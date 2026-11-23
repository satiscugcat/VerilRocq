# Where the Coq standard model diverges from real tools

Two small designs on which the standard model in
`src/Lang/Equiv/Standard.v` disagrees with simulation and synthesis.
Each design mirrors a Coq example in `src/Lang/Equiv/Sig/Prototype.v`
(logical path `Pfv.Lang.Equiv.Sig.Prototype`).
A third design is a control: a genuine combinational loop.

Run with `./run.sh`. It needs Verilator ≥ 5 and Yosys; tested with
Verilator 5.054 and Yosys 0.66. Each design is checked three ways:

1. RTL simulation (Verilator);
2. Yosys loop check (`check`, `ltp`) on the flattened design;
3. gate-level simulation of the Yosys netlist.

## 1. Feedback through an instance (`feedback.sv`)

```verilog
module child(input logic i1, i2, output logic o1, o2);
  assign o1 = i1;  assign o2 = i2;
endmodule
module feedback(input logic a, output logic y, u, w);
  child c(.i1(a), .o1(u), .i2(w), .o2(y));
  assign w = u;
endmodule
```

The signal graph `a -> u -> w -> y` is acyclic. The process graph
(instance `c` ↔ `assign`) is cyclic.

- **Coq model:** no input time slot finishes, from any state, for any
  input. Every update wakes the sensitive processes even if no value
  changed, so `c` and `assign` wake each other forever.
  [`Feedback.input_slot_diverges`](../../src/Lang/Equiv/Sig/Prototype.v#L447):
  ```coq
  Theorem input_slot_diverges: forall st0 ins1 t,
    hfind [HEltVid 0%nat] st0 <> None -> hfind [HEltVid 0%nat] (HMapStr ins1) <> None ->
    ~ ExecTimeSlot ds fs ms ps st0 (inputsR ps ins1) (nilR ps) t.
  ```
  Key `0` is `a`, and `ps` are the processes of `feedback`. Hence the
  conclusion of `executable_clock_equiv` fails here:
  [`Feedback.conclusion_false`](../../src/Lang/Equiv/Sig/Prototype.v#L462).
- **Verilator, RTL and gates:** each input slot settles after one value
  change per signal, with no `UNOPTFLAT` warning.
  ```
  t=1 a=0 u=0 w=0 y=0  value changes so far: u=0 w=0 y=0
  t=2 a=1 u=1 w=1 y=1  value changes so far: u=1 w=1 y=1
  t=3 a=0 u=0 w=0 y=0  value changes so far: u=2 w=2 y=2
  PASS: every input time slot settled, y follows a
  ```
- **Yosys:** `Found and reported 0 problems` (no logic loop). The netlist
  is `assign u = a; assign w = a; assign y = a;`.

## 2. Stateful child with a registered output (`stale.sv`)

```verilog
module child(input logic clk, i, output logic o);
  logic r;
  always_ff @(posedge clk) r <= i;
  assign o = r;
endmodule
module stale(input logic clk, a, output logic y);
  child c(.clk(clk), .i(a), .o(y));
endmodule
```

The Coq child has no `clk` port, because the model treats every
instance as clocked.

- **Coq model:** from `a=1, r=0, y=0`, *every* run of the input slot
  followed by the clock slot ends with `y=0`, while the source
  semantics' next state has `y=1`.
  [`StaleRegister.every_run_stale`](../../src/Lang/Equiv/Sig/Prototype.v#L849):
  ```coq
  Theorem every_run_stale: forall mid' t,
    ExecTimeSlot ds fs ms ps st0 (inputsR ps ins) (nilR ps) mid' ->
    ExecTimeSlot ds fs ms ps mid' (clkR ps) (nilR ps) t ->
    hfind [HEltVid 1%nat] t = Some zero /\
    forall src, ExecutableStateOf ds fs ms circuit ins flops1 src ->
      hfind [HEltVid 1%nat] src = Some one.
  ```
  Key `1` is `y`; `st0` is `a=1, r=0, y=0`; `flops1` is `r=1`, the
  source semantics' next register state. One such run ends with `r=1`,
  `y=0` ([`input_slot`](../../src/Lang/Equiv/Sig/Prototype.v#L553), [`clock_slot`](../../src/Lang/Equiv/Sig/Prototype.v#L568)). No source
  state has that shape, so the conclusion of `executable_clock_equiv`
  fails for every `flops1`
  ([`StaleRegister.conclusion_false`](../../src/Lang/Equiv/Sig/Prototype.v#L608)). The cause: at the
  posedge the instance's outputs are discarded and only its state
  update is scheduled. Nothing re-evaluates the instance afterwards.
- **Verilator, RTL and gates:** `y` shows the new register value right
  after the edge.
  ```
  t=3 start (like st0):       a=0 y=0
  t=4 after input slot:      a=1 y=0
  t=5 after clock slot:      a=1 y=1
  PASS: y shows the new register value right after the clock edge
  ```
- **Yosys:** no logic loop. The netlist is `always @(posedge clk) y <= a;`,
  so `y` is the register itself.

## 3. Control: a genuine loop (`loop.sv`)

`assign x = a ? ~x : 1'b0;` oscillates when `a = 1`. Here the real
tools report what the Coq model reports for design 1:

```
%Warning-UNOPTFLAT: loop.sv:2:41: Signal unoptimizable: Circular combinational logic: 'tb.dut.x'
%Error-DIDNOTCONVERGE: Active region did not converge after '--converge-limit' of 10000 tries
Warning: found logic loop in module loop:
```

## Summary

| design   | Coq standard model                  | Verilator (RTL, gates) | Yosys      |
|----------|-------------------------------------|------------------------|------------|
| feedback | never settles                       | settles, `y = a`       | no loop    |
| stale    | `y` stale after the edge, every run | `y` = new register     | no loop    |
| loop     | —                                   | does not converge      | logic loop |
