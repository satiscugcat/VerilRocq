#!/usr/bin/env bash
# Simulate and synthesize the divergence examples.
# Requires verilator (>= 5, for --timing) and yosys.
# Build products go to $BUILD (default: ./build).
set -u
cd "$(dirname "$0")"
BUILD=${BUILD:-build}
mkdir -p "$BUILD"

sim() { # sim <name> <tb> <design files...>
  local name=$1 tb=$2; shift 2
  echo "--- verilator: $name"
  if ! verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style \
       --top-module tb -Mdir "$BUILD/$name" -o sim "$tb" "$@" \
       > "$BUILD/$name.build.log" 2>&1; then
    echo "build failed, see $BUILD/$name.build.log"; return
  fi
  grep -h "%Warning-UNOPTFLAT" "$BUILD/$name.build.log" | head -1
  timeout 20 "$BUILD/$name/sim" 2>&1 | grep -v "^- " || true
}

synth() { # synth <top> <file> : loop check on the flattened RTL, then a netlist
  local top=$1 file=$2
  echo "--- yosys: $top"
  yosys -q -p "read_verilog -sv $file; hierarchy -top $top; proc; flatten; opt;
               tee -o $BUILD/$top.check.log check; tee -o $BUILD/$top.ltp.log ltp -noff;
               synth -top $top; opt_clean -purge;
               write_verilog -noattr $BUILD/${top}_netlist.v" > "$BUILD/$top.yosys.log" 2>&1
  grep -hE "logic loop|Found and reported" "$BUILD/$top.check.log"
  grep -h "Longest topological path" "$BUILD/$top.ltp.log"
}

echo "=== 1. Feedback through an instance (acyclic signal graph)"
sim feedback_rtl tb_feedback.sv feedback.sv
synth feedback feedback.sv
sim feedback_gates tb_feedback.sv "$BUILD/feedback_netlist.v"
echo "netlist:"; grep -E "assign|always" "$BUILD/feedback_netlist.v"

echo; echo "=== 2. Stateful child with a registered output"
sim stale_rtl tb_stale.sv stale.sv
synth stale stale.sv
sim stale_gates tb_stale.sv "$BUILD/stale_netlist.v"
echo "netlist:"; grep -E "assign|always|<=" "$BUILD/stale_netlist.v"

echo; echo "=== 3. Control: a genuine combinational loop"
sim loop_rtl tb_loop.sv loop.sv
synth loop loop.sv
