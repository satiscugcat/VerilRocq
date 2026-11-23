// Mirrors Prototype.StaleRegister: the child's output is its register.
// (The Coq model's instance is implicitly clocked; real Verilog needs clk.)
module child(input logic clk, input logic i, output logic o);
  logic r;
  always_ff @(posedge clk) r <= i;
  assign o = r;
endmodule

module stale(input logic clk, input logic a, output logic y);
  child c(.clk(clk), .i(a), .o(y));
endmodule
