// Mirrors Prototype.Feedback (src/Lang/Equiv/Sig/Prototype.v).
// Signal graph a -> u -> w -> y is acyclic; the process graph
// (instance c <-> assign) is cyclic.
module child(input logic i1, input logic i2, output logic o1, output logic o2);
  assign o1 = i1;
  assign o2 = i2;
endmodule

module feedback(input logic a, output logic y, output logic u, output logic w);
  child c(.i1(a), .o1(u), .i2(w), .o2(y));
  assign w = u;
endmodule
