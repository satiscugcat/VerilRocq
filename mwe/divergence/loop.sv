// Control: a genuine combinational loop. For a = 1 it oscillates.
module loop(input logic a, output logic x);
  assign x = a ? ~x : 1'b0;
endmodule
