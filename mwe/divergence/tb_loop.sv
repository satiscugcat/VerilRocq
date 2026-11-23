module tb;
  logic a, x;
  loop dut(.a(a), .x(x));
  initial begin
    a = 0; #1 $display("t=%0t a=%b x=%b", $time, a, x);
    a = 1; #1 $display("t=%0t a=%b x=%b", $time, a, x);
    $finish;
  end
endmodule
