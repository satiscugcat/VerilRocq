module tb;
  logic clk = 0, a, y;
  stale dut(.clk(clk), .a(a), .y(y));
  initial begin
    a = 0; #1 clk = 1; #1 clk = 0;   // r := 0
    #1 $display("t=%0t start (like st0):       a=%b y=%b", $time, a, y);
    a = 1; #1;                       // input time slot
    $display("t=%0t after input slot:      a=%b y=%b", $time, a, y);
    clk = 1; #1;                     // clock time slot
    $display("t=%0t after clock slot:      a=%b y=%b", $time, a, y);
    if (y !== 1'b1) $fatal(1, "y is stale");
    $display("PASS: y shows the new register value right after the clock edge");
    $finish;
  end
endmodule
