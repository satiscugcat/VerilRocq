module tb;
  logic a, y, u, w;
  int nu = 0, nw = 0, ny = 0;
  feedback dut(.a(a), .y(y), .u(u), .w(w));
  always @(u) nu++;
  always @(w) nw++;
  always @(y) ny++;
  task show; $display("t=%0t a=%b u=%b w=%b y=%b  value changes so far: u=%0d w=%0d y=%0d",
                      $time, a, u, w, y, nu, nw, ny); endtask
  initial begin
    a = 0; #1 show();
    a = 1; #1 show(); if (y !== 1'b1) $fatal(1, "y did not follow a");
    a = 0; #1 show(); if (y !== 1'b0) $fatal(1, "y did not follow a");
    $display("PASS: every input time slot settled, y follows a");
    $finish;
  end
endmodule
