module
public import LadderCheck
public import LadderToQuadrillion_L0_42
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5376 : Covers 461812176781317 463512170914817 := ranges rs5376 463411842383873 (prime_of_thm2B (R := 110485993) (k := 1434088) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5392 : Covers 460214398615557 461912505312257 := ranges rs5392 461812176781313 (prime_of_thm2B (R := 110104603) (k := 1052698) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5408 : Covers 458616830164997 460314727146497 := ranges rs5408 460214398615553 (prime_of_thm2B (R := 109723663) (k := 671758) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5424 : Covers 457026601746437 458717158695937 := ranges rs5424 458616830164993 (prime_of_thm2B (R := 109342773) (k := 290868) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5440 : Covers 455427439460357 457126930277377 := ranges rs5440 457026601746433 (prime_of_thm2B (R := 108963633) (k := 8300336) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5456 : Covers 453827899686917 455527767991297 := ranges rs5456 455427439460353 (prime_of_thm2B (R := 108582363) (k := 7919066) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5472 : Covers 452231253983237 453928228217857 := ranges rs5472 453827899686913 (prime_of_thm2B (R := 108201003) (k := 7537706) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5488 : Covers 450636663488517 452331582514177 := ranges rs5488 452231253983233 (prime_of_thm2B (R := 107820333) (k := 7157036) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
