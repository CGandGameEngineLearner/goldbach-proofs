module
public import LadderCheck
public import LadderToQuadrillion_L0_8
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1024 : Covers 896195941629957 897890525111297 := ranges rs1024 897790196580353 (prime_of_thm2B (R := 214049863) (k := 4334662) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1040 : Covers 894599505641477 896296270160897 := ranges rs1040 896195941629953 (prime_of_thm2B (R := 213669763) (k := 3954562) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1056 : Covers 893000511127557 894699834172417 := ranges rs1056 894599505641473 (prime_of_thm2B (R := 213289143) (k := 3573942) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1072 : Covers 891400677752837 893100839658497 := ranges rs1072 893000511127553 (prime_of_thm2B (R := 212907913) (k := 3192712) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1088 : Covers 889805416169477 891501006283777 := ranges rs1088 891400677752833 (prime_of_thm2B (R := 212526483) (k := 2811282) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1104 : Covers 888209902927877 889905744700417 := ranges rs1104 889805416169473 (prime_of_thm2B (R := 212146143) (k := 2430942) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1120 : Covers 886616025464837 888310231458817 := ranges rs1120 888209902927873 (prime_of_thm2B (R := 211765743) (k := 2050542) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1136 : Covers 885017995640837 886716353995777 := ranges rs1136 886616025464833 (prime_of_thm2B (R := 211385733) (k := 1670532) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
