module
public import LadderCheck
public import LadderToQuadrillion_L0_78
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9984 : Covers 1750589243397 3449325085697 := ranges rs9984 3348996554753 (prime_of_thm2B (R := 798463) (k := 798463) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c10000 : Covers 150881697797 1850917774337 := ranges rs10000 1750589243393 (prime_of_thm2B (R := 417373) (k := 417373) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c10016 : Covers 51602522117 251210228737 := ranges rs10016 150881697793 (prime_of_thm2B (R := 35973) (k := 35973) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
