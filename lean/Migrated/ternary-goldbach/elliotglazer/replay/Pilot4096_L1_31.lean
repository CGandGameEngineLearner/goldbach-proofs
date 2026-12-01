module
public import LadderCheck
public import Pilot4096_L0_31
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3968 : Covers 99999603330773942277 99999605028251493377 := ranges rs3968 99999604927922962433 (prime_of_thm2B (R := 23841763717633) (k := 5992959) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3984 : Covers 99999601733582979077 99999603431102473217 := ranges rs3984 99999603330773942273 (prime_of_thm2B (R := 23841763336843) (k := 5612168) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4000 : Covers 99999600141886554117 99999601833911510017 := ranges rs4000 99999601733582979073 (prime_of_thm2B (R := 23841762956043) (k := 5231368) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4016 : Covers 99999598549477097477 99999600242215085057 := ranges rs4016 99999600141886554113 (prime_of_thm2B (R := 23841762576553) (k := 4851878) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4032 : Covers 99999596954383286277 99999598649805628417 := ranges rs4032 99999598549477097473 (prime_of_thm2B (R := 23841762196893) (k := 4472218) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4048 : Covers 99999595361218854917 99999597054711817217 := ranges rs4048 99999596954383286273 (prime_of_thm2B (R := 23841761816593) (k := 4091918) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4064 : Covers 99999593771032379397 99999595461547385857 := ranges rs4064 99999595361218854913 (prime_of_thm2B (R := 23841761436753) (k := 3712077) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4080 : Covers 99999592175351365637 99999593871360910337 := ranges rs4080 99999593771032379393 (prime_of_thm2B (R := 23841761057623) (k := 3332947) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
