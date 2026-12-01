module
public import LadderCheck
public import LadderToQuadrillion_L0_4
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c512 : Covers 947304794161157 949000635933697 := ranges rs512 948900307402753 (prime_of_thm2B (R := 226235463) (k := 8131654) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c528 : Covers 945707687084037 947405122692097 := ranges rs528 947304794161153 (prime_of_thm2B (R := 225855063) (k := 7751254) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c544 : Covers 944111418867717 945808015614977 := ranges rs544 945707687084033 (prime_of_thm2B (R := 225474283) (k := 7370474) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c560 : Covers 942514605391877 944211747398657 := ranges rs560 944111418867713 (prime_of_thm2B (R := 225093703) (k := 6989894) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c576 : Covers 940917078884357 942614933922817 := ranges rs576 942514605391873 (prime_of_thm2B (R := 224712993) (k := 6609184) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c592 : Covers 939316406648837 941017407415297 := ranges rs592 940917078884353 (prime_of_thm2B (R := 224332113) (k := 6228304) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c608 : Covers 937719299571717 939416735179777 := ranges rs608 939316406648833 (prime_of_thm2B (R := 223950483) (k := 5846674) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c624 : Covers 936123115241477 937819628102657 := ranges rs624 937719299571713 (prime_of_thm2B (R := 223569703) (k := 5465894) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
