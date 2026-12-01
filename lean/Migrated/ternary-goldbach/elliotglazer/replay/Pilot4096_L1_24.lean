module
public import LadderCheck
public import Pilot4096_L0_24
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3072 : Covers 99999692575706447877 99999694266515055617 := ranges rs3072 99999694166186524673 (prime_of_thm2B (R := 23841784993693) (k := 2103191) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3088 : Covers 99999690978305769477 99999692676034978817 := ranges rs3088 99999692575706447873 (prime_of_thm2B (R := 23841784614493) (k := 1723990) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3104 : Covers 99999689390300332037 99999691078634300417 := ranges rs3104 99999690978305769473 (prime_of_thm2B (R := 23841784233643) (k := 1343138) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3120 : Covers 99999687801078546437 99999689490628862977 := ranges rs3120 99999689390300332033 (prime_of_thm2B (R := 23841783855033) (k := 964525) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3136 : Covers 99999686206110564357 99999687901407077377 := ranges rs3136 99999687801078546433 (prime_of_thm2B (R := 23841783476133) (k := 585617) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3152 : Covers 99999684611603955717 99999686306439095297 := ranges rs3152 99999686206110564353 (prime_of_thm2B (R := 23841783095863) (k := 205311) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3168 : Covers 99999683016845688837 99999684711932486657 := ranges rs3168 99999684611603955713 (prime_of_thm2B (R := 23841782715703) (k := 8213813) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3184 : Covers 99999681423094054917 99999683117174219777 := ranges rs3184 99999683016845688833 (prime_of_thm2B (R := 23841782335483) (k := 7833593) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
