module
public import LadderCheck
public import LadderToQuadrillion_L0_53
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6784 : Covers 321247460196357 322944182772737 := ranges rs6784 322843854241793 (prime_of_thm2B (R := 76971973) (k := 1474500) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6800 : Covers 319651150036997 321347788727297 := ranges rs6800 321247460196353 (prime_of_thm2B (R := 76591363) (k := 1093890) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6816 : Covers 318052742725637 319751478567937 := ranges rs6816 319651150036993 (prime_of_thm2B (R := 76210773) (k := 713300) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6832 : Covers 316454838730757 318153071256577 := ranges rs6832 318052742725633 (prime_of_thm2B (R := 75829683) (k := 332210) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6848 : Covers 314854711754757 316555167261697 := ranges rs6848 316454838730753 (prime_of_thm2B (R := 75448713) (k := 8339848) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6864 : Covers 313255046152197 314955040285697 := ranges rs6864 314854711754753 (prime_of_thm2B (R := 75067213) (k := 7958348) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6880 : Covers 311657519644677 313355374683137 := ranges rs6880 313255046152193 (prime_of_thm2B (R := 74685823) (k := 7576958) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6896 : Covers 310062090289157 311757848175617 := ranges rs6896 311657519644673 (prime_of_thm2B (R := 74304943) (k := 7196078) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
