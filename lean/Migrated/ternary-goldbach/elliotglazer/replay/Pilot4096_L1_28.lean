module
public import LadderCheck
public import Pilot4096_L0_28
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3584 : Covers 99999641580813156357 99999643273341428737 := ranges rs3584 99999643173012897793 (prime_of_thm2B (R := 23841772835973) (k := 6722691) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3600 : Covers 99999639989200617477 99999641681141687297 := ranges rs3600 99999641580813156353 (prime_of_thm2B (R := 23841772456363) (k := 6343081) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3616 : Covers 99999638394568179717 99999640089529148417 := ranges rs3616 99999639989200617473 (prime_of_thm2B (R := 23841772076893) (k := 5963611) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3632 : Covers 99999636798551621637 99999638494896710657 := ranges rs3632 99999638394568179713 (prime_of_thm2B (R := 23841771696703) (k := 5583420) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3648 : Covers 99999635202367291397 99999636898880152577 := ranges rs3648 99999636798551621633 (prime_of_thm2B (R := 23841771316183) (k := 5202900) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3664 : Covers 99999633617423695877 99999635302695822337 := ranges rs3664 99999635202367291393 (prime_of_thm2B (R := 23841770935623) (k := 4822340) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3680 : Covers 99999632023672061957 99999633717752226817 := ranges rs3680 99999633617423695873 (prime_of_thm2B (R := 23841770557743) (k := 4444460) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3696 : Covers 99999630427697446917 99999632124000592897 := ranges rs3696 99999632023672061953 (prime_of_thm2B (R := 23841770177763) (k := 4064480) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
