module
public import LadderCheck
public import Pilot4096_L0_10
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1280 : Covers 99999871106298150917 99999872795722638337 := ranges rs1280 99999872695394107393 (prime_of_thm2B (R := 23841827558373) (k := 2724832) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1296 : Covers 99999869510281592837 99999871206626681857 := ranges rs1296 99999871106298150913 (prime_of_thm2B (R := 23841827179503) (k := 2345962) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1312 : Covers 99999867915313610757 99999869610610123777 := ranges rs1312 99999869510281592833 (prime_of_thm2B (R := 23841826798983) (k := 1965441) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1328 : Covers 99999866321142546437 99999868015642141697 := ranges rs1328 99999867915313610753 (prime_of_thm2B (R := 23841826418713) (k := 1585169) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1344 : Covers 99999864724119355397 99999866421471077377 := ranges rs1344 99999866321142546433 (prime_of_thm2B (R := 23841826038633) (k := 1205087) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1360 : Covers 99999863134436196357 99999864824447886337 := ranges rs1360 99999864724119355393 (prime_of_thm2B (R := 23841825657873) (k := 824323) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1376 : Covers 99999861540810391557 99999863234764727297 := ranges rs1376 99999863134436196353 (prime_of_thm2B (R := 23841825278863) (k := 445301) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1392 : Covers 99999859949407567877 99999861641138922497 := ranges rs1392 99999861540810391553 (prime_of_thm2B (R := 23841824898913) (k := 65202) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
