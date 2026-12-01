module
public import LadderCheck
public import Pilot4096_L0_16
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2048 : Covers 99999794587597012997 99999796282222437377 := ranges rs2048 99999796181893906433 (prime_of_thm2B (R := 23841809316133) (k := 1259803) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2064 : Covers 99999792995145613317 99999794687925543937 := ranges rs2064 99999794587597012993 (prime_of_thm2B (R := 23841808936023) (k := 879690) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2080 : Covers 99999791403784732677 99999793095474144257 := ranges rs2080 99999792995145613313 (prime_of_thm2B (R := 23841808556353) (k := 500010) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2096 : Covers 99999789811501105157 99999791504113263617 := ranges rs2096 99999791403784732673 (prime_of_thm2B (R := 23841808176943) (k := 120528) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2112 : Covers 99999788223160123397 99999789911829636097 := ranges rs2112 99999789811501105153 (prime_of_thm2B (R := 23841807797313) (k := 8129599) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2128 : Covers 99999786626011103237 99999788323488654337 := ranges rs2128 99999788223160123393 (prime_of_thm2B (R := 23841807418623) (k := 7750909) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2144 : Covers 99999785033391931397 99999786726339634177 := ranges rs2144 99999786626011103233 (prime_of_thm2B (R := 23841807037833) (k := 7370119) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2160 : Covers 99999783439514468357 99999785133720462337 := ranges rs2160 99999785033391931393 (prime_of_thm2B (R := 23841806658123) (k := 6990409) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
