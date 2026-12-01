module
public import LadderCheck
public import Pilot4096_L0_18
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2304 : Covers 99999769092981522437 99999770787061687297 := ranges rs2304 99999770686733156353 (prime_of_thm2B (R := 23841803237613) (k := 3569897) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2320 : Covers 99999767502920876037 99999769193310053377 := ranges rs2320 99999769092981522433 (prime_of_thm2B (R := 23841802857633) (k := 3189917) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2336 : Covers 99999765904219963397 99999767603249406977 := ranges rs2336 99999767502920876033 (prime_of_thm2B (R := 23841802478533) (k := 2810816) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2352 : Covers 99999764311642734597 99999766004548494337 := ranges rs2352 99999765904219963393 (prime_of_thm2B (R := 23841802097373) (k := 2429656) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2368 : Covers 99999762718352474117 99999764411971265537 := ranges rs2368 99999764311642734593 (prime_of_thm2B (R := 23841801717673) (k := 2049955) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2384 : Covers 99999761129550118917 99999762818681005057 := ranges rs2384 99999762718352474113 (prime_of_thm2B (R := 23841801337803) (k := 1670084) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2400 : Covers 99999759540328333317 99999761229878649857 := ranges rs2400 99999761129550118913 (prime_of_thm2B (R := 23841800959003) (k := 1291282) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2416 : Covers 99999757942298509317 99999759640656864257 := ranges rs2416 99999759540328333313 (prime_of_thm2B (R := 23841800580103) (k := 912378) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
