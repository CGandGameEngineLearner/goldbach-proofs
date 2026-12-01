module
public import LadderCheck
public import LadderToQuadrillion_L0_61
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7808 : Covers 219015075069957 220712678450177 := ranges rs7808 220612349919233 (prime_of_thm2B (R := 52598083) (k := 2266434) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7824 : Covers 217416541929477 219115403600897 := ranges rs7824 219015075069953 (prime_of_thm2B (R := 52217263) (k := 1885614) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7840 : Covers 215825516593157 217516870460417 := ranges rs7840 217416541929473 (prime_of_thm2B (R := 51836143) (k := 1504494) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7856 : Covers 214227151224837 215925845124097 := ranges rs7856 215825516593153 (prime_of_thm2B (R := 51456813) (k := 1125164) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7872 : Covers 212629079457797 214327479755777 := ranges rs7872 214227151224833 (prime_of_thm2B (R := 51075733) (k := 744084) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7888 : Covers 211029329969157 212729407988737 := ranges rs7888 212629079457793 (prime_of_thm2B (R := 50694723) (k := 363074) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7904 : Covers 209429370765317 211129658500097 := ranges rs7904 211029329969153 (prime_of_thm2B (R := 50313313) (k := 8370272) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7920 : Covers 207833983352837 209529699296257 := ranges rs7920 209429370765313 (prime_of_thm2B (R := 49931853) (k := 7988812) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
