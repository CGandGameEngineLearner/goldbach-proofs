module
public import LadderCheck
public import LadderToQuadrillion_L0_73
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9344 : Covers 65655046930437 67354789405697 := ranges rs9344 67254460874753 (prime_of_thm2B (R := 16034713) (k := 7646104) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9360 : Covers 64058149568517 65755375461377 := ranges rs9360 65655046930433 (prime_of_thm2B (R := 15653383) (k := 7264774) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9376 : Covers 62461755523077 64158478099457 := ranges rs9376 64058149568513 (prime_of_thm2B (R := 15272653) (k := 6884044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9392 : Covers 60863809585157 62562084054017 := ranges rs9392 62461755523073 (prime_of_thm2B (R := 14892043) (k := 6503434) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9408 : Covers 59264647299077 60964138116097 := ranges rs9408 60863809585153 (prime_of_thm2B (R := 14511063) (k := 6122454) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9424 : Covers 57667540221957 59364975830017 := ranges rs9424 59264647299073 (prime_of_thm2B (R := 14129793) (k := 5741184) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9440 : Covers 56066574385157 57767868752897 := ranges rs9440 57667540221953 (prime_of_thm2B (R := 13749013) (k := 5360404) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9456 : Covers 54470348111877 56166902916097 := ranges rs9456 56066574385153 (prime_of_thm2B (R := 13367313) (k := 4978704) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
