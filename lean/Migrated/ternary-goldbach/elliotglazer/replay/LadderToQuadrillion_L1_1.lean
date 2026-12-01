module
public import LadderCheck
public import LadderToQuadrillion_L0_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c128 : Covers 985622781100037 987314764112897 := ranges rs128 987214435581953 (prime_of_thm2B (R := 235370263) (k := 489238) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c144 : Covers 984024164073477 985723109630977 := ranges rs144 985622781100033 (prime_of_thm2B (R := 234990783) (k := 109758) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c160 : Covers 982426637565957 984124492604417 := ranges rs160 984024164073473 (prime_of_thm2B (R := 234609643) (k := 8117226) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c176 : Covers 980828314140677 982526966096897 := ranges rs176 982426637565953 (prime_of_thm2B (R := 234228763) (k := 7736346) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c192 : Covers 979232297582597 980928642671617 := ranges rs192 980828314140673 (prime_of_thm2B (R := 233847693) (k := 7355276) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c208 : Covers 977636029366277 979332626113537 := ranges rs208 979232297582593 (prime_of_thm2B (R := 233467173) (k := 6974756) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c224 : Covers 976046723694597 977736357897217 := ranges rs224 977636029366273 (prime_of_thm2B (R := 233086593) (k := 6594176) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c240 : Covers 974448442212357 976147052225537 := ranges rs240 976046723694593 (prime_of_thm2B (R := 232707673) (k := 6215256) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
