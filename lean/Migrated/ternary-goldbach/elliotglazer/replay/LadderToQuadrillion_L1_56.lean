module
public import LadderCheck
public import LadderToQuadrillion_L0_56
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7168 : Covers 282910934433797 284606818149377 := ranges rs7168 284506489618433 (prime_of_thm2B (R := 67831633) (k := 722768) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7184 : Covers 281313701527557 283011262964737 := ranges rs7184 282910934433793 (prime_of_thm2B (R := 67451223) (k := 342358) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7200 : Covers 279715671703557 281414030058497 := ranges rs7200 281313701527553 (prime_of_thm2B (R := 67070413) (k := 8350156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7216 : Covers 278118396854277 279816000234497 := ranges rs7216 279715671703553 (prime_of_thm2B (R := 66689413) (k := 7969156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7232 : Covers 276519234568197 278218725385217 := ranges rs7232 278118396854273 (prime_of_thm2B (R := 66308593) (k := 7588336) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7248 : Covers 274921582231557 276619563099137 := ranges rs7248 276519234568193 (prime_of_thm2B (R := 65927323) (k := 7207066) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7264 : Covers 273320909996037 275021910762497 := ranges rs7264 274921582231553 (prime_of_thm2B (R := 65546413) (k := 6826156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7280 : Covers 271727032532997 273421238526977 := ranges rs7280 273320909996033 (prime_of_thm2B (R := 65164783) (k := 6444526) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
