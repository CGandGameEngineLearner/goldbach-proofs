module
public import LadderCheck
public import LadderToQuadrillion_L0_45
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5760 : Covers 423494441500677 425194813121537 := ranges rs5760 425094484590593 (prime_of_thm2B (R := 101350423) (k := 687126) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5776 : Covers 421903919480837 423594770031617 := ranges rs5776 423494441500673 (prime_of_thm2B (R := 100968943) (k := 305646) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5792 : Covers 420306812403717 422004248011777 := ranges rs5792 421903919480833 (prime_of_thm2B (R := 100589733) (k := 8315044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5808 : Covers 418707104858117 420407140934657 := ranges rs5808 420306812403713 (prime_of_thm2B (R := 100208953) (k := 7934264) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5824 : Covers 417112262705157 418807433389057 := ranges rs5824 418707104858113 (prime_of_thm2B (R := 99827553) (k := 7552864) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5840 : Covers 415514694254597 417212591236097 := ranges rs5840 417112262705153 (prime_of_thm2B (R := 99447313) (k := 7172624) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5856 : Covers 413918467981317 415615022785537 := ranges rs5856 415514694254593 (prime_of_thm2B (R := 99066423) (k := 6791734) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5872 : Covers 412319137923077 414018796512257 := ranges rs5872 413918467981313 (prime_of_thm2B (R := 98685853) (k := 6411164) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
