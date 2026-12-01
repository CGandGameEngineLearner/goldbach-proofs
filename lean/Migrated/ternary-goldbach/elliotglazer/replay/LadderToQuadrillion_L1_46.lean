module
public import LadderCheck
public import LadderToQuadrillion_L0_46
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5888 : Covers 410721863073797 412419466454017 := ranges rs5888 412319137923073 (prime_of_thm2B (R := 98304543) (k := 6029854) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5904 : Covers 409122574958597 410822191604737 := ranges rs5904 410721863073793 (prime_of_thm2B (R := 97923723) (k := 5649034) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5920 : Covers 407524293476357 409222903489537 := ranges rs5920 409122574958593 (prime_of_thm2B (R := 97542423) (k := 5267734) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5936 : Covers 405924753702917 407624622007297 := ranges rs5936 407524293476353 (prime_of_thm2B (R := 97161363) (k := 4886674) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5952 : Covers 404328275771397 406025082233857 := ranges rs5952 405924753702913 (prime_of_thm2B (R := 96780003) (k := 4505314) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5968 : Covers 402727855194117 404428604302337 := ranges rs5968 404328275771393 (prime_of_thm2B (R := 96399373) (k := 4124684) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5984 : Covers 401128399306757 402828183725057 := ranges rs5984 402727855194113 (prime_of_thm2B (R := 96017803) (k := 3743114) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6000 : Covers 399529153134597 401228727837697 := ranges rs6000 401128399306753 (prime_of_thm2B (R := 95636463) (k := 3361774) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
