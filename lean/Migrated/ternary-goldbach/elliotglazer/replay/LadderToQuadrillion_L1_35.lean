module
public import LadderCheck
public import LadderToQuadrillion_L0_35
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4480 : Covers 551236373839877 552932844758017 := ranges rs4480 552832516227073 (prime_of_thm2B (R := 131805543) (k := 5976422) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4496 : Covers 549639728136197 551336702370817 := ranges rs4496 551236373839873 (prime_of_thm2B (R := 131424993) (k := 5595872) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4512 : Covers 548044214894597 549740056667137 := ranges rs4512 549639728136193 (prime_of_thm2B (R := 131044323) (k := 5215202) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4528 : Covers 546450463260677 548144543425537 := ranges rs4528 548044214894593 (prime_of_thm2B (R := 130663923) (k := 4834802) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4544 : Covers 544852433436677 546550791791617 := ranges rs4544 546450463260673 (prime_of_thm2B (R := 130283943) (k := 4454822) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4560 : Covers 543256794365957 544952761967617 := ranges rs4560 544852433436673 (prime_of_thm2B (R := 129902943) (k := 4073822) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4576 : Covers 541662161928197 543357122896897 := ranges rs4576 543256794365953 (prime_of_thm2B (R := 129522513) (k := 3693392) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4592 : Covers 540067906977797 541762490459137 := ranges rs4592 541662161928193 (prime_of_thm2B (R := 129142323) (k := 3313202) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
