module
public import LadderCheck
public import LadderToQuadrillion_L0_62
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7936 : Covers 206235869642757 207934311883777 := ranges rs7936 207833983352833 (prime_of_thm2B (R := 49551483) (k := 7608442) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7952 : Covers 204637588160517 206336198173697 := ranges rs7952 206235869642753 (prime_of_thm2B (R := 49170463) (k := 7227422) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7968 : Covers 203039138906117 204737916691457 := ranges rs7968 204637588160513 (prime_of_thm2B (R := 48789403) (k := 6846362) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7984 : Covers 201441276854277 203139467437057 := ranges rs7984 203039138906113 (prime_of_thm2B (R := 48408303) (k := 6465262) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8000 : Covers 199842701770757 201541605385217 := ranges rs8000 201441276854273 (prime_of_thm2B (R := 48027343) (k := 6084302) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8016 : Covers 198243833085957 199943030301697 := ranges rs8016 199842701770753 (prime_of_thm2B (R := 47646213) (k := 5703172) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8032 : Covers 196645677432837 198344161616897 := ranges rs8032 198243833085953 (prime_of_thm2B (R := 47265013) (k := 5321972) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8048 : Covers 195045005197317 196746005963777 := ranges rs8048 196645677432833 (prime_of_thm2B (R := 46883983) (k := 4940942) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
