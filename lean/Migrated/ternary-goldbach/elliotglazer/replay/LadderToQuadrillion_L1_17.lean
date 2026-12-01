module
public import LadderCheck
public import LadderToQuadrillion_L0_17
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2176 : Covers 781207503634437 782906575021057 := ranges rs2176 782806246490113 (prime_of_thm2B (R := 186635553) (k := 2086176) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2192 : Covers 779607838031877 781307832165377 := ranges rs2192 781207503634433 (prime_of_thm2B (R := 186254383) (k := 1705006) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2208 : Covers 778014463885317 779708166562817 := ranges rs2208 779607838031873 (prime_of_thm2B (R := 185872993) (k := 1323616) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2224 : Covers 776419076472837 778114792416257 := ranges rs2224 778014463885313 (prime_of_thm2B (R := 185493103) (k := 943726) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2240 : Covers 774820627218437 776519405003777 := ranges rs2240 776419076472833 (prime_of_thm2B (R := 185112733) (k := 563356) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2256 : Covers 773223897628677 774920955749377 := ranges rs2256 774820627218433 (prime_of_thm2B (R := 184731633) (k := 182256) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2272 : Covers 771623854538757 773324226159617 := ranges rs2272 773223897628673 (prime_of_thm2B (R := 184350943) (k := 8190174) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2288 : Covers 770027712151557 771724183069697 := ranges rs2288 771623854538753 (prime_of_thm2B (R := 183969463) (k := 7808694) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
