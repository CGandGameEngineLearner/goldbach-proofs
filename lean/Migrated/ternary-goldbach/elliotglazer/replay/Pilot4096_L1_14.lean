module
public import LadderCheck
public import Pilot4096_L0_14
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1792 : Covers 99999820086868180997 99999821779983655937 := ranges rs1792 99999821679655124993 (prime_of_thm2B (R := 23841815395273) (k := 7338951) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1808 : Covers 99999818491354939397 99999820187196711937 := ranges rs1808 99999820086868180993 (prime_of_thm2B (R := 23841815015523) (k := 6959201) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1824 : Covers 99999816896470843397 99999818591683470337 := ranges rs1824 99999818491354939393 (prime_of_thm2B (R := 23841814635123) (k := 6578801) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1840 : Covers 99999815305613279237 99999816996799374337 := ranges rs1840 99999816896470843393 (prime_of_thm2B (R := 23841814254873) (k := 6198551) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1856 : Covers 99999813713036050437 99999815405941810177 := ranges rs1856 99999815305613279233 (prime_of_thm2B (R := 23841813875583) (k := 5819261) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1872 : Covers 99999812118781100037 99999813813364581377 := ranges rs1872 99999813713036050433 (prime_of_thm2B (R := 23841813495883) (k := 5439560) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1888 : Covers 99999810527420219397 99999812219109630977 := ranges rs1888 99999812118781100033 (prime_of_thm2B (R := 23841813115783) (k := 5059460) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1904 : Covers 99999808937024028677 99999810627748750337 := ranges rs1904 99999810527420219393 (prime_of_thm2B (R := 23841812736373) (k := 4680050) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
