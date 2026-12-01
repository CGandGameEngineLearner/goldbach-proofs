module
public import LadderCheck
public import LadderToQuadrillion_L0_39
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4992 : Covers 500138090954757 501834184385537 := ranges rs4992 501733855854593 (prime_of_thm2B (R := 119622673) (k := 2182160) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5008 : Covers 498543542403077 500238419485697 := ranges rs5008 500138090954753 (prime_of_thm2B (R := 119242213) (k := 1801700) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5024 : Covers 496945386749957 498643870934017 := ranges rs5024 498543542403073 (prime_of_thm2B (R := 118862043) (k := 1421530) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5040 : Covers 495345217830917 497045715280897 := ranges rs5040 496945386749953 (prime_of_thm2B (R := 118481013) (k := 1040500) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5056 : Covers 493747859095557 495445546361857 := ranges rs5056 495345217830913 (prime_of_thm2B (R := 118099503) (k := 658990) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5072 : Covers 492148193492997 493848187626497 := ranges rs5072 493747859095553 (prime_of_thm2B (R := 117718663) (k := 278150) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5088 : Covers 490553057738757 492248522023937 := ranges rs5088 492148193492993 (prime_of_thm2B (R := 117337273) (k := 8285368) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5104 : Covers 488953979338757 490653386269697 := ranges rs5104 490553057738753 (prime_of_thm2B (R := 116956963) (k := 7905058) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
