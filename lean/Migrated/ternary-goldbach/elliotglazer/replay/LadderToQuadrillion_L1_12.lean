module
public import LadderCheck
public import LadderToQuadrillion_L0_12
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1536 : Covers 845090318712837 846789935358977 := ranges rs1536 846689606828033 (prime_of_thm2B (R := 201866533) (k := 539940) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1552 : Covers 843491114483717 845190647243777 := ranges rs1552 845090318712833 (prime_of_thm2B (R := 201485233) (k := 158640) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1568 : Covers 841894007406597 843591443014657 := ranges rs1568 843491114483713 (prime_of_thm2B (R := 201103953) (k := 8165968) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1584 : Covers 840297948905477 841994335937537 := ranges rs1584 841894007406593 (prime_of_thm2B (R := 200723173) (k := 7785188) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1600 : Covers 838700799885317 840398277436417 := ranges rs1600 840297948905473 (prime_of_thm2B (R := 200342643) (k := 7404658) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1616 : Covers 837105034985477 838801128416257 := ranges rs1616 838700799885313 (prime_of_thm2B (R := 199961853) (k := 7023868) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1632 : Covers 835508640940037 837205363516417 := ranges rs1632 837105034985473 (prime_of_thm2B (R := 199581393) (k := 6643408) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1648 : Covers 833913001869317 835608969470977 := ranges rs1648 835508640940033 (prime_of_thm2B (R := 199200783) (k := 6262798) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
