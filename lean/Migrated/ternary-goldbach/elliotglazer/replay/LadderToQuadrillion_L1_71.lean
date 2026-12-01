module
public import LadderCheck
public import LadderToQuadrillion_L0_71
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9088 : Covers 91219497582597 92917352621057 := ranges rs9088 92817024090113 (prime_of_thm2B (R := 22129303) (k := 5352086) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9104 : Covers 89621174157317 91319826113537 := ranges rs9104 91219497582593 (prime_of_thm2B (R := 21748423) (k := 4971206) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9120 : Covers 88025912573957 89721502688257 := ranges rs9120 89621174157313 (prime_of_thm2B (R := 21367353) (k := 4590136) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9136 : Covers 86430021844997 88126241104897 := ranges rs9136 88025912573953 (prime_of_thm2B (R := 20987013) (k := 4209796) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9152 : Covers 84834760261637 86530350375937 := ranges rs9152 86430021844993 (prime_of_thm2B (R := 20606523) (k := 3829306) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9168 : Covers 83236604608517 84935088792577 := ranges rs9168 84834760261633 (prime_of_thm2B (R := 20226183) (k := 3448966) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9184 : Covers 81639749189637 83336933139457 := ranges rs9184 83236604608513 (prime_of_thm2B (R := 19845153) (k := 3067936) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9200 : Covers 80040461074437 81740077720577 := ranges rs9200 81639749189633 (prime_of_thm2B (R := 19464433) (k := 2687216) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
