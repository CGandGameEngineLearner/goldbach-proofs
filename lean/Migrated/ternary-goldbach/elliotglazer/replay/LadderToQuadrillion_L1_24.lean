module
public import LadderCheck
public import LadderToQuadrillion_L0_24
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3072 : Covers 691779489759237 693476925367297 := ranges rs3072 693376596836353 (prime_of_thm2B (R := 165313863) (k := 5930310) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3088 : Covers 690184437891077 691879818290177 := ranges rs3088 691779489759233 (prime_of_thm2B (R := 164933083) (k := 5549530) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3104 : Covers 688587288870917 690284766422017 := ranges rs3104 690184437891073 (prime_of_thm2B (R := 164552793) (k := 5169240) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3120 : Covers 686991901458437 688687617401857 := ranges rs3120 688587288870913 (prime_of_thm2B (R := 164172003) (k := 4788450) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3136 : Covers 685394920210437 687092229989377 := ranges rs3136 686991901458433 (prime_of_thm2B (R := 163791633) (k := 4408080) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3152 : Covers 683797645361157 685495248741377 := ranges rs3152 685394920210433 (prime_of_thm2B (R := 163410883) (k := 4027330) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3168 : Covers 682203222638597 683897973892097 := ranges rs3168 683797645361153 (prime_of_thm2B (R := 163030063) (k := 3646510) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3184 : Covers 680603347320837 682303551169537 := ranges rs3184 682203222638593 (prime_of_thm2B (R := 162649923) (k := 3266370) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
