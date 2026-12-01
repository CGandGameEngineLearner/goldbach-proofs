module
public import LadderCheck
public import LadderToQuadrillion_L0_54
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6912 : Covers 308462592458757 310162418820097 := ranges rs6912 310062090289153 (prime_of_thm2B (R := 73924563) (k := 6815698) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6928 : Covers 306866911444997 308562920989697 := ranges rs6928 308462592458753 (prime_of_thm2B (R := 73543213) (k := 6434348) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6944 : Covers 305269636595717 306967239975937 := ranges rs6944 306866911444993 (prime_of_thm2B (R := 73162773) (k := 6053908) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6960 : Covers 303670390423557 305369965126657 := ranges rs6960 305269636595713 (prime_of_thm2B (R := 72781953) (k := 5673088) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6976 : Covers 302070179561477 303770718954497 := ranges rs6976 303670390423553 (prime_of_thm2B (R := 72400663) (k := 5291798) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6992 : Covers 300471898079237 302170508092417 := ranges rs6992 302070179561473 (prime_of_thm2B (R := 72019143) (k := 4910278) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7008 : Covers 298873994084357 300572226610177 := ranges rs7008 300471898079233 (prime_of_thm2B (R := 71638083) (k := 4529218) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7024 : Covers 297278229184517 298974322615297 := ranges rs7024 298873994084353 (prime_of_thm2B (R := 71257113) (k := 4148248) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
