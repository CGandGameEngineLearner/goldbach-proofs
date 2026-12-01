module
public import LadderCheck
public import LadderToQuadrillion_L0_67
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8576 : Covers 142334935171077 144032916038657 := ranges rs8576 143932587507713 (prime_of_thm2B (R := 34316203) (k := 761770) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8592 : Covers 140741141594117 142435263702017 := ranges rs8592 142334935171073 (prime_of_thm2B (R := 33935293) (k := 380860) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8608 : Covers 139141014618117 140841470125057 := ranges rs8608 140741141594113 (prime_of_thm2B (R := 33555303) (k := 870) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8624 : Covers 137544830287877 139241343149057 := ranges rs8624 139141014618113 (prime_of_thm2B (R := 33173803) (k := 8007978) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8640 : Covers 135949065388037 137645158818817 := ranges rs8640 137544830287873 (prime_of_thm2B (R := 32793243) (k := 7627418) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8656 : Covers 134351580823557 136049393918977 := ranges rs8656 135949065388033 (prime_of_thm2B (R := 32412783) (k := 7246958) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8672 : Covers 132755019005957 134451909354497 := ranges rs8672 134351580823553 (prime_of_thm2B (R := 32031913) (k := 6866088) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8688 : Covers 131161435144197 132855347536897 := ranges rs8688 132755019005953 (prime_of_thm2B (R := 31651263) (k := 6485438) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
