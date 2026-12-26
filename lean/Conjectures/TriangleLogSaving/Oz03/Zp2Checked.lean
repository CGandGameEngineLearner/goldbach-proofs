import Conjectures.TriangleLogSaving.Oz03.Zp2Check0
import Conjectures.TriangleLogSaving.Oz03.Zp2Check5
import Conjectures.TriangleLogSaving.Oz03.Zp2Check10
import Conjectures.TriangleLogSaving.Oz03.Zp2Check15
import Conjectures.TriangleLogSaving.Oz03.Zp2Check20
import Conjectures.TriangleLogSaving.Oz03.Zp2Check25

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- Adapted for OZ04 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates for each surviving table. -/
namespace OZ03Rows2.Gale

set_option maxHeartbeats 2500000 in
theorem tested (k : ℕ) (hk : k < 4171) : eval (Cover.frame k) = true := by
  by_cases h150 : k < 150
  · exact Cover.check_sound checked0 (by omega) h150
  by_cases h300 : k < 300
  · exact Cover.check_sound checked150 (by omega) h300
  by_cases h450 : k < 450
  · exact Cover.check_sound checked300 (by omega) h450
  by_cases h600 : k < 600
  · exact Cover.check_sound checked450 (by omega) h600
  by_cases h750 : k < 750
  · exact Cover.check_sound checked600 (by omega) h750
  by_cases h900 : k < 900
  · exact Cover.check_sound checked750 (by omega) h900
  by_cases h1050 : k < 1050
  · exact Cover.check_sound checked900 (by omega) h1050
  by_cases h1200 : k < 1200
  · exact Cover.check_sound checked1050 (by omega) h1200
  by_cases h1350 : k < 1350
  · exact Cover.check_sound checked1200 (by omega) h1350
  by_cases h1500 : k < 1500
  · exact Cover.check_sound checked1350 (by omega) h1500
  by_cases h1650 : k < 1650
  · exact Cover.check_sound checked1500 (by omega) h1650
  by_cases h1800 : k < 1800
  · exact Cover.check_sound checked1650 (by omega) h1800
  by_cases h1950 : k < 1950
  · exact Cover.check_sound checked1800 (by omega) h1950
  by_cases h2100 : k < 2100
  · exact Cover.check_sound checked1950 (by omega) h2100
  by_cases h2250 : k < 2250
  · exact Cover.check_sound checked2100 (by omega) h2250
  by_cases h2400 : k < 2400
  · exact Cover.check_sound checked2250 (by omega) h2400
  by_cases h2550 : k < 2550
  · exact Cover.check_sound checked2400 (by omega) h2550
  by_cases h2700 : k < 2700
  · exact Cover.check_sound checked2550 (by omega) h2700
  by_cases h2850 : k < 2850
  · exact Cover.check_sound checked2700 (by omega) h2850
  by_cases h3000 : k < 3000
  · exact Cover.check_sound checked2850 (by omega) h3000
  by_cases h3150 : k < 3150
  · exact Cover.check_sound checked3000 (by omega) h3150
  by_cases h3300 : k < 3300
  · exact Cover.check_sound checked3150 (by omega) h3300
  by_cases h3450 : k < 3450
  · exact Cover.check_sound checked3300 (by omega) h3450
  by_cases h3600 : k < 3600
  · exact Cover.check_sound checked3450 (by omega) h3600
  by_cases h3750 : k < 3750
  · exact Cover.check_sound checked3600 (by omega) h3750
  by_cases h3900 : k < 3900
  · exact Cover.check_sound checked3750 (by omega) h3900
  by_cases h4050 : k < 4050
  · exact Cover.check_sound checked3900 (by omega) h4050
  exact Cover.check_sound checked4050 (by omega) hk
end OZ03Rows2.Gale
