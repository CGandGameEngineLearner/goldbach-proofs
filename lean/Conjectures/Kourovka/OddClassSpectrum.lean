import Mathlib
import Conjectures.Kourovka.OddClassSpectrum.Low01
import Conjectures.Kourovka.OddClassSpectrum.Low02
import Conjectures.Kourovka.OddClassSpectrum.Low03
import Conjectures.Kourovka.OddClassSpectrum.Low04
import Conjectures.Kourovka.OddClassSpectrum.Low05
import Conjectures.Kourovka.OddClassSpectrum.Low06
import Conjectures.Kourovka.OddClassSpectrum.Mid.Proof
import Conjectures.Kourovka.OddClassSpectrum.Dig.Proof
import Conjectures.Kourovka.OddClassSpectrum.Join.Proof
import Conjectures.Kourovka.OddClassSpectrum.Bank.Proof
import Conjectures.Kourovka.OddClassSpectrum.Upper.Proof

private theorem oddSpectrum_low_band : OddSpectrum.band 8 (10 ^ 7) :=
  OddSpectrum.band_append OddSpectrum.LowSeries.band01
    (OddSpectrum.band_append OddSpectrum.LowSeries.band02
      (OddSpectrum.band_append OddSpectrum.LowSeries.band03
        (OddSpectrum.band_append OddSpectrum.LowSeries.band04
          (OddSpectrum.band_append OddSpectrum.LowSeries.band05
            OddSpectrum.LowSeries.band06))))

private theorem oddSpectrum_low_from_rows (p : ℕ) (hp : p.Prime) (h0 : 3 < p) (h1 : p < 10 ^ 7) :
    OddSpectrum.HasCount p :=
  OddSpectrum.band_complete oddSpectrum_low_band p hp h0 h1

private theorem oddSpectrum_middle (t : ℕ) (hc : Nat.Coprime t 6)
    (h0 : 10 ^ 7 ≤ t) (h1 : t < 10 ^ 15) : OddSpectrum.HasCount t := by
  by_cases hmid : t < 90000000
  · exact OddSpectrum.Mid.mid_covered t hc h0 hmid
  · by_cases hdig : t < 5100000000
    · exact OddSpectrum.Dig.dig_covered t hc (by omega) hdig
    · by_cases hjoin : t < 280010379325
      · exact OddSpectrum.Join.join_covered t hc (by omega) hjoin
      · exact OddSpectrum.Bank.bank_covered t hc (by omega) h1

theorem Conjectures.Kourovka.OddClassSpectrum : (by
  classical
  exact
    ∀ t : ℕ, 3 < t → Odd t →
      ∃ (G : Type) (_ : Group G), Finite G ∧ Odd (Nat.card G) ∧
        (∃ x y : G, x*y ≠ y*x) ∧ Nat.card (ConjClasses G) = t) := by
  exact OddSpectrum.splice OddSpectrum.nine oddSpectrum_low_from_rows oddSpectrum_middle
    OddSpectrum.Upper.upper_covered
