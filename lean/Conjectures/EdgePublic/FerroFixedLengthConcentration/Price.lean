import Conjectures.EdgePublic.FerroFixedLengthConcentration.Estimate
import Conjectures.EdgePublic.FerroFixedLengthConcentration.SortResult

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical
variable {l D : ℕ} {β t ε d r q : ℝ}

def price (k D : ℕ) := 1000000000*((k:ℝ)+1)*((D:ℝ)+1)
def rate (k : ℕ) (q : ℝ) := 6*((k:ℝ)+1)*q

lemma choices (k : ℕ) (hb : 0 < β) (he : 0 < ε) :
    ∃ D : ℕ, dt β D ≤ 1 ∧ price k D * (dt β D)^2 ≤ ε/4 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (β/2) (1000000000*((k:ℝ)+1)*β^2/ε))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hD
  have hd : 0 < (D:ℝ)+1 := by positivity
  refine ⟨D,(div_le_one hd).mpr (by linarith only [h1]),?_⟩
  have hx : price k D * (dt β D)^2 = (1000000000*((k:ℝ)+1)*β^2)/(4*((D:ℝ)+1)) := by
    unfold price dt
    field_simp; norm_num
  rw [hx,div_le_iff₀ (by positivity : 0 < 4*((D:ℝ)+1))]
  linarith only [(div_lt_iff₀ he).mp h2,he]

lemma rate_exists (k D : ℕ) (hr : 0 < r) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      8*(d*t) ≤ (r*t)*ε ∧ rate k (d*t) ≤ 1 ∧ price k D * rate k (d*t) ≤ ε/4 := by
  let L := 6*((k:ℝ)+1)
  have hl : 0 < L := by unfold L; positivity
  have hp : 0 < price k D := by unfold price; positivity
  let d := min (r*ε/8) (min (1/L) (ε/4/price k D/L))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro t ht ht'
  have ht1 := mul_le_of_le_one_right hd.le ht'
  have hm : d ≤ min (1/L) (ε/4/price k D/L) := min_le_right _ _
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (show d ≤ r*ε/8 from min_le_left _ _) ht.le]
  · exact (le_div_iff₀' hl).mp (ht1.trans (hm.trans (min_le_left _ _)))
  exact (le_div_iff₀' hp).mp ((le_div_iff₀' hl).mp (ht1.trans (hm.trans (min_le_right _ _))))

lemma safe (k : ℕ) (hq : 0 < q) (hq' : rate k q ≤ 1) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    SafeTilt (D:=D) (rate k q) (tilt k a q) := by
  refine ⟨fun p => (Real.exp_pos _).le,?_⟩
  intro p i A B S e
  have ht := score_insert k a ha p i A B (insert e S) S e
  have hh := mul_le_mul_of_nonneg_left ht hq.le
  unfold rate at hq' ⊢
  unfold tilt
  rw [show 6*((k:ℝ)+1)*q = 3 * (2*((k:ℝ)+1)*q) by ring]
  refine exp_delta ?_ (by linarith only [hq',hq])
  rw [← mul_sub,abs_mul,abs_of_pos hq]
  linarith only [hh,hq]

end FTOD.FLC
