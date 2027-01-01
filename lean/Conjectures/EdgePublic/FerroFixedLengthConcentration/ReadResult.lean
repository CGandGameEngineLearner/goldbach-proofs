import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadTest

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}


lemma bad_abs (e : E l) (w : W l) : |bad e w| ≤ 1 := by
  unfold bad
  split <;> simp

lemma bad_half {e : E l} {w : W l} (hw : Half e w) : bad e w = 0 :=
  ite_eq_right fun h => hw.1 h.1

lemma bad_clear {e : E l} {w : W l} (hw : Clear e w) :
    bad e w = 0 ∧ bad e (tick e w) = 0 := by
  have hal : alone (tick e w).2 e := by
    intro i hi h
    exact (mem_insert.mp hi).resolve_right (fun h' => hw.2.2.2 i h' h)
  have h1 : (tick e w).1 e.1 = tip e := by
    change w.1 (swap e.1 (tip e) e.1) = _
    rw [swap_apply_left,hw.2.2.1]
  have h2 : (tick e w).1 (tip e) = e.1 := by
    change w.1 (swap e.1 (tip e) (tip e)) = _
    rw [swap_apply_right,hw.2.1]
  exact ⟨ite_eq_right fun h => hw.1 h.1,ite_eq_right fun h => h.2 ⟨hal,h1,h2⟩⟩

lemma bad_sum (β t : ℝ) (P : FixedClock.Path l D → ℝ) (z : Slot l D) :
    (∑ p, ∑ u, FLC.joint β t p u * (P p * bad z.2 (p z.1))) =
      ∑ p, FLC.law β p * (cap t P p * bad z.2 (p z.1)) := by
  refine sum_congr rfl fun p _ => ?_
  simp only [FLC.joint,← sum_mul,← Finset.mul_sum,sum_dye,cap]
  ring

end FTOD.FLC.Read

namespace FTOD.FLC
open Finset Equiv Function FixedClock Read
open scoped Classical
variable {l D : ℕ} {β : ℝ}

theorem bad_read (hb : 0 < β) (_hs : dt β D ≤ 1) (t : ℝ) {δ : ℝ} (_hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P) (z : Slot l D) :
    (∑ p, ∑ u : Spins l D, FLC.joint β t p u * (P p * bad z.2 (p z.1))) ≤
      1000000 * (dt β D)^2 * ∑ p, ∑ u : Spins l D, FLC.joint β t p u * P p := by
  rw [bad_sum]
  refine (le_abs_self _).trans (cap_bound hb t hd' P hp z
    (fun p => cap t P p * bad z.2 (p z.1)) le_rfl ?_ ?_ ?_ ?_)
  · linarith only [sq_nonneg (dt β D)]
  · intro p
    rw [abs_mul,abs_of_nonneg (cap_nn hp p t)]
    exact mul_le_of_le_one_right (cap_nn hp _ t) (bad_abs _ _)
  · intro p w hw
    obtain ⟨h0,h1⟩ := bad_clear hw
    simp only [update_self,h0,h1,mul_zero,zero_mul,add_zero,abs_zero,le_refl]
  · intro p hw
    have hpos : 0 ≤ dt β D := by unfold dt; positivity
    rw [bad_half hw, mul_zero,abs_zero]
    exact mul_nonneg hpos (cap_nn hp _ t)

theorem bit_read (hb : 0 < β) (_hs : dt β D ≤ 1) (t : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P) (z : Slot l D)
    (F : Bits l D → Spins l D → ℝ) (hf : ∀ b u, |F b u| ≤ 1)
    (hi : ∀ (a b : Bits l D) u, (∀ z', z' ≠ z → a z' = b z') → F a u = F b u) :
    |∑ p, ∑ u : Spins l D, FLC.joint β t p u *
      (P p * (bit p z - chance (dt β D) u z) * F (mask p) u)| ≤
      1000000 * ((dt β D)^2 + δ) * ∑ p, ∑ u : Spins l D, FLC.joint β t p u * P p := by
  have hs : 0 < dt β D := by unfold dt; positivity
  rw [test_sum]
  refine cap_bound hb t hd' P hp z (fun p => P p * mean t (dt β D) z F p)
    hd ?_ (test_one hp hs t z hf) (test_clear hp hs t z hf hi)
      (test_small hp hs t z hf)
  linarith only [sq_nonneg (dt β D),hd]

end FTOD.FLC
