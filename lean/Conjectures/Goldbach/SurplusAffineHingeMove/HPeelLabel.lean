import Conjectures.Goldbach.SurplusAffineHingeMove.HPLowBound
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace NianAffineMove.Peel
noncomputable section
open Finset
open scoped Classical
variable {N m s v w p q : ℕ} {δ h a : ℝ} {b : Bool}

/-- A positive summand is charged to a summand with its own projected index.
This accounts for multiplicities even though the targets need not be unique. -/
lemma projected_sum {α β : Type*} [DecidableEq α] (S : Finset α) (T : Finset β)
    (f : α → ℝ) (g : β → ℝ) (key : β → α) (hg : ∀ t ∈ T, 0 ≤ g t)
    (hw : ∀ i ∈ S, 0 < f i → ∃ t ∈ T, key t = i ∧ f i ≤ g t) :
    (∑ i ∈ S, f i) ≤ ∑ t ∈ T, g t := by
  calc
    _ ≤ ∑ i ∈ S, ∑ t ∈ T, if key t = i then g t else 0 := by
      refine sum_le_sum fun i hi => ?_
      have hnn (t : β) (ht : t ∈ T) : 0 ≤ if key t = i then g t else 0 := by
        split
        · exact hg t ht
        · exact le_rfl
      rcases le_or_gt (f i) 0 with h|h
      · exact h.trans (sum_nonneg hnn)
      obtain ⟨t,ht,he,hg'⟩ := hw i hi h
      exact hg'.trans (by simpa only [he,ite_true] using single_le_sum hnn ht)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hg t ht

abbrev Label := Σ _s : ℕ, Σ _v : ℕ, Σ _w : ℕ, Σ _p : ℕ, ℕ

def labels (N m : ℕ) (δ : ℝ) : Finset Label :=
  (bands N).sigma fun s => (roughAt N s).sigma fun v => (smoothAt N s δ).sigma fun w =>
    (primesAt N s).sigma fun p => (primesAt N s).filter (fun q => q*(p*v*w)=m)

lemma label_mem (hs : s ∈ bands N) (hv : v ∈ roughAt N s) (hw : w ∈ smoothAt N s δ)
    (hp : p ∈ primesAt N s) (hq : q ∈ primesAt N s) (he : q*(p*v*w) = m) :
    (⟨s,v,w,p,q⟩ : Label) ∈ labels N m δ := by
  simp only [labels,mem_sigma,mem_filter]
  exact ⟨hs,hv,hw,hp,hq,he⟩

def fwd (N : ℕ) (b : Bool) (h a : ℝ) (l : Label) : ℝ :=
  swing b h (G N l.2.2.1) (a-u N l.2.2.2.1)

def rev (N : ℕ) (b : Bool) (h a : ℝ) (l : Label) : ℝ :=
  swing b (-h) (G N l.2.2.1)
    (u N (rad l.2.1) + u N (rad l.2.2.1) - a + u N l.2.2.2.1)

lemma bill_labels (N m : ℕ) (δ : ℝ) (b : Bool) (h a : ℝ) :
    pairBill N m δ b h a =
      (∑ l ∈ labels N m δ, fwd N b h a l) + (∑ l ∈ labels N m δ, rev N b h a l) := by
  rw [← sum_add_distrib]
  simp only [labels,sum_sigma]
  rfl

lemma pair_nn (N m : ℕ) (δ : ℝ) (b : Bool) (h a : ℝ) : 0 ≤ pairBill N m δ b h a := by
  rw [bill_labels]
  exact add_nonneg (sum_nonneg fun _ _ => swing_nonneg _ _ _ _)
    (sum_nonneg fun _ _ => swing_nonneg _ _ _ _)

lemma front_nn (hL : 0 < Real.log N) (w : ℕ) (b : Bool) (h : ℝ) :
    0 ≤ firstCharge N w b h :=
  mul_nonneg (mul_nonneg (by norm_num) (gain_nn b h))
    (prod_nonneg fun p _ => Real.rpow_nonneg (u_nn hL p) _)

lemma bill_nn (hL : 0 < Real.log N) (m : ℕ) (b : Bool) (h : ℝ) :
    0 ≤ firstBill N m b h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => front_nn hL _ _ _

lemma front_le_bill (hL : 0 < Real.log N) (hw : w ∈ Icc 1 N) (hq : q ∈ fronts N)
    (he : q*w = m) (b : Bool) (h : ℝ) :
    firstCharge N w b h ≤ firstBill N m b h := by
  have hq' : q ∈ (fronts N).filter (fun q => q*w=m) := mem_filter.mpr ⟨hq,he⟩
  exact le_trans (single_le_sum (f := fun _ => firstCharge N w b h)
    (fun _ _ => front_nn hL _ _ _) hq')
    (single_le_sum (f := fun w => ∑ _q ∈ (fronts N).filter (fun q => q*w=m),
      firstCharge N w b h) (fun _ _ => sum_nonneg fun _ _ => front_nn hL _ _ _) hw)

end
end NianAffineMove.Peel
