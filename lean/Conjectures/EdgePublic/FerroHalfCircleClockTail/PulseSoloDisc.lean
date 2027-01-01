import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseBase

noncomputable section
namespace FTOD.HalfPulse.Solo
open Lee Finset Function
open scoped Classical
variable {A : Type} [DecidableEq A]

def slot (D : Finset A) (z : A → ℂ) (x y : A → ℂ) (u v : A → Bool) (i : A) : ℂ :=
  if i ∈ D then (if u i = v i then tag (z i) (u i) else 0) else tag (x i) (u i) * tag (y i) (v i)

variable [Fintype A]

def form (M : Mat A) (D : Finset A) (z : A → ℂ) (x y : A → ℂ) : ℂ :=
  ∑ u, ∑ v, (M u v : ℂ) * ∏ i, slot D z x y u v i

def diagVal (M : Mat A) (z : A → ℂ) : ℂ :=
  ∑ u, (M u u : ℂ) * ∏ i, tag (z i) (u i)

lemma form_empty (M : Mat A) (z : A → ℂ) (x y : A → ℂ) :
    form M ∅ z x y = Lee.sym M x y := by simp [Lee.sym, Lee.form, Lee.slot, form, slot]

lemma form_full (M : Mat A) (z : A → ℂ) (x y : A → ℂ) :
    form M univ z x y = diagVal M z := by
  unfold form diagVal
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single u]
  · simp [slot]
  intro v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [prod_eq_zero (mem_univ i) (by simp [slot,Ne.symm hi]), mul_zero]

private def outside (M : Mat A) (D : Finset A) (z : A → ℂ)
    (x y : A → ℂ) (i : A) (u v : A → Bool) : ℂ :=
  (M u v : ℂ) * ∏ j ∈ univ.erase i, slot D z x y u v j

private def cell (M : Mat A) (D : Finset A) (z : A → ℂ)
    (x y : A → ℂ) (i : A) (a b : Bool) : ℂ :=
  ∑ u, ∑ v, if u i = a ∧ v i = b then outside M D z x y i u v else 0

private lemma split_prod (D : Finset A) (z : A → ℂ) (x y : A → ℂ)
    (u v : A → Bool) (i : A) (hi : i ∉ D) (r s : ℂ) :
    (∏ j, slot D z (update x i r) (update y i s) u v j) =
    (∏ j ∈ univ.erase i, slot D z x y u v j) * (tag r (u i) * tag s (v i)) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by
      simp only [slot, update_of_ne (mem_erase.mp hj).1]
  · simp [slot, hi]

/-- Expose one free input and output as a bivariate polynomial. -/
private lemma split_form (M : Mat A) (D : Finset A) (z : A → ℂ) (x y : A → ℂ)
    (i : A) (hi : i ∉ D) (r s : ℂ) :
    form M D z (update x i r) (update y i s) =
    bil (cell M D z x y i true true) (cell M D z x y i false true)
      (cell M D z x y i true false) (cell M D z x y i false false) r s := by
  unfold form bil cell
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [split_prod D z x y u v i hi, ← mul_assoc]
  change outside M D z x y i u v * _ = _
  cases u i <;> cases v i <;> simp [tag,mul_assoc]

private lemma close_form (M : Mat A) (D : Finset A) (z : A → ℂ) (x y : A → ℂ) (i : A) :
    form M (insert i D) z x y =
    cell M D z x y i true true + cell M D z x y i false false * z i := by
  unfold form cell
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he : (∏ j ∈ univ.erase i, slot (insert i D) z x y u v j) =
      ∏ j ∈ univ.erase i, slot D z x y u v j :=
    prod_congr rfl fun j hj => by simp [slot, (mem_erase.mp hj).1]
  rw [← prod_erase_mul _ _ (mem_univ i), he, ← mul_assoc]
  change outside M D z x y i u v * _ = _
  simp only [slot, mem_insert_self, ↓reduceIte]
  cases u i <;> cases v i <;> simp [tag]

lemma form_ne {M : Mat A} (h : Stable M) {z : A → ℂ} (hz : Small z)
    (D : Finset A) (x y : A → ℂ) (hx : Small x) (hy : Small y) :
    form M D z x y ≠ 0 := by
  induction D using Finset.induction_on generalizing x y with
  | empty => rw [form_empty]; exact h _ _ hx hy
  | @insert i D hi ih =>
    rw [close_form]
    refine PairFree.contract (b := cell M D z x y i false true)
      (c := cell M D z x y i true false) ?_ (hz i)
    intro r hr s hs
    rw [← split_form M D z x y i hi]
    exact ih _ _ (hx.update i hr) (hy.update i hs)

theorem diag_ne {M : Mat A} (h : Stable M) {z : A → ℂ} (hz : Small z) :
    diagVal M z ≠ 0 := by
  have h0 : Small (fun _ : A => (0 : ℂ)) := fun _ => by simp
  rw [← form_full M z (fun _ => 0) (fun _ => 0)]
  exact form_ne h hz univ _ _ h0 h0

end FTOD.HalfPulse.Solo
