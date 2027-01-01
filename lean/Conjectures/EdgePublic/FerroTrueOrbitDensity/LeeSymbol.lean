import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinTrace

noncomputable section
namespace FTOD.Lee
open Complex

/-- A zero-free affine polynomial controls the modulus of its coefficient. -/
lemma linear_bound {a b : ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → a + b*z ≠ 0) : ‖b‖ ≤ ‖a‖ := by
  by_contra! hl
  have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)
  apply h (-a / b)
  · rw [norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hb)).mpr hl
  · rw [mul_div_cancel₀ _ hb, add_neg_cancel]

lemma linear_lower {a b z : ℂ} (h : ∀ w : ℂ, ‖w‖ < 1 → a + b*w ≠ 0) :
    (1 - ‖z‖) * ‖a‖ ≤ ‖a + b*z‖ := by
  have he := norm_sub_norm_le a (-(b*z))
  rw [norm_neg, sub_neg_eq_add, norm_mul] at he
  linarith only [he, mul_le_mul_of_nonneg_left (linear_bound h) (norm_nonneg z)]

lemma linear_free {a b z : ℂ} (ha : a ≠ 0) (hb : ‖b‖ ≤ ‖a‖) (hz : ‖z‖ < 1) :
    a + b*z ≠ 0 := by
  have h : ‖b*z‖ < ‖a‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg z)).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hz)
  intro he
  rw [show a = -(b*z) from eq_neg_of_add_eq_zero_left he, norm_neg] at h
  exact lt_irrefl _ h

def bil (a b c d u v : ℂ) := a + b*u + (c + d*u)*v

def PairFree (a b c d : ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ < 1 → ∀ v : ℂ, ‖v‖ < 1 → bil a b c d u v ≠ 0

namespace PairFree
variable {a b c d : ℂ}

lemma const_ne (h : PairFree a b c d) : a ≠ 0 := by
  simpa [bil] using h 0 (by simp) 0 (by simp)

lemma diagonal_bound (h : PairFree a b c d) : ‖d‖ ≤ ‖a‖ := by
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((b+c)^2 - 4*a*d) (by decide : 0 < 2)
  let r := fun w : ℂ => (w-(b+c))/(2*d)
  have hr (w : ℂ) (hw : w^2 = (b+c)^2 - 4*a*d) : 1 ≤ ‖r w‖ := by
    by_contra! hp
    apply h _ hp _ hp
    unfold bil r
    field_simp
    linear_combination hw
  have hp : r z * r (-z) = a/d := by
    unfold r
    field_simp
    linear_combination -hz
  have hm := one_le_mul_of_one_le_of_one_le (hr z hz) (hr (-z) (by rw [neg_sq,hz]))
  rw [← norm_mul, hp, norm_div] at hm
  exact (one_le_div (norm_pos_iff.mpr hd)).mp hm

theorem contract (h : PairFree a b c d) {z : ℂ} (hz : ‖z‖ < 1) :
    a + d*z ≠ 0 :=
  linear_free h.const_ne h.diagonal_bound hz

lemma reverse (h : PairFree a b c d) : PairFree a c b d := by
  intro u hu v hv
  rw [show bil a c b d u v = bil a b c d v u by unfold bil; ring]
  exact h _ hv _ hu

lemma side (h : PairFree a b c d) {u : ℂ} (hu : ‖u‖ < 1) :
    normSq (c+d*u) ≤ normSq (a+b*u) := by
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (linear_bound (h u hu)) 2

private lemma blend (x y : ℂ) (p : ℝ) :
    normSq (x + p*y) =
    (1+p) * (normSq x + p * normSq y) - p * normSq (x-y) := by
  rw [normSq_add, normSq_mul, normSq_ofReal, normSq_sub, map_mul]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma blend_diff (a b c d u : ℂ) (p : ℝ) :
    normSq ((a+b*u) + p*(a+c*u)) - normSq ((c+d*u) + p*(b+d*u)) =
      (1+p) * ((normSq (a+b*u) - normSq (c+d*u)) +
        p * (normSq (a+c*u) - normSq (b+d*u))) +
      p * (1 - normSq u) * normSq (b-c) := by
  rw [blend, blend, show a+b*u-(a+c*u) = (b-c)*u by ring,
    show c+d*u-(b+d*u) = -(b-c) by ring, normSq_mul, normSq_neg]
  ring

/-- Positive symmetrization of a pair preserves nonvanishing. -/
theorem symmetrize (h : PairFree a b c d) {p : ℝ} (hp : 0 ≤ p)
    {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    bil a b c d u v + p * bil a b c d v u ≠ 0 := by
  by_cases hp0 : p = 0
  · simpa only [hp0, ofReal_zero, zero_mul, add_zero] using h u hu v hv
  by_cases hb : b = c
  · have he : bil a b c d v u = bil a b c d u v := by unfold bil; rw [hb]; ring
    rw [he, ← one_add_mul]
    refine mul_ne_zero ?_ (h u hu v hv)
    exact_mod_cast (show 1 + p ≠ 0 by positivity)
  have hu' : 0 < 1 - normSq u := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have hd : 0 < normSq (b-c) := normSq_pos.mpr (sub_ne_zero.mpr hb)
  have hpos : 0 < normSq ((a+b*u) + p*(a+c*u)) - normSq ((c+d*u) + p*(b+d*u)) := by
    rw [blend_diff]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
      (add_nonneg (sub_nonneg.mpr (h.side hu)) (mul_nonneg hp (sub_nonneg.mpr
        (h.reverse.side hu))))) (mul_pos (mul_pos (lt_of_le_of_ne' hp hp0) hu') hd)
  have hlt := sub_pos.mp hpos
  have ha := normSq_pos.mp ((normSq_nonneg _).trans_lt hlt)
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hlt
  rw [show bil a b c d u v + p * bil a b c d v u =
    ((a+b*u) + p*(a+c*u)) + ((c+d*u) + p*(b+d*u))*v by unfold bil; ring]
  apply linear_free ha _ hv
  exact (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt).le

end PairFree
end FTOD.Lee

end

noncomputable section
namespace FTOD.Lee
open Finset Function

variable {A : Type}

def tag (r : ℂ) (b : Bool) : ℂ := if b then 1 else r

def Small (x : A → ℂ) := ∀ i, ‖x i‖ < 1

variable [DecidableEq A]

lemma Small.update {x : A → ℂ} (hx : Small x) (i : A) {r : ℂ} (hr : ‖r‖ < 1) :
    Small (Function.update x i r) := by
  intro j
  by_cases h : j = i
  · simpa only [h, Function.update_self] using hr
  rw [Function.update_of_ne h]
  exact hx j

def slot (D : Finset A) (z : ℂ) (x y : A → ℂ) (u v : A → Bool) (i : A) : ℂ :=
  if i ∈ D then (if u i = v i then tag z (u i) else 0) else tag (x i) (u i) * tag (y i) (v i)

variable [Fintype A]

abbrev Mat (A : Type) := FSM.Mat (A → Bool)

def form (M : Mat A) (D : Finset A) (z : ℂ) (x y : A → ℂ) : ℂ :=
  ∑ u, ∑ v, (M u v : ℂ) * ∏ i, slot D z x y u v i

def sym (M : Mat A) (x y : A → ℂ) := form M ∅ 0 x y

def Stable (M : Mat A) := ∀ x y, Small x → Small y → sym M x y ≠ 0

def diagVal (M : Mat A) (z : ℂ) : ℂ :=
  ∑ u, (M u u : ℂ) * ∏ i, tag z (u i)

lemma sym_eq (M : Mat A) (x y : A → ℂ) :
    sym M x y =
    ∑ u, ∑ v, (M u v : ℂ) * ((∏ i, tag (x i) (u i)) * ∏ i, tag (y i) (v i)) := by
  simp only [sym, form, slot, notMem_empty, ↓reduceIte, prod_mul_distrib]

lemma form_empty (M : Mat A) (z : ℂ) (x y : A → ℂ) :
    form M ∅ z x y = sym M x y := by simp [sym, form, slot]

lemma form_full (M : Mat A) (z : ℂ) (x y : A → ℂ) :
    form M univ z x y = diagVal M z := by
  unfold form diagVal
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single u]
  · simp [slot]
  intro v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [prod_eq_zero (mem_univ i) (by simp [slot,Ne.symm hi]), mul_zero]

private def outside (M : Mat A) (D : Finset A) (z : ℂ)
    (x y : A → ℂ) (i : A) (u v : A → Bool) : ℂ :=
  (M u v : ℂ) * ∏ j ∈ univ.erase i, slot D z x y u v j

private def cell (M : Mat A) (D : Finset A) (z : ℂ)
    (x y : A → ℂ) (i : A) (a b : Bool) : ℂ :=
  ∑ u, ∑ v, if u i = a ∧ v i = b then outside M D z x y i u v else 0

private lemma split_prod (D : Finset A) (z : ℂ) (x y : A → ℂ)
    (u v : A → Bool) (i : A) (hi : i ∉ D) (r s : ℂ) :
    (∏ j, slot D z (update x i r) (update y i s) u v j) =
    (∏ j ∈ univ.erase i, slot D z x y u v j) * (tag r (u i) * tag s (v i)) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by
      simp only [slot, update_of_ne (mem_erase.mp hj).1]
  · simp [slot, hi]

/-- Expose one free input and output as a bivariate polynomial. -/
private lemma split_form (M : Mat A) (D : Finset A) (z : ℂ) (x y : A → ℂ)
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

private lemma close_form (M : Mat A) (D : Finset A) (z : ℂ) (x y : A → ℂ) (i : A) :
    form M (insert i D) z x y =
    cell M D z x y i true true + cell M D z x y i false false * z := by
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

lemma Stable.form_ne {M : Mat A} (h : Stable M) {z : ℂ} (hz : ‖z‖ < 1)
    (D : Finset A) (x y : A → ℂ) (hx : Small x) (hy : Small y) :
    form M D z x y ≠ 0 := by
  induction D using Finset.induction_on generalizing x y with
  | empty => rw [form_empty]; exact h _ _ hx hy
  | @insert i D hi ih =>
    rw [close_form]
    refine PairFree.contract (b := cell M D z x y i false true)
      (c := cell M D z x y i true false) ?_ hz
    intro r hr s hs
    rw [← split_form M D z x y i hi]
    exact ih _ _ (hx.update i hr) (hy.update i hs)

theorem Stable.diag_ne {M : Mat A} (h : Stable M) {z : ℂ} (hz : ‖z‖ < 1) :
    diagVal M z ≠ 0 := by
  have h0 : Small (fun _ : A => (0 : ℂ)) := fun _ => by simp
  rw [← form_full M z (fun _ => 0) (fun _ => 0)]
  exact h.form_ne hz univ _ _ h0 h0

end FTOD.Lee

end
