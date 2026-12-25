import Mathlib
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination

noncomputable section
open Finset SunD
namespace SunLow

def edge (r i : ℕ) := min i (r-i)
def massEdge (r i : ℕ) := mass 0 (edge r i) * (i.gcd r : ℝ)
def triangle (r i : ℕ) := (range r).filter (fun j => edge r j ≤ edge r i)

lemma countEdge (r i : ℕ) (he : 0 < edge r i) : (triangle r i).card ≤ 4 * edge r i := by
  let b := edge r i
  have hs : triangle r i ⊆ range (b+1) ∪ Icc (r-b) r := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    rw [mem_range] at h1
    rw [mem_union,mem_range,mem_Icc]
    change min j (r-j) ≤ b at h2
    omega
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_range,Nat.card_Icc]
  change 0 < b at he
  change _ ≤ 4*b
  omega

lemma edge_sum {r : ℕ} (hr : 0 < r) :
    ∑ i ∈ range r, massEdge r i ≤ 2 * (tau r * logM r 0) := by
  let f := fun i : ℕ => mass 0 i * (i.gcd r : ℝ)
  have hn (i : ℕ) : 0 ≤ f i := mul_nonneg (mass_nn _ _) (Nat.cast_nonneg _)
  have hh : ∑ i ∈ Icc 1 r, f i ≤ tau r * logM r 0 := by
    simpa only [f,zero_add,pow_one] using gcd_sum 0 hr (Icc 1 r) (Subset.refl _)
  have h1 : ∑ i ∈ range r, f i ≤ tau r * logM r 0 := by
    refine le_trans ?_ hh
    have he : ∑ i ∈ (range r).filter (fun i => i ≠ 0), f i = ∑ i ∈ range r, f i := by
      refine sum_filter_of_ne fun i _ h hi => h ?_
      simp [hi,f,mass]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [mem_filter,mem_range,mem_Icc] at hi ⊢; omega)
      (fun i _ _ => hn i)
  have h2 : ∑ i ∈ range r, f (r-i) ≤ tau r * logM r 0 := by
    refine le_trans ?_ hh
    refine sum_le_sum_of_injOn (fun i => r-i) ?_ ?_ (fun _ _ => le_rfl) (fun i _ _ => hn i)
    · intro i hi j hj he
      have := mem_range.mp hi
      have := mem_range.mp hj
      change r-i = r-j at he
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_range.mp hj
      rw [mem_Icc]
      omega
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold massEdge edge
  rcases le_total i (r-i) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (hn _)
  · rw [min_eq_right h,← Nat.gcd_self_sub_left hi'.le]
    exact le_add_of_nonneg_left (hn _)

def triCost (r : ℕ) (C : ℝ) (i j : ℕ) : ℝ :=
  if j ∈ triangle r i then C * (i.gcd r:ℝ) / (edge r i:ℝ)^2 else 0

lemma tri_nn {C : ℝ} (hc : 0 ≤ C) (r i j : ℕ) : 0 ≤ triCost r C i j := by
  unfold triCost
  split <;> positivity

lemma tri_total {C : ℝ} (hc : 0 ≤ C) {r : ℕ} (hr : 0 < r) :
    ∑ i ∈ range r, ∑ j ∈ range r, triCost r C i j ≤
      4*C*(2 * (tau r * logM r 0)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_sum hr) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold triCost
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show triangle r i ⊆ range r from
    filter_subset _ _),sum_const,nsmul_eq_mul]
  unfold massEdge mass
  rw [pow_zero]
  rcases Nat.eq_zero_or_pos (edge r i) with h|h
  · simp [h]
  have hh : ((triangle r i).card:ℝ) ≤ 4*(edge r i:ℝ) := by exact_mod_cast countEdge r i h
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma tri_both {C : ℝ} (hc : 0 ≤ C) {r : ℕ} (hr : 0 < r) (F : ℕ → ℕ → ℂ)
    (hz : F 0 0 = 0)
    (h1 : ∀ i < r, ∀ j < r, 0 < edge r i →
      ‖F i j‖ ≤ C * (i.gcd r:ℝ) / (edge r i:ℝ)^2)
    (h2 : ∀ i < r, ∀ j < r, 0 < edge r j →
      ‖F i j‖ ≤ C * (j.gcd r:ℝ) / (edge r j:ℝ)^2) :
    ‖∑ i ∈ range r, ∑ j ∈ range r, F i j‖ ≤ 16*C*(tau r*logM r 0) := by
  have hh (i j : ℕ) (hi : i < r) (hj : j < r) :
      ‖F i j‖ ≤ triCost r C i j + triCost r C j i := by
    by_cases h : i = 0 ∧ j = 0
    · rw [h.1,h.2,hz,norm_zero]
      exact add_nonneg (tri_nn hc _ _ _) (tri_nn hc _ _ _)
    rcases le_total (edge r j) (edge r i) with he|he
    · refine le_trans ?_ (le_add_of_nonneg_right (tri_nn hc _ _ _))
      rw [triCost,ite_eq_left (show j ∈ triangle r i from mem_filter.mpr ⟨mem_range.mpr hj,he⟩)]
      exact h1 i hi j hj (by unfold edge at *; omega)
    · refine le_trans ?_ (le_add_of_nonneg_left (tri_nn hc _ _ _))
      rw [triCost,ite_eq_left (show i ∈ triangle r j from mem_filter.mpr ⟨mem_range.mpr hi,he⟩)]
      exact h2 i hi j hj (by unfold edge at *; omega)
  calc
    _ ≤ ∑ i ∈ range r, ∑ j ∈ range r, (triCost r C i j + triCost r C j i) :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum fun j hj => hh i j (mem_range.mp hi) (mem_range.mp hj)))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => triCost r C j i)]
      linarith only [tri_total hc hr]

def standard (r : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (r:ℂ))

lemma choose_root {r : ℕ} (hr : 0 < r) (hc : r.Coprime L) :
    ∃ z : ℂ, IsPrimitiveRoot z r ∧ z^L = standard r := by
  have hs : IsPrimitiveRoot (standard r) r := Complex.isPrimitiveRoot_exp r hr.ne'
  obtain ⟨a,ha⟩ : ∃ a : ℕ, L*a ≡ 1 [MOD r] := by
    rcases eq_or_ne r 1 with h|h
    · exact ⟨1, by rw [h];decide⟩
    obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm (by omega)
    exact ⟨a,by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < r)] using ha⟩
  have hcop : a.Coprime r := by
    rw [Nat.Coprime]
    exact Nat.eq_one_of_dvd_one ((ha.dvd_iff (Nat.gcd_dvd_right a r)).mp
      ((Nat.gcd_dvd_left a r).trans (dvd_mul_left _ _)))
  refine ⟨_,hs.pow_of_coprime a hcop,?_⟩
  rw [← pow_mul, mul_comm a]
  have he (n : ℕ) : standard r^(n % r) = standard r^n := by
    calc
      _ = standard r^(n % r + r*(n/r)) := by rw [pow_add,pow_mul,hs.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [← he (L*a),show L*a % r = 1 % r from ha,he,pow_one]

lemma phase_lower {r i : ℕ} (hr : 0 < r) (hi : i < r) :
    (edge r i:ℝ) / r ≤ ‖1-standard r ^ i‖ := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : standard r ^ i = Complex.exp (Complex.I * (↑(2*Real.pi*i/(r:ℝ)):ℂ)) := by
    unfold standard
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have hk : 2*(edge r i:ℝ) ≤ r := by exact_mod_cast (show 2*edge r i ≤ r by unfold edge; omega)
  have hpi := Real.pi_pos
  have hu : Real.pi * edge r i / r ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hr' (by norm_num)]
    nlinarith
  have hl := Real.mul_le_sin (by positivity) hu
  have hsin : Real.sin (2*Real.pi*i/(r:ℝ)/2) = Real.sin (Real.pi * edge r i / r) := by
    unfold edge
    rcases le_total i (r-i) with h|h
    · rw [min_eq_left h]; congr 1;ring
    · rw [min_eq_right h,Nat.cast_sub hi.le,← Real.sin_pi_sub (2*Real.pi*i/(r:ℝ)/2)]
      congr 1; field_simp
  rw [hsin]
  have hh : 2 / Real.pi * (Real.pi * edge r i / r) = 2 * ((edge r i:ℝ)/r) := by
    field_simp
  rw [hh] at hl
  refine le_trans ?_ (le_abs_self _)
  linarith [show 0 ≤ (edge r i:ℝ)/r by positivity]

end SunLow
