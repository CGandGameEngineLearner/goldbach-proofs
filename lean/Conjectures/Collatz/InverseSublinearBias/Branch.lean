import Conjectures.Collatz.InverseSublinearBias.First

noncomputable section
open Finset
namespace SubBias

def band (r : ℕ) := 2*3^(2*r-1)
def freq (r : ℕ) (x : ℝ) (a b : ℕ) := -2*root r (root r x a) b
def Primary (r : ℕ) (z : ℤ) (a : ℕ) : Prop := (3:ℤ)^r ∣ z + 2*a
def toll (r : ℕ) := room (3^r) (band r) ^ r
def smallToll (r : ℕ) := room 2 (band r) ^ r

variable {r h i j : ℕ} {x : ℝ} {z : ℤ}

lemma band_pos (r : ℕ) : 0 < band r := by unfold band; positivity
lemma toll_nonneg (r : ℕ) : 0 ≤ toll r := by unfold toll room; positivity
lemma smallToll_nonneg (r : ℕ) : 0 ≤ smallToll r := by unfold smallToll room; positivity

lemma digit_inj (hi : i ∈ range (3^r)) (hj : j ∈ range (3^r))
    (he : (3:ℤ)^r ∣ 2*((i:ℤ)-j)) : i=j := by
  have h2 : IsCoprime ((3:ℤ)^r) 2 := by simpa using cop32 r 1
  have e := h2.dvd_of_dvd_mul_left he
  have u : (j:ℤ) ≡ i [ZMOD ((3^r:ℕ):ℤ)] := Int.modEq_iff_dvd.mpr (by push_cast; exact e)
  exact ((Int.natCast_modEq_iff.mp u).eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hi)).symm

lemma Primary.unique (hi : i ∈ range (3^r)) (hj : j ∈ range (3^r))
    (ei : Primary r z i) (ej : Primary r z j) : i = j := by
  apply digit_inj hi hj
  rw [show (2:ℤ)*(i-j) = z+2*i-(z+2*j) by ring]
  exact dvd_sub ei ej

lemma freq_formula (r : ℕ) (x : ℝ) (a b : ℕ) :
    freq r x a b * 3^(2*r) = -(2*x+2*a+2*3^r*b) := by
  unfold freq root
  rw [two_mul,pow_add]
  field_simp

lemma freq_sep (hr : 0 < r) (x : ℝ) (b : ℕ → ℕ) :
    Sep (3^r) (band r) (r-1) (fun i => freq r x i (b i)) := by
  apply sep_of_gap (by omega : r-1 ≤ 2*r-1)
  intro i hi j hj hij
  let w : ℤ := 2*((i:ℤ)-j)+3^r*(2*((b i:ℤ)-b j))
  refine ⟨-w,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*r),sub_mul,freq_formula,freq_formula]
    unfold w
    push_cast
    ring
  · intro he
    have t := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : r ≤ 2*r-1+1-(r-1))) he
    exact hij (digit_inj hi hj ((dvd_add_left (dvd_mul_right _ _)).mp (dvd_neg.mp t)))

lemma ways_small (hr : 0 < r) (hh : h < r) : ways r h = 0 := by
  unfold ways
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : h-1 < r-1),Nat.cast_zero]

lemma cap_small (hr : 0 < r) (hh : h < r) (x : ℝ) : cap r h x = 0 :=
  le_antisymm ((cap_le ..).trans_eq (ways_small hr hh)) (cap_nonneg ..)

lemma cap_reps (r n : ℕ) (x : ℝ) :
    ∃ b : ℕ → ℕ, ∀ i, cap r (n+1) (root r x i) = ‖amp (r-1) n (freq r x i (b i))‖ := by
  choose b _ e using fun i => cap_attain r (n+1) (root r x i)
  exact ⟨b,fun i => (e i).trans (coeff_amp ..)⟩

theorem cap_sum (hr : 14 ≤ r) (h : ℕ) (x : ℝ) :
    (∑ a ∈ range (3^r), cap r h (root r x a)) ≤ ways r h + toll r * minor r h := by
  by_cases hh : h < r
  · simp only [cap_small (by omega) hh,sum_const_zero,ways_small (by omega) hh,
      minor,ite_eq_left hh,mul_zero,add_zero,le_refl]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨b,e⟩ := cap_reps r n x
  simp_rw [e]
  rw [ways,ite_eq_right (by omega),Nat.succ_sub_one]
  exact (joint (band_pos r) (freq_sep (by omega) x b) n).trans
    (add_le_add le_rfl (cost_minor hr (by omega) ..))

lemma cap_off (hr : 14 ≤ r) (hi : ¬ Primary r z i) (h : ℕ) :
    cap r h (root r (z/2) i) ≤ smallToll r * minor r h := by
  by_cases hh : h < r
  · rw [cap_small (by omega) hh,minor,ite_eq_left hh,mul_zero]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨b,e⟩ := cap_reps r n (z/2)
  rw [e]
  let c : ℤ := -(z+2*i+3^r*(2*b i))
  have he : freq r (z/2) i (b i) * 3^(2*r-1+1) = (c:ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*r),freq_formula]
    unfold c; push_cast; ring
  have ht : ¬(3:ℤ)^(2*r-1+1-(r-1)) ∣ c := by
    intro t
    have v := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : r ≤ 2*r-1+1-(r-1))) t
    exact hi ((dvd_add_left (dvd_mul_right _ _)).mp (dvd_neg.mp v))
  exact (isolated (by omega : r-1 ≤ 2*r-1) he ht n).trans (cost_minor hr (by omega) ..)

end SubBias
