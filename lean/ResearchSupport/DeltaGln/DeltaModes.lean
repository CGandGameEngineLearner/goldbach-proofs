import ResearchSupport.DeltaGln.DeltaTwists

/-!
The cosine change of basis is exact even at 0 and π. Only modes 0 and 2
carry the trivial representation. These are paid for with the unsigned mass.
-/
set_option autoImplicit false
noncomputable section
open Finset Polynomial.Chebyshev
namespace GoldbachGL

def cMoment (θ : ℕ → ℝ) (m p : ℕ) : ℝ :=
  primeLog p * Real.cos ((m:ℝ) * θ p)

theorem uMoment_zero (θ : ℕ → ℝ) : uMoment θ 0 = primeLog := by
  funext p
  simp [uMoment]

theorem cMoment_zero (θ : ℕ → ℝ) : cMoment θ 0 = primeLog := by
  funext p
  simp [cMoment]

theorem ap_cos_one (θ : ℕ → ℝ) (h a y : ℕ) :
    2 * ap (cMoment θ 1) h a y = ap (uMoment θ 1) h a y := by
  unfold ap
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [cMoment,uMoment]
  ring

theorem ap_cos_add_two (θ : ℕ → ℝ) (m h a y : ℕ) :
    2 * ap (cMoment θ (m+2)) h a y =
      ap (uMoment θ (m+2)) h a y - ap (uMoment θ m) h a y := by
  unfold ap
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold cMoment uMoment
  simp only [Nat.cast_add, Nat.cast_ofNat, U_eq_two_mul_T_add_U, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, T_real_cos]
  push_cast
  ring

def Modes (θ : ℕ → ℝ) (M h a y : ℕ) (B : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 8*M → |ap (uMoment θ m) h a y| ≤ ((m:ℝ)+1)*B

theorem Modes.cos_bound {θ : ℕ → ℝ} {M h a y m : ℕ} {B : ℝ}
    (hm : Modes θ M h a y B) (hB : 0 ≤ B) (hi : m ≤ 8*M) :
    |ap (cMoment θ m) h a y| ≤ ((m:ℝ)+1)*B +
      (if m = 0 then |ap primeLog h a y| else 0) +
      (if m = 2 then |ap primeLog h a y| else 0) := by
  have hp := abs_nonneg (ap primeLog h a y)
  match m with
  | 0 =>
    rw [cMoment_zero]
    norm_num
    linarith
  | 1 =>
    have hx := hm 1 le_rfl hi
    rw [← ap_cos_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    norm_num at hx ⊢
    linarith
  | j+2 =>
    have h := abs_sub (ap (uMoment θ (j+2)) h a y) (ap (uMoment θ j) h a y)
    rw [← ap_cos_add_two, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    have ht := hm (j+2) (by omega) hi
    by_cases hj : j = 0
    · subst j
      rw [uMoment_zero] at h
      norm_num at ht h ⊢
      linarith
    · have hj' := hm j (by omega) (by omega)
      rw [ite_eq_right (by omega : j + 2 ≠ 0), ite_eq_right (by omega : j + 2 ≠ 2)]
      push_cast at ht ⊢
      linarith

theorem Modes.polynomial {θ : ℕ → ℝ} {M h a y : ℕ} {B C : ℝ}
    (hm : Modes θ M h a y B) (hB : 0 ≤ B) (hM : 2 ≤ M)
    (c : ℕ → ℝ) (hc : ∀ m ≤ 8*M, |c m| ≤ C / ((m:ℝ)+1))
    (hc₀ : |c 0| ≤ C / (M:ℝ)) (hc₂ : |c 2| ≤ C / (M:ℝ)) :
    |∑ m ∈ range (8*M+1), c m * ap (cMoment θ m) h a y| ≤
      (8*(M:ℝ)+1)*(C*B) + 2*(C/(M:ℝ))*|ap primeLog h a y| := by
  set S := range (8*M+1)
  set P := |ap primeLog h a y|
  have p0 : 0 ≤ P := abs_nonneg _
  have h0 : 0 ∈ S := mem_range.mpr (by omega)
  have h2 : 2 ∈ S := mem_range.mpr (by omega)
  calc
    _ ≤ ∑ m ∈ S, |c m * ap (cMoment θ m) h a y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, (C*B + (if m = 0 then |c 0| * P else 0) +
        (if m = 2 then |c 2| * P else 0)) := by
      refine sum_le_sum fun m ht => ?_
      have hi : m ≤ 8*M := Nat.le_of_lt_succ (mem_range.mp ht)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hm.cos_bound hB hi) (abs_nonneg _)).trans ?_
      rw [mul_add, mul_add]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine (mul_le_mul_of_nonneg_right (hc m hi) (by positivity : 0 ≤ ((m:ℝ)+1)*B)).trans_eq ?_
        field_simp
      · by_cases he : m = 0 <;> simp [he, P]
      · by_cases he : m = 2 <;> simp [he, P]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq',
          sum_ite_eq', ite_eq_left h0, ite_eq_left h2]
      have hcard : (S.card : ℝ) = 8*(M:ℝ)+1 := by
        unfold S
        rw [card_range]
        push_cast
        rfl
      rw [hcard]
      linarith [mul_le_mul_of_nonneg_right hc₀ p0, mul_le_mul_of_nonneg_right hc₂ p0]

structure SignAngles (θ : ℕ → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ θ p
  le_pi : ∀ p, θ p ≤ Real.pi
  sign : ∀ p, p.Prime → (0 ≤ Real.cos (θ p) ↔ 0 ≤ tau p)

theorem SignAngles.eq_weight {θ : ℕ → ℝ} (hθ : SignAngles θ) (p : ℕ) :
    w p = primeLog p * (if 0 ≤ Real.cos (θ p) then 1 else -1) := by
  by_cases hp : p.Prime
  · simp only [w,primeLog,ite_eq_left hp,hθ.sign p hp]
    split <;> ring
  · simp [w, primeLog,hp]

def wave (θ : ℕ → ℝ) (M : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ m ∈ range (8*M+1), c m * Real.cos ((m:ℝ)*θ p)

theorem ap_wave (θ : ℕ → ℝ) (M h a y : ℕ) (c : ℕ → ℝ) :
    ap (fun p => primeLog p * wave θ M c p) h a y =
      ∑ m ∈ range (8*M+1), c m * ap (cMoment θ m) h a y := by
  simp only [wave, ap, cMoment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem SignAngles.sandwich {θ : ℕ → ℝ} {M : ℕ} (hθ : SignAngles θ)
    (c d : ℕ → ℝ)
    (hc : ∀ p, wave θ M c p ≤ (if 0 ≤ Real.cos (θ p) then 1 else -1) ∧
      (if 0 ≤ Real.cos (θ p) then 1 else -1) ≤ wave θ M d p)
    (h a y : ℕ) :
    (∑ m ∈ range (8*M+1), c m * ap (cMoment θ m) h a y) ≤ ap w h a y ∧
    ap w h a y ≤ (∑ m ∈ range (8*M+1), d m * ap (cMoment θ m) h a y) := by
  rw [← ap_wave, ← ap_wave]
  unfold ap
  simp_rw [hθ.eq_weight]
  exact ⟨sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc p).1 (primeLog_nonneg p),
         sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc p).2 (primeLog_nonneg p)⟩

end GoldbachGL
