import Conjectures.Goldbach.PoleLong.PoleBlock

/-! A power saving uniform in the width of the grid. The lower bound on
step size is explicit and will be compared with the TH-8002 upper bound. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

theorem choose_scale {n : ℕ} {y : ℝ} (hy : 2^27 ≤ y) (hz : y^5400 ≤ n) :
    ∃ D K : ℕ, 0 < D ∧ y^6 ≤ D ∧ (8*D)^64 ≤ K ∧ (8192*K^6)^2 ≤ n ∧
      scaleAt n K ≤ y^2689*(n:ℝ)^(11/2:ℝ) := by
  let D := ⌈y^6⌉₊
  let K := (8*D)^64
  have h₁ : 1 ≤ y := by linarith
  have hd : y^6 ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : 0 < D := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) hd
  have hu : 8*(D:ℝ) ≤ y^7 := by
    have he : (D:ℝ) < y^6+1 := Nat.ceil_lt_add_one (by positivity)
    have hh : 16 ≤ y := by linarith
    rw [pow_succ]
    linarith only [he,one_le_pow₀ (n:=6) h₁,mul_le_mul_of_nonneg_left hh (sq_nonneg (y^3))]
  have hk : (K:ℝ)^6 ≤ y^2688 := by
    unfold K
    push_cast
    calc
      _ ≤ ((y^7)^64)^6 := by gcongr
      _ = _ := by rw [← pow_mul,← pow_mul]
  have hcost : (2:ℝ)^27*(K:ℝ)^6 ≤ y^2689 := by
    rw [show (2689:ℕ) = 2688+1 from rfl,pow_succ y,mul_comm]
    gcongr
  refine ⟨D,K,hd',hd,le_rfl,?_,mul_le_mul_of_nonneg_right hcost (by positivity)⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have ht : 8192*(K:ℝ)^6 ≤ y^2689 :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8192:ℝ) ≤ 2^27) (by positivity)).trans hcost
  refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ h₁ (by decide : 2689*2 ≤ 5400)).trans hz

theorem scale_cap {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 2^27 ≤ y) (hz : y^5400 ≤ n)
    (hl : 512*Real.log n ≤ y) {a : Fin 30} (ha : a.val.Coprime 30)
    {v : ℕ → ℝ} (hv : Data v (samples n a))
    (hs : (n:ℝ) ≤ 512*(samples n a).card * Real.log n) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ y^2689 * (n:ℝ)^(11/2:ℝ) ∧
      ∀ p ∈ samples n a, ((around v (samples n a) p B).card:ℝ) ≤ (1/y^5)*(samples n a).card := by
  obtain ⟨D,K,hd,hd',hk,hsize,hscale⟩ := choose_scale hy hz
  have hp : 0 < y := by linarith
  refine ⟨scaleAt n K,by unfold scaleAt; positivity,hscale,?_⟩
  intro p hi
  let A := around v (samples n a) p (scaleAt n K)
  have hh : (D:ℝ)*A.card ≤ n := by exact_mod_cast around_bound hn hd hk hsize ha hv hi
  have he : (n:ℝ) ≤ y*(samples n a).card := by
    linarith only [hs,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (samples n a).card)]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  change y*((A.card:ℝ)*y^5) ≤ _
  linarith only [he,hh,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem grid_budget {n M H : ℕ} {y B : ℝ} (hy : 2^27 ≤ y) (hm : (M:ℝ) ≤ y)
    (hb : 0 ≤ B) (hc : B ≤ y^2689 * (n:ℝ)^(11/2:ℝ))
    (hh : y^2700 * (n:ℝ)^(11/2:ℝ) ≤ H) :
    (M:ℝ)*(2*M*H*(1/y^5)+B) ≤ H/y := by
  have hp : 0 < y := by linarith
  have h₁ : 1 ≤ y := by linarith
  have h₂ : 4 ≤ y^2 := by nlinarith
  have ht : y^2692 ≤ y^2700 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : (M:ℝ)*B*y ≤ H/2 := by
    have he : 2*((M:ℝ)*B*y) ≤ y^2692 * (n:ℝ)^(11/2:ℝ) := by
      calc
        _ ≤ y*(y*(y^2689*(n:ℝ)^(11/2:ℝ))*y) := by
          have h₄ : 2 ≤ y := by linarith
          gcongr
        _ = _ := by ring
    linarith only [he,hh,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(11/2:ℝ))]
  have h₄ : (M:ℝ)*(2*M*H*(1/y^5))*y ≤ H/2 := by
    calc
      _ ≤ y*(2*y*H*(1/y^5))*y := by gcongr
      _ = 2*H/y^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) H)]
  rw [le_div_iff₀ hp]
  linarith only [h₃,h₄]

end HeckeShadow.Pole
