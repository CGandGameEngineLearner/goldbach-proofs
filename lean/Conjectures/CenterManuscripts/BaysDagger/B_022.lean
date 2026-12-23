import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_001

section BaysSec_185




















 

open Real Filter Height Metric

namespace Matveev.Baker



 
lemma lemma4_numerics {N k J : ℕ} (hk : 1 ≤ k) {x B Dd L T l P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hD : 0 ≤ Dd) (hL : L = x ^ (2 * k - 2)) (hT0 : 0 ≤ T) (hT : T ≤ x ^ (2 * k))
    (hl : l ≤ x ^ (k + J + 1)) (hP : log P ≤ x ^ (3 * k)) :
    ((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) + log P +
        2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
      (2 * T * B + Dd * (((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) +
        log P) + l * L * ((N : ℝ) + 1) * B) ≤
      ((1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
        4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B) * x ^ (3 * k + J) := by
  set e := 3 * k + J with he
  set Λ := log (4 * B ^ 2 * (2 * x ^ e)) with hΛ_def
  set A := (N : ℝ) + 3 + 2 * T + L with hA_def
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  
  have hΛ0 : 0 ≤ Λ := log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)])
  have hΛ : Λ ≤ (8 * B ^ 2 + e) * x := by
    rw [hΛ_def, show 4 * B ^ 2 * (2 * x ^ e) = (8 * B ^ 2) * x ^ e by ring,
      log_mul (by positivity) (by have := hpow1 e; positivity), log_pow]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : (e : ℝ) * log x ≤ e * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg _)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  
  have hA : A ≤ ((N : ℝ) + 6) * x ^ (2 * k) := by
    have h1 := hpow1 (2 * k)
    have h2 : L ≤ x ^ (2 * k) := hL ▸ hmono _ _ (by omega)
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have p1 : A * Λ ≤ ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e := by
    calc A * Λ ≤ (((N : ℝ) + 6) * x ^ (2 * k)) * ((8 * B ^ 2 + e) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p3 : (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    calc (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ (2 * k - 2) * x ^ (k + J + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * x ^ e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p4 : T ≤ x ^ e := hT.trans (hmono _ _ (by omega))
  have p5 : l * L ≤ x ^ e := by
    calc l * L ≤ x ^ (k + J + 1) * x ^ (2 * k - 2) := by
          rw [hL]; exact mul_le_mul_of_nonneg_right hl (pow_nonneg hx0 _)
      _ = x ^ (3 * k + J - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ e := hmono _ _ (by omega)
  have h1D : 0 ≤ 1 + Dd := by linarith
  calc A * Λ + log P + 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
        (2 * T * B + Dd * (A * Λ + log P) + l * L * ((N : ℝ) + 1) * B)
      = (1 + Dd) * (A * Λ) + (1 + Dd) * log P +
          2 * ((N : ℝ) + 1) * B ^ 2 * ((L + 1) * x ^ (k + J + 2)) + 2 * B * T +
          ((N : ℝ) + 1) * B * (l * L) := by ring
    _ ≤ (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e) + (1 + Dd) * x ^ e +
          2 * ((N : ℝ) + 1) * B ^ 2 * (2 * x ^ e) + 2 * B * x ^ e +
          ((N : ℝ) + 1) * B * x ^ e := add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 h1D) (mul_le_mul_of_nonneg_left p2 h1D))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
          (mul_le_mul_of_nonneg_left p4 (by positivity)))
          (mul_le_mul_of_nonneg_left p5 (by positivity))
    _ = _ := by ring

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}



 
theorem lemma4_step (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) (J : ℕ) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J))
        (t ^ (2 * k) / 2 ^ J) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J + 1))
        (t ^ (2 * k) / 2 ^ (J + 1)) := by
  set Dd : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hDd
  set C : ℝ := (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
    4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B with hC
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (J + 2) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 4 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 * exp (2 ^ (J + 2) * C) + 1 < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
  intro p hp hvan
  have hD : 0 ≤ Dd := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx4 : 4 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by
    simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), (p j).natAbs ≤ Pn :=
    fun j hj ↦ Nat.le_floor (hp j hj)
  
  set e := 3 * k + J with he
  set X : ℝ := 2 * x ^ e with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hscast_le : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ x ^ (2 * k) := by
    have : t ^ (2 * k) / 2 ^ (J + 1) ≤ t ^ (2 * k) := Nat.div_le_self _ _
    have h' : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ ((t ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hx_def]; simpa using h'
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) e (by omega), hpow1 e]
  have hTX : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; linarith [hmono (2 * k) e (by omega), hpow1 e]
  have hRX : x ^ (k + J + 2) ≤ X := by
    rw [hX]; linarith [hmono (k + J + 2) e (by omega), hpow1 e]
  
  have hs_lower : x ^ (2 * k) / 2 ^ (J + 2) ≤ ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (J + 1)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (J + 1) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (J + 1) * (((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (J + 1) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
    rw [this]
    nlinarith
  
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg : 2 ^ (J + 2) * C < Lg := by
    rw [hLg_def, ← log_exp (2 ^ (J + 2) * C)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hC0 : 0 ≤ C := by positivity
  have hLg0 : 0 ≤ Lg := (by positivity : (0 : ℝ) ≤ 2 ^ (J + 2) * C).trans hLg.le
  refine Data.vanishes_step hvan (s := t ^ (2 * k) / 2 ^ (J + 1)) ?_ (ρ := x ^ (k + J + 1))
    (R := x ^ (k + J + 2))
    (M := exp ((N + 3 + 2 * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) +
      ((t ^ (2 * k - 2) : ℕ) : ℝ)) * log (4 * B ^ 2 * X) + log Pn +
        2 * (N + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + J + 2)))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  · push_cast; exact hmono _ _ (by omega)
  · push_cast; exact le_rfl
  · have h := pow_pos hx0 (k + J + 1)
    rw [show x ^ (k + J + 2) = x ^ (k + J + 1) * x from pow_succ _ _]
    nlinarith
  · refine one_le_exp (add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)]))) (log_nonneg (by
        exact_mod_cast hPn1))) (by positivity))
  · intro m₀ m hm z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (A.toData σ ℓ).norm_f_box_le_exp hB hβc hβ₀c hℓc _ hPn0
      (fun j hj ↦ by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hpP j hj) hm (hpow1 _) hLX hTX hRX hz
  · intro l hl0 hl1 m₀ m hm hf
    have hlX : (l : ℝ) + 1 ≤ X := by
      have : (l : ℝ) ≤ x ^ (k + J + 1) := by rw [hx_def]; exact_mod_cast hl1
      rw [hX]; linarith [hmono (k + J + 1) e (by omega), hpow1 e]
    have hV := log_norm_f_box_ge hℓ hℓn hrel hB hlogℓ hα hαn hβ hβ₀ Pn hPn1 p hpP hLX hTX hlX
      hm hf
    have hnum := lemma4_numerics (N := N) (J := J) hk hx1 hB hD hLcast
      (Nat.cast_nonneg _) hscast_le (l := (l : ℝ)) (by rw [hx_def]; exact_mod_cast hl1) hlogP
    
    have hgain : C * x ^ e < ((t ^ (k + J) * (t ^ (2 * k) / 2 ^ (J + 1)) : ℕ) : ℝ) * Lg := by
      have hxe : x ^ (k + J) * x ^ (2 * k) = x ^ e := by rw [← pow_add]; congr 1; omega
      calc C * x ^ e < x ^ e * Lg / 2 ^ (J + 2) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_left hLg (pow_pos hx0 e)
            calc C * x ^ e * 2 ^ (J + 2) = x ^ e * (2 ^ (J + 2) * C) := by ring
              _ < x ^ e * Lg := this
        _ = x ^ (k + J) * (x ^ (2 * k) / 2 ^ (J + 2)) * Lg := by rw [← hxe]; ring
        _ ≤ x ^ (k + J) * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) * Lg := by gcongr
        _ = _ := by rw [hx_def]; push_cast; ring
    have hq : 2 * x ^ (k + J + 1) / (x ^ (k + J + 2) - x ^ (k + J + 1)) = exp (-Lg) := by
      rw [exp_neg, hLg_def, exp_log (by linarith)]
      have : x ^ (k + J + 2) - x ^ (k + J + 1) = x ^ (k + J + 1) * (x - 1) := by ring
      rw [this]
      field_simp
    rw [hq, ← exp_nat_mul, ← exp_add]
    refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log (norm_pos_iff.mpr hf))
    simp only [hX, he, hDd] at hV hnum hgain ⊢
    linarith





 
theorem lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) →
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  have h := (eventually_all_finset (Finset.range (k ^ 2))).mpr fun J _ ↦
    lemma4_step hℓ hℓn hrel hk J hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀
  filter_upwards [h] with t ht p hp h0
  exact Data.vanishes_of_steps (fun J ↦ t ^ (k + J)) (fun J ↦ t ^ (2 * k) / 2 ^ J)
    (by simpa using h0) (fun K hK ↦ ht K (Finset.mem_range.mpr hK) p hp)

end AlgData

end Matveev.Baker
end BaysSec_185

section BaysSec_186

open Filter
namespace Q475


 
theorem AlgebraicSupport.linear {ι : Type} {n r : ℕ} (H : AlgebraicSupport)
    (U : Ultrafilter ι) (χ : (Fin n → ℤ) → Ultra U)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ)
    (hdiv : ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (h0 : χ 0 = 1) (hne : ∀ v, χ v ≠ 0) :
    ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) → ∑ u ∈ S, algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
  classical
  rintro S p ⟨u, hu, hp⟩ he
  have hterm : algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ (Ultra U)).injective).mpr hp) ?_
    by_cases h : u = 0
    · rw [h, h0]
      exact one_ne_zero
    · exact hne u
  obtain ⟨T, hT, hsum, hmin, v, hv, w, hw, hvw⟩ :=
    laurent_minimal (fun a => algebraMap ℂ (Ultra U) (p a) * χ a) S ⟨u, hu, hterm⟩ he
  let f := fun (a : Fin n → ℤ) (i : ι) => p a * (ζ a * ∏ t, α t ^ (m i a t))
  have hf (a : Fin n → ℤ) : germHom U (f a) = algebraMap ℂ (Ultra U) (p a) * χ a := by
    rw [hformula]
    rfl
  have hev := laurent_eventually_minimal U f T
    (by simpa only [hf] using hsum)
    (by simpa only [hf] using hmin)
  obtain ⟨C, _, hbound⟩ := H.on_finset α hα ha hi ζ T (fun a => Polynomial.C (p a))
  have eventual := (hdiv (v - w) (sub_ne_zero.mpr hvw)).eventually
    (eventually_gt_atTop (C * Real.log (2 + ‖(0 : ℤ)‖)))
  obtain ⟨i, hrel, hlarge⟩ := (hev.and eventual).exists
  apply hlarge.not_ge
  exact hbound 0 (m i) (by simpa only [Polynomial.eval_C] using hrel.1)
    (by simpa only [Polynomial.eval_C] using hrel.2) v hv w hw

variable {ι : Type} {n r : ℕ}


 
theorem AlgebraicSupport.slow (H : AlgebraicSupport) (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (χ : (Fin n → ℤ) → Ultra U)
    (hdiv : ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t))) :
    ∀ L : Submodule ℤ (Fin n → ℤ), L ≠ ⊥ →
      ∃ K : Submodule ℤ (Fin n → ℤ), K ≤ L ∧ Module.finrank ℤ K < Module.finrank ℤ L ∧
        ∀ u ∈ L, ∀ j : Fin r, ¬ IsAlgebraic ℂ (germHom U (fun i => (m i u j : ℂ))) →
        ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → Polynomial ℂ), S.Nonempty →
          (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) →
          (∑ v ∈ S, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) = 0 →
          (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
            (∑ v ∈ R, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) ≠ 0) →
          ∀ v ∈ S, ∀ w ∈ S, v - w ∈ K := by
  classical
  intro L hL
  obtain ⟨s, g, K, hg, hspan, hKL, hrank, _, _, hslow⟩ :=
    slow_growth U m L hL (fun v _ => hdiv v)
  have hgen : L = Submodule.span ℤ (Set.range g) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨a, ha⟩ := hspan v hv
      rw [ha]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hg k
  refine ⟨K, hKL, hrank, ?_⟩
  intro u hu j _ S p hS hp he hmin
  obtain ⟨C, hC, hbound⟩ := H.on_finset α hα ha hi ζ S p
  obtain ⟨A, _, hscale⟩ := row_log_scale L g hgen u hu j
  let x : ι → ℂ := fun i => (m i u j : ℂ)
  let f : (Fin n → ℤ) → ι → ℂ := fun v i =>
    (p v).eval (x i) * (ζ v * ∏ t, α t ^ (m i v t))
  have hsum (R : Finset (Fin n → ℤ)) :
      (∑ v ∈ R, germHom U (f v)) =
        ∑ v ∈ R, Polynomial.aeval (germHom U x) (p v) * χ v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    change germHom U ((fun i => (p v).eval (x i)) *
      (fun i => ζ v * ∏ t, α t ^ (m i v t))) = _
    rw [map_mul, germHom_polynomial_eval, hformula]
  have hev := laurent_eventually_minimal U f S ((hsum S).trans he)
    (fun R hR hne hz => hmin R hR hne ((hsum R).symm.trans hz))
  intro v hv w hw
  refine hslow (v - w) (L.sub_mem (hp v hv).1 (hp w hw).1) ⟨C * A, ?_⟩
  filter_upwards [hev] with i hi'
  rw [mul_assoc]
  exact (hbound (m i u j) (m i) hi'.1 hi'.2 v hv w hw).trans
    (mul_le_mul_of_nonneg_left (hscale (m i)) hC)

end Q475
end BaysSec_186

section BaysSec_187

namespace Q475

 
theorem coordinate_mem_character_range {n : ℕ} {F : Type*} [Field F]
    (y : Fin n → F) (i : Fin n) :
    y i ∈ Set.range (fun v : Fin n → ℤ => ∏ j, y j ^ v j) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∏ j, y j ^ (if j = i then (1 : ℤ) else 0)) = y i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp



 
theorem arithmetic_contradiction (HL : LaurentLog) (HC : LaurentConstant)
    {ι : Type} {n r : ℕ} (hn : 0 < n) (U : Ultrafilter ι)
    (y : Fin n → Ultra U) (hy : ∀ i, y i ≠ 0)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ)
    (hformula : ∀ v : Fin n → ℤ, (∏ i, y i ^ v i) =
      germHom U (fun a => ζ v * ∏ t, α t ^ (m a v t)))
    (hfree : ∀ v : Fin n → ℤ, v ≠ 0 → ∀ c : ℂ,
      (∏ i, y i ^ v i) ≠ algebraMap ℂ (Ultra U) c)
    (halg : AlgebraicIndependent ℂ y → ∀ v j,
      IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y))
        (germHom U (fun a => (m a v j : ℂ)))) : False := by
  classical
  let χ := fun v : Fin n → ℤ => ∏ i, y i ^ v i
  have h0 : χ 0 = 1 := by simp [χ]
  have hne (v) : χ v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hy i)
  have hadd (u v) : χ (u + v) = χ u * χ v := by
    simp only [χ, Pi.add_apply, zpow_add₀ (hy _), Finset.prod_mul_distrib]
  have hlin := laurent_linear HC U χ m α hα ζ hformula hfree h0 hne
  have hind := algebraicIndependent_of_character_linear y hlin
  have hdiv := faith_diverges U m χ ζ α hformula hfree
  have hfaith := faith_algebraic U m χ ζ α hformula hfree
  have hslow := slow_bridge HL U m α hα hi ζ χ hdiv hformula
  have hvar : ∃ v : Fin n → ℤ, v ≠ 0 :=
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (⟨0, hn⟩ : Fin n) : (1 : ℤ) = 0)⟩
  refine descent_false χ (fun v j => germHom U (fun a => (m a v j : ℂ)))
    h0 hadd hlin hvar hfaith hslow ?_
  have hle : IntermediateField.adjoin ℂ (Set.range y) ≤
      IntermediateField.adjoin ℂ (Set.range χ) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℂ (Set.range χ)
      (coordinate_mem_character_range y i)
  intro v j
  exact IsAlgebraic.tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℂ (Set.range y)).toSubalgebra)
    (B := (IntermediateField.adjoin ℂ (Set.range χ)).toSubalgebra)
    hle (halg hind v j)

end Q475
end BaysSec_187

section BaysSec_188

open Filter
namespace Q475


 
theorem denominator_reduction (HG : Gunaydin) {n r : ℕ} (V : Set (Point n))
    (ht : Toric V) (hc : TorusClosed V) (hs : (pureStabilizer V).Finite)
    (Λ : AddSubgroup (Fin n → ℂ)) (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (hΛ : ∀ x ∈ Λ, ∀ i, x i ∈ Submodule.span ℚ (Set.range β))
    (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0) :
    ∃ (B : Finset (ExpBlock n)) (γ : Fin r → ℂ) (G : AddSubgroup (Fin n → ℂ)),
      Submodule.span ℚ (blockDifferences B) = ⊤ ∧ G.FG ∧
      ∀ᶠ a in (U : Filter (Hits V Λ)), (∀ b ∈ B, b.Minimal (hit V Λ a).val) ∧
        a.val ∈ G ∧ ∃ M : Fin n → Fin r → ℤ, ∀ i, a.val i = ∑ j, (M i j : ℂ) * γ j := by
  classical
  obtain ⟨B, hB, hst⟩ := denominator_blocks V ht (denominator_closed V hc)
  have hspan := denominator_span V B hs hst
  obtain ⟨N, hN, hbound⟩ := denominator_bound HG β hli B hspan
  obtain ⟨γ, G, hG, hgen⟩ := denominator_fg (n := n) β N hN
  refine ⟨B, γ, G, hspan, hG, ?_⟩
  have hmin : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ b ∈ B, b.Minimal (hit V Λ a).val := by
    rw [eventually_all_finset]
    exact fun b hb => denominator_generic V Λ U hU b (hB b hb)
  filter_upwards [hmin] with a ha
  refine ⟨ha, ?_⟩
  obtain ⟨Q, hQ⟩ := denominator_basis β a.val (hΛ a.val a.property.1)
  change ∀ b ∈ B, b.Minimal (graph a.val) at ha
  rw [hQ] at ha ⊢
  exact hgen Q (hbound Q ha)

end Q475
end BaysSec_188

section BaysSec_189

open Filter

namespace Q475

variable {n : ℕ} {ι : Type*}


 
theorem fixed_order_vector
    (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (D : Derivation (algebraicClosure ℚ ℂ) F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : algebraicClosure ℚ ℂ,
      algebraMap (algebraicClosure ℚ ℂ) F b = z)
    (P : DivisorSystem (algebraicClosure ℚ ℂ) F)
    (V W : Submodule (algebraicClosure ℚ ℂ) F) (hV : V.FG) (hW : W.FG)
    (U : Ultrafilter ι) (x : ι → Fin n → ℂ) (y : ι → Fin n → F)
    (B : Finset (ExpBlock n)) (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (hmin : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, b.Minimal (graph (x a)))
    (hy : ∀ᶠ a in (U : Filter ι), ∀ i, (y a i : ℂ) = Complex.exp (x a i))
    (ha : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, ∀ u ∈ b.support, ∃ z ∈ V,
      (z : ℂ) = MvPolynomial.eval (x a) (b.coeff u))
    (hWlog : ∀ᶠ a in (U : Filter ι), ∀ u : Fin n → ℤ,
      D (∏ i, y a i ^ u i) / (∏ i, y a i ^ u i) ∈ W)
    (ν : F → ℤ) (hν : ν ∈ P.places) :
    ∃ v : Fin n → ℤ, ∀ᶠ a in (U : Filter ι), (fun i => ν (y a i)) = v := by
  classical
  apply eventually_orders_constant U B hspan (fun a i => ν (y a i))
  intro b hb u hu w hw
  obtain ⟨C, _, hC⟩ := wronskian_difference_bound (↥b.support) D hconst V W hV hW
    ν (P.sep ν hν) (P.sc ν hν) (P.div ν hν)
  refine ⟨C, ?_⟩
  filter_upwards [hmin, hy, ha, hWlog] with a hm hye hcoeff hlog
  have hne (i) : y a i ≠ 0 := by
    intro h
    have hz := hye i
    rw [h] at hz
    exact Complex.exp_ne_zero _ hz.symm
  obtain ⟨c, hc, hcV, hzero, hminimal⟩ :=
    lift_block F V b (x a) (hm b hb) (hcoeff b hb) (y a) hye
  have bound := hC c (fun t => ∏ i, y a i ^ t.val i) hc
    (fun t => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne i))
    hcV (fun t => hlog t.val) hzero hminimal ⟨u, hu⟩ ⟨w, hw⟩
  change |ν (∏ i, y a i ^ u i) - ν (∏ i, y a i ^ w i)| ≤ C at bound
  rw [wronskianOrder ν (P.div ν hν) _ hne u, wronskianOrder ν (P.div ν hν) _ hne w,
    ← Finset.sum_sub_distrib] at bound
  simpa only [sub_mul] using bound

end Q475
end BaysSec_189

section BaysSec_190

namespace Q475



 
theorem strictRotund_stabilizer_finite {n : ℕ} (hn : 0 < n)
    (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V) (hir : Irred V)
    (ha : AddFree V) (hd : DimLE V n) (hs : StrictRotund V) :
    (pureStabilizer V).Finite := by
  obtain ⟨B, hB, hst⟩ := denominator_blocks V ht (denominator_closed V hc)
  refine stabilizer_finite_full V B ?_ (fun z hz b hb => stabilizer_blocks V b (hB b hb) z hz)
  by_contra hproper
  obtain ⟨A, z, i, hA, hinj, hz, hrow⟩ := stabilizer_rows hn V B hproper hst
  by_cases he : n = 1
  · subst n
    exact stabilizer_dimension V ht hd z i hinj hz _
      (fun _ => addForm_mem_coord V (fun _ : Fin 1 => (1 : ℤ)))
      (stabilizer_one V hir ha) (by intros; rfl)
  have hproj : RowDimGE V A n := by
    simpa only [Nat.sub_add_cancel hn] using hs (n-1) A (by omega) (by omega) hA
  obtain ⟨f, hf, hind⟩ := hproj
  have H (s : ℝ) (j : Fin n) :=
    stabilizer_coord V ht A (z s) (hz s) (hrow s) (f j) (hf j)
  exact stabilizer_dimension V ht hd z i hinj hz f (fun j => (H 0 j).1)
    hind (fun s j => (H s j).2)

end Q475
end BaysSec_190

section BaysSec_191




 

























































































 

public section

namespace Matrix

open Module exteriorPower



 

section Submatrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}


 
theorem plucker_row_submatrix {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ R) (f : ι ↪o κ) (s : Set.powersetCard ι q) :
    plucker q (B.submatrix id f).row s
      = plucker q B.row ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
          simp [Set.powersetCard.card_eq s])⟩ := by
  rw [plucker_apply, plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.row]
  congr 1
  exact congrFun (Finset.orderEmbOfFin_unique _
    (fun x ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ x))
    (f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono)) j

end Submatrix



 

section Monotone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}


 
theorem det_mul_transpose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᵀ).det ≤ (B * Bᵀ).det := by
  classical
  rw [det_mul_transpose_self_eq_sum_sq, det_mul_transpose_self_eq_sum_sq]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s ^ 2
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t ^ 2 :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t ^ 2) fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _



 
theorem det_mul_transpose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᵀ).det ≤ (V * Vᵀ + W * Wᵀ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᵀ = V * Vᵀ + W * Wᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᵀ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᵀ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_transpose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

end Monotone



 

section Hadamard

theorem baysDetConjEq {K : Type*} [Field K] {p q : ℕ} {ι : Type*} [Fintype ι]
    (U : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K)
    (M N : Matrix (Fin p ⊕ Fin q) ι K)
    (hU : U.det = 1) (hUM : U * M = N) :
    (M * Mᵀ).det = (N * Nᵀ).det := by
  symm
  rw [← hUM]
  have heq : U * M * (U * M)ᵀ = U * (M * Mᵀ) * Uᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU]
  ring


variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q : ℕ}




 
theorem det_mul_transpose_self_fromRows_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  · 
    rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᵀ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
      nth_rewrite 2 [← Matrix.mulVec_transpose]
      rw [Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (baysFunext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  · 
    have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
    set X : Matrix (Fin q) (Fin p) K := B * Aᵀ * (A * Aᵀ)⁻¹ with hX
    set B' : Matrix (Fin q) ι K := B - X * A with hB'
    have hXA : X * (A * Aᵀ) = B * Aᵀ := by
      rw [hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : B' * Aᵀ = 0 := by
      rw [hB', Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hAB' : A * B'ᵀ = 0 := by
      have h := congrArg Matrix.transpose hB'A
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    
    have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have key : ((fromRows A B') * (fromRows A B')ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAB',
        Matrix.det_fromBlocks_zero₁₂]
    have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1) * fromRows A B
        = fromRows A B' := by
      erw [Matrix.fromBlocks_mul_fromRows]
      rw [Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.one_mul, Matrix.neg_mul, hB']
      congr 1
      abel
    have hdetM : ((fromRows A B) * (fromRows A B)ᵀ).det
        = ((fromRows A B') * (fromRows A B')ᵀ).det :=
      baysDetConjEq _ _ _ hUdet hUM
    have hBeq : B = B' + X * A := by rw [hB']; abel
    have hY1 : B' * (X * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
    have hY2 : (X * A) * B'ᵀ = 0 := by rw [Matrix.mul_assoc, hAB', Matrix.mul_zero]
    have hsplit : B * Bᵀ = B' * B'ᵀ + (X * A) * (X * A)ᵀ := by
      conv_lhs => rw [hBeq]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
          rw [hdetM, key]
      _ ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_transpose_self_nonneg A)
          rw [hsplit]
          exact det_mul_transpose_self_le_det_add B' (X * A)


 
theorem det_mul_transpose_self_le_mul (A : Matrix (Fin (p + q)) ι K) :
    (A * Aᵀ).det
      ≤ ((A.submatrix (Fin.castAdd q) id) * (A.submatrix (Fin.castAdd q) id)ᵀ).det *
          ((A.submatrix (Fin.natAdd p) id) * (A.submatrix (Fin.natAdd p) id)ᵀ).det := by
  have hfr : fromRows (A.submatrix (Fin.castAdd q) id) (A.submatrix (Fin.natAdd p) id)
      = A.submatrix finSumFinEquiv id := by
    ext (i | i) j <;> rfl
  have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
      = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp [Matrix.mul_apply]
  have h := det_mul_transpose_self_fromRows_le (A.submatrix (Fin.castAdd q) id)
    (A.submatrix (Fin.natAdd p) id)
  rwa [hfr, hre, Matrix.det_submatrix_equiv_self] at h




 
theorem det_mul_transpose_self_le_prod {m : ℕ} (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det ≤ ∏ i, A.row i ⬝ᵥ A.row i := by
  induction m with
  | zero => simp
  | succ m ih =>
      set A' : Matrix (Fin m) ι K := A.submatrix Fin.castSucc id with hA'
      set a : Matrix (Fin 1) ι K := A.submatrix (fun _ ↦ Fin.last m) id with ha
      have hfr : fromRows A' a = A.submatrix finSumFinEquiv id := by
        ext (i | i) j
        · rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          rfl
      have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
          = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        simp [Matrix.mul_apply]
      have h1 : (a * aᵀ).det = A.row (Fin.last m) ⬝ᵥ A.row (Fin.last m) := by
        rw [Matrix.det_fin_one]
        rfl
      calc (A * Aᵀ).det = ((fromRows A' a) * (fromRows A' a)ᵀ).det := by
            rw [hfr, hre, Matrix.det_submatrix_equiv_self]
        _ ≤ (A' * A'ᵀ).det * (a * aᵀ).det := det_mul_transpose_self_fromRows_le A' a
        _ ≤ (∏ i : Fin m, A'.row i ⬝ᵥ A'.row i) * (a * aᵀ).det := by
            refine mul_le_mul_of_nonneg_right (ih A') ?_
            rw [h1]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        _ = ∏ i : Fin (m + 1), A.row i ⬝ᵥ A.row i := by
            rw [Fin.prod_univ_castSucc, h1]
            rfl

end Hadamard










 

section Square

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}




 
theorem abs_det_le_prod_sum_abs (M : Matrix (Fin n) (Fin n) K) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  have hrow : ∀ i : Fin n, M.row i ⬝ᵥ M.row i ≤ (∑ j, |M i j|) ^ 2 := fun i ↦ by
    have hsum : M.row i ⬝ᵥ M.row i = ∑ j, |M i j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, pow_two]; rfl
    rw [hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  have hsq : |M.det| ^ 2 ≤ (∏ i, ∑ j, |M i j|) ^ 2 := by
    rw [sq_abs, ← Finset.prod_pow]
    calc M.det ^ 2 = (M * Mᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two]
      _ ≤ ∏ i, M.row i ⬝ᵥ M.row i := det_mul_transpose_self_le_prod M
      _ ≤ ∏ i, (∑ j, |M i j|) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            fun i _ ↦ hrow i
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hsq

end Square



 

section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ}


 
def reGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).re * (B a' j).re + (B a j).im * (B a' j).im)

 
def imGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).im * (B a' j).re - (B a j).re * (B a' j).im)




 
def realify (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m ⊕ Fin m) (ι ⊕ₗ ι) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun a ↦ Sum.elim (fun b ↦ (B a b).re) (fun b ↦ (B a b).im) (ofLex j))
      (fun a ↦ Sum.elim (fun b ↦ -(B a b).im) (fun b ↦ (B a b).re) (ofLex j)) i

omit [LinearOrder ι] in
 
private theorem bp191_sum_lex_mul (f g f' g' : ι → ℝ) :
    (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = (∑ b, f b * f' b) + ∑ b, g b * g' b := by
  rw [show (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = ∑ c : ι ⊕ ι, Sum.elim f g c * Sum.elim f' g' c from
    Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
  simp

omit [LinearOrder ι] in
 
theorem realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    realify B * (realify B)ᵀ =
      Matrix.fromBlocks (reGram B) (imGram B) (-(imGram B)) (reGram B) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [realify, Matrix.of_apply, Matrix.transpose_apply]
  cases i with
  | inl a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl]
        rw [bp191_sum_lex_mul, Matrix.fromBlocks_apply₁₁]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
    | inr a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [bp191_sum_lex_mul, Matrix.fromBlocks_apply₁₂]
        simp only [imGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  | inr a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [bp191_sum_lex_mul, Matrix.fromBlocks_apply₂₁]
        simp only [imGram, Matrix.neg_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | inr a' =>
        simp only [Sum.elim_inr]
        rw [bp191_sum_lex_mul, Matrix.fromBlocks_apply₂₂]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
private theorem bp191_mul_conj_eq (z w : ℂ) :
    z * (starRingEnd ℂ) w
      = ((z.re * w.re + z.im * w.im : ℝ) : ℂ)
        + Complex.I * ((z.im * w.re - z.re * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

omit [LinearOrder ι] in
 
theorem gram_eq_reGram_add (B : Matrix (Fin m) ι ℂ) :
    B * Bᴴ = (reGram B).map (↑) + Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ bp191_mul_conj_eq _ _

omit [LinearOrder ι] in

 
theorem gram_transpose_eq_reGram_sub (B : Matrix (Fin m) ι ℂ) :
    (B * Bᴴ)ᵀ = (reGram B).map (↑) - Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Bᴴ j a = (starRingEnd ℂ) (B a j) from rfl, bp191_mul_conj_eq]
  push_cast
  ring



 
theorem det_fromBlocks_neg_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det
      = (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  set L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1 with hLdef
  set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1 with hRdef
  have hL : L.det = 1 := by rw [hLdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : R.det = 1 := by rw [hRdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : L * Matrix.fromBlocks X Y (-Y) X * R
      = Matrix.fromBlocks (X - Complex.I • Y) 0 (-Y) (X + Complex.I • Y) := by
    rw [hLdef, hRdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, Complex.I_mul_I] <;> module
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at h
  exact h

omit [LinearOrder ι] in
private theorem bp191_map_fromBlocks_cast (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks P Q (-Q) P).map ((↑) : ℝ → ℂ)
      = Matrix.fromBlocks (P.map (↑)) (Q.map (↑)) (-(Q.map (↑))) (P.map (↑)) := by
  ext i j
  cases i <;> cases j <;> simp

omit [LinearOrder ι] in


 
theorem det_realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    (((realify B * (realify B)ᵀ).det : ℝ) : ℂ) = (B * Bᴴ).det ^ 2 := by
  rw [show (((realify B * (realify B)ᵀ).det : ℝ) : ℂ)
      = ((realify B * (realify B)ᵀ).map ((↑) : ℝ → ℂ)).det from
    Complex.ofRealHom.map_det _, realify_mul_transpose, bp191_map_fromBlocks_cast,
    det_fromBlocks_neg_comm, ← gram_transpose_eq_reGram_sub, ← gram_eq_reGram_add,
    Matrix.det_transpose, sq]

omit [LinearOrder ι] in
private theorem bp191_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

omit [LinearOrder ι] in
 
theorem row_dotProduct_realify (B : Matrix (Fin m) ι ℂ) (i : Fin m ⊕ Fin m) :
    (realify B).row i ⬝ᵥ (realify B).row i = ∑ j, ‖B (Sum.elim id id i) j‖ ^ 2 := by
  cases i with
  | inl a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inl, id_eq]
      rw [bp191_sum_lex_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (bp191_norm_sq_eq _).symm
  | inr a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inr, id_eq]
      rw [bp191_sum_lex_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bp191_norm_sq_eq]
      ring









 
theorem sum_sq_norm_plucker_row_le_prod (B : Matrix (Fin m) ι ℂ) :
    ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  set S : ℝ := ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 with hS
  set T : ℝ := ∏ i, ∑ j, ‖B i j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by positivity
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set D : Matrix (Fin (m + m)) (ι ⊕ₗ ι) ℝ :=
    (realify B).submatrix ⇑finSumFinEquiv.symm id with hD
  have hDD : D * Dᵀ = (realify B * (realify B)ᵀ).submatrix
      ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm := by
    ext i k
    simp [hD, Matrix.mul_apply]
  have hdet : (D * Dᵀ).det = S ^ 2 := by
    have h := det_realify_mul_transpose B
    rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm] at h
    rw [hDD, Matrix.det_submatrix_equiv_self, hS]
    exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)
  have hprod : ∏ i, D.row i ⬝ᵥ D.row i = T ^ 2 := by
    rw [show (∏ i, D.row i ⬝ᵥ D.row i)
        = ∏ i : Fin m ⊕ Fin m, (realify B).row i ⬝ᵥ (realify B).row i from
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl, Fintype.prod_sum_type]
    simp only [row_dotProduct_realify, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hT, sq]
  have hle : S ^ 2 ≤ T ^ 2 := by
    rw [← hdet, ← hprod]
    exact Matrix.det_mul_transpose_self_le_prod D
  nlinarith [hle, hS0, hT0]

end Complex


end Matrix

section Examples

open Matrix exteriorPower



 
example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det
    ≤ ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i :=
  Matrix.det_mul_transpose_self_le_prod _



 
example : ((Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ).det = 1 ∧
    ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ) *
      (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ).det ≠
    ∏ i, (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i ⬝ᵥ
        (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row i := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]


 
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {p q m : ℕ} (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K)
    (C : Matrix (Fin m) ι K) :
    ((Matrix.fromRows A B) * (Matrix.fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det ∧
      (C * Cᵀ).det ≤ ∏ i, C.row i ⬝ᵥ C.row i :=
  ⟨Matrix.det_mul_transpose_self_fromRows_le A B, Matrix.det_mul_transpose_self_le_prod C⟩

end Examples

end
end BaysSec_191

section BaysSec_192




 







































































 

public section

noncomputable section

namespace NumberField.mixedEmbedding

open Module MeasureTheory Matrix NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in



 
 def mixedTrace : mixedSpace K →ₗ[ℝ] ℝ where
  toFun z := (∑ w, z.1 w) + ∑ w, (z.2 w).re
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
      mul_add, Finset.mul_sum]

variable {K}

omit [NumberField K] in
@[simp] theorem star_fst (z : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (star z).1 w = z.1 w := rfl

omit [NumberField K] in
@[simp] theorem star_snd (z : mixedSpace K) (w : {w : InfinitePlace K // IsComplex w}) :
    (star z).2 w = conj (z.2 w) := rfl

open scoped Classical in
 
theorem inner_euclidean (a b : euclidean.mixedSpace K) :
    inner ℝ a b = mixedTrace K (star (euclidean.toMixed K a) * (euclidean.toMixed K b)) := by
  rw [show (inner ℝ a b : ℝ) = inner ℝ a.ofLp.1 b.ofLp.1 + inner ℝ a.ofLp.2 b.ofLp.2 from rfl,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, star_fst, star_snd, RCLike.inner_apply, Complex.inner, conj_trivial]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl

variable (K)

open scoped Classical in

 
abbrev mixedPi (ι : Type*) := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)

open scoped Classical in
 
 def toMixedPi (ι : Type*) : (ι → mixedSpace K) ≃ₗ[ℝ] mixedPi K ι :=
  (LinearEquiv.piCongrRight fun _ ↦ (euclidean.toMixed K).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm

open scoped Classical in

 
instance instBorelSpaceMixedPi (ι : Type*) [Finite ι] : BorelSpace (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

open scoped Classical in
 
instance instFiniteDimensionalMixedPi (ι : Type*) [Finite ι] :
    FiniteDimensional ℝ (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

variable {K}

open scoped Classical in
@[simp] theorem toMixedPi_apply {ι : Type*} (u : ι → mixedSpace K) :
    toMixedPi K ι u = (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm
      (fun l ↦ (euclidean.toMixed K).symm (u l)) := rfl

open scoped Classical in
 
theorem inner_toMixedPi {ι : Type*} [Fintype ι] (u v : ι → mixedSpace K) :
    inner ℝ (toMixedPi K ι u) (toMixedPi K ι v) = ∑ l, mixedTrace K (star (u l) * v l) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_euclidean]
  congr 1

section Matrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [NumberField K] [DecidableEq κ] in

 
theorem sum_star_mulVec (Y : Matrix κ ι (mixedSpace K)) (u v : κ → mixedSpace K) :
    ∑ l, star ((Yᵀ *ᵥ u) l) * ((Yᵀ *ᵥ v) l) = ∑ j, star ((((Y * Yᴴ)ᵀ) *ᵥ u) j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun l _ ↦ by ring

open scoped Classical in
 
 def mixedPiMap (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K ι :=
  (toMixedPi K ι).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' Yᵀ)) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in
 
 def mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K κ :=
  (toMixedPi K κ).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' ((Y * Yᴴ)ᵀ))) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in
 
theorem inner_mixedPiMap (Y : Matrix κ ι (mixedSpace K)) (x y : mixedPi K κ) :
    inner ℝ (mixedPiMap Y x) (mixedPiMap Y y) = inner ℝ (mixedPiEnd Y x) y := by
  set u := (toMixedPi K κ).symm x with hu
  set v := (toMixedPi K κ).symm y with hv
  have hx : x = toMixedPi K κ u := by rw [hu]; simp
  have hy : y = toMixedPi K κ v := by rw [hv]; simp
  rw [mixedPiMap, mixedPiEnd]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply, ← hu, ← hv]
  rw [inner_toMixedPi, hy, inner_toMixedPi, ← map_sum, ← map_sum, sum_star_mulVec]

open scoped Classical in
 
theorem det_mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) :
    LinearMap.det (mixedPiEnd Y) = Algebra.norm ℝ (Y * Yᴴ).det := by
  rw [mixedPiEnd, LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Matrix.det_transpose]

end Matrices

section Archimedean

open exteriorPower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in
 
theorem norm_mixedSpace (z : mixedSpace K) :
    Algebra.norm ℝ z = (∏ w, z.1 w) * ∏ w, Complex.normSq (z.2 w) := by
  rw [Algebra.norm_prod, Algebra.norm_pi, Algebra.norm_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Algebra.norm_algebraMap (R := ℝ) (S := ℝ) (z.1 w)
    rwa [Module.finrank_self, pow_one, Algebra.algebraMap_self_apply] at h
  · exact Finset.prod_congr rfl fun w _ ↦ Algebra.norm_complex_apply _

open scoped Classical in


 
theorem norm_det_gram (Y : Matrix (Fin m) ι K) :
    Algebra.norm ℝ ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det
      = ∏ w : InfinitePlace K,
        (∑ s : Set.powersetCard ι m, w (plucker m Y.row s) ^ 2) ^ w.mult := by
  classical
  set p : Set.powersetCard ι m → K := plucker m Y.row with hp
  set z : mixedSpace K := ∑ s, (mixedEmbedding K (p s)) * star (mixedEmbedding K (p s)) with hz
  have hdet : ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det = z := by
    rw [Matrix.det_mul_conjTranspose_self_eq_sum, hz]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.plucker_row_map]
  have h1 : ∀ w : {w : InfinitePlace K // IsReal w},
      z.1 w = ∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 := by
    intro w
    rw [hz]
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Pi.mul_apply, star_fst]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).1 ⟨w.1, w.2⟩‖ := by
      rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
    rw [hw, Real.norm_eq_abs, sq_abs, sq]
  have h2 : ∀ w : {w : InfinitePlace K // IsComplex w},
      Complex.normSq (z.2 w) = (∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2) ^ 2 := by
    intro w
    have hzw : z.2 w = ((∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 : ℝ) : ℂ) := by
      rw [hz]
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, star_snd]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).2 ⟨w.1, w.2⟩‖ := by
        rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
      rw [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hzw, Complex.normSq_ofReal, sq]
  rw [hdet, norm_mixedSpace, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h1 w, InfinitePlace.mult_isReal, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h2 w, InfinitePlace.mult_isComplex]

end Archimedean

end NumberField.mixedEmbedding

end

end
end BaysSec_192
