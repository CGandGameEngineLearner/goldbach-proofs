import Conjectures.TriangleLogSaving.Mv04.Base

noncomputable section
namespace MVFour.Inn
open Finset Filter Mv01Sum1
open scoped Classical

def root (X : ℕ) := ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊

lemma root_lb {X : ℕ} (hx : 8 ≤ X) : 2 ≤ root X := by
  by_contra! h
  have := floor_cbrt_lt_iff.mp h
  omega

lemma cop {X q p : ℕ} (hq : q ∈ mods X) (hp : p.Prime) (hr : root X < p) :
    p.Coprime q := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  obtain h := (mem_filter.mp hq).2 p hp hd
  have hX : X < p^3 := floor_cbrt_lt_iff.mp hr
  have hx : 1 ≤ X := by
    by_contra! e
    have : X = 0 := by omega
    subst X
    simp [U, MvPairEight.cut] at h
    exact hp.ne_zero (by omega)
  have h1 : p^4 ≤ X := (Nat.pow_le_pow_left h 4).trans (MvPairEight.cut_bounds hx).2
  exact hX.not_ge ((Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 4)).trans h1)

def Tw (C : ℝ) : Prop :=
  ∀ (d l u : ℕ), 1 ≤ d → 2 ≤ l → l ≤ u → ∀ χ : DirichletCharacter ℂ d,
  χ ≠ 1 →
    ‖∑ p ∈ (Ioc l u).filter Nat.Prime, χ (p : ZMod d)‖ ≤
      d * (C * Real.sqrt (u:ℝ) * (Real.log (2 * (d:ℝ) * (u:ℝ)))^2)

theorem twist_exists : ∃ C : ℝ, 0 < C ∧ Tw C := by
  obtain ⟨C,hC,hap⟩ := Mv01Primes.prime_ap_interval
  refine ⟨C,hC,fun d l u hd hl hu χ hχ => ?_⟩
  have : NeZero d := ⟨by omega⟩
  let A := (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (d.totient:ℝ)
  let S := (Ioc l u).filter Nat.Prime
  let B := C * Real.sqrt (u:ℝ) * (Real.log (2 * (d:ℝ) * (u:ℝ)))^2
  let f := fun a : ZMod d => ∑ _p ∈ S.filter (fun p : ℕ => (p:ZMod d) = a), (1:ℝ)
  have hrepr : (∑ p ∈ S, χ (p : ZMod d)) =
      ∑ a : ZMod d, χ a * ((f a - A : ℝ):ℂ) := by
    simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul,
      MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
    simp only [f, sum_filter, Complex.ofReal_sum, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    simp
  rw [hrepr]
  calc
    _ ≤ ∑ _ : ZMod d, B := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro a _
      by_cases ha : IsUnit a
      · have hcop := ZMod.val_coe_unit_coprime ha.unit
        rw [IsUnit.unit_spec] at hcop
        have hf : f a =
            ∑ _p ∈ (Ioc l u).filter (fun p => p.Prime ∧ p % d = a.val % d), (1:ℝ) := by
          dsimp [f,S]
          rw [filter_filter]
          have he (p : ℕ) : ((p:ZMod d) = a) ↔ p % d = a.val % d := by
            change _ ↔ p ≡ a.val [MOD d]
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
          simp only [he]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf]
        exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one a)).trans
          (hap d a.val l u hd hcop hl hu)
      · rw [χ.map_nonunit ha, zero_mul, norm_zero]
        dsimp [B]
        positivity
    _ = _ := by simp [B, ZMod.card]
end MVFour.Inn
