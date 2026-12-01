import New.Colmez.LocalIntertwining
import Lib.Analytic.HeckeHalfPlane
import Lib.ClassField.HeckeL.EulerProduct

/-!
# The product of the local intertwining integrals is `L(s, η) / L(s + 1, η)`

Yuan–Zhang §7.1, "Decomposition of constant term": the constant Whittaker integral of the
Eisenstein series of the incoherent binary space `E_𝔸 j` is the product over the places of the
local intertwining integrals, and at the unramified finite places these are the quotients of
Euler factors `(1 - η(v) q_v^{-(s+1)}) / (1 - η(v) q_v^{-s})`
(`IsUnramified.integral_intertwining_eq_euler`, YZZ Proposition 6.1).  This file proves the
global statement for the `L`-function of the tree:

* `entireRayHeckeL_eq_eulerProd`: for a non-principal narrow ray-class character `η` of modulus
  `m ≠ ⊥` and real `s > 1`, `New.entireRayHeckeL k η s` is the Euler product
  `New.eulerProd (η ∘ asIdeal) s`;
* **`hasProd_intertwining`**: for a family of local Weil data `D v` of dimension two
  (`(D v).m = 1`) that, outside a finite set `S` of finite places, are unramified with
  `χ_v(ϖ_v) = η(v)`, and real `s > 1`, the product over `v ∉ S` of the local intertwining
  integrals `∫_{K_v} δ(w n(b))^s r(w n(b)) φ⁰_v(0) db` converges to
  `(L(s, η) / L(s + 1, η)) / ∏_{v ∈ S} (1 - η(v) q_v^{-(s+1)}) / (1 - η(v) q_v^{-s})`.

The logarithmic derivative at `s = 0` of `L(s, η) / L(s + 1, η)` (completed) is the constant
`c₀` of `DerivativeConstant.lean`.  Not in this file: the places of `S` (ramified, dyadic), the
real places, general `g`, and the continuation to `s = 0`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex DedekindZetaZeroFree MeasureTheory

open scoped Classical

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}

/-- **The `L`-function of a non-principal ray-class character is its Euler product** for real
`s > 1`. -/
theorem entireRayHeckeL_eq_eulerProd (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (hnon : ¬ η.IsPrincipal) {s : ℝ} (hs : 1 < s) :
    entireRayHeckeL k η (s : ℂ) = eulerProd (fun v : FinPlace k ↦ η v.asIdeal) s := by
  obtain ⟨L, hL, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm η
  have hre : 1 < ((s : ℝ) : ℂ).re := by simpa using hs
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL, hL.2 s hre, ite_eq_right_of_eq_false _ _
    (eq_false hnon), one_mul]
  let χI : Ideal (𝓞 k) →* ℂ :=
    { toFun := η
      map_one' := by rw [Ideal.one_eq_top]; exact η.map_top'
      map_mul' := η.map_mul' }
  exact (hasSum_eulerProd χI (norm_rayClassChar_le_one k hm η) hs).tsum_eq

/-- The quotient of Euler factors `(1 - a q_v^{-(s+1)}) / (1 - a q_v^{-s})`. -/
def eulerQuot (v : FinPlace k) (a : ℂ) (s : ℝ) : ℂ :=
  (1 - a * (v.q : ℂ) ^ (-((s : ℂ) + 1))) / (1 - a * (v.q : ℂ) ^ (-(s : ℂ)))

/-- **The product of the quotients of Euler factors outside a finite set** is
`L(s, η) / L(s + 1, η)` divided by the factors of the finite set. -/
theorem hasProd_eulerQuot (hm : m ≠ ⊥) (η : RayClassCharacter k m) (hnon : ¬ η.IsPrincipal)
    (S : Finset (FinPlace k)) {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : FinPlace k ↦ if v ∈ S then 1 else eulerQuot v (η v.asIdeal) s)
      (entireRayHeckeL k η (s : ℂ) / entireRayHeckeL k η ((s : ℂ) + 1) /
        ∏ v ∈ S, eulerQuot v (η v.asIdeal) s) := by
  have ha : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1 := fun v ↦ norm_rayClassChar_le_one k hm η _
  have hs1 : (1 : ℝ) < s + 1 := by linarith
  -- the logarithms of the Euler factors at `s` and at `s + 1`
  obtain ⟨l0, hl0⟩ : ∃ l0 : FinPlace k → ℂ, l0 = fun v ↦
      Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-(s : ℂ)))) := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : FinPlace k → ℂ, l1 = fun v ↦
      Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-((s + 1 : ℝ) : ℂ)))) := ⟨_, rfl⟩
  have hS0 : Summable l0 := by
    rw [hl0]
    exact summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs
  have hS1 : Summable l1 := by
    rw [hl1]
    exact summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hs1
  have hE0 : entireRayHeckeL k η (s : ℂ) = cexp (-∑' v, l0 v) := by
    rw [entireRayHeckeL_eq_eulerProd hm η hnon hs,
      eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs, hl0]
  have hE1 : entireRayHeckeL k η ((s : ℂ) + 1) = cexp (-∑' v, l1 v) := by
    have h := entireRayHeckeL_eq_eulerProd hm η hnon hs1
    rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hs1] at h
    rw [← hl1] at h
    rw [← h]
    push_cast
    rfl
  have hexp0 : ∀ v : FinPlace k, cexp (l0 v) = 1 - η v.asIdeal * (v.q : ℂ) ^ (-(s : ℂ)) := by
    intro v
    rw [hl0]
    change cexp (Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-(s : ℂ))))) = _
    rw [Complex.exp_log (Complex.slitPlane_ne_zero
      (one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one ha hs.le v)), sub_eq_add_neg]
  have hexp1 : ∀ v : FinPlace k,
      cexp (l1 v) = 1 - η v.asIdeal * (v.q : ℂ) ^ (-((s : ℂ) + 1)) := by
    intro v
    rw [hl1]
    change cexp (Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-((s + 1 : ℝ) : ℂ))))) = _
    rw [Complex.exp_log (Complex.slitPlane_ne_zero
      (one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one ha hs1.le v)), sub_eq_add_neg]
    push_cast
    rfl
  have hquot : ∀ v : FinPlace k, cexp (l1 v - l0 v) = eulerQuot v (η v.asIdeal) s := fun v ↦ by
    rw [Complex.exp_sub, hexp0, hexp1, eulerQuot]
  -- the sum of the differences outside `S`
  have hsum : HasSum (fun v : FinPlace k ↦ (l1 v - l0 v) - if v ∈ S then l1 v - l0 v else 0)
      ((∑' v, l1 v - ∑' v, l0 v) - ∑ v ∈ S, (l1 v - l0 v)) := by
    refine (hS1.hasSum.sub hS0.hasSum).sub ?_
    have h : HasSum (fun v : FinPlace k ↦ if v ∈ S then l1 v - l0 v else 0)
        (∑ v ∈ S, if v ∈ S then l1 v - l0 v else 0) :=
      hasSum_sum_of_ne_finset_zero fun v hv ↦ by simp [hv]
    have e : ∑ v ∈ S, (if v ∈ S then l1 v - l0 v else 0) = ∑ v ∈ S, (l1 v - l0 v) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    rw [e] at h
    exact h
  have hprod := hsum.cexp
  have hfun : (cexp ∘ fun v : FinPlace k ↦ (l1 v - l0 v) - if v ∈ S then l1 v - l0 v else 0) =
      fun v : FinPlace k ↦ if v ∈ S then 1 else eulerQuot v (η v.asIdeal) s := by
    funext v
    by_cases hv : v ∈ S
    · simp [hv]
    · simp only [Function.comp_apply, hv, ↓reduceIte, sub_zero]
      exact hquot v
  rw [hfun] at hprod
  have hval : cexp ((∑' v, l1 v - ∑' v, l0 v) - ∑ v ∈ S, (l1 v - l0 v)) =
      entireRayHeckeL k η (s : ℂ) / entireRayHeckeL k η ((s : ℂ) + 1) /
        ∏ v ∈ S, eulerQuot v (η v.asIdeal) s := by
    rw [Complex.exp_sub, Complex.exp_sum, hE0, hE1, Finset.prod_congr rfl fun v _ ↦ hquot v,
      Complex.exp_sub, Complex.exp_neg, Complex.exp_neg, inv_div_inv]
  rw [hval] at hprod
  exact hprod

/-- **The product of the local intertwining integrals at the unramified places**: for local Weil
data of dimension two that are unramified with `χ_v(ϖ_v) = η(v)` outside a finite set `S`, and
real `s > 1`, the product over `v ∉ S` of
`∫_{K_v} δ(w n(b))^s r(w n(b)) φ⁰_v(0) db` is `L(s, η) / L(s + 1, η)` divided by the quotients
of Euler factors of the places of `S`. -/
theorem hasProd_intertwining {n : Type} [Fintype n] (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (hnon : ¬ η.IsPrincipal) (D : ∀ v : FinPlace k, WeilDatum k v n) (S : Finset (FinPlace k))
    (hD : ∀ v, v ∉ S → (D v).IsUnramified ∧ (D v).m = 1 ∧
      (D v).chiC (uniformizer v) = η v.asIdeal) {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : FinPlace k ↦
        if v ∈ S then 1 else ∫ b : LocField v, (D v).eisSec (s : ℂ) b)
      (entireRayHeckeL k η (s : ℂ) / entireRayHeckeL k η ((s : ℂ) + 1) /
        ∏ v ∈ S, eulerQuot v (η v.asIdeal) s) := by
  have hfun : (fun v : FinPlace k ↦
      if v ∈ S then 1 else ∫ b : LocField v, (D v).eisSec (s : ℂ) b) =
      fun v : FinPlace k ↦ if v ∈ S then 1 else eulerQuot v (η v.asIdeal) s := by
    funext v
    by_cases hv : v ∈ S
    · simp [hv]
    · obtain ⟨hur, hm1, hχ⟩ := hD v hv
      have hs' : 1 < ((s : ℝ) : ℂ).re + (D v).m := by
        rw [hm1]
        simp only [Complex.ofReal_re, Nat.cast_one]
        linarith
      simp only [hv, ↓reduceIte]
      rw [hur.integral_intertwining_eq_euler (s : ℂ) hs', hχ, hm1, eulerQuot]
      simp only [Nat.cast_one, add_sub_cancel_right]
  rw [hfun]
  exact hasProd_eulerQuot hm η hnon S hs

end ERH.Colmez
