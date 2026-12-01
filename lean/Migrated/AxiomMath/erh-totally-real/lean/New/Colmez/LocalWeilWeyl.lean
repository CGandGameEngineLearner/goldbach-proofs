import New.Colmez.LocalWeilGL2Unramified
import New.Colmez.RealWeilGL2

/-!
# The Weyl element on the generators of the local spaces

Explicit formulas for the operator `r(w)`, `w = (0 1; -1 0)`, of the local Weil representations
on the vectors that span the local spaces:

* finite place: `WeilDatum.rW_cosetVec_apply` — on the indicator function of a coset
  `y + c O_w^n`,
  `r(w) 1_{y + c O_w^n}(x) = κ |c|^n ψ_w(∑ y_i z_i) 1_{(c⁻¹ d O_w)^n}(z)`, `z_i = 2 s_i x_i`
  (`d` a generator of the dual lattice of `O_w`);
* real place: `RealWeilDatum.realScaleRep_sl2W_gvec` — for the form `u q`, `u ∈ ℝ^×` of either
  sign, on a Gaussian `exp(-a q)`, `Re a > 0`:
  `r_u(w) exp(-a q) = (-2πi u / a)^m exp(-(4π² u² / a) q)`.

These are the local inputs of the Poisson summation formula for the theta series of
Yuan–Zhang §6.1 (invariance under the rational Weyl element).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

variable (K w) in
/-- The indicator function of the coset `y + c O_w^n` as a vector of the Schwartz–Bruhat
space. -/
def cosetVec (y : n → LocField w) (c : (LocField w)ˣ) : schwartzSpace K w n :=
  ⟨cosetFn K w y 0 c, cosetFn_mem_schwartzSpace K w y 0 c⟩

open Classical in
lemma cosetVec_apply (y : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    (cosetVec K w y c : (n → LocField w) → ℂ) x = if x ∈ piCoset K w y c then 1 else 0 := by
  change cosetFn K w y 0 c x = _
  unfold cosetFn
  split_ifs
  · simp
  · rfl

/-- **The Weyl element on the indicator of a coset**:
`r(w) 1_{y + c O_w^n}(x) = κ |c|^n ψ_w(y ⬝ z) 1_{(c⁻¹ d O_w)^n}(z)` with `z_i = 2 s_i x_i`. -/
theorem rW_cosetVec_apply (y : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    (D.rW (cosetVec K w y c) : (n → LocField w) → ℂ) x =
      D.kap * (((haarMod K w c : ℝ) : ℂ) ^ Fintype.card n *
        cosetFn K w 0 y (c⁻¹ * D.d)
          fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i) := by
  change D.kap * fourierPi K w (cosetFn K w y 0 c) _ = _
  rw [fourierPi_cosetFn D.hd]
  simp

end WeilDatum

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

omit [Fintype ι] in
lemma re_pos_scaleW {a : ℂ} (ha : 0 < a.re) (u : ℝˣ) :
    0 < (4 * (Real.pi : ℂ) ^ 2 * ((u : ℝ) : ℂ) ^ 2 / a).re := by
  have h : 4 * (Real.pi : ℂ) ^ 2 * ((u : ℝ) : ℂ) ^ 2 / a =
      (((u : ℝ) ^ 2 : ℝ) : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / a) := by
    push_cast
    ring
  rw [h]
  exact re_pos_dil (sq_pos_of_ne_zero u.ne_zero) (re_pos_W ha)

/-- **The Weyl element of the form `u q` on a Gaussian**, `u ∈ ℝ^×` of either sign:
`r_u(w) exp(-a q) = (-2πi u / a)^m exp(-(4π² u² / a) q)`. -/
theorem realScaleRep_sl2W_gvec (u : ℝˣ) (a : ℂ) (ha : 0 < a.re) :
    D.realScaleRep u sl2W (D.gvec a ha) =
      ((-(2 * Real.pi * I * ((u : ℝ) : ℂ)) / a) ^ D.m) •
        D.gvec (4 * (Real.pi : ℂ) ^ 2 * ((u : ℝ) : ℂ) ^ 2 / a) (re_pos_scaleW ha u) := by
  set t : ℝ := ((absU u : ℝˣ) : ℝ) with ht
  have htpos : 0 < t := absU_pos u
  have h1 : D.realScaleRep u sl2W =
      D.rDil t htpos * (D.rM (sgnU u)⁻¹ * D.rW) * D.rDil t⁻¹ (inv_pos.2 htpos) := by
    change D.rDil t htpos * D.weilRep (sl2ConjD (sgnU u) sl2W) * D.rDil t⁻¹ _ = _
    rw [sl2ConjD_sl2W, map_mul, weilRep_sl2M, weilRep_sl2W]
  rw [h1]
  change D.rDil t htpos (D.rM (sgnU u)⁻¹ (D.rW (D.rDil t⁻¹ (inv_pos.2 htpos) (D.gvec a ha)))) = _
  rw [rDil_gvec, rW_gvec, map_smul, rM_gvec, map_smul, map_smul, rDil_gvec, smul_smul]
  have hs : (((sgnU u)⁻¹ : ℝˣ) : ℝ) * t = (u : ℝ) := by
    have habs : t * t = (u : ℝ) * u := by
      have := congrArg (fun a : ℝˣ ↦ (a : ℝ)) (absU_mul_self u)
      simpa using this
    have hu : (u : ℝ) ≠ 0 := u.ne_zero
    simp only [sgnU, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← ht]
    field_simp
    linear_combination habs
  have hs' : ((((sgnU u)⁻¹ : ℝˣ) : ℝ) : ℂ) * (t : ℂ) = ((u : ℝ) : ℂ) := by exact_mod_cast hs
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  refine D.smul_gvec_congr ?_ ?_
  · generalize ((((sgnU u)⁻¹ : ℝˣ) : ℝ) : ℂ) = e at hs' ⊢
    rw [← mul_pow, ← hs']
    congr 1
    push_cast
    field_simp
  · generalize ((((sgnU u)⁻¹ : ℝˣ) : ℝ) : ℂ) = e at hs' ⊢
    rw [← hs']
    push_cast
    field_simp

end RealWeilDatum

end ERH.Colmez
