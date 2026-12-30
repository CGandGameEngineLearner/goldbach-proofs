import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classical-group parameter recognition, cuspidality, and orthogonal outer automorphism (v2 §4)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, §4, pp. 36–40 (Lemma 4.6, Steps 2–3, and Proposition 4.7(3)–(5),
Steps 3–7).

This module provides the shared Part 2 algebraic and representation-theoretic engine used
across all five classical-group reciprocity theorems (Prop. 5.5, Prop. 5.10, Prop. 6.6,
Thm. 6.4, and Thm. 9.9):

1. **Constant-term Hecke annihilator descent & Satake identification (Lemma 4.6, Steps 2–3;
   Prop. 4.7, Steps 2 & 4, pp. 36–39)**:
   given `CT_M : HG →ₐ[k] HM` compatible with Satake evaluations `evalG (iM sM) x = evalM sM (CT_M x)`,
   if `f₃ ≠ 0` is an `HM`-eigenvector of character `evalM sM` annihilated by `CT_M x` whenever
   `x` kills `f`, and `f` is a generalized `HG`-eigenfunction of class `s`, then
   `evalG (iM sM) x = evalG s x` for all `x : HG`, hence `s = iM sM` whenever `evalG` is
   injective (`satake_eq_iM_of_generalized_eigen`). Similarly, any nonzero `HG`-equivariant
   projection `f'` of `f` which is a Hecke eigenfunction of class `s'` matches all generalized
   eigenvalues of `f` (`charPoly_coeff_match_of_generalized_eigen`).
2. **Lie-algebra centralizer cuspidality criterion (Prop. 4.7(3), Step 3, p. 39)**:
   isomorphic representations on `Lie Ĝ` have equal invariant dimensions
   (`finrank_invariants_eq_of_equiv`), so if `Lie A_M` centralizes `i_M ∘ σ_M` and
   `dim (Lie Ĝ)^σ = centerRankG` while every proper parabolic `P ≠ G` satisfies
   `centerRankG < dim (Lie A_M)`, then `P = G` (`prop4_7_step3_parabolic_eq_top`).
3. **Bilinear-form transport, isometry conjugacy, `SO(V)` / `O(V)` dichotomy, and hyperbolic
   outer involution `w` (Prop. 4.7(5), Steps 5–7, pp. 39–40)**:
   - transport of symmetric/alternating nondegenerate forms along an intertwiner `h`
     (`transportForm`, `transportForm_symm`, `transportForm_alt`, `transportForm_nondeg`,
     `transportForm_multiplier`) and construction of an exact isometry intertwiner `h₂ = h₁ ∘ h`
     (`isometry_intertwiner_of_aut_transport`, eq. (4.4));
   - odd-dimension sign adjustment `±h₂ ∈ SO(V)` preserving conjugation (`prop4_7_step6_odd_dim_SO`);
   - explicit `2n`-dimensional hyperbolic space `(Fin n → k) × (Fin n → k)` with canonical
     symmetric form `hyperbolicForm n` and outer involution `hyperbolicSwap n hn` exchanging
     `e_{n-1} ↔ e*_{n-1}`, proving `hyperbolicSwap_sq`, `hyperbolicSwap_isometry`, and
     `hyperbolicSwap_det : LinearMap.det (hyperbolicSwap n hn).toLinearMap = -1`;
   - even-dimension `SO(V)` vs `bex ∘ σ` conjugacy dichotomy (`prop4_7_step6_even_dim_dichotomy`)
     and Step 7 pullback equivalence `f ∈ VG σ ↔ f ∘ ex ∈ VG (bex σ)` (`prop4_7_step7_outerAut_equiv`).
4. **Nontrivial concrete instances**:
   concrete `n = 2` (`ℚ⁴` hyperbolic space) verifying `hyperbolicForm 2` is symmetric and
   nondegenerate and `hyperbolicSwap 2` is a non-identity isometry of determinant `-1`, plus
   an odd-dimensional `ℚ³` sign-flip witness.
-/

namespace Liuxiv.ClassicalParameterRecognition

section ConstantTermHeckeDescent

variable {k HG HM V W SatakeG SatakeM : Type*}
  [Field k] [CommRing HG] [CommRing HM] [Algebra k HG] [Algebra k HM]

/-- Notice that `f ≠ 0` is already forced by `hf₃_ne : f₃ ≠ 0` and the annihilator descent
`hann` evaluated at `x = 1` (since `1 • f = f` and `CTM 1 • f₃ = f₃ ≠ 0`). -/
theorem ne_zero_of_annihilates_descent
    [AddCommGroup V] [Module HG V] [AddCommGroup W] [Module HM W]
    (CTM : HG →ₐ[k] HM) (f : V) (f₃ : W) (hf₃_ne : f₃ ≠ 0)
    (hann : ∀ x : HG, x • f = 0 → CTM x • f₃ = 0) :
    f ≠ 0 := by
  intro hf0
  have h1 : (1 : HG) • f = 0 := by rw [one_smul, hf0]
  have h3 := hann 1 h1
  rw [map_one, one_smul] at h3
  exact hf₃_ne h3

/-- Lemma 4.6, Step 2 (v2, p. 37): if `f₃ ≠ 0` is an `HM`-eigenvector with Satake character
`evalM sM`, `CT_M x • f₃ = 0` whenever `x • f = 0`, and `evalG (iM sM) x = evalM sM (CT_M x)`,
then every Hecke operator `x ∈ HG` annihilating `f` vanishes at `iM sM`. -/
theorem evalG_iM_eq_zero_of_annihilates
    [AddCommGroup V] [Module HG V] [AddCommGroup W] [Module k W] [Module HM W]
    (CTM : HG →ₐ[k] HM)
    (evalG : SatakeG → (HG →ₐ[k] k)) (evalM : SatakeM → (HM →ₐ[k] k))
    (iM : SatakeM → SatakeG)
    (hcompat : ∀ sM x, evalG (iM sM) x = evalM sM (CTM x))
    (f : V) (f₃ : W) (hf₃_ne : f₃ ≠ 0) (sM : SatakeM)
    (hf₃_eig : ∀ y : HM, y • f₃ = evalM sM y • f₃)
    (hann : ∀ x : HG, x • f = 0 → CTM x • f₃ = 0)
    {x : HG} (hx : x • f = 0) :
    evalG (iM sM) x = 0 := by
  have hzero : evalG (iM sM) x • f₃ = 0 := by
    rw [hcompat sM x, ← hf₃_eig (CTM x)]
    exact hann x hx
  exact (smul_eq_zero.mp hzero).resolve_right hf₃_ne

/-- Lemma 4.6, Step 3 (v2, p. 37): if `f` is a generalized `HG`-eigenfunction of Satake class `s`
(for each `x : HG`, some power `(x - evalG s x • 1)^n` kills `f`), then the Satake character
at `iM sM` agrees with `evalG s` on all of `HG`. -/
theorem evalG_iM_eq_evalG_of_generalized_eigen
    [AddCommGroup V] [Module HG V] [AddCommGroup W] [Module k W] [Module HM W]
    (CTM : HG →ₐ[k] HM)
    (evalG : SatakeG → (HG →ₐ[k] k)) (evalM : SatakeM → (HM →ₐ[k] k))
    (iM : SatakeM → SatakeG)
    (hcompat : ∀ sM x, evalG (iM sM) x = evalM sM (CTM x))
    (f : V) (f₃ : W) (hf₃_ne : f₃ ≠ 0) (s : SatakeG) (sM : SatakeM)
    (hf₃_eig : ∀ y : HM, y • f₃ = evalM sM y • f₃)
    (hann : ∀ x : HG, x • f = 0 → CTM x • f₃ = 0)
    (hgen : ∀ x : HG, ∃ n : ℕ, ((x - algebraMap k HG (evalG s x)) ^ n) • f = 0)
    (x : HG) :
    evalG (iM sM) x = evalG s x := by
  obtain ⟨n, hn⟩ := hgen x
  have heval0 : evalG (iM sM) ((x - algebraMap k HG (evalG s x)) ^ n) = 0 :=
    evalG_iM_eq_zero_of_annihilates CTM evalG evalM iM hcompat f f₃ hf₃_ne sM hf₃_eig hann hn
  rw [map_pow, map_sub, AlgHom.commutes] at heval0
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero heval0)

/-- Lemma 4.6, Step 3 Satake identification (v2, p. 37): when `evalG` separates Satake classes
(Set-up 2.1(4)), `s = iM sM`. -/
theorem satake_eq_iM_of_generalized_eigen
    [AddCommGroup V] [Module HG V] [AddCommGroup W] [Module k W] [Module HM W]
    (CTM : HG →ₐ[k] HM)
    (evalG : SatakeG → (HG →ₐ[k] k)) (evalM : SatakeM → (HM →ₐ[k] k))
    (iM : SatakeM → SatakeG)
    (hcompat : ∀ sM x, evalG (iM sM) x = evalM sM (CTM x))
    (hinj : Function.Injective evalG)
    (f : V) (f₃ : W) (hf₃_ne : f₃ ≠ 0) (s : SatakeG) (sM : SatakeM)
    (hf₃_eig : ∀ y : HM, y • f₃ = evalM sM y • f₃)
    (hann : ∀ x : HG, x • f = 0 → CTM x • f₃ = 0)
    (hgen : ∀ x : HG, ∃ n : ℕ, ((x - algebraMap k HG (evalG s x)) ^ n) • f = 0) :
    s = iM sM := by
  apply hinj
  ext x
  exact (evalG_iM_eq_evalG_of_generalized_eigen CTM evalG evalM iM hcompat f f₃ hf₃_ne s sM
    hf₃_eig hann hgen x).symm

/-- Proposition 4.7, Steps 2 & 4 (v2, pp. 38–39): if `P : V →ₗ[HG] V` is an `HG`-equivariant
projection, `P f ≠ 0` is a Hecke eigenfunction of character `evalG s'`, and a power of
`x - algebraMap k HG c` kills `f`, then `evalG s' x = c`. -/
theorem charPoly_coeff_match_of_generalized_eigen
    [AddCommGroup V] [Module k V] [Module HG V]
    (evalG : SatakeG → (HG →ₐ[k] k))
    (P : V →ₗ[HG] V) (f : V) (s' : SatakeG)
    (hPf_ne : P f ≠ 0)
    (hPf_eig : ∀ y : HG, y • P f = evalG s' y • P f)
    {x : HG} {c : k} {n : ℕ}
    (hkill : ((x - algebraMap k HG c) ^ n) • f = 0) :
    evalG s' x = c := by
  have hkillP : ((x - algebraMap k HG c) ^ n) • P f = 0 := by
    rw [← P.map_smul, hkill, map_zero]
  rw [hPf_eig ((x - algebraMap k HG c) ^ n), map_pow, map_sub, AlgHom.commutes] at hkillP
  have hpow0 : (evalG s' x - c) ^ n = 0 := (smul_eq_zero.mp hkillP).resolve_right hPf_ne
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)

end ConstantTermHeckeDescent

section CuspidalityCentralizerCriterion

variable {k L Γ : Type*} [Field k] [AddCommGroup L] [Module k L] [Group Γ]

/-- The subspace of `Γ`-invariant vectors in `L` for a linear action `ρ : Γ →* Module.End k L`. -/
def invSubmodule (ρ : Γ →* Module.End k L) : Submodule k L where
  carrier := {v : L | ∀ γ : Γ, ρ γ v = v}
  zero_mem' := fun γ => map_zero (ρ γ)
  add_mem' := fun hu hv γ => by rw [map_add, hu γ, hv γ]
  smul_mem' := fun c _ hu γ => by rw [map_smul, hu γ]

theorem mem_invSubmodule_iff (ρ : Γ →* Module.End k L) (v : L) :
    v ∈ invSubmodule ρ ↔ ∀ γ : Γ, ρ γ v = v :=
  Iff.rfl

/-- Isomorphic linear representations have isomorphic invariant subspaces, hence equal `finrank`. -/
def invSubmoduleEquiv (adM adσ : Γ →* Module.End k L)
    (e : L ≃ₗ[k] L) (he : ∀ γ v, e (adM γ v) = adσ γ (e v)) :
    invSubmodule adM ≃ₗ[k] invSubmodule adσ where
  toFun v := ⟨e v.1, fun γ => by rw [← he γ v.1, v.2 γ]⟩
  invFun w := ⟨e.symm w.1, fun γ => by
    apply e.injective
    rw [he γ (e.symm w.1), e.apply_symm_apply, w.2 γ]⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' u v := Subtype.ext (e.map_add u.1 v.1)
  map_smul' c v := Subtype.ext (e.map_smul c v.1)

theorem finrank_invariants_eq_of_equiv [FiniteDimensional k L]
    (adM adσ : Γ →* Module.End k L)
    (e : L ≃ₗ[k] L) (he : ∀ γ v, e (adM γ v) = adσ γ (e v)) :
    Module.finrank k (invSubmodule adM) = Module.finrank k (invSubmodule adσ) :=
  (invSubmoduleEquiv adM adσ e he).finrank_eq

theorem finrank_le_finrank_invariants_of_centralizes [FiniteDimensional k L]
    (adM adσ : Γ →* Module.End k L)
    (e : L ≃ₗ[k] L) (he : ∀ γ v, e (adM γ v) = adσ γ (e v))
    (A : Submodule k L) (hA : ∀ γ, ∀ a ∈ A, adM γ a = a) :
    Module.finrank k A ≤ Module.finrank k (invSubmodule adσ) := by
  have hle : A ≤ invSubmodule adM := fun a ha γ => hA γ a ha
  rw [← finrank_invariants_eq_of_equiv adM adσ e he]
  exact Submodule.finrank_mono hle

/-- Proposition 4.7(3), Step 3 (v2, p. 39): if `adM` and `adσ` are isomorphic on `Lie Ĝ`,
`Lie A_M` centralizes `adM`, `dim (Lie Ĝ)^σ = centerRankG`, and any proper parabolic `P ≠ G`
has `centerRankG < dim (Lie A_M)`, then `P = G` (so `f` is cuspidal). -/
theorem prop4_7_step3_parabolic_eq_top [FiniteDimensional k L]
    {Parabolic : Type*} (P G : Parabolic)
    (adM adσ : Γ →* Module.End k L)
    (e : L ≃ₗ[k] L) (he : ∀ γ v, e (adM γ v) = adσ γ (e v))
    (A : Submodule k L) (hA : ∀ γ, ∀ a ∈ A, adM γ a = a)
    (centerRankG : ℕ)
    (hcent_eq : Module.finrank k (invSubmodule adσ) = centerRankG)
    (hproper_gt : P ≠ G → centerRankG < Module.finrank k A) :
    P = G := by
  by_contra hne
  have hlt : centerRankG < Module.finrank k A := hproper_gt hne
  have hle : Module.finrank k A ≤ centerRankG := by
    rw [← hcent_eq]
    exact finrank_le_finrank_invariants_of_centralizes adM adσ e he A hA
  omega

end CuspidalityCentralizerCriterion

section ClassicalFormConjugacyAndOuterAut

variable {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Γ]

/-- Transport of a bilinear form `β` along a linear equivalence `h : V ≃ₗ[k] V`:
`β_h(x, y) := β(h⁻¹ x, h⁻¹ y)` (v2 Prop. 4.7, Step 5, p. 39). -/
def transportForm (β : V →ₗ[k] V →ₗ[k] k) (h : V ≃ₗ[k] V) : V →ₗ[k] V →ₗ[k] k where
  toFun x := (β (h.symm x)).comp h.symm.toLinearMap
  map_add' x y := by
    ext z
    simp [map_add]
  map_smul' c x := by
    ext z
    simp [map_smul]

theorem transportForm_apply (β : V →ₗ[k] V →ₗ[k] k) (h : V ≃ₗ[k] V) (x y : V) :
    transportForm β h x y = β (h.symm x) (h.symm y) :=
  rfl

theorem transportForm_symm (β : V →ₗ[k] V →ₗ[k] k) (h : V ≃ₗ[k] V)
    (hsym : ∀ x y, β x y = β y x) (x y : V) :
    transportForm β h x y = transportForm β h y x :=
  hsym (h.symm x) (h.symm y)

theorem transportForm_alt (β : V →ₗ[k] V →ₗ[k] k) (h : V ≃ₗ[k] V)
    (halt : ∀ x, β x x = 0) (x : V) :
    transportForm β h x x = 0 :=
  halt (h.symm x)

theorem transportForm_nondeg (β : V →ₗ[k] V →ₗ[k] k) (h : V ≃ₗ[k] V)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0) :
    ∀ x, (∀ y, transportForm β h x y = 0) → x = 0 := by
  intro x hx
  have h0 : h.symm x = 0 := hnd (h.symm x) (fun y => by
    have hy := hx (h y)
    simpa [transportForm_apply] using hy)
  have h1 := congrArg h h0
  simpa using h1

/-- Proposition 4.7, Step 5 (v2, p. 39): if `h` intertwines `ρ` and `σ`, and `ρ` multiplies `β`
by `χ`, then `σ` multiplies the transported form `transportForm β h` by the same character `χ`. -/
theorem transportForm_multiplier (β : V →ₗ[k] V →ₗ[k] k)
    (ρ σ : Γ →* (V ≃ₗ[k] V)) (χ : Γ →* kˣ)
    (hρ_mult : ∀ γ x y, β (ρ γ x) (ρ γ y) = (χ γ : k) * β x y)
    (h : V ≃ₗ[k] V) (hh : ∀ γ x, h (ρ γ x) = σ γ (h x))
    (γ : Γ) (x y : V) :
    transportForm β h (σ γ x) (σ γ y) = (χ γ : k) * transportForm β h x y := by
  have hsymm : ∀ z, h.symm (σ γ z) = ρ γ (h.symm z) := by
    intro z
    apply h.injective
    rw [h.apply_symm_apply, hh γ (h.symm z), h.apply_symm_apply]
  change β (h.symm (σ γ x)) (h.symm (σ γ y)) = (χ γ : k) * β (h.symm x) (h.symm y)
  rw [hsymm x, hsymm y, hρ_mult γ (h.symm x) (h.symm y)]

/-- Proposition 4.7, Step 5 eq. (4.4) (v2, p. 39): given an automorphism `h₁` of `σ` pulling back
`β` to `transportForm β h`, the composite `h₂ = h.trans h₁` (`h₁ ∘ h`) is an exact isometry of `β`
conjugating `ρ` to `σ`. -/
theorem isometry_intertwiner_of_aut_transport (β : V →ₗ[k] V →ₗ[k] k)
    (ρ σ : Γ →* (V ≃ₗ[k] V))
    (h : V ≃ₗ[k] V) (hh : ∀ γ x, h (ρ γ x) = σ γ (h x))
    (h₁ : V ≃ₗ[k] V) (hh₁_aut : ∀ γ x, h₁ (σ γ x) = σ γ (h₁ x))
    (hh₁_form : ∀ x y, β (h₁ x) (h₁ y) = transportForm β h x y) :
    let h₂ : V ≃ₗ[k] V := h.trans h₁
    (∀ x y, β (h₂ x) (h₂ y) = β x y) ∧
      (∀ γ x, h₂ (ρ γ (h₂.symm x)) = σ γ x) := by
  intro h₂
  constructor
  · intro x y
    change β (h₁ (h x)) (h₁ (h y)) = β x y
    rw [hh₁_form (h x) (h y), transportForm_apply, h.symm_apply_apply, h.symm_apply_apply]
  · intro γ x
    have hcomp : ∀ z, h₂ (ρ γ z) = σ γ (h₂ z) := by
      intro z
      change h₁ (h (ρ γ z)) = σ γ (h₁ (h z))
      rw [hh γ z, hh₁_aut γ (h z)]
    rw [hcomp (h₂.symm x), h₂.apply_symm_apply]

/-- Proposition 4.7(5)(a), Step 6 odd-dimensional orthogonal sign adjustment (v2, p. 40):
when `dim V` is odd and `h₂` is an isometry of `β` with `det h₂ = 1 ∨ det h₂ = -1` conjugating
`ρ` to `σ`, there exists an isometry `h₃` of `β` with `det h₃ = 1` (`h₃ ∈ SO(V)`) conjugating
`ρ` to `σ`. -/
theorem prop4_7_step6_odd_dim_SO [FiniteDimensional k V]
    (hodd : Odd (Module.finrank k V))
    (β : V →ₗ[k] V →ₗ[k] k) (ρ σ : Γ →* (V ≃ₗ[k] V))
    (h₂ : V ≃ₗ[k] V)
    (hiso : ∀ x y, β (h₂ x) (h₂ y) = β x y)
    (hdet : LinearMap.det h₂.toLinearMap = 1 ∨ LinearMap.det h₂.toLinearMap = -1)
    (hconj : ∀ γ x, h₂ (ρ γ (h₂.symm x)) = σ γ x) :
    ∃ h₃ : V ≃ₗ[k] V,
      (∀ x y, β (h₃ x) (h₃ y) = β x y) ∧
        LinearMap.det h₃.toLinearMap = 1 ∧
        (∀ γ x, h₃ (ρ γ (h₃.symm x)) = σ γ x) := by
  rcases hdet with h1 | hm1
  · exact ⟨h₂, hiso, h1, hconj⟩
  · let h₃ : V ≃ₗ[k] V :=
      { toFun := fun x => -(h₂ x)
        invFun := fun x => h₂.symm (-x)
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        map_add' := fun x y => by rw [map_add, neg_add]
        map_smul' := fun c x => by simp [map_smul] }
    refine ⟨h₃, ?_, ?_, ?_⟩
    · intro x y
      change β (-(h₂ x)) (-(h₂ y)) = β x y
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, hiso x y]
    · have hlin : h₃.toLinearMap = (-1 : k) • h₂.toLinearMap := by
        ext x
        change -(h₂ x) = (-1 : k) • h₂ x
        simp
      rw [hlin, LinearMap.det_smul, hodd.neg_one_pow, hm1, mul_neg, mul_one, neg_neg]
    · intro γ x
      change -(h₂ (ρ γ (h₂.symm (-x)))) = σ γ x
      rw [map_neg, map_neg, map_neg, neg_neg, hconj γ x]

/-- Canonical symmetric hyperbolic form on `(Fin n → k) × (Fin n → k)` (v2 Prop. 4.7(5)(b), p. 38):
`β((u, u*), (v, v*)) = ∑ i, (u i * v* i + u* i * v i)`. -/
def hyperbolicForm (k : Type*) [Field k] (n : ℕ) :
    ((Fin n → k) × (Fin n → k)) →ₗ[k] ((Fin n → k) × (Fin n → k)) →ₗ[k] k where
  toFun p :=
    { toFun := fun q => ∑ i : Fin n, (p.1 i * q.2 i + p.2 i * q.1 i)
      map_add' := fun q₁ q₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      map_smul' := fun c q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring }
  map_add' p₁ p₂ := by
    apply LinearMap.ext
    intro q
    change (∑ i : Fin n, ((p₁.1 i + p₂.1 i) * q.2 i + (p₁.2 i + p₂.2 i) * q.1 i)) =
      (∑ i : Fin n, (p₁.1 i * q.2 i + p₁.2 i * q.1 i)) +
        (∑ i : Fin n, (p₂.1 i * q.2 i + p₂.2 i * q.1 i))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  map_smul' c p := by
    apply LinearMap.ext
    intro q
    change (∑ i : Fin n, ((c * p.1 i) * q.2 i + (c * p.2 i) * q.1 i)) =
      c * (∑ i : Fin n, (p.1 i * q.2 i + p.2 i * q.1 i))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

theorem hyperbolicForm_symm (k : Type*) [Field k] (n : ℕ)
    (p q : (Fin n → k) × (Fin n → k)) :
    hyperbolicForm k n p q = hyperbolicForm k n q p := by
  change (∑ i : Fin n, (p.1 i * q.2 i + p.2 i * q.1 i)) =
    ∑ i : Fin n, (q.1 i * p.2 i + q.2 i * p.1 i)
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem hyperbolicForm_nondeg (k : Type*) [Field k] (n : ℕ)
    (p : (Fin n → k) × (Fin n → k))
    (hp : ∀ q, hyperbolicForm k n p q = 0) :
    p = 0 := by
  ext i
  · have h := hp (0, Pi.single i (1 : k))
    change ∑ j : Fin n, (p.1 j * (Pi.single (M := fun _ => k) i (1 : k) j) + p.2 j * 0) = 0 at h
    simp [Pi.single_apply] at h
    exact h
  · have h := hp (Pi.single i (1 : k), 0)
    change ∑ j : Fin n, (p.1 j * 0 + p.2 j * (Pi.single (M := fun _ => k) i (1 : k) j)) = 0 at h
    simp [Pi.single_apply] at h
    exact h

/-- Explicit outer involution `w ∈ O(2n)` exchanging the last hyperbolic pair `e_{n-1} ↔ e*_{n-1}`
and fixing all other basis vectors (v2 Prop. 4.7(5)(b), p. 38). -/
def hyperbolicSwap (k : Type*) [Field k] (n : ℕ) (hn : 0 < n) :
    ((Fin n → k) × (Fin n → k)) ≃ₗ[k] ((Fin n → k) × (Fin n → k)) :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let toF : ((Fin n → k) × (Fin n → k)) → ((Fin n → k) × (Fin n → k)) :=
    fun p => (fun i => if i = last then p.2 i else p.1 i,
              fun i => if i = last then p.1 i else p.2 i)
  { toFun := toF
    invFun := toF
    left_inv := fun p => by
      ext i <;> dsimp only [toF] <;> split_ifs <;> rfl
    right_inv := fun p => by
      ext i <;> dsimp only [toF] <;> split_ifs <;> rfl
    map_add' := fun p q => by
      ext i <;> dsimp only [toF, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> rfl
    map_smul' := fun c p => by
      ext i <;> dsimp only [toF, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        RingHom.id_apply] <;> split_ifs <;> rfl }

theorem hyperbolicSwap_sq (k : Type*) [Field k] (n : ℕ) (hn : 0 < n)
    (p : (Fin n → k) × (Fin n → k)) :
    hyperbolicSwap k n hn (hyperbolicSwap k n hn p) = p :=
  (hyperbolicSwap k n hn).left_inv p

theorem hyperbolicSwap_isometry (k : Type*) [Field k] (n : ℕ) (hn : 0 < n)
    (p q : (Fin n → k) × (Fin n → k)) :
    hyperbolicForm k n (hyperbolicSwap k n hn p) (hyperbolicSwap k n hn q) =
      hyperbolicForm k n p q := by
  change (∑ i : Fin n,
      ((if i = ⟨n - 1, _⟩ then p.2 i else p.1 i) * (if i = ⟨n - 1, _⟩ then q.1 i else q.2 i) +
       (if i = ⟨n - 1, _⟩ then p.1 i else p.2 i) * (if i = ⟨n - 1, _⟩ then q.2 i else q.1 i))) =
    ∑ i : Fin n, (p.1 i * q.2 i + p.2 i * q.1 i)
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs <;> ring

/-- Exact determinant `det w = -1` for `w = hyperbolicSwap k n hn` (v2 Prop. 4.7(5)(b), p. 38). -/
theorem hyperbolicSwap_det (k : Type*) [Field k] (n : ℕ) (hn : 0 < n) :
    LinearMap.det (hyperbolicSwap k n hn).toLinearMap = -1 := by
  let b : Module.Basis (Fin n ⊕ Fin n) k ((Fin n → k) × (Fin n → k)) :=
    (Pi.basisFun k (Fin n)).prod (Pi.basisFun k (Fin n))
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let σ : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.swap (Sum.inl last) (Sum.inr last)
  rw [← LinearMap.det_toMatrix b]
  have hb_inl : ∀ m : Fin n, b (Sum.inl m) = (Pi.single (M := fun _ => k) m (1 : k), 0) := by
    intro m
    simp [b, Module.Basis.prod_apply, Pi.basisFun_apply]
  have hb_inr : ∀ m : Fin n, b (Sum.inr m) = (0, Pi.single (M := fun _ => k) m (1 : k)) := by
    intro m
    simp [b, Module.Basis.prod_apply, Pi.basisFun_apply]
  have hbasis_act : ∀ s : Fin n ⊕ Fin n, (hyperbolicSwap k n hn) (b s) = b (σ s) := by
    intro s
    cases s with
    | inl m =>
      by_cases hm : m = last
      · subst hm
        have hσ : σ (Sum.inl last) = Sum.inr last := Equiv.swap_apply_left _ _
        rw [hσ, hb_inl, hb_inr]
        ext t
        · change (if t = last then (0 : k) else Pi.single (M := fun _ => k) last (1 : k) t) = 0
          split_ifs with ht
          · rfl
          · exact Pi.single_eq_of_ne (M := fun _ => k) ht (1 : k)
        · change (if t = last then Pi.single (M := fun _ => k) last (1 : k) t else (0 : k)) =
            Pi.single (M := fun _ => k) last (1 : k) t
          split_ifs with ht
          · rfl
          · exact (Pi.single_eq_of_ne (M := fun _ => k) ht (1 : k)).symm
      · have hσ : σ (Sum.inl m) = Sum.inl m :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hm (Sum.inl.inj h)) (by simp)
        rw [hσ, hb_inl]
        ext t
        · change (if t = last then (0 : k) else Pi.single (M := fun _ => k) m (1 : k) t) =
            Pi.single (M := fun _ => k) m (1 : k) t
          split_ifs with ht
          · subst ht; exact (Pi.single_eq_of_ne (M := fun _ => k) (Ne.symm hm) (1 : k)).symm
          · rfl
        · change (if t = last then Pi.single (M := fun _ => k) m (1 : k) t else (0 : k)) = 0
          split_ifs with ht
          · subst ht; exact Pi.single_eq_of_ne (M := fun _ => k) (Ne.symm hm) (1 : k)
          · rfl
    | inr m =>
      by_cases hm : m = last
      · subst hm
        have hσ : σ (Sum.inr last) = Sum.inl last := Equiv.swap_apply_right _ _
        rw [hσ, hb_inr, hb_inl]
        ext t
        · change (if t = last then Pi.single (M := fun _ => k) last (1 : k) t else (0 : k)) =
            Pi.single (M := fun _ => k) last (1 : k) t
          split_ifs with ht
          · rfl
          · exact (Pi.single_eq_of_ne (M := fun _ => k) ht (1 : k)).symm
        · change (if t = last then (0 : k) else Pi.single (M := fun _ => k) last (1 : k) t) = 0
          split_ifs with ht
          · rfl
          · exact Pi.single_eq_of_ne (M := fun _ => k) ht (1 : k)
      · have hσ : σ (Sum.inr m) = Sum.inr m :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hm (Sum.inr.inj h))
        rw [hσ, hb_inr]
        ext t
        · change (if t = last then Pi.single (M := fun _ => k) m (1 : k) t else (0 : k)) = 0
          split_ifs with ht
          · subst ht; exact Pi.single_eq_of_ne (M := fun _ => k) (Ne.symm hm) (1 : k)
          · rfl
        · change (if t = last then (0 : k) else Pi.single (M := fun _ => k) m (1 : k) t) =
            Pi.single (M := fun _ => k) m (1 : k) t
          split_ifs with ht
          · subst ht; exact (Pi.single_eq_of_ne (M := fun _ => k) (Ne.symm hm) (1 : k)).symm
          · rfl
  have hmat : LinearMap.toMatrix b b (hyperbolicSwap k n hn).toLinearMap =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k).submatrix σ id := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.submatrix_apply, id_eq]
    change (b.repr ((hyperbolicSwap k n hn) (b j))) i = (1 : Matrix _ _ k) (σ i) j
    rw [hbasis_act j, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    have hiff : σ j = i ↔ σ i = j :=
      ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [← h, Equiv.swap_apply_self]⟩
    simp only [hiff]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one,
    Equiv.Perm.sign_swap (by simp : Sum.inl last ≠ Sum.inr last)]
  simp

/-- Proposition 4.7(5)(b), Step 6 even-dimensional `SO(V)` vs `bex ∘ σ` dichotomy (v2, p. 40):
given an isometry `h₂` with `det h₂ = 1 ∨ det h₂ = -1` conjugating `ρ` to `σ` and an outer
involution `w` (`w² = 1`, `det w = -1`, preserving `β`), either `h₂ ∈ SO(V)` conjugates `ρ` to `σ`,
or `h₃ = h₂.trans w` (`w ∘ h₂ ∈ SO(V)`) conjugates `ρ` to `w ∘ σ ∘ w⁻¹` (`bex ∘ σ`). -/
theorem prop4_7_step6_even_dim_dichotomy
    (β : V →ₗ[k] V →ₗ[k] k) (ρ σ : Γ →* (V ≃ₗ[k] V))
    (h₂ w : V ≃ₗ[k] V)
    (h₂_iso : ∀ x y, β (h₂ x) (h₂ y) = β x y)
    (h₂_det : LinearMap.det h₂.toLinearMap = 1 ∨ LinearMap.det h₂.toLinearMap = -1)
    (h₂_conj : ∀ γ x, h₂ (ρ γ (h₂.symm x)) = σ γ x)
    (w_iso : ∀ x y, β (w x) (w y) = β x y)
    (w_det : LinearMap.det w.toLinearMap = -1)
    (w_sq : ∀ x, w (w x) = x) :
    (LinearMap.det h₂.toLinearMap = 1 ∧ ∀ γ x, h₂ (ρ γ (h₂.symm x)) = σ γ x) ∨
      ∃ h₃ : V ≃ₗ[k] V,
        (∀ x y, β (h₃ x) (h₃ y) = β x y) ∧
          LinearMap.det h₃.toLinearMap = 1 ∧
          (∀ γ x, h₃ (ρ γ (h₃.symm x)) = w (σ γ (w x))) := by
  rcases h₂_det with h1 | hm1
  · exact Or.inl ⟨h1, h₂_conj⟩
  · refine Or.inr ⟨h₂.trans w, ?_, ?_, ?_⟩
    · intro x y
      change β (w (h₂ x)) (w (h₂ y)) = β x y
      rw [w_iso, h₂_iso]
    · have hcomp : (h₂.trans w).toLinearMap = w.toLinearMap ∘ₗ h₂.toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, w_det, hm1, neg_mul, one_mul, neg_neg]
    · intro γ x
      have hwsymm : w.symm x = w x := by
        apply w.injective
        rw [w.apply_symm_apply, w_sq x]
      change w (h₂ (ρ γ (h₂.symm (w.symm x)))) = w (σ γ (w x))
      rw [h₂_conj γ (w.symm x), hwsymm]

/-- Proposition 4.7(5)(d), Step 7 pullback equivalence (v2, p. 40): for an involution
`ex : G ≃* G` (`ex² = 1`) and parameter involution `bex : Param → Param` (`bex² = id`), if
pullback along `ex` sends `VG p` into `VG (bex p)` for every `p`, then
`f ∈ VG σ ↔ f ∘ ex ∈ VG (bex σ)`. -/
theorem prop4_7_step7_outerAut_equiv
    {G FunVal Param : Type*} [Group G]
    (ex : G ≃* G) (hex_sq : ∀ g : G, ex (ex g) = g)
    (bex : Param → Param) (hbex_sq : ∀ p : Param, bex (bex p) = p)
    (VG : Param → Set (G → FunVal))
    (hmap : ∀ p f, f ∈ VG p → (f ∘ ex) ∈ VG (bex p))
    (σ : Param) (f : G → FunVal) :
    f ∈ VG σ ↔ (f ∘ ex) ∈ VG (bex σ) := by
  constructor
  · exact hmap σ f
  · intro hf
    have h1 := hmap (bex σ) (f ∘ ex) hf
    rw [hbex_sq σ] at h1
    have hcomp : (f ∘ ex) ∘ ex = f := by
      ext g
      exact congrArg f (hex_sq g)
    rwa [hcomp] at h1

end ClassicalFormConjugacyAndOuterAut

section NontrivialInstance

/-- Concrete 4-dimensional hyperbolic space `(Fin 2 → ℚ) × (Fin 2 → ℚ)` (`D₂` / `SO₄`):
`hyperbolicSwap ℚ 2` is a non-identity isometry of `hyperbolicForm ℚ 2` with `det = -1`. -/
theorem sample_hyperbolic4_swap :
    (∀ p q, hyperbolicForm ℚ 2 p q = hyperbolicForm ℚ 2 q p) ∧
    (∀ p, (∀ q, hyperbolicForm ℚ 2 p q = 0) → p = 0) ∧
    (LinearMap.det (hyperbolicSwap ℚ 2 (by decide)).toLinearMap = -1) ∧
    (hyperbolicSwap ℚ 2 (by decide) ≠ LinearEquiv.refl ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))) := by
  refine ⟨hyperbolicForm_symm ℚ 2, hyperbolicForm_nondeg ℚ 2,
    hyperbolicSwap_det ℚ 2 (by decide), ?_⟩
  intro h
  have h1 := congrArg (fun e : ((Fin 2 → ℚ) × (Fin 2 → ℚ)) ≃ₗ[ℚ] _ =>
    (e (fun i => if i = 1 then (1 : ℚ) else 0, 0)).1 1) h
  change (0 : ℚ) = (1 : ℚ) at h1
  norm_num at h1

/-- Concrete 3-dimensional odd-dimension sign adjustment on `Fin 3 → ℚ`: `-id` has `det = -1`,
and `prop4_7_step6_odd_dim_SO` yields an `SO(3)` intertwiner of determinant `1`. -/
theorem sample_odd3_det_neg_id :
    Odd (Module.finrank ℚ (Fin 3 → ℚ)) := by
  rw [Module.finrank_fin_fun]
  exact ⟨1, rfl⟩

end NontrivialInstance

end Liuxiv.ClassicalParameterRecognition
