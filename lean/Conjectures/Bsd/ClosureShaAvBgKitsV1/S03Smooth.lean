import Conjectures.Bsd.ClosureShaAvBgKitsV1.S02Inf

/-!
Formal coordinate derivatives, AV.tangent spaces, parameters, and smoothness lemmas
for Conjectures.Bsd.ShaAvSmoothV1, wired directly onto ClosureShaAvCoarseV1.SAV.{PV, AV}.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Smooth/*.lean
-/
open MvPolynomial
noncomputable section

/-! ### OAI.NumberTheory.ShaAV.Smooth.PDeriv -/

/-!
# Euler derivations and coordinate derivatives of multivariate power series

We define the Euler derivation for any additive weighting of monomials. For the
weight which takes the exponent at variable `i`, dividing the result by that variable
gives the coordinate derivative.
-/

section

namespace MvPowerSeries

variable {σ R : Type*} [CommSemiring R]

section Euler

variable (w : (σ →₀ ℕ) →+ ℕ)

def eulerLinear : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => (w d : R) • coeff d

lemma coeff_eulerLinear (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerLinear w f) = w d * coeff d f := rfl

/-- The Euler derivation for monomial weight `w`. -/
def euler : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerLinear w
  map_one_eq_zero' := by
    classical
    ext d
    rw [coeff_eulerLinear, coeff_one]
    split
    · subst d; simp
    · simp
  leibniz' f g := by
    classical
    rw [smul_eq_mul, smul_eq_mul, mul_comm g]
    ext d
    rw [coeff_eulerLinear, coeff_mul, map_add, coeff_mul, coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add, Nat.cast_add, coeff_eulerLinear,
      coeff_eulerLinear, add_mul]
    ac_rfl

lemma coeff_euler (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (euler w f) = w d * coeff d f := rfl

lemma euler_X (i : σ) :
    euler w (X i : MvPowerSeries σ R) = (w (Finsupp.single i 1) : R) • X i := by
  classical
  ext d
  rw [coeff_euler, coeff_smul, coeff_X]
  split
  · subst d; rfl
  · simp

end Euler

def eulerPDerivLinear (i : σ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => ((d i : R) + 1) • coeff (d + Finsupp.single i 1)

lemma coeff_eulerPDerivLinear (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDerivLinear i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_injective (i : σ) :
    Function.Injective (HMul.hMul (X i : MvPowerSeries σ R) : MvPowerSeries σ R → MvPowerSeries σ R) := by
  intro f g h
  ext d
  replace h := congrArg (coeff (d + Finsupp.single i 1)) h
  simpa [X, coeff_monomial_mul] using h

lemma X_mul_eulerPDerivLinear (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDerivLinear i f = euler (Finsupp.applyAddHom i) f := by
  ext d
  rw [X, coeff_monomial_mul, coeff_euler]
  by_cases h : Finsupp.single i 1 ≤ d
  · obtain ⟨e, rfl⟩ := exists_add_of_le h
    rw [add_comm (Finsupp.single i 1)]
    simp [coeff_eulerPDerivLinear]
  · rw [if_neg h]
    rw [Finsupp.single_le_iff] at h
    have hd : d i = 0 := Nat.eq_zero_of_not_pos h
    simp [hd]

/-- Partial differentiation in one variable. -/
def eulerPDeriv (i : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerPDerivLinear i
  map_one_eq_zero' := by
    apply X_mul_injective i
    rw [X_mul_eulerPDerivLinear, Derivation.map_one_eq_zero, mul_zero]
  leibniz' f g := by
    apply X_mul_injective i
    rw [smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (X i) f, mul_left_comm (X i) g,
      X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]

lemma coeff_eulerPDeriv (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDeriv i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDeriv i f = euler (Finsupp.applyAddHom i) f :=
  X_mul_eulerPDerivLinear i f

lemma constantCoeff_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    constantCoeff (eulerPDeriv i f) = coeff (Finsupp.single i 1) f := by
  simpa using coeff_eulerPDeriv i 0 f

lemma eulerPDeriv_C (i : σ) (r : R) : eulerPDeriv i (C r) = 0 :=
  (eulerPDeriv i).map_algebraMap r

lemma eulerPDeriv_X [DecidableEq σ] (i j : σ) :
    eulerPDeriv i (X j : MvPowerSeries σ R) = if i = j then 1 else 0 := by
  apply X_mul_injective i
  rw [X_mul_eulerPDeriv, euler_X]
  split
  · subst j; simp
  · rename_i h; simp [Ne.symm h]

end MvPowerSeries
end

namespace Conjectures.Bsd.ShaAvSmoothV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

/-! ### OAI.NumberTheory.ShaAV.Smooth.Tangent -/

/-!
# Tangent spaces

We model a projective AV.tangent space concretely by vectors in an affine coordinate
hyperplane annihilating the derivatives of all homogeneous vanishing polynomials.
-/

section



section Differential

variable {σ : Type*} [Fintype σ]

theorem dPol_apply (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    AV.dPol f z v = ∑ i, v i * eval z (pderiv i f) := rfl

end Differential

theorem mem_tangent (X : PV) {x : X.pts} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ AV.tangent X x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → AV.dPol f (X.coord x) v = 0 :=
  Iff.rfl



end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Basic -/

/-!
# Linear parameters at the identity of an abelian variety

We measure dimension directly by the identity AV.tangent space.
`Params` bundles a linear projection in the canonical affine chart at the identity,
whose differential gives coordinates on the AV.tangent space.
-/

section



variable (X : AV)

theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ AV.tangent X.toPV 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : Params X)

/-- Parameter values. Used where denominator coordinate is nonzero. -/
def eval (x : X.pts) (a : Fin X.g) : ℂ :=
  ∑ j, p.mat a j * (X.coord x j / X.coord x X.den)

theorem eval_zero : p.eval 0 = 0 := by
  funext a
  simp [eval, coord_zero_den, p.center]

/-- Parameters regular at a center: denominator nonzero and parameters
separate AV.tangent vectors. -/
def Reg (x : X.pts) : Prop :=
  X.coord x X.den ≠ 0 ∧
    ∀ v ∈ AV.tangent X.toPV x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by rw [coord_zero_den]; exact one_ne_zero, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : Params X} {F K : IntermediateField ℚ ℂ} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

end Params

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Arc -/

/-!
# Formal parameter charts

For parameters regular at a center we choose the formal inverse expansion there.
`SmoothKit` packages the two smoothness theorems we need: AV.tangent dimension
is constant, and these formal inverses always exist.
-/

section


namespace Params

variable {X : AV} (p : Params X)

/-- Parameter values on infinitesimal points (in the identity chart). -/
def evalInf {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (ξ : Inf X.toPV R) (a : Fin X.g) : R :=
  ∑ j, algebraMap ℂ R (p.mat a j) * ξ.aff X.den j

/-- An arc centered at `x` parametrized by the coordinates `p`. -/
def IsArc (x : X.pts) (ξ : Arc X.toPV (Fin X.g)) : Prop :=
  ξ.base = x ∧ ∀ a, p.evalInf ξ a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a)

open Classical in
/-- Formal inverse arc at `x`. Used when the parameters are regular there. -/
def arc (x : X.pts) : Arc X.toPV (Fin X.g) :=
  if h : ∃ ξ, p.IsArc x ξ then h.choose else Inf.lift X.toPV x

theorem arc_base (x : X.pts) : (p.arc x).base = x := by
  unfold arc
  split
  · rename_i h
    exact h.choose_spec.1
  · rfl

end Params

/-- Smoothness theorems for abelian varieties. -/
class SmoothKit : Prop where
  dim (X : AV) (x : X.pts) (i : X.ι) : X.coord x i ≠ 0 →
    Module.finrank ℂ (AV.tangent X.toPV x i) = X.g
  exists_arc {X : AV} (p : Params X) (x : X.pts) : p.Reg x → ∃ ξ, p.IsArc x ξ



variable [SmoothKit]

theorem finrank_tangent (X : AV) {x : X} {i : X.ι} (hne : X.coord x i ≠ 0) :
    Module.finrank ℂ (AV.tangent X.toPV x i) = X.g :=
  SmoothKit.dim X x i hne

namespace Params

variable {X : AV} (p : Params X)

theorem evalInf_arc {x : X} (hx : p.Reg x) (a : Fin X.g) :
    p.evalInf (p.arc x) a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a) := by
  have h := SmoothKit.exists_arc p x hx
  rw [arc, dif_pos h]
  exact h.choose_spec.2 a

theorem evalInf_arc_zero (a : Fin X.g) :
    p.evalInf (p.arc 0) a = MvPowerSeries.X a := by
  rw [p.evalInf_arc p.reg_zero, p.eval_zero]
  simp

end Params


end

/-! ### OAI.NumberTheory.ShaAV.Smooth.DPol -/

/-!
# Differential identities and finite AV.tangent tests
-/

section



section
variable {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) (z v : σ → ℂ)

lemma dPol_zero : AV.dPol 0 z v = 0 := by
  simp [dPol_apply]

lemma dPol_C (c : ℂ) : AV.dPol (C c) z v = 0 := by
  simp [dPol_apply]

lemma dPol_X (i : σ) : AV.dPol (X i) z v = v i := by
  classical
  simp [dPol_apply, pderiv_X, Pi.single_apply, apply_ite (eval z)]

lemma dPol_add : AV.dPol (f + g) z v = AV.dPol f z v + AV.dPol g z v := by
  simp [dPol_apply, mul_add, Finset.sum_add_distrib]

lemma dPol_sub : AV.dPol (f - g) z v = AV.dPol f z v - AV.dPol g z v := by
  simp [dPol_apply, mul_sub, Finset.sum_sub_distrib]

lemma dPol_mul : AV.dPol (f * g) z v = f.eval z * AV.dPol g z v + g.eval z * AV.dPol f z v := by
  simp only [dPol_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]
  ac_rfl

lemma dPol_smul_point {f : MvPolynomial σ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (c : ℂ) :
    AV.dPol f (c • z) v = c ^ (d-1) * AV.dPol f z v := by
  rw [dPol_apply, dPol_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.pderiv.eval_smul, mul_left_comm]

lemma dPol_vanish_of_mem_span {s : Set (MvPolynomial σ ℂ)}
    (hs : ∀ p ∈ s, p.eval z = 0 ∧ AV.dPol p z v = 0) (hf : f ∈ Ideal.span s) :
    f.eval z = 0 ∧ AV.dPol f z v = 0 := by
  induction hf using Submodule.span_induction with
  | mem p hp => exact hs p hp
  | zero => simp [dPol_zero]
  | add _ _ _ _ hp hq => simp [hp, hq, dPol_add]
  | smul a p _ hp => simp [smul_eq_mul, hp, dPol_mul]

end

namespace PV

/-- A generating set of homogeneous equations suffices to test AV.tangent vectors. -/
lemma mem_tangent_of_generators (X : PV) {s : Set (MvPolynomial X.ι ℂ)}
    (hs : Ideal.span s = X.I)
    (hh : ∀ p ∈ s, ∃ d, p.IsHomogeneous d)
    {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ AV.tangent X x i ↔ v i = 0 ∧ ∀ p ∈ s, AV.dPol p (X.coord x) v = 0 := by
  have hz (p) (hp : p ∈ s) (y : X.pts) : p.eval (X.coord y) = 0 := by
    have h : p ∈ X.I := hs ▸ Ideal.subset_span hp
    simp only [PV.I, Ideal.mem_iInf, RingHom.mem_ker] at h
    simpa using h y 1
  rw [mem_tangent X, and_congr_right_iff]
  intro _
  constructor
  · intro h p hp
    obtain ⟨d, hd⟩ := hh p hp
    exact h d p hd (hz p hp)
  · intro h d f hf hv
    have hf' : f ∈ Ideal.span s := by
      rw [hs]
      simp only [PV.I, Ideal.mem_iInf, RingHom.mem_ker, hf.eval_smul, hv, mul_zero, implies_true]
    exact (dPol_vanish_of_mem_span f _ _ (fun p hp => ⟨hz p hp x, h p hp⟩) hf').2

end PV
end

/-! ### OAI.NumberTheory.ShaAV.Smooth.MultiDual -/


/-!
# Multi-dual numbers

For a set `σ`, use the square-zero algebra on `σ` infinitesimal directions. First-order
truncation of series defines an algebra map into this ring.
-/

section



open TrivSqZeroExt

/-- Multi-dual numbers. -/
abbrev MultiDual (σ : Type*) := TrivSqZeroExt ℂ (σ → ℂ)

namespace MultiDual
variable {σ ι : Type*}

instance : Aug (MultiDual σ) where
  res := fstHom ℂ ℂ (σ → ℂ)
  unit h := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma res_eq (x : MultiDual σ) : Aug.res x = x.fst := rfl

lemma snd_mul_apply (x y : MultiDual σ) (j : σ) :
    (x * y).snd j = x.fst * y.snd j + y.fst * x.snd j := by
  rw [snd_mul, op_smul_eq_smul]
  simp

section

lemma fst_aeval (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) :
    (aeval z f).fst = eval (fun i => (z i).fst) f := by
  rw [← res_eq, comp_aeval_apply]
  simp [res_eq]

lemma snd_aeval [Fintype ι] (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) (j : σ) :
    (aeval z f).snd j = AV.dPol f (fun i => (z i).fst) (fun i => (z i).snd j) := by
  induction f using MvPolynomial.induction_on with
  | C => simp [algebraMap_eq_inl, dPol_C]
  | add f g hf hg => rw [map_add, snd_add, Pi.add_apply, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, snd_mul_apply, hf, fst_aeval, aeval_X, dPol_mul, dPol_X, eval_X]

end

section
open MvPowerSeries

lemma coeff_linear_mul (f g : MvPowerSeries σ ℂ) (j : σ) :
    coeff (Finsupp.single j 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single j 1) g +
      constantCoeff g * coeff (Finsupp.single j 1) f := by
  simp only [← constantCoeff_eulerPDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul]

/-- First jet algebra homomorphism. -/
def trunc : MvPowerSeries σ ℂ →ₐ[ℂ] MultiDual σ where
  toFun f := (constantCoeff f, fun j => coeff (Finsupp.single j 1) f)
  map_zero' := by apply TrivSqZeroExt.ext; exact map_zero MvPowerSeries.constantCoeff; funext j; exact map_zero _
  map_add' f g := by apply TrivSqZeroExt.ext; exact map_add MvPowerSeries.constantCoeff f g; funext j; exact map_add _ f g
  map_one' := by
    classical
    apply TrivSqZeroExt.ext
    · exact map_one MvPowerSeries.constantCoeff
    · funext j; simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul MvPowerSeries.constantCoeff f g
    · funext j
      exact (coeff_linear_mul f g j).trans (snd_mul_apply (MvPowerSeries.constantCoeff f, fun k => MvPowerSeries.coeff (Finsupp.single k 1) f) (MvPowerSeries.constantCoeff g, fun k => MvPowerSeries.coeff (Finsupp.single k 1) g) j).symm
  commutes' c := by
    classical
    apply TrivSqZeroExt.ext
    · simp [algebraMap_eq_inl, MvPowerSeries.algebraMap_apply]
    · funext j; simp [algebraMap_eq_inl, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

end
end MultiDual

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Velocity -/

/-!
# Velocities

The velocity vectors of an arc come from the associated multi-dual point.
-/

section

namespace Inf
variable {X : PV} {σ : Type*}


/-- Direction vectors of a multi-dual point. -/
def dirs (p : Inf X (MultiDual σ)) (j : σ) (i : X.ι) : ℂ :=
  (p.coord i).snd j

lemma dual_fst_coord (p : Inf X (MultiDual σ)) (i : X.ι) :
    (p.coord i).fst = X.coord p.base i :=
  p.reduce i

lemma dPol_dirs (p : Inf X (MultiDual σ)) (j : σ) (f : MvPolynomial X.ι ℂ) :
    AV.dPol f (X.coord p.base) (p.dirs j) = (aeval p.coord f).snd j := by
  rw [MultiDual.snd_aeval]
  simp_rw [dual_fst_coord]
  rfl

lemma dirs_mem_tangent (p : Inf X (MultiDual σ)) (j : σ) :
    p.dirs j ∈ AV.tangent X p.base (X.lead p.base) := by
  rw [mem_tangent X]
  refine ⟨by simp [dirs, Inf.norm], fun d f hf hv => ?_⟩
  rw [dPol_dirs, p.vanish hf hv]
  simp

/-- Linear coefficients of an arc. -/
def velocity (ξ : Arc X σ) (j : σ) (i : X.ι) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single j 1) (ξ.coord i)

lemma dirs_map_trunc (ξ : Arc X σ) :
    (ξ.map MultiDual.trunc).dirs = ξ.velocity :=
  rfl

lemma dPol_velocity (ξ : Arc X σ) (j : σ) (f : MvPolynomial X.ι ℂ) :
    AV.dPol f (X.coord ξ.base) (ξ.velocity j) =
      MvPowerSeries.coeff (Finsupp.single j 1) (aeval ξ.coord f) := by
  have h := (ξ.map MultiDual.trunc).dPol_dirs j f
  change _ = (aeval (fun i => MultiDual.trunc (ξ.coord i)) f).snd j at h
  rw [← comp_aeval_apply] at h
  exact h

lemma velocity_mem_tangent (ξ : Arc X σ) (j : σ) :
    ξ.velocity j ∈ AV.tangent X ξ.base (X.lead ξ.base) :=
  (ξ.map MultiDual.trunc).dirs_mem_tangent j

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Affine -/

/-!
# Tangent vectors and chart normalization
-/

section


variable (X : PV)

lemma aff_eq_smul_coord (x : X.pts) (i : X.ι) :
    PVX.aff X x i = (X.coord x i)⁻¹ • X.coord x := by
  funext j
  simp [PVX.aff, div_eq_inv_mul]

lemma eval_aff_eq_zero {d : ℕ} {f : MvPolynomial X.ι ℂ}
    (hf : f.IsHomogeneous d) (hv : ∀ y, f.eval (X.coord y) = 0) (x : X.pts) (i : X.ι) :
    f.eval (PVX.aff X x i) = 0 := by
  rw [PVX.aff_eq_inv_smul, hf.eval_smul, hv, mul_zero]

lemma mem_tangent_aff {x : X} {i : X.ι} (hx : X.coord x i ≠ 0) {v : X.ι → ℂ} :
    v ∈ AV.tangent X x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → AV.dPol f (PVX.aff X x i) v = 0 := by
  rw [mem_tangent X, PVX.aff_eq_inv_smul]
  refine and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun f =>
    forall_congr' fun hf => forall_congr' fun _ => ?_)
  rw [dPol_smul_point _ _ hf,
    mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hx))]


end

/-! ### OAI.NumberTheory.ShaAV.Smooth.DirsAff -/

/-!
# Chart-independent AV.tangent tests

In each chart at a point the lifts over multi-dual numbers are just families of
AV.tangent vectors. Linear independence can be tested intrinsically by the action
of linear combinations on the algebra of definition.
-/

section

namespace Inf

variable {X : PV} {σ : Type*} (p : Inf X (MultiDual σ)) {i : X.ι}

/-- Directions in affine coordinates. -/
def dirsAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  (p.aff i k).snd j

lemma dirsAff_lead : p.dirsAff (X.lead p.base) = p.dirs := by
  funext j k
  simp [dirsAff, dirs, Inf.aff_lead]

lemma dual_fst_aff (i k : X.ι) :
    (p.aff i k).fst = PVX.aff X p.base i k :=
  p.res_aff i k

lemma ext_dirsAff {q : Inf X (MultiDual σ)} (hi : X.coord p.base i ≠ 0)
    (hb : p.base = q.base) (he : p.dirsAff i = q.dirsAff i) : p = q := by
  apply p.ext_aff hb hi
  funext k
  exact TrivSqZeroExt.ext (by simp [dual_fst_aff, hb]) (funext fun j => congrFun (congrFun he j) k)

lemma dirsAff_mem_tangent (hi : X.coord p.base i ≠ 0) (j : σ) :
    p.dirsAff i j ∈ AV.tangent X p.base i := by
  rw [mem_tangent_aff X hi]
  refine ⟨by simp [dirsAff, p.aff_self hi], fun d f hf hv => ?_⟩
  have h := MultiDual.snd_aeval f (p.aff i) j
  rw [p.aeval_aff hf, p.vanish hf hv, mul_zero] at h
  simp_rw [dual_fst_aff] at h
  exact h.symm

lemma exists_dirsAff {x : X} (hi : X.coord x i ≠ 0)
    {v : σ → X.ι → ℂ} (hv : ∀ j, v j ∈ AV.tangent X x i) :
    ∃ p : Inf X (MultiDual σ), p.base = x ∧ p.dirsAff i = v := by
  simp_rw [mem_tangent_aff X hi] at hv
  let z : X.ι → MultiDual σ := fun k => (PVX.aff X x i k, fun j => v j k)
  have hzi : z i = 1 := by
    exact TrivSqZeroExt.ext (by simp [z, PVX.aff, hi]) (funext fun j => (hv j).1)
  have hz {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval z f = 0 := by
    apply TrivSqZeroExt.ext
    · rw [MultiDual.fst_aeval]
      exact eval_aff_eq_zero X hf h x i
    · funext j
      rw [MultiDual.snd_aeval]
      exact (hv j).2 d f hf h
  obtain ⟨q, hq, he⟩ := exists_inf_aff X x hi z hzi (fun _ => rfl) hz
  refine ⟨q, hq, ?_⟩
  funext j k
  rw [dirsAff, he]
  rfl

variable [Fintype σ]

/-- Test a linear combination by mapping down to one direction. -/
def testDir (c : σ → ℂ) : MultiDual σ →ₐ[ℂ] MultiDual Unit :=
  TrivSqZeroExt.map
    { toFun := fun f _ => ∑ j, c j * f j
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }

lemma dirsAff_map_testDir (c : σ → ℂ) (i : X.ι) (u : Unit) :
    (p.map (testDir c)).dirsAff i u = ∑ j, c j • p.dirsAff i j := by
  funext k
  rw [dirsAff, map_aff, testDir, TrivSqZeroExt.snd_map, Finset.sum_apply]
  rfl

lemma linearIndependent_dirsAff_iff (hi : X.coord p.base i ≠ 0) :
    LinearIndependent ℂ (p.dirsAff i) ↔
      ∀ c, p.map (testDir c) = p.map (testDir 0) → ∀ j, c j = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun c => imp_congr ?_ Iff.rfl
  constructor
  · intro he
    refine ext_dirsAff _ (i := i) ?_ ?_ ?_
    · exact hi
    · rfl
    funext u
    simp [dirsAff_map_testDir, he]
  · intro he
    rw [← dirsAff_map_testDir _ c i (), he]
    simp [dirsAff_map_testDir]

lemma linearIndependent_dirs_iff (hi : X.coord p.base i ≠ 0) :
    LinearIndependent ℂ p.dirs ↔ LinearIndependent ℂ (p.dirsAff i) := by
  rw [← dirsAff_lead, p.linearIndependent_dirsAff_iff (by simp), p.linearIndependent_dirsAff_iff hi]

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Smooth.ParamsLinear -/

/-!
# Parameter linear algebra
-/

section



instance params_nonempty (X : AV) : Nonempty (Params X) := by
  let e : (AV.tangent X.toPV 0 X.den) ≃ₗ[ℂ] (Fin X.g → ℂ) := (Module.finBasis ℂ _).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  let f := g - (LinearMap.proj X.den).smulRight (g (X.coord 0))
  have hf (v : X.ι → ℂ) : f v = g v - v X.den • g (X.coord 0) := rfl
  refine ⟨⟨LinearMap.toMatrix' f, ?_, ?_⟩⟩
  · intro a
    change (LinearMap.toMatrix' f).mulVec (X.coord 0) a = 0
    rw [LinearMap.toMatrix'_mulVec, hf, coord_zero_den X, one_smul, sub_self]
    rfl
  · intro v hv h
    have h' : (LinearMap.toMatrix' f).mulVec v = 0 := funext h
    rw [LinearMap.toMatrix'_mulVec, hf, ((mem_tangent X.toPV).mp hv).1, zero_smul, sub_zero] at h'
    have he : (⟨v, hv⟩ : AV.tangent X.toPV 0 X.den) = 0 := by
      apply e.injective
      rw [map_zero]
      change e.toLinearMap _ = 0
      rw [← hg]
      exact h'
    exact congrArg Subtype.val he

namespace Params

variable {X : AV} (p : Params X)

/-- The linear map defined by the parameter matrix. -/
def lin : (X.ι → ℂ) →ₗ[ℂ] (Fin X.g → ℂ) :=
  Matrix.toLin' p.mat

lemma lin_apply (v : X.ι → ℂ) (a : Fin X.g) :
    p.lin v a = ∑ j, p.mat a j * v j := rfl

lemma reg_iff_injective {x : X} (hx : X.coord x X.den ≠ 0) :
    p.Reg x ↔ Function.Injective (p.lin.comp (AV.tangent X.toPV x X.den).subtype) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact Subtype.ext (h.2 _ v.property (congrFun hv))
  · intro h
    exact ⟨hx, fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ (funext he))⟩

lemma reg_iff_surjective {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (AV.tangent X.toPV x X.den) = X.g) :
    p.Reg x ↔ Function.Surjective (p.lin.comp (AV.tangent X.toPV x X.den).subtype) := by
  rw [p.reg_iff_injective hx,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])]

lemma reg_iff_exists {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (AV.tangent X.toPV x X.den) = X.g) :
    p.Reg x ↔ ∀ z, ∃ v ∈ AV.tangent X.toPV x X.den, p.lin v = z := by
  rw [p.reg_iff_surjective hx hdim]
  simp only [Function.Surjective, Subtype.exists, LinearMap.comp_apply, Submodule.coe_subtype, exists_prop]

end Params

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Dimension -/

/-!
# Translation and AV.tangent dimension
-/

section


namespace Inf

variable {X : AV} {σ : Type*} [Fintype σ]

lemma linearIndependent_dirs_translate (p : Inf X.toPV (MultiDual σ)) (z : X.pts) :
    LinearIndependent ℂ (Inf.lift X.toPV z + p).dirs ↔ LinearIndependent ℂ p.dirs := by
  rw [← dirsAff_lead, ← dirsAff_lead p,
    linearIndependent_dirsAff_iff _ (by rw [PVH.coord_lead]; exact one_ne_zero), p.linearIndependent_dirsAff_iff (by rw [PVH.coord_lead]; exact one_ne_zero)]
  simp only [add_map, lift_map, add_left_cancel_iff]

lemma linearIndependent_velocity_translate (ξ : Arc X.toPV σ) (z : X.pts) :
    LinearIndependent ℂ (Inf.lift X.toPV z + ξ).velocity ↔ LinearIndependent ℂ ξ.velocity := by
  rw [← dirs_map_trunc, ← dirs_map_trunc ξ, add_map, lift_map,
    linearIndependent_dirs_translate]

end Inf



lemma finrank_tangent_le (X : AV) {x y : X} {i j : X.ι}
    (hi : X.coord x i ≠ 0) (hj : X.coord y j ≠ 0) :
    Module.finrank ℂ (AV.tangent X.toPV x i) ≤ Module.finrank ℂ (AV.tangent X.toPV y j) := by
  let b := Module.finBasis ℂ (AV.tangent X.toPV x i)
  obtain ⟨p, hp, hd⟩ := Inf.exists_dirsAff hi (fun k => (b k).property)
  have hind : LinearIndependent ℂ p.dirs := by
    rw [p.linearIndependent_dirs_iff (i := i) (by rwa [hp]), hd]
    exact b.linearIndependent.map' (AV.tangent X.toPV x i).subtype (by simp)
  let q := Inf.lift X.toPV (y - x) + p
  have hq : q.base = y := by
    change y - x + p.base = y
    rw [hp, sub_add_cancel]
  have hj' : X.coord q.base j ≠ 0 := by rwa [hq]
  let w := fun k => (⟨q.dirsAff j k, q.dirsAff_mem_tangent hj' k⟩ : AV.tangent X.toPV q.base j)
  have hw : LinearIndependent ℂ w :=
    .of_comp (AV.tangent X.toPV q.base j).subtype ((q.linearIndependent_dirs_iff hj').mp
      ((p.linearIndependent_dirs_translate _).mpr hind))
  rw [← hq]
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

lemma tangent_dimension (X : AV) {x : X} {i : X.ι} (hi : X.coord x i ≠ 0) :
    Module.finrank ℂ (AV.tangent X.toPV x i) = X.g := by
  have hj : X.coord 0 X.den ≠ 0 := by rw [coord_zero_den]; exact one_ne_zero
  exact le_antisymm (finrank_tangent_le X hi hj) (finrank_tangent_le X hj hi)



end

/-! ### OAI.NumberTheory.ShaAV.Smooth.ParamSys -/

/-!
# Polynomial systems for implicit coordinates

When linear parameters separate AV.tangent vectors at a point, one can combine
equations and parameters to get a square system with identity Jacobian at the
point. We put its source at the origin using shifted affine coordinates.
-/

section



section
variable {ι : Type*}

/-- Shift a polynomial by `c`. -/
def shiftPol (c : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  bind₁ fun i => X i + C (c i)

lemma shiftPol_C (c : ι → ℂ) (z : ℂ) : shiftPol c (C z) = C z := by simp [shiftPol]

lemma shiftPol_X (c : ι → ℂ) (i : ι) : shiftPol c (X i) = X i + C (c i) := by simp [shiftPol]

lemma aeval_shiftPol {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → R) :
    aeval z (shiftPol c f) = aeval (fun i => z i + algebraMap ℂ R (c i)) f := by
  rw [shiftPol, aeval_bind₁]
  simp

lemma eval_shiftPol (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (shiftPol c f) = eval (z + c) f := by
  change _ = eval (fun i => z i + c i) f
  simpa using aeval_shiftPol c f z

lemma dPol_shiftPol [Fintype ι] (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    AV.dPol (shiftPol c f) z v = AV.dPol f (z + c) v := by
  induction f using MvPolynomial.induction_on with
  | C => rw [shiftPol_C, dPol_C, dPol_C]
  | add f g hf hg => rw [map_add, dPol_add, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, dPol_mul, eval_shiftPol, eval_shiftPol, hf, shiftPol_X, dPol_add,
      dPol_X, dPol_C, add_zero, dPol_mul, dPol_X]

lemma dPol_sum [Fintype ι] {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℂ)
    (z v : ι → ℂ) :
    AV.dPol (∑ a ∈ s, f a) z v = ∑ a ∈ s, AV.dPol (f a) z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPol_zero]
  | @insert a s ha hs => rw [Finset.sum_insert ha, Finset.sum_insert ha, dPol_add, hs]

lemma dPol_zero_single [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι ℂ) (j : ι) :
    AV.dPol f 0 (Pi.single j 1) = f.coeff (Finsupp.single j 1) := by
  simp [dPol_apply, Pi.single_apply, eval_zero]
  change AddMonoidAlgebra.coeff _ 0 = _
  rw [coeff_pderiv]
  simp

end

namespace Params
variable {X : AV}

/-- Square equations for implicit solution in identity chart coordinates,
shifted by `x`. -/
structure ParamSys (p : Params X) (x : X.pts) where
  q : X.ι → MvPolynomial X.ι ℂ
  A : X.ι → Fin X.g → ℂ
  chart : X.coord x X.den ≠ 0
  jac : ∀ i v, AV.dPol (q i) 0 v = v i
  eqn : ∀ i y, X.coord y X.den ≠ 0 →
    (q i).eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) =
      ∑ a, A i a * (p.eval y a - p.eval x a)

namespace ParamSys
variable {p : Params X} {x : X} (S : p.ParamSys x)

lemma eval_zero (i : X.ι) : (S.q i).eval 0 = 0 := by simpa using S.eqn i x S.chart

lemma coeff_linear (i j : X.ι) :
    (S.q i).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  rw [← dPol_zero_single, S.jac, Pi.single_apply]

end ParamSys

lemma eval_eq (p : Params X) (x : X.pts) (a : Fin X.g) :
    p.eval x a = ∑ j, p.mat a j * PVX.aff X.toPV x X.den j := rfl

def linPol (p : Params X) (a : Fin X.g) : MvPolynomial X.ι ℂ :=
  ∑ j, C (p.mat a j) * MvPolynomial.X j

lemma linPol_eval (p : Params X) (a : Fin X.g) (z : X.ι → ℂ) :
    (p.linPol a).eval z = p.lin z a := by
  simp [linPol, lin_apply]

lemma dPol_linPol (p : Params X) (a : Fin X.g) (z v : X.ι → ℂ) :
    AV.dPol (p.linPol a) z v = p.lin v a := by
  simp [linPol, lin_apply, dPol_sum, dPol_mul, dPol_X, dPol_C]

/-- Equation-compatible row, ignoring derivative constraint. -/
def Row (p : Params X) (x : X.pts) (q : MvPolynomial X.ι ℂ) (A : Fin X.g → ℂ) : Prop :=
  ∀ y, X.coord y X.den ≠ 0 →
    q.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) =
      ∑ a, A a * (p.eval y a - p.eval x a)

lemma Row.add {p : Params X} {x : X} {q q' : MvPolynomial X.ι ℂ} {A A' : Fin X.g → ℂ}
    (h : p.Row x q A) (h' : p.Row x q' A') : p.Row x (q+q') (A+A') := by
  intro y hy
  simp [h y hy, h' y hy, add_mul, Finset.sum_add_distrib]

lemma Row.scale {p : Params X} {x : X} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (h : p.Row x q A) (c : ℂ) : p.Row x (C c * q) (c • A) := by
  intro y hy
  simp [h y hy, mul_assoc, Finset.mul_sum]

lemma row_linPol (p : Params X) (x : X.pts) (a : Fin X.g) :
    p.Row x (p.linPol a) (Pi.single a 1) := by
  intro y _
  rw [linPol_eval, map_sub, Pi.sub_apply]
  simp only [Pi.single_apply]
  simp
  rfl

lemma row_separates {p : Params X} {x : X} (hx : p.Reg x) (v : X.ι → ℂ)
    (h : ∀ q A, p.Row x q A → AV.dPol q 0 v = 0) : v = 0 := by
  apply hx.2
  · rw [mem_tangent_aff X.toPV hx.1]
    constructor
    · have hr : p.Row x (MvPolynomial.X X.den) 0 := by
        intro y hy
        simp [PVX.aff, hx.1, hy]
      simpa [dPol_X] using h _ _ hr
    · intro d f hf hv
      have hr : p.Row x (shiftPol (PVX.aff X.toPV x X.den) f) 0 := by
        intro y _
        rw [eval_shiftPol, sub_add_cancel, eval_aff_eq_zero X.toPV hf hv]
        simp
      simpa [dPol_shiftPol] using h _ _ hr
  · intro a
    simpa only [dPol_linPol, lin_apply] using h _ _ (p.row_linPol x a)

theorem nonempty_system {p : Params X} {x : X} (hx : p.Reg x) : Nonempty (p.ParamSys x) := by
  let s : Set ((X.ι → ℂ) →ₗ[ℂ] ℂ) :=
    {D | ∃ q A, p.Row x q A ∧ ∀ v, AV.dPol q 0 v = D v}
  have hs : Submodule.span ℂ s = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    exact hz (row_separates hx z fun q A hr => h (AV.dPol q 0) ⟨q,A,hr,fun _ => rfl⟩)
  have hall (D) : D ∈ s := by
    have hd : D ∈ Submodule.span ℂ s := hs.symm ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem D h => exact h
    | zero => exact ⟨0, 0, by simp [Row], by simp [dPol_zero]⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨q, A, hr, he⟩ := h₁
      obtain ⟨q', A', hr', he'⟩ := h₂
      exact ⟨_, _, hr.add hr', by simp [dPol_add, he, he']⟩
    | smul c _ _ h =>
      obtain ⟨q, A, hr, he⟩ := h
      exact ⟨_, _, hr.scale c, by simp [dPol_mul, dPol_C, he]⟩
  have each (i : X.ι) : ∃ q A, p.Row x q A ∧ ∀ v, AV.dPol q 0 v = v i :=
    hall (LinearMap.proj i)
  choose q A hr he using each
  exact ⟨⟨q, A, hx.1, he, hr⟩⟩

end Params

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.SystemUniq -/

/-!
# Uniqueness for implicit systems

A square polynomial system with identity Jacobian at the origin is injective on
tuples reducing to the origin, over any augmented local algebra. Factor differences
using a matrix reducing to the identity.
-/

section




variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R] [Aug R]
  {v w : ι → R}

lemma exists_divided_row [DecidableEq ι]
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (f : MvPolynomial ι ℂ) :
    ∃ L : ι → R,
      (∀ j, Aug.res (L j) = AV.dPol f 0 (Pi.single j 1)) ∧
      aeval v f - aeval w f = ∑ j, L j * (v j - w j) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [dPol_C], by simp⟩
  | add f g ihf ihg =>
    obtain ⟨L, hL, eL⟩ := ihf
    obtain ⟨M, hM, eM⟩ := ihg
    refine ⟨L+M, by simp [hL, hM, dPol_add], ?_⟩
    rw [map_add, map_add, add_sub_add_comm, eL, eM]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X f i ih =>
    obtain ⟨L, _, eL⟩ := ih
    refine ⟨fun j => v i * L j + if j = i then aeval w f else 0, ?_, ?_⟩
    · intro j
      have hf : Aug.res (aeval w f) = f.eval 0 := by
        rw [comp_aeval_apply, show (fun j => Aug.res (w j)) = 0 from funext hw]
        simp
      by_cases h : j = i
      · subst j
        simp [hv, hf, dPol_mul, dPol_X]
      · simp [h, hv, dPol_mul, dPol_X, Ne.symm h]
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← eL,
        map_mul, aeval_X]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

lemma implicit_unique
    (q : ι → MvPolynomial ι ℂ)
    (hjac : ∀ i z, AV.dPol (q i) 0 z = z i)
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (heq : ∀ i, aeval v (q i) = aeval w (q i)) :
    v = w := by
  classical
  choose L hL eL using fun i => exists_divided_row hv hw (q i)
  let M := Matrix.of L
  have hres : (Aug.res (R := R)).mapMatrix M = 1 := by
    ext i j
    change Aug.res (L i j) = _
    rw [hL, hjac, Matrix.one_apply, Pi.single_apply]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply Aug.unit
    rw [AlgHom.map_det, hres, Matrix.det_one]
    exact one_ne_zero
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  change (∑ j, L i j * (v j - w j)) = 0
  rw [← eL, heq, sub_self]


end

/-! ### OAI.NumberTheory.ShaAV.Smooth.SystemInf -/

/-!
# Infinitesimal solution and uniqueness

A square implicit system continues to hold on infinitesimal points, by the
transfer of regular identities to these points. Thus infinitesimal points in
a regular chart are uniquely determined by parameter values and base.
-/

section




variable {X : AV} {R T : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing T] [Algebra ℂ T] [Aug T]

/-- Vanishing on the affine chart in coordinates centered at `x`. -/
def Residual (X : AV) (x : X.pts) (f : MvPolynomial X.ι ℂ) : Prop :=
  ∀ y : X, X.coord y X.den ≠ 0 →
    f.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) = 0

lemma Residual.eval_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : Residual X x f)
    (hx : X.coord x X.den ≠ 0) : f.eval 0 = 0 := by
  simpa using hf x hx

lemma Residual.aeval_eq_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : Residual X x f)
    (ξ : Inf X.toPV R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun i => ξ.aff X.den i - algebraMap ℂ R (PVX.aff X.toPV x X.den i)) f = 0 := by
  have h : ξ.eval (fun y => (shiftPol (-(PVX.aff X.toPV x X.den)) f).eval (PVX.aff X.toPV y X.den)) = 0 :=
    ξ.eval_eq_zero ((PVX.eventually_ne_zero X.toPV (PVX.var_mem X.toPV _) hξ).mono fun y hy => by
      rw [eval_shiftPol, ← sub_eq_add_neg, hf y hy])
  rw [ξ.eval_poly_aff hξ, aeval_shiftPol] at h
  simpa only [Pi.neg_apply, map_neg, ← sub_eq_add_neg] using h

namespace Params

variable (p : Params X)

lemma eval_linPol_aff (y : X.pts) (a : Fin X.g) :
    (p.linPol a).eval (PVX.aff X.toPV y X.den) = p.eval y a := by
  rw [linPol_eval]
  rfl

lemma regAt_eval {x : X} (hx : X.coord x X.den ≠ 0) (a : Fin X.g) :
    X.RegAt x (fun y => p.eval y a) := by
  simp only [← p.eval_linPol_aff]
  exact Inf.regAt_eval_poly (fun i => PVX.regAt_div X.toPV (PVX.var_mem X.toPV i) (PVX.var_mem X.toPV X.den) hx) _

lemma eval_eval (ξ : Inf X.toPV R) (hξ : X.coord ξ.base X.den ≠ 0) (a : Fin X.g) :
    ξ.eval (fun y => p.eval y a) = p.evalInf ξ a := by
  simp only [← p.eval_linPol_aff, ξ.eval_poly_aff hξ]
  simp [evalInf, linPol]

lemma evalInf_map (ξ : Inf X.toPV R) (f : R →ₐ[ℂ] T) (a : Fin X.g) :
    p.evalInf (ξ.map f) a = f (p.evalInf ξ a) := by
  simp [evalInf, Inf.map_aff]

lemma res_evalInf (ξ : Inf X.toPV R) (a : Fin X.g) :
    Aug.res (p.evalInf ξ a) = p.eval ξ.base a := by
  simp [evalInf, Inf.res_aff, PVX.aff, eval]

lemma ParamSys.residual {p : Params X} {x : X} (S : p.ParamSys x) (i : X.ι) :
    Residual X x (S.q i - ∑ a, C (S.A i a) * p.linPol a) := by
  intro y hy
  simp only [map_sub, S.eqn i y hy, map_sum, map_mul, eval_C, linPol_eval, Pi.sub_apply]
  exact sub_self _

lemma ParamSys.eqn_inf {p : Params X} {x : X} (S : p.ParamSys x)
    (i : X.ι) (ξ : Inf X.toPV R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun j => ξ.aff X.den j - algebraMap ℂ R (PVX.aff X.toPV x X.den j)) (S.q i) =
      ∑ a, algebraMap ℂ R (S.A i a) * (p.evalInf ξ a - algebraMap ℂ R (p.eval x a)) := by
  have h := (S.residual i).aeval_eq_zero ξ hξ
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp [linPol, mul_sub, Finset.sum_sub_distrib, evalInf, eval_eq]

theorem ext_inf {ξ η : Inf X.toPV R} {x : X} (hx : p.Reg x)
    (hξ : ξ.base = x) (hη : η.base = x)
    (he : ∀ a, p.evalInf ξ a = p.evalInf η a) : ξ = η := by
  obtain ⟨S⟩ := nonempty_system hx
  have hnξ : X.coord ξ.base X.den ≠ 0 := hξ.symm ▸ hx.1
  have hnη : X.coord η.base X.den ≠ 0 := hη.symm ▸ hx.1
  apply ξ.ext_aff (hξ.trans hη.symm) hnξ
  rw [← sub_left_inj (a := (fun i => algebraMap ℂ R (PVX.aff X.toPV x X.den i)))]
  refine implicit_unique S.q S.jac (by simp [Inf.res_aff, hξ]) (by simp [Inf.res_aff, hη]) fun i => ?_
  refine (S.eqn_inf i ξ hnξ).trans (Eq.trans ?_ (S.eqn_inf i η hnη).symm)
  simp_rw [he]

theorem IsArc.eq_arc {p : Params X} {x : X.pts} {ξ : Arc X.toPV (Fin X.g)}
    (h : p.IsArc x ξ) (hx : p.Reg x) : ξ = p.arc x := by
  have hex : ∃ η, p.IsArc x η := ⟨ξ, h⟩
  rw [arc, dif_pos hex]
  exact p.ext_inf hx h.1 hex.choose_spec.1 fun a =>
    (h.2 a).trans (hex.choose_spec.2 a).symm

end Params

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Residual -/

/-!
# Differential closure of residual equations

A residual polynomial is one vanishing on shifted affine coordinates.
For each parameter direction, the square system gives a polynomial vector
field: the implicit derivative, multiplied by the square of the Jacobian
determinant. Residuals are stable under differentiation along this field.

Indeed wherever the determinant is nonzero, the parameters are regular,
so by AV.tangent dimension we can lift the direction to a AV.tangent vector. By
the system identity, this lift must equal the implicit derivative; it kills
residuals. Where the determinant is zero, our field vanishes.
-/

section




variable {X : AV} {x y : X}

lemma Residual.dPol_eq_zero {f : MvPolynomial X.ι ℂ} (hf : Residual X x f)
    (hy : X.coord y X.den ≠ 0) {v : X.ι → ℂ} (hv : v ∈ AV.tangent X.toPV y X.den) :
    AV.dPol f (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) v = 0 := by
  obtain ⟨ξ, hξ, hd⟩ := Inf.exists_dirsAff hy (fun _ : Unit => hv)
  let z i := ξ.aff X.den i - algebraMap ℂ (MultiDual Unit) (PVX.aff X.toPV x X.den i)
  have e₁ : (fun i => (z i).fst) = PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den := by
    funext i
    simp [z, TrivSqZeroExt.algebraMap_eq_inl, ξ.dual_fst_aff, hξ]
  have e₂ : (fun i => (z i).snd ()) = v := by
    simp only [z, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_inl, sub_zero]
    exact congrFun hd ()
  have h : aeval z f = 0 := hf.aeval_eq_zero ξ (by rwa [hξ])
  rw [← e₁, ← e₂, ← MultiDual.snd_aeval, h]
  rfl

namespace Params.ParamSys

variable {p : Params X} (S : p.ParamSys x)

/-- Jacobian matrix. -/
def J : Matrix X.ι X.ι (MvPolynomial X.ι ℂ) :=
  Matrix.of fun i j => pderiv j (S.q i)

lemma eval_J_mulVec (z v : X.ι → ℂ) (i : X.ι) :
    ((MvPolynomial.eval z).mapMatrix S.J).mulVec v i = AV.dPol (S.q i) z v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma eval_zero_J : (MvPolynomial.eval 0).mapMatrix S.J = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  funext i
  rw [S.eval_J_mulVec, S.jac]

lemma eval_zero_det : MvPolynomial.eval 0 S.J.det = 1 := by
  rw [RingHom.map_det, S.eval_zero_J, Matrix.det_one]

lemma jac_tangent (hy : X.coord y X.den ≠ 0)
    {v : X.ι → ℂ} (hv : v ∈ AV.tangent X.toPV y X.den) (i : X.ι) :
    ((MvPolynomial.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den)).mapMatrix S.J).mulVec v i =
      ∑ a, S.A i a * p.lin v a := by
  rw [S.eval_J_mulVec]
  simpa only [dPol_sub, sub_eq_zero, dPol_sum, dPol_mul, dPol_linPol,
    dPol_C, eval_C, mul_zero, add_zero] using (S.residual i).dPol_eq_zero hy hv

lemma reg_of_det (hy : X.coord y X.den ≠ 0)
    (hdet : MvPolynomial.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) S.J.det ≠ 0) :
    p.Reg y := by
  refine ⟨hy, fun v hv h => ?_⟩
  have he : p.lin v = 0 := funext h
  rw [RingHom.map_det] at hdet
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.mulVec_zero]
  funext i
  rw [S.jac_tangent hy hv, he]
  simp

lemma exists_tangentLift (hy : X.coord y X.den ≠ 0)
    (hdet : MvPolynomial.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) S.J.det ≠ 0)
    (a : Fin X.g) :
    ∃ v ∈ AV.tangent X.toPV y X.den, p.lin v = Pi.single a 1 ∧
      ∀ i, ((MvPolynomial.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den)).mapMatrix S.J).mulVec v i =
        S.A i a := by
  obtain ⟨v, hv, he⟩ := (p.reg_iff_exists hy (tangent_dimension X hy)).mp
    (S.reg_of_det hy hdet) (Pi.single a 1)
  exact ⟨v, hv, he, fun i => by
    rw [S.jac_tangent hy hv, he]
    simp [Pi.single_apply]⟩

lemma lin_A (a : Fin X.g) : p.lin (fun i => S.A i a) = Pi.single a 1 := by
  obtain ⟨v, _, he, hv⟩ := S.exists_tangentLift S.chart
    (by rw [sub_self, S.eval_zero_det]; exact one_ne_zero) a
  simp only [sub_self, S.eval_zero_J, Matrix.one_mulVec] at hv
  exact (congrArg p.lin (funext hv)).symm.trans he

/-- Differentiation along the determinant-cleared implicit vector field. -/
def D (a : Fin X.g) (f : MvPolynomial X.ι ℂ) : MvPolynomial X.ι ℂ :=
  S.J.det * ∑ j, (S.J.adjugate.mulVec fun i => C (S.A i a)) j * pderiv j f

lemma map_D {R : Type*} [CommRing R]
    (φ : MvPolynomial X.ι ℂ →+* R) (a : Fin X.g) (f : MvPolynomial X.ι ℂ)
    (v : X.ι → R) (hv : ∀ i, (φ.mapMatrix S.J).mulVec v i = φ (C (S.A i a))) :
    φ (S.D a f) = φ S.J.det ^ 2 * ∑ j, v j * φ (pderiv j f) := by
  have he (j : X.ι) :
      φ ((S.J.adjugate.mulVec fun i => C (S.A i a)) j) = φ S.J.det * v j := by
    rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      show φ ∘ (fun i => C (S.A i a)) = (φ.mapMatrix S.J).mulVec v from (funext hv).symm,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      RingHom.map_det]
    rfl
  simp only [D, map_mul, map_sum, he, mul_assoc, ← Finset.mul_sum, sq]

lemma residual_D (a : Fin X.g) {f : MvPolynomial X.ι ℂ} (hf : Residual X x f) :
    Residual X x (S.D a f) := by
  intro y hy
  by_cases h : MvPolynomial.eval (PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den) S.J.det = 0
  · rw [D, map_mul, h, zero_mul]
  · obtain ⟨v, hv, _, he⟩ := S.exists_tangentLift hy h a
    rw [S.map_D _ _ _ v (by simpa using he), ← dPol_apply,
      hf.dPol_eq_zero hy hv, mul_zero]

lemma A_injective {R : Type*} [CommRing R] (φ : ℂ →+* R) (u v : Fin X.g → R)
    (h : ∀ i, ∑ a, φ (S.A i a) * u a = ∑ a, φ (S.A i a) * v a) :
    u = v := by
  funext b
  have recover (w : Fin X.g → R) :
      ∑ i, φ (p.mat b i) * ∑ a, φ (S.A i a) * w a = w b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have he (a : Fin X.g) : ∑ i, p.mat b i * S.A i a = if b = a then 1 else 0 :=
      (congrFun (S.lin_A a) b).trans (Pi.single_apply ..)
    simp [he, apply_ite φ]
  rw [← recover u, ← recover v]
  simp_rw [h]

end Params.ParamSys

end

/-! ### OAI.NumberTheory.ShaAV.Smooth.ImplicitResidual -/

/-!
# Implicit solutions satisfy all residual equations

The implicit identities make parameter differentiation of substituted
polynomials correspond to the implicit vector fields on affine coordinates,
up to a unit factor. Applying this to the residual family yields vanishing
coefficient by coefficient in characteristic zero.
-/

section



section Chain

lemma derivation_aeval_poly {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]
    (d : Derivation ℂ R R) (f : MvPolynomial ι ℂ) (z : ι → R) :
    d (aeval z f) = ∑ j, d (z j) * aeval z (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => simp [hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hx : d (aeval (R := ℂ) z (X i)) = ∑ j, d (z j) * aeval (R := ℂ) z (pderiv j (X i)) := by
      simp [pderiv_X, Pi.single_apply, apply_ite (aeval (R := ℂ) z)]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hf, hx, map_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end Chain

open MvPowerSeries
open Finsupp (single degree)

/-- A family of positive-order series, closed under coordinate derivatives
up to multiplication, vanishes. -/
lemma family_eq_zero {σ : Type*} (P : MvPowerSeries σ ℂ → Prop)
    (hc : ∀ f, P f → constantCoeff f = 0)
    (hd : ∀ f, P f → ∀ i, ∃ g u, P g ∧ eulerPDeriv i f = u * g)
    (f) (hf : P f) : f = 0 := by
  classical
  ext d
  rw [map_zero]
  induction d using (measure degree).wf.induction generalizing f with
  | h d ih =>
    by_cases h : d = 0
    · subst d
      simpa using hc f hf
    obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr h
    have hle : single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    obtain ⟨e, rfl⟩ := exists_add_of_le hle
    obtain ⟨g, u, hg, he⟩ := hd f hf i
    have hz : coeff e (eulerPDeriv i f) = 0 := by
      rw [he, MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hlt : degree p.2 < degree (single i 1 + e) := by
        rw [map_add, Finsupp.degree_single, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add]
        omega
      rw [ih _ hlt g hg, mul_zero]
    rw [coeff_eulerPDeriv, add_comm e, mul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast Nat.succ_ne_zero (e i))

namespace Params.ParamSys


variable {X : AV} {p : Params X} {x : X}

/-- Formal solution of the square system. -/
structure Solution (S : p.ParamSys x) where
  z : X.ι → MvPowerSeries (Fin X.g) ℂ
  cc : ∀ i, Aug.res (z i) = 0
  solves : ∀ i, aeval z (S.q i) = ∑ a, MvPowerSeries.C (S.A i a) * MvPowerSeries.X a

namespace Solution
variable {S : p.ParamSys x} (t : S.Solution)

lemma res_aeval (f : MvPolynomial X.ι ℂ) :
    Aug.res (aeval t.z f) = f.eval 0 := by
  rw [MvPolynomial.comp_aeval_apply, show (fun i => Aug.res (t.z i)) = 0 from funext t.cc]
  simp

lemma unit_det : IsUnit (aeval t.z S.J.det) := by
  apply Aug.unit
  rw [t.res_aeval, S.eval_zero_det]
  exact one_ne_zero

lemma pderiv_aeval (f : MvPolynomial X.ι ℂ) (a : Fin X.g) :
    aeval t.z S.J.det ^ 2 * eulerPDeriv a (aeval t.z f) = aeval t.z (S.D a f) := by
  rw [derivation_aeval_poly]
  refine (S.map_D (aeval t.z).toRingHom a f (fun j => eulerPDeriv a (t.z j)) ?_).symm
  intro i
  have he : eulerPDeriv a (aeval t.z (S.q i)) = aeval t.z (MvPolynomial.C (S.A i a)) := by
    simp [t.solves, Derivation.leibniz, eulerPDeriv_X, eulerPDeriv_C, MvPowerSeries.algebraMap_apply]
  refine Eq.trans ?_ he
  rw [derivation_aeval_poly]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vanish {f : MvPolynomial X.ι ℂ} (hf : Residual X x f) : aeval t.z f = 0 := by
  refine family_eq_zero (fun w => ∃ g, Residual X x g ∧ aeval t.z g = w) ?_ ?_ _ ⟨f,hf,rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    change Aug.res _ = 0
    rw [t.res_aeval, hg.eval_zero S.chart]
  · rintro _ ⟨g,hg,rfl⟩ a
    refine ⟨_, Ring.inverse (aeval t.z S.J.det ^ 2), ⟨_, S.residual_D a hg, rfl⟩, ?_⟩
    rw [← t.pderiv_aeval, ← mul_assoc, Ring.inverse_mul_cancel _ (t.unit_det.pow 2), one_mul]

lemma z_den : t.z X.den = 0 := by
  rw [← MvPolynomial.aeval_X (R := ℂ) t.z]
  apply t.vanish
  intro y hy
  simp [PVX.aff, hy, S.chart]

theorem exists_arc (t : S.Solution) : ∃ ξ, p.IsArc x ξ := by
  let c := PVX.aff X.toPV x X.den
  let R := MvPowerSeries (Fin X.g) ℂ
  let u (i : X.ι) := t.z i + algebraMap ℂ R (c i)
  have hu : u X.den = 1 := by simp [u, t.z_den, c, PVX.aff, S.chart]
  have hr (i) : Aug.res (u i) = PVX.aff X.toPV x X.den i := by simp [u, t.cc, c, R]
  have hv {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval u f = 0 := by
    refine (aeval_shiftPol c f t.z).symm.trans (t.vanish ?_)
    intro y _
    rw [eval_shiftPol, show c = PVX.aff X.toPV x X.den from rfl, sub_add_cancel,
      eval_aff_eq_zero X.toPV hf h]
  obtain ⟨ξ,hξ,he⟩ := exists_inf_aff X.toPV x S.chart u hu hr hv
  have hz : (fun i => ξ.aff X.den i - algebraMap ℂ R (PVX.aff X.toPV x X.den i)) = t.z := by
    funext i
    rw [he]
    exact add_sub_cancel_right _ _
  have hparams : (fun a => p.evalInf ξ a - algebraMap ℂ R (p.eval x a)) =
      (fun a => MvPowerSeries.X a) := by
    apply S.A_injective (algebraMap ℂ R)
    intro i
    have hi := S.eqn_inf i ξ (by rw [hξ]; exact S.chart)
    have hq := t.solves i
    have hLHS : MvPolynomial.aeval (fun j => ξ.aff X.den j - algebraMap ℂ R (PVX.aff X.toPV x X.den j)) (S.q i) =
        ∑ a, MvPowerSeries.C (S.A i a) * MvPowerSeries.X a := by
      rw [hz]; exact hq
    have hsum : ∑ a, MvPowerSeries.C (S.A i a) * MvPowerSeries.X a =
        ∑ a, algebraMap ℂ R (S.A i a) * MvPowerSeries.X a := rfl
    exact hi.symm.trans (hLHS.trans hsum)
  exact ⟨ξ,hξ,fun a => sub_eq_iff_eq_add.mp (congrFun hparams a)⟩

end Solution
end Params.ParamSys

end

end Conjectures.Bsd.ShaAvSmoothV1
