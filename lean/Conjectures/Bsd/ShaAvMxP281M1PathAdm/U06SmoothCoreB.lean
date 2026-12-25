import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U06SmoothParams

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/VelocityArc.lean -/
/-!
# Parameter arc velocities

The affine velocities of an arc solving for the parameters map to the standard
basis by the parameter matrix. They are a tangent basis. In particular existence
of such an arc already implies regularity.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open MvPowerSeries
namespace PV.Inf

variable {X : PV} {σ : Type*} (ξ : X.Arc σ)

/-- Arc velocities in affine coordinates. -/
def velocityAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  coeff (Finsupp.single j 1) (ξ.aff i k)

lemma velocityAff_lead : ξ.velocityAff (X.lead ξ.base) = ξ.velocity := by
  funext j k
  simp [velocityAff, velocity]

lemma velocityAff_eq (i : X.ι) :
    ξ.velocityAff i = (ξ.map MultiDual.trunc).dirsAff i := by
  funext j k
  rw [dirsAff, map_aff]
  simp [velocityAff, MultiDual.trunc]

lemma velocityAff_mem_tangent {i : X.ι} (hi : X.coord ξ.base i ≠ 0) (j : σ) :
    ξ.velocityAff i j ∈ X.tangent ξ.base i := by
  rw [velocityAff_eq]
  exact (ξ.map MultiDual.trunc).dirsAff_mem_tangent hi j

lemma linearIndependent_velocity_iff [Fintype σ] {i : X.ι} (hi : X.coord ξ.base i ≠ 0) :
    LinearIndependent ℂ ξ.velocity ↔ LinearIndependent ℂ (ξ.velocityAff i) := by
  rw [velocityAff_eq, ← dirs_map_trunc]
  exact (ξ.map MultiDual.trunc).linearIndependent_dirs_iff hi

end PV.Inf
namespace AV
namespace Params

variable {X : AV} (p : X.Params)

lemma lin_velocityAff {σ : Type*} (ξ : X.Arc σ) (j : σ) (a : Fin X.g) :
    p.lin (ξ.velocityAff X.den j) a = coeff (Finsupp.single j 1) (p.evalInf ξ a) := by
  simp [lin_apply, PV.Inf.velocityAff, evalInf, MvPowerSeries.algebraMap_apply]

lemma lin_velocity {σ : Type*} (ξ : X.Arc σ) (hξ : ξ.base = 0) (j : σ) (a : Fin X.g) :
    p.lin (ξ.velocity j) a = coeff (Finsupp.single j 1) (p.evalInf ξ a) := by
  rw [← ξ.velocityAff_lead, hξ]
  exact p.lin_velocityAff ξ j a

variable {p} {x : X} {ξ : X.Arc (Fin X.g)}

lemma IsArc.lin_velocityAff (h : p.IsArc x ξ) (j : Fin X.g) :
    p.lin (ξ.velocityAff X.den j) = Pi.single j 1 := by
  funext a
  rw [Params.lin_velocityAff, h.2]
  have e : (Finsupp.single j 1 : Fin X.g →₀ ℕ) = Finsupp.single a 1 ↔ a = j := by
    constructor
    · intro he
      by_contra hne
      simpa [hne] using DFunLike.congr_fun he j
    · rintro rfl; rfl
  simp [coeff_X, coeff_C, Pi.single_apply, e]

lemma IsArc.linearIndependent_velocity (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) :
    LinearIndependent ℂ ξ.velocity := by
  rw [ξ.linearIndependent_velocity_iff (i := X.den) (by rwa [h.1])]
  apply LinearIndependent.of_comp p.lin
  convert (Pi.basisFun ℂ (Fin X.g)).linearIndependent using 1
  funext j
  simp [h.lin_velocityAff]

lemma IsArc.reg (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) : p.Reg x := by
  rw [p.reg_iff_exists hx (X.tangent_dimension hx)]
  intro z
  refine ⟨∑ j, z j • ξ.velocityAff X.den j, ?_, ?_⟩
  · rw [← h.1]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (ξ.velocityAff_mem_tangent (by rwa [h.1]) _)
  · funext a
    simp [h.lin_velocityAff, Finset.sum_apply, Pi.single_apply]

variable (p) [SmoothKit]

lemma isArc_arc (hx : p.Reg x) : p.IsArc x (p.arc x) :=
  ⟨p.arc_base x, p.evalInf_arc hx⟩

lemma linearIndependent_velocity_arc (hx : p.Reg x) :
    LinearIndependent ℂ (p.arc x).velocity :=
  (p.isArc_arc hx).linearIndependent_velocity hx.1

lemma linearIndependent_velocity_translate_arc (x z : X) (hx : p.Reg x) :
    LinearIndependent ℂ (X.lift z + p.arc x).velocity :=
  ((p.arc x).linearIndependent_velocity_translate z).mpr (p.linearIndependent_velocity_arc hx)

lemma linearIndependent_velocity_translate (x : X) :
    LinearIndependent ℂ (X.lift x + p.arc 0).velocity :=
  p.linearIndependent_velocity_translate_arc 0 x p.reg_zero

end Params

theorem exists_regular_arc [SmoothKit] (X : AV) (x : X) :
    ∃ ξ : X.Arc (Fin X.g), ξ.base = x ∧ LinearIndependent ℂ ξ.velocity := by
  obtain ⟨p⟩ := X.params_nonempty
  exact ⟨_, by simp, p.linearIndependent_velocity_translate x⟩

end AV
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/SmoothSys.lean -/
/-!
# Polynomial systems for implicit coordinates

When linear parameters separate tangent vectors at a point, one can combine
equations and parameters to get a square system with identity Jacobian at the
point. We put its source at the origin using shifted affine coordinates.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

section
open MvPolynomial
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
    dPol (shiftPol c f) z v = dPol f (z + c) v := by
  induction f using MvPolynomial.induction_on with
  | C => rw [shiftPol_C, dPol_C, dPol_C]
  | add f g hf hg => rw [map_add, dPol_add, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, dPol_mul, eval_shiftPol, eval_shiftPol, hf, shiftPol_X, dPol_add,
      dPol_X, dPol_C, add_zero, dPol_mul, dPol_X]

lemma dPol_sum [Fintype ι] {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℂ)
    (z v : ι → ℂ) :
    dPol (∑ a ∈ s, f a) z v = ∑ a ∈ s, dPol (f a) z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPol_zero]
  | @insert a s ha hs => rw [Finset.sum_insert ha, Finset.sum_insert ha, dPol_add, hs]

lemma dPol_zero_single [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι ℂ) (j : ι) :
    dPol f 0 (Pi.single j 1) = f.coeff (Finsupp.single j 1) := by
  simp [dPol_apply, Pi.single_apply, eval_zero]
  change AddMonoidAlgebra.coeff _ 0 = _
  rw [coeff_pderiv]
  simp

end

namespace AV.Params
variable {X : AV}
open MvPolynomial

/-- Square equations for implicit solution in identity chart coordinates,
shifted by `x`. -/
structure SmoothSys (p : X.Params) (x : X) where
  q : X.ι → MvPolynomial X.ι ℂ
  A : X.ι → Fin X.g → ℂ
  chart : X.coord x X.den ≠ 0
  jac : ∀ i v, dPol (q i) 0 v = v i
  eqn : ∀ i y, X.coord y X.den ≠ 0 →
    (q i).eval (X.aff y X.den - X.aff x X.den) =
      ∑ a, A i a * (p.eval y a - p.eval x a)

namespace SmoothSys
variable {p : X.Params} {x : X} (S : p.SmoothSys x)

lemma eval_zero (i : X.ι) : (S.q i).eval 0 = 0 := by simpa using S.eqn i x S.chart

lemma coeff_linear (i j : X.ι) :
    (S.q i).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  rw [← dPol_zero_single, S.jac, Pi.single_apply]

end SmoothSys

lemma eval_eq (p : X.Params) (x : X) (a : Fin X.g) :
    p.eval x a = ∑ j, p.mat a j * X.aff x X.den j := rfl

def linPol (p : X.Params) (a : Fin X.g) : MvPolynomial X.ι ℂ :=
  ∑ j, C (p.mat a j) * MvPolynomial.X j

lemma linPol_eval (p : X.Params) (a : Fin X.g) (z : X.ι → ℂ) :
    (p.linPol a).eval z = p.lin z a := by
  simp [linPol, lin_apply]

lemma dPol_linPol (p : X.Params) (a : Fin X.g) (z v : X.ι → ℂ) :
    dPol (p.linPol a) z v = p.lin v a := by
  simp [linPol, lin_apply, dPol_sum, dPol_mul, dPol_X, dPol_C]

/-- Equation-compatible row, ignoring derivative constraint. -/
def Row (p : X.Params) (x : X) (q : MvPolynomial X.ι ℂ) (A : Fin X.g → ℂ) : Prop :=
  ∀ y, X.coord y X.den ≠ 0 →
    q.eval (X.aff y X.den - X.aff x X.den) =
      ∑ a, A a * (p.eval y a - p.eval x a)

lemma Row.add {p : X.Params} {x : X} {q q' : MvPolynomial X.ι ℂ} {A A' : Fin X.g → ℂ}
    (h : p.Row x q A) (h' : p.Row x q' A') : p.Row x (q+q') (A+A') := by
  intro y hy
  simp [h y hy, h' y hy, add_mul, Finset.sum_add_distrib]

lemma Row.scale {p : X.Params} {x : X} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (h : p.Row x q A) (c : ℂ) : p.Row x (C c * q) (c • A) := by
  intro y hy
  simp [h y hy, mul_assoc, Finset.mul_sum]

lemma row_linPol (p : X.Params) (x : X) (a : Fin X.g) :
    p.Row x (p.linPol a) (Pi.single a 1) := by
  intro y _
  rw [linPol_eval, map_sub, Pi.sub_apply]
  simp only [Pi.single_apply]
  simp
  rfl

lemma row_separates {p : X.Params} {x : X} (hx : p.Reg x) (v : X.ι → ℂ)
    (h : ∀ q A, p.Row x q A → dPol q 0 v = 0) : v = 0 := by
  apply hx.2
  · rw [X.mem_tangent_aff hx.1]
    constructor
    · have hr : p.Row x (MvPolynomial.X X.den) 0 := by
        intro y hy
        simp [PVX.aff, hx.1, hy]
      simpa [dPol_X] using h _ _ hr
    · intro d f hf hv
      have hr : p.Row x (shiftPol (X.aff x X.den) f) 0 := by
        intro y _
        rw [eval_shiftPol, sub_add_cancel, X.eval_aff_eq_zero hf hv]
        simp
      simpa [dPol_shiftPol] using h _ _ hr
  · intro a
    simpa only [dPol_linPol, lin_apply] using h _ _ (p.row_linPol x a)

theorem nonempty_system {p : X.Params} {x : X} (hx : p.Reg x) : Nonempty (p.SmoothSys x) := by
  let s : Set ((X.ι → ℂ) →ₗ[ℂ] ℂ) :=
    {D | ∃ q A, p.Row x q A ∧ ∀ v, dPol q 0 v = D v}
  have hs : Submodule.span ℂ s = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    exact hz (row_separates hx z fun q A hr => h (dPol q 0) ⟨q,A,hr,fun _ => rfl⟩)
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
  have each (i : X.ι) : ∃ q A, p.Row x q A ∧ ∀ v, dPol q 0 v = v i :=
    hall (LinearMap.proj i)
  choose q A hr he using each
  exact ⟨⟨q, A, hx.1, he, hr⟩⟩

end AV.Params
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/SystemUniq.lean -/
/-!
# Uniqueness for implicit systems

A square polynomial system with identity Jacobian at the origin is injective on
tuples reducing to the origin, over any augmented local algebra. Factor differences
using a matrix reducing to the identity.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R] [Aug R]
  {v w : ι → R}

lemma exists_divided_row [DecidableEq ι]
    (hv : ∀ i, Aug.res (v i) = 0) (hw : ∀ i, Aug.res (w i) = 0)
    (f : MvPolynomial ι ℂ) :
    ∃ L : ι → R,
      (∀ j, Aug.res (L j) = dPol f 0 (Pi.single j 1)) ∧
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
    (hjac : ∀ i z, dPol (q i) 0 z = z i)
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

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/SystemInf.lean -/
/-!
# Infinitesimal solution and uniqueness

A square implicit system continues to hold on infinitesimal points, by the
transfer of regular identities to these points. Thus infinitesimal points in
a regular chart are uniquely determined by parameter values and base.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

open MvPolynomial

variable {X : AV} {R T : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing T] [Algebra ℂ T] [Aug T]

/-- Vanishing on the affine chart in coordinates centered at `x`. -/
def Residual (X : AV) (x : X) (f : MvPolynomial X.ι ℂ) : Prop :=
  ∀ y : X, X.coord y X.den ≠ 0 →
    f.eval (X.aff y X.den - X.aff x X.den) = 0

lemma Residual.eval_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f)
    (hx : X.coord x X.den ≠ 0) : f.eval 0 = 0 := by
  simpa using hf x hx

lemma Residual.aeval_eq_zero {x : X} {f : MvPolynomial X.ι ℂ} (hf : X.Residual x f)
    (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun i => ξ.aff X.den i - algebraMap ℂ R (X.aff x X.den i)) f = 0 := by
  have h : ξ.eval (fun y => (shiftPol (-(X.aff x X.den)) f).eval (X.aff y X.den)) = 0 :=
    ξ.eval_eq_zero ((X.eventually_ne_zero (X.var_mem _) hξ).mono fun y hy => by
      rw [eval_shiftPol, ← sub_eq_add_neg, hf y hy])
  rw [ξ.eval_poly_aff hξ, aeval_shiftPol] at h
  simpa only [Pi.neg_apply, map_neg, ← sub_eq_add_neg] using h

namespace Params

variable (p : X.Params)

lemma eval_linPol_aff (y : X) (a : Fin X.g) :
    (p.linPol a).eval (X.aff y X.den) = p.eval y a := by
  rw [linPol_eval]
  rfl

lemma regAt_eval {x : X} (hx : X.coord x X.den ≠ 0) (a : Fin X.g) :
    X.RegAt x (fun y => p.eval y a) := by
  simp only [← p.eval_linPol_aff]
  exact PV.Inf.regAt_eval_poly (fun i => X.regAt_aff hx i) _

lemma eval_eval (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) (a : Fin X.g) :
    ξ.eval (fun y => p.eval y a) = p.evalInf ξ a := by
  simp only [← p.eval_linPol_aff, ξ.eval_poly_aff hξ]
  simp [evalInf, linPol]

lemma evalInf_map (ξ : X.Inf R) (f : R →ₐ[ℂ] T) (a : Fin X.g) :
    p.evalInf (ξ.map f) a = f (p.evalInf ξ a) := by
  simp [evalInf]

lemma res_evalInf (ξ : X.Inf R) (a : Fin X.g) :
    Aug.res (p.evalInf ξ a) = p.eval ξ.base a := by
  simp [evalInf, eval_eq]

lemma SmoothSys.residual {p : X.Params} {x : X} (S : p.SmoothSys x) (i : X.ι) :
    X.Residual x (S.q i - ∑ a, C (S.A i a) * p.linPol a) := by
  intro y hy
  simp only [map_sub, S.eqn i y hy, map_sum, map_mul, eval_C, linPol_eval, Pi.sub_apply]
  exact sub_self _

lemma SmoothSys.eqn_inf {p : X.Params} {x : X} (S : p.SmoothSys x)
    (i : X.ι) (ξ : X.Inf R) (hξ : X.coord ξ.base X.den ≠ 0) :
    aeval (fun j => ξ.aff X.den j - algebraMap ℂ R (X.aff x X.den j)) (S.q i) =
      ∑ a, algebraMap ℂ R (S.A i a) * (p.evalInf ξ a - algebraMap ℂ R (p.eval x a)) := by
  have h := (S.residual i).aeval_eq_zero ξ hξ
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp [linPol, mul_sub, Finset.sum_sub_distrib, evalInf, eval_eq]

theorem ext_inf {ξ η : X.Inf R} {x : X} (hx : p.Reg x)
    (hξ : ξ.base = x) (hη : η.base = x)
    (he : ∀ a, p.evalInf ξ a = p.evalInf η a) : ξ = η := by
  obtain ⟨S⟩ := nonempty_system hx
  have hnξ : X.coord ξ.base X.den ≠ 0 := hξ.symm ▸ hx.1
  have hnη : X.coord η.base X.den ≠ 0 := hη.symm ▸ hx.1
  apply ξ.ext_aff (hξ.trans hη.symm) hnξ
  rw [← sub_left_inj (a := (fun i => algebraMap ℂ R (X.aff x X.den i)))]
  refine implicit_unique S.q S.jac (by simp [hξ]) (by simp [hη]) fun i => ?_
  refine (S.eqn_inf i ξ hnξ).trans (Eq.trans ?_ (S.eqn_inf i η hnη).symm)
  simp_rw [he]

theorem IsArc.eq_arc {p : X.Params} {x : X} {ξ : X.Arc (Fin X.g)}
    (h : p.IsArc x ξ) (hx : p.Reg x) : ξ = p.arc x := by
  have hex : ∃ η, p.IsArc x η := ⟨ξ, h⟩
  rw [arc, dif_pos hex]
  exact p.ext_inf hx h.1 hex.choose_spec.1 fun a =>
    (h.2 a).trans (hex.choose_spec.2 a).symm

end Params
end Conjectures.Bsd.ShaAvCoarseV1.SAV.AV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/SystemArith.lean -/
/-!
# Field of definition of implicit systems

The linear choice of a square system may be made over any field of definition of
the data. Choose sparsest solutions, which are unique with given support.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open OAI.NumberTheory.ShaFiniteness

section

private lemma exists_stable_affine
    {α ι : Type*} (val : α → ι → ℂ) (P : α → Prop)
    (hfin : ∀ x, (Function.support (val x)).Finite)
    (hex : ∃ x, P x)
    (haff : ∀ x y, P x → P y → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ i, val z i = t * val x i + (1-t) * val y i) :
    ∃ x, P x ∧ ∀ (g : AutC),
      (∃ y, P y ∧ ∀ i, val y i = g (val x i)) →
      ∀ i, g (val x i) = val x i := by
  let size (x : α) := (Function.support (val x)).ncard
  obtain ⟨x, hx, hmin⟩ := (measure size).wf.has_min {x | P x} hex
  refine ⟨x, hx, ?_⟩
  rintro g ⟨y, hy, he⟩ i
  rw [← he]
  by_contra hne
  have hd : val y i - val x i ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z, hz, hz'⟩ := haff x y hx hy (val y i / (val y i - val x i))
  have hz0 : val z i = 0 := by
    rw [hz']
    field_simp
    ring
  have hxi : i ∈ Function.support (val x) := by
    intro h
    exact hne (by rw [he, h, map_zero])
  apply hmin z hz
  change size z < size x
  refine Set.ncard_lt_ncard ⟨?_, fun h => h hxi hz0⟩ (hfin x)
  intro j hj h
  exact hj (by rw [hz', he j, h, map_zero, mul_zero, mul_zero, add_zero])

open MvPolynomial

lemma eval_map_conj {ι : Type*} (f : MvPolynomial ι ℂ) (g : AutC) (z : ι → ℂ) :
    eval (g ∘ z) (map g.toRingHom f) = g (eval z f) := by
  rw [eval_map]
  exact (eval₂_comp g.toRingHom z f).symm

lemma dPol_map_conj {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ) (g : AutC)
    (z v : ι → ℂ) :
    dPol (map g.toRingHom f) (g ∘ z) (g ∘ v) = g (dPol f z v) := by
  rw [dPol_apply, dPol_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_map, eval_map_conj, map_mul]
  rfl

end

namespace AV.Params
variable {X : AV}
open MvPolynomial

/-- The parameter matrix is fixed by a field automorphism. -/
def Stable (p : X.Params) (g : AutC) : Prop :=
  ∀ a j, g (p.mat a j) = p.mat a j

lemma Defined.stable {p : X.Params} {F : Amb} {g : AutC}
    (hp : p.Defined F) (hg : Fixes g F) : p.Stable g :=
  fun a j => hg _ (hp a j)

lemma Stable.eval_act {p : X.Params} {g : AutC} (hp : p.Stable g)
    (hX : X.Stable g) (y : X) (a : Fin X.g) :
    p.eval (X.act g y) a = g (p.eval y a) := by
  simp [Params.eval, hX.coord_act, hp _ _]

private lemma Row.act {p : X.Params} {x : X} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (hr : p.Row x q A)
    (g : AutC) (hX : X.Stable g) (hp : p.Stable g) (hx : X.act g x = x) :
    p.Row x (map g.toRingHom q) (g ∘ A) := by
  intro y hy
  obtain ⟨z, rfl⟩ := hX.surjective y
  rw [hX.coord_act] at hy
  have hz : X.coord z X.den ≠ 0 := fun h => hy (by rw [h, map_zero])
  rw [← hx]
  have hdiff :
      X.aff (X.act g z) X.den - X.aff (X.act g x) X.den =
      g ∘ (X.aff z X.den - X.aff x X.den) := by
    funext j
    simp [PVX.aff, hX.coord_act]
  rw [hdiff, eval_map_conj, hr z hz]
  simp [hp.eval_act hX]

namespace SmoothSys

variable {p : X.Params} {x : X}

/-- Coefficients lying in the given subfield. -/
structure Defined (S : p.SmoothSys x) (F : Amb) : Prop where
  coeff (i d) : (S.q i).coeff d ∈ F
  mat (i a) : S.A i a ∈ F

end SmoothSys

private lemma exists_stable_row {p : X.Params} {x : X} (hx : p.Reg x) (i : X.ι) :
    ∃ q A, p.Row x q A ∧ (∀ v, dPol q 0 v = v i) ∧
      ∀ g : AutC, X.Stable g → p.Stable g → X.act g x = x →
        (∀ d, g (q.coeff d) = q.coeff d) ∧ (∀ a, g (A a) = A a) := by
  let P (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) : Prop :=
    p.Row x r.1 r.2 ∧ ∀ v, dPol r.1 0 v = v i
  let val (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) :=
    Sum.elim (fun d => r.1.coeff d) r.2
  have hfin (r) : (Function.support (val r)).Finite := by
    refine ((r.1.support.finite_toSet.image Sum.inl).union
      (Set.finite_range Sum.inr)).subset ?_
    rintro (d | a) h
    · exact Or.inl ⟨d, MvPolynomial.mem_support_iff.mpr h, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have hex : ∃ r, P r := by
    obtain ⟨S⟩ := nonempty_system hx
    exact ⟨(S.q i, S.A i), S.eqn i, S.jac i⟩
  have haff : ∀ r s, P r → P s → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ j, val z j = t * val r j + (1-t) * val s j := by
    rintro ⟨q,A⟩ ⟨u,B⟩ ⟨hr,hd⟩ ⟨hr',hd'⟩ t
    refine ⟨(C t * q + C (1-t) * u, t • A + (1-t) • B),
      ⟨(hr.scale t).add (hr'.scale _), ?_⟩, ?_⟩
    · intro v
      dsimp at hd hd' ⊢
      rw [dPol_add, dPol_mul, dPol_mul, dPol_C, dPol_C, eval_C, eval_C, hd, hd']
      ring
    · rintro (d | a)
      · exact (MvPolynomial.coeff_add _ _ _).trans (by rw [coeff_C_mul, coeff_C_mul]; rfl)
      · rfl
  obtain ⟨⟨q,A⟩, ⟨hr,hd⟩, h⟩ := exists_stable_affine val P hfin hex haff
  refine ⟨q,A,hr,hd,fun g hX hp h0 => ?_⟩
  have hg : ∃ y, P y ∧ ∀ j, val y j = g (val (q,A) j) := by
    refine ⟨(map g.toRingHom q, g ∘ A), ⟨hr.act g hX hp h0, ?_⟩, ?_⟩
    · intro v
      let w := g.symm ∘ v
      have hw : g ∘ w = v := by funext; simp [w]
      have hz : g ∘ (0 : X.ι → ℂ) = 0 := by funext; simp
      rw [← hw, ← hz, dPol_map_conj, hd]
      rfl
    · rintro (d | a)
      · exact coeff_map _ _ _
      · rfl
  exact ⟨fun d => h g hg (.inl d), fun a => h g hg (.inr a)⟩

theorem exists_defined_system {p : X.Params} {x : X} (hx : p.Reg x) :
    ∃ S : p.SmoothSys x, ∀ F : Amb, X.Defined F → p.Defined F → X.Rat F x → S.Defined F := by
  choose q A hr hd h using exists_stable_row hx
  refine ⟨⟨q,A,hx.1,hd,hr⟩, fun F hX hp h0 => ⟨fun i d => ?_, fun i a => ?_⟩⟩
  · exact Gal.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (hp.stable hg) (X.toPV.coord_injective (funext fun i => by rw [(hX hg).toStable.coord_act, hg _ (h0 i)]))).1 d
  · exact Gal.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (hp.stable hg) (X.toPV.coord_injective (funext fun i => by rw [(hX hg).toStable.coord_act, hg _ (h0 i)]))).2 a

/-- A system respecting all fields of definition. -/
def system (p : X.Params) {x : X} (hx : p.Reg x) : p.SmoothSys x :=
  (exists_defined_system hx).choose

lemma system_defined (p : X.Params) {x : X} (hx : p.Reg x)
    {F : Amb} (hX : X.Defined F) (hp : p.Defined F) (h0 : X.Rat F x) :
    (p.system hx).Defined F :=
  (exists_defined_system hx).choose_spec F hX hp h0

end AV.Params
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/Arith.lean -/
/-!
# Conjugation of parameter arcs
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {p : X.Params} {g : AutC} {K : Amb} {x : X}

lemma Stable.evalInf_act {σ : Type*} (hp : p.Stable g) (hX : X.Stable g)
    (ξ : X.Arc σ) (a : Fin X.g) :
    p.evalInf (ξ.act g) a =
      MvPowerSeries.map (g : ℂ →+* ℂ) (p.evalInf ξ a) := by
  simp only [evalInf, map_sum, map_mul, PV.Inf.map_series_algebraMap, hp _ _,
    ξ.act_aff hX.toStable]

lemma IsArc.act {ξ : X.Arc (Fin X.g)} (h : p.IsArc x ξ) (hX : X.Stable g)
    (hp : p.Stable g) :
    p.IsArc (X.act g x) (ξ.act g) := by
  refine ⟨by rw [ξ.act_base hX.toStable, h.1], fun a => ?_⟩
  rw [hp.evalInf_act hX, h.2, hp.eval_act hX]
  simp

lemma Defined.eval_mem (hp : p.Defined K) (hx : X.Rat K x) (a : Fin X.g) :
    p.eval x a ∈ K :=
  K.sum_mem fun j _ => K.mul_mem (hp a j) (K.div_mem (hx j) (hx _))

lemma Defined.evalInf_mem {σ : Type*} {ξ : X.Arc σ} (hp : p.Defined K)
    (hξ : ξ.Rat K) (a : Fin X.g) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (p.evalInf ξ a) ∈ K := by
  simp [evalInf, MvPowerSeries.algebraMap_apply]
  exact K.sum_mem fun j _ => K.mul_mem (hp a j) (hξ.aff _ j d)

variable [SmoothKit]

lemma Reg.act (hx : p.Reg x) (hX : X.Stable g) (hp : p.Stable g) :
    p.Reg (X.act g x) := by
  apply ((p.isArc_arc hx).act hX hp).reg
  rw [hX.coord_act]
  exact (map_ne_zero g).mpr hx.1

lemma Stable.act_arc (hp : p.Stable g) (hX : X.Stable g) (hx : p.Reg x) :
    (p.arc x).act g = p.arc (X.act g x) :=
  ((p.isArc_arc hx).act hX hp).eq_arc (hx.act hX hp)

lemma Defined.rat_arc (hp : p.Defined K) (hX : X.Defined K) (hx : X.Rat K x)
    (hr : p.Reg x) :
    (p.arc x).Rat K := by
  rw [PV.Inf.rat_iff (fun _ hg => (hX hg).toStable)]
  intro g hg
  have hxa : X.toPV.act g x = x := X.toPV.coord_injective (funext fun i => by rw [(hX hg).toStable.coord_act, hg _ (hx i)])
  rw [(hp.stable hg).act_arc (hX hg) hr, hxa]

lemma Defined.rat_arc_zero (hp : p.Defined K) (hX : X.Defined K) :
    (p.arc 0).Rat K :=
  hp.rat_arc hX (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) p.reg_zero

end Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params
end
end
