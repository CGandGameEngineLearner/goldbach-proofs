import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U05InfActB
import Conjectures.Bsd.ClosureShaAvBgKitsV1.S03Smooth
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.TrivSqZeroExt.Basic

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! Reuses `MvPowerSeries.{euler, eulerPDeriv, ...}` from `ClosureShaAvBgKitsV1.S03Smooth`. -/


namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
noncomputable abbrev dPol {σ : Type*} [Fintype σ] := @Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.dPol σ _
lemma dPol_apply {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    dPol f z v = ∑ i, v i * MvPolynomial.eval z (MvPolynomial.pderiv i f) := rfl
namespace PV
abbrev tangent (X : PV) (x : X.pts) (i : X.ι) : Submodule ℂ (X.ι → ℂ) :=
  Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i
lemma mem_tangent (X : PV) {x : X.pts} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔ v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
      f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0 := Iff.rfl
end PV
end Conjectures.Bsd.ShaAvCoarseV1.SAV

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/DPol.lean -/
/-!
# Differential identities and finite tangent tests
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

section
open MvPolynomial
variable {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) (z v : σ → ℂ)

lemma dPol_zero : dPol 0 z v = 0 := by
  simp [dPol_apply]

lemma dPol_C (c : ℂ) : dPol (C c) z v = 0 := by
  simp [dPol_apply]

lemma dPol_X (i : σ) : dPol (X i) z v = v i := by
  classical
  simp only [dPol_apply, pderiv_X, Pi.single_apply, apply_ite (eval z), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma dPol_add : dPol (f + g) z v = dPol f z v + dPol g z v := by
  simp [dPol_apply, mul_add, Finset.sum_add_distrib]

lemma dPol_sub : dPol (f - g) z v = dPol f z v - dPol g z v := by
  simp [dPol_apply, mul_sub, Finset.sum_sub_distrib]

lemma dPol_mul : dPol (f * g) z v = f.eval z * dPol g z v + g.eval z * dPol f z v := by
  simp only [dPol_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]
  ac_rfl

lemma dPol_smul_point {f : MvPolynomial σ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (c : ℂ) :
    dPol f (c • z) v = c ^ (d-1) * dPol f z v := by
  rw [dPol_apply, dPol_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.pderiv.eval_smul, mul_left_comm]

lemma dPol_vanish_of_mem_span {s : Set (MvPolynomial σ ℂ)}
    (hs : ∀ p ∈ s, p.eval z = 0 ∧ dPol p z v = 0) (hf : f ∈ Ideal.span s) :
    f.eval z = 0 ∧ dPol f z v = 0 := by
  induction hf using Submodule.span_induction with
  | mem p hp => exact hs p hp
  | zero => simp [dPol_zero]
  | add _ _ _ _ hp hq => simp [hp, hq, dPol_add]
  | smul a p _ hp => simp [smul_eq_mul, hp, dPol_mul]

end

namespace PV

/-- A generating set of homogeneous equations suffices to test tangent vectors. -/
lemma mem_tangent_of_generators (X : PV) {s : Set (MvPolynomial X.ι ℂ)}
    (hs : Ideal.span s = X.I)
    (hh : ∀ p ∈ s, ∃ d, p.IsHomogeneous d)
    {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔ v i = 0 ∧ ∀ p ∈ s, dPol p (X.coord x) v = 0 := by
  have hz (p) (hp : p ∈ s) (y : X) : p.eval (X.coord y) = 0 := by
    have h : p ∈ X.I := hs ▸ Ideal.subset_span hp
    simp only [PV.I, Ideal.mem_iInf, RingHom.mem_ker] at h
    simpa using h y 1
  rw [X.mem_tangent, and_congr_right_iff]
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
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/Affine.lean -/
/-!
# Tangent vectors and chart normalization
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
variable (X : PV)

lemma aff_eq_smul_coord (x : X) (i : X.ι) :
    PVX.aff X x i = (X.coord x i)⁻¹ • X.coord x := by
  funext j
  simp [PVX.aff, div_eq_inv_mul]

lemma eval_aff_eq_zero {d : ℕ} {f : MvPolynomial X.ι ℂ}
    (hf : f.IsHomogeneous d) (hv : ∀ y, f.eval (X.coord y) = 0) (x : X) (i : X.ι) :
    f.eval (PVX.aff X x i) = 0 := by
  rw [aff_eq_smul_coord X, hf.eval_smul, hv, mul_zero]

lemma mem_tangent_aff {x : X} {i : X.ι} (hx : X.coord x i ≠ 0) {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (PVX.aff X x i) v = 0 := by
  rw [X.mem_tangent, aff_eq_smul_coord X]
  refine and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun f =>
    forall_congr' fun hf => forall_congr' fun _ => ?_)
  rw [dPol_smul_point _ _ hf,
    mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hx))]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/MultiDual.lean -/
/-!
# Multi-dual numbers

For a set `σ`, use the square-zero algebra on `σ` infinitesimal directions. First-order
truncation of series defines an algebra map into this ring.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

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
open MvPolynomial

lemma fst_aeval (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) :
    (aeval z f).fst = eval (fun i => (z i).fst) f := by
  rw [← res_eq, comp_aeval_apply]
  simp [res_eq]

lemma snd_aeval [Fintype ι] (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) (j : σ) :
    (aeval z f).snd j = dPol f (fun i => (z i).fst) (fun i => (z i).snd j) := by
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
  toFun f := TrivSqZeroExt.inl (constantCoeff f) + TrivSqZeroExt.inr (fun j => coeff (Finsupp.single j 1) f)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · simp
    · funext j; simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · funext j; simp
  map_one' := by
    classical
    apply TrivSqZeroExt.ext
    · simp
    · funext j; simp [coeff_one]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul]
    · funext j
      rw [snd_mul_apply]
      simp [coeff_linear_mul f g j]
  commutes' c := by
    classical
    ext <;> simp [algebraMap_eq_inl, MvPowerSeries.algebraMap_apply, coeff_C]

end
end MultiDual
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/Velocity.lean -/
/-!
# Velocities

The velocity vectors of an arc come from the associated multi-dual point.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
variable {X : PV} {σ : Type*}

open MvPolynomial

/-- Direction vectors of a multi-dual point. -/
def dirs (p : X.Inf (MultiDual σ)) (j : σ) (i : X.ι) : ℂ :=
  (p.coord i).snd j

lemma dual_fst_coord (p : X.Inf (MultiDual σ)) (i : X.ι) :
    (p.coord i).fst = X.coord p.base i :=
  p.reduce i

lemma dPol_dirs (p : X.Inf (MultiDual σ)) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord p.base) (p.dirs j) = (aeval p.coord f).snd j := by
  rw [MultiDual.snd_aeval]
  simp_rw [dual_fst_coord]
  rfl

lemma dirs_mem_tangent (p : X.Inf (MultiDual σ)) (j : σ) :
    p.dirs j ∈ X.tangent p.base (X.lead p.base) := by
  rw [X.mem_tangent]
  refine ⟨by simp [dirs, Inf.norm], fun d f hf hv => ?_⟩
  rw [dPol_dirs, p.vanish hf hv]
  simp

/-- Linear coefficients of an arc. -/
def velocity (ξ : X.Arc σ) (j : σ) (i : X.ι) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single j 1) (ξ.coord i)

lemma dirs_map_trunc (ξ : X.Arc σ) :
    (ξ.map MultiDual.trunc).dirs = ξ.velocity := by
  funext j i; simp [dirs, velocity, MultiDual.trunc]

lemma dPol_velocity (ξ : X.Arc σ) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord ξ.base) (ξ.velocity j) =
      MvPowerSeries.coeff (Finsupp.single j 1) (aeval ξ.coord f) := by
  have h := (ξ.map MultiDual.trunc).dPol_dirs j f
  rw [dirs_map_trunc ξ, map_base] at h
  have hcoord : (ξ.map MultiDual.trunc).coord = fun i => MultiDual.trunc (ξ.coord i) := rfl
  rw [hcoord, ← comp_aeval_apply] at h
  change _ = (MultiDual.trunc (aeval ξ.coord f)).snd j at h
  exact h.trans (by simp only [MultiDual.trunc, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, Pi.add_apply, Pi.zero_apply, zero_add])

lemma velocity_mem_tangent (ξ : X.Arc σ) (j : σ) :
    ξ.velocity j ∈ X.tangent ξ.base (X.lead ξ.base) := by
  rw [← dirs_map_trunc ξ]
  exact (ξ.map MultiDual.trunc).dirs_mem_tangent j

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/VelocityGroup.lean -/
/-!
# Addition of velocities at the identity

Linearity follows just by functoriality over multi-dual numbers: place each of
two summands in different infinitesimal directions, then project onto each
direction or take their sum.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X : AV} {σ τ υ : Type*}

/-- Apply a linear map to the space of infinitesimal directions. -/
def dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) : X.Inf (MultiDual τ) :=
  p.map (TrivSqZeroExt.map f)

lemma snd_coord_dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) (i : X.ι) :
    ((p.dmap f).coord i).snd = f (p.coord i).snd := by
  rw [dmap, map_coord, TrivSqZeroExt.snd_map]

lemma dirs_dmap_add (p : X.Inf (MultiDual σ)) (f g : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    (p.dmap (f + g)).dirs = (p.dmap f).dirs + (p.dmap g).dirs := by
  funext j i
  simp [dirs, snd_coord_dmap]

lemma add_dmap (p q : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    (p + q).dmap f = p.dmap f + q.dmap f :=
  by exact add_map _ _ _

lemma dmap_dmap (p : X.Inf (MultiDual σ)) (f : (σ → ℂ) →ₗ[ℂ] (τ → ℂ))
    (g : (τ → ℂ) →ₗ[ℂ] (υ → ℂ)) :
    (p.dmap f).dmap g = p.dmap (g.comp f) := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap]

lemma dmap_id (p : X.Inf (MultiDual σ)) : p.dmap LinearMap.id = p := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap]

lemma dmap_zero (p : X.Inf (MultiDual σ)) :
    p.dmap (τ := τ) 0 = X.lift p.base := by
  refine ext fun i => TrivSqZeroExt.ext ?_ ?_
  · rw [dual_fst_coord, dual_fst_coord]; rfl
  · simp [snd_coord_dmap, TrivSqZeroExt.algebraMap_eq_inl]

lemma dirs_add {p q : X.Inf (MultiDual σ)} (hp : p.base = 0) (hq : q.base = 0) :
    (p + q).dirs = p.dirs + q.dirs := by
  let i : (σ → ℂ) →ₗ[ℂ] (σ ⊕ σ → ℂ) :=
    { toFun := fun f => Sum.elim f 0
      map_add' := by intros; ext (_|_) <;> simp
      map_smul' := by intros; ext (_|_) <;> simp }
  let j : (σ → ℂ) →ₗ[ℂ] (σ ⊕ σ → ℂ) :=
    { toFun := fun f => Sum.elim 0 f
      map_add' := by intros; ext (_|_) <;> simp
      map_smul' := by intros; ext (_|_) <;> simp }
  let l : (σ ⊕ σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ⟨⟨fun f => f ∘ Sum.inl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r : (σ ⊕ σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ⟨⟨fun f => f ∘ Sum.inr, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have li : l.comp i = LinearMap.id := LinearMap.ext fun _ => rfl
  have lj : l.comp j = 0 := LinearMap.ext fun _ => rfl
  have ri : r.comp i = 0 := LinearMap.ext fun _ => rfl
  have rj : r.comp j = LinearMap.id := LinearMap.ext fun _ => rfl
  simpa only [add_dmap, dmap_dmap, LinearMap.add_comp, li, lj, ri, rj, add_zero, zero_add, dmap_id, dmap_zero, hp, hq, lift_zero]
    using (p.dmap i + q.dmap j).dirs_dmap_add l r

lemma velocity_add {ξ η : X.Arc σ} (hξ : ξ.base = 0) (hη : η.base = 0) :
    (ξ + η).velocity = ξ.velocity + η.velocity := by
  simp only [← dirs_map_trunc, add_map]
  exact dirs_add hξ hη

lemma velocity_lift (x : X) : (X.lift x : X.Arc σ).velocity = 0 := by
  classical
  funext j i
  simp [velocity, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

lemma velocity_zero : (0 : X.Arc σ).velocity = 0 :=
  velocity_lift 0

lemma velocity_neg {ξ : X.Arc σ} (hξ : ξ.base = 0) :
    (-ξ).velocity = -ξ.velocity := by
  apply eq_neg_of_add_eq_zero_left
  rw [← velocity_add (by simp [hξ]) hξ, neg_add_cancel, velocity_zero]

lemma velocity_nsmul {ξ : X.Arc σ} (hξ : ξ.base = 0) (n : ℕ) :
    (n • ξ).velocity = n • ξ.velocity := by
  induction n with
  | zero => simp [velocity_zero]
  | succ n ih => rw [succ_nsmul, velocity_add (by simp [hξ]) hξ, ih, succ_nsmul]

lemma velocity_zsmul {ξ : X.Arc σ} (hξ : ξ.base = 0) (n : ℤ) :
    (n • ξ).velocity = n • ξ.velocity := by
  cases n with
  | ofNat n => simpa using velocity_nsmul hξ n
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, velocity_neg (by simp [hξ]), velocity_nsmul hξ]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/DirsAff.lean -/
/-!
# Chart-independent tangent tests

In each chart at a point the lifts over multi-dual numbers are just families of
tangent vectors. Linear independence can be tested intrinsically by the action
of linear combinations on the algebra of definition.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X : PV} {σ : Type*} (p : X.Inf (MultiDual σ)) {i : X.ι}
open MvPolynomial

/-- Directions in affine coordinates. -/
def dirsAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  (p.aff i k).snd j

lemma dirsAff_lead : p.dirsAff (X.lead p.base) = p.dirs := by
  funext j k
  simp [dirsAff, dirs]

lemma dual_fst_aff (i k : X.ι) :
    (p.aff i k).fst = X.aff p.base i k :=
  p.res_aff i k

lemma ext_dirsAff {q : X.Inf (MultiDual σ)} (hi : X.coord p.base i ≠ 0)
    (hb : p.base = q.base) (he : p.dirsAff i = q.dirsAff i) : p = q := by
  apply p.ext_aff hb hi
  funext k
  exact TrivSqZeroExt.ext (by simp [dual_fst_aff, hb]) (funext fun j => congrFun (congrFun he j) k)

lemma dirsAff_mem_tangent (hi : X.coord p.base i ≠ 0) (j : σ) :
    p.dirsAff i j ∈ X.tangent p.base i := by
  rw [X.mem_tangent_aff hi]
  refine ⟨by simp [dirsAff, p.aff_self hi], fun d f hf hv => ?_⟩
  have h := MultiDual.snd_aeval f (p.aff i) j
  rw [p.aeval_aff hf, p.vanish hf hv, mul_zero] at h
  simp_rw [dual_fst_aff] at h
  exact h.symm

lemma exists_dirsAff {x : X} (hi : X.coord x i ≠ 0)
    {v : σ → X.ι → ℂ} (hv : ∀ j, v j ∈ X.tangent x i) :
    ∃ p : X.Inf (MultiDual σ), p.base = x ∧ p.dirsAff i = v := by
  simp_rw [X.mem_tangent_aff hi] at hv
  let z : X.ι → MultiDual σ := fun k => (PVX.aff X x i k, fun j => v j k)
  have hzi : z i = 1 := by
    exact TrivSqZeroExt.ext (by simp [z, PVX.aff, hi]) (funext fun j => (hv j).1)
  have hz {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval z f = 0 := by
    apply TrivSqZeroExt.ext
    · rw [MultiDual.fst_aeval]
      exact X.eval_aff_eq_zero hf h x i
    · funext j
      rw [MultiDual.snd_aeval]
      exact (hv j).2 d f hf h
  obtain ⟨q, hq, he⟩ := X.exists_inf_aff x hi z hzi (fun _ => rfl) hz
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

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/Dimension.lean -/
/-!
# Translation and tangent dimension
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
namespace PV.Inf

variable {X : AV} {σ : Type*} [Fintype σ]

lemma linearIndependent_dirs_translate (p : X.Inf (MultiDual σ)) (z : X) :
    LinearIndependent ℂ (X.lift z + p).dirs ↔ LinearIndependent ℂ p.dirs := by
  rw [← dirsAff_lead, ← dirsAff_lead p,
    linearIndependent_dirsAff_iff _ (by simp), p.linearIndependent_dirsAff_iff (by simp)]
  simp

lemma linearIndependent_velocity_translate (ξ : X.Arc σ) (z : X) :
    LinearIndependent ℂ (X.lift z + ξ).velocity ↔ LinearIndependent ℂ ξ.velocity := by
  rw [← dirs_map_trunc, ← dirs_map_trunc ξ, add_map, lift_map,
    linearIndependent_dirs_translate]

end PV.Inf

namespace AV

lemma finrank_tangent_le (X : AV) {x y : X} {i j : X.ι}
    (hi : X.coord x i ≠ 0) (hj : X.coord y j ≠ 0) :
    Module.finrank ℂ (X.toPV.tangent x i) ≤ Module.finrank ℂ (X.toPV.tangent y j) := by
  let b := Module.finBasis ℂ (X.toPV.tangent x i)
  obtain ⟨p, hp, hd⟩ := PV.Inf.exists_dirsAff hi (fun k => (b k).property)
  have hind : LinearIndependent ℂ p.dirs := by
    rw [p.linearIndependent_dirs_iff (i := i) (by rwa [hp]), hd]
    exact b.linearIndependent.map' (X.toPV.tangent x i).subtype (by simp)
  let q := X.lift (y - x) + p
  have hq : q.base = y := by
    change y - x + p.base = y
    rw [hp, sub_add_cancel]
  have hj' : X.coord q.base j ≠ 0 := by rwa [hq]
  let w := fun k => (⟨q.dirsAff j k, q.dirsAff_mem_tangent hj' k⟩ : X.toPV.tangent q.base j)
  have hw : LinearIndependent ℂ w :=
    .of_comp (X.toPV.tangent q.base j).subtype ((q.linearIndependent_dirs_iff hj').mp
      ((p.linearIndependent_dirs_translate _).mpr hind))
  rw [← hq]
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

lemma tangent_dimension (X : AV) {x : X} {i : X.ι} (hi : X.coord x i ≠ 0) :
    Module.finrank ℂ (X.toPV.tangent x i) = X.g := by
  have hj : X.coord 0 X.den ≠ 0 := by change X.toPV.coord 0 (X.toPV.lead 0) ≠ 0; simp
  exact le_antisymm (X.finrank_tangent_le hi hj) (X.finrank_tangent_le hj hi)

end AV
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

