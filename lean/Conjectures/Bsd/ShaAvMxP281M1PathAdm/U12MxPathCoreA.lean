import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U02Base
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U09MxPathB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U10DiscEvalRev

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Adm.lean -/
/-!
# Admissible power series

An admissible series over a number field has coefficients in the field,
is convergent on some disc at every place, and has integral coefficients
away from finitely many primes. Here we encode the last two properties by
a single uniform Gauss bound with a slack factor (almost everywhere 1).

This notion is used only for *fixed* data: e.g. a path of centers is chosen
once for all relevant values of packet length and probe depth.
-/

section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

variable {σ : Type*}

/-- Admissibility of a power series over a field. -/
structure Adm (K : Amb) (f : MvPowerSeries σ ℂ) : Prop where
  mem (d) : coeff d f ∈ K
  gauss : ∃ C : Slack, ∀ w : World, w.Gauss (fun _ => (C.toFun w)⁻¹) f (C.toFun w)

lemma Adm.cc {K : Amb} {f : MvPowerSeries σ ℂ} (hf : Adm K f) :
    constantCoeff f ∈ K :=
  hf.mem 0

lemma Adm.mono {K L : Amb} {f : MvPowerSeries σ ℂ} (hf : Adm K f) (h : K ≤ L) :
    Adm L f :=
  ⟨fun d => h (hf.mem d), hf.gauss⟩

namespace PV.Inf

variable {X : PV}

/-- Arc with admissible coordinate series. -/
structure Adm (K : Amb) (p : X.Arc σ) : Prop where
  coord (i) : Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.coord i)

lemma Adm.mono {K L : Amb} {p : X.Arc σ} (hp : p.Adm K) (h : K ≤ L) :
    p.Adm L :=
  ⟨fun i => (hp.coord i).mono h⟩

end PV.Inf
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/AdmKit.lean -/
/-!
# Admissible germs form an augmented local algebra

Closure interface, including compositional inversion.
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

/-- Closure properties of admissible germs. -/
class AdmKit : Prop where
  C {K : Amb} [NumberField K] {σ : Type} [Finite σ] {c : ℂ} :
    c ∈ K → Adm K (C c : MvPowerSeries σ ℂ)
  X {K : Amb} [NumberField K] {σ : Type} [Finite σ] (i : σ) :
    Adm K (X i)
  add {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f + g)
  mul {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f * g)
  inverse {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f : MvPowerSeries σ ℂ} :
    Adm K f → Adm K (Ring.inverse f)
  subst {K : Amb} [NumberField K] {σ τ : Type} [Finite σ] [Finite τ]
      {f : MvPowerSeries σ ℂ} {a : σ → MvPowerSeries τ ℂ} :
    Adm K f → HasSubst a → (∀ i, Adm K (a i)) → Adm K (subst a f)
  revert {K : Amb} [NumberField K] {σ : Type} [Finite σ]
      {f : σ → MvPowerSeries σ ℂ} :
    Unipotent f → (∀ i, Adm K (f i)) → ∀ i, Adm K (revert f i)

namespace Adm

variable [AdmKit] {K : Amb} [NumberField K]
variable {σ τ : Type} [Finite σ] [Finite τ] {f g : MvPowerSeries σ ℂ}

protected lemma C {c : ℂ} (hc : c ∈ K) : Adm K (C c : MvPowerSeries σ ℂ) :=
  AdmKit.C hc

protected lemma X (i : σ) : Adm K (X i) :=
  AdmKit.X i

lemma zero : Adm K (0 : MvPowerSeries σ ℂ) := by
  simpa using Adm.C (σ := σ) (K.zero_mem)

lemma one : Adm K (1 : MvPowerSeries σ ℂ) := by
  simpa using Adm.C (σ := σ) (K.one_mem)

lemma add (hf : Adm K f) (hg : Adm K g) : Adm K (f + g) := AdmKit.add hf hg
lemma mul (hf : Adm K f) (hg : Adm K g) : Adm K (f * g) := AdmKit.mul hf hg

lemma neg (hf : Adm K f) : Adm K (-f) := by
  simpa using (Adm.C (K.neg_mem K.one_mem)).mul hf

lemma inverse (hf : Adm K f) : Adm K (Ring.inverse f) := AdmKit.inverse hf

lemma subst (hf : Adm K f) {a : σ → MvPowerSeries τ ℂ}
    (ha : HasSubst a) (hadm : ∀ i, Adm K (a i)) : Adm K (subst a f) :=
  AdmKit.subst hf ha hadm

lemma rename (hf : Adm K f) (a : σ → τ) : Adm K (rename a f) := by
  rw [rename_eq_subst]
  exact hf.subst (.X_comp _) (fun _ => Adm.X _)

omit [AdmKit] [Finite σ] in
lemma series_inv_eq (f : MvPowerSeries σ ℂ) :
    f⁻¹ = Ring.inverse f := by
  by_cases h : IsUnit f
  · apply h.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ h, MvPowerSeries.mul_inv_cancel _ ((Aug.isUnit_iff f).mp h)]
  · rw [Ring.inverse_non_unit _ h]
    apply MvPowerSeries.inv_eq_zero.mpr
    exact not_ne_iff.mp (mt (Aug.isUnit_iff f).mpr h)

lemma inv (hf : Adm K f) : Adm K f⁻¹ := by
  rw [series_inv_eq]
  exact hf.inverse

variable (K σ) in
def ring : Subring (MvPowerSeries σ ℂ) :=
  { carrier := {f | Adm K f}, add_mem' := add, zero_mem' := zero,
    neg_mem' := neg, mul_mem' := mul, one_mem' := one }

lemma sub (hf : Adm K f) (hg : Adm K g) : Adm K (f - g) :=
  (ring K σ).sub_mem hf hg

lemma pow (hf : Adm K f) (n : ℕ) : Adm K (f ^ n) :=
  (ring K σ).pow_mem hf n

lemma smul (hf : Adm K f) {c : ℂ} (hc : c ∈ K) : Adm K (c • f) := by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  simpa using (Adm.C hc).mul hf

variable {ι : Type*}

lemma sum {s : Finset ι} {f : ι → MvPowerSeries σ ℂ}
    (hf : ∀ i ∈ s, Adm K (f i)) :
    Adm K (∑ i ∈ s, f i) :=
  (ring K σ).sum_mem hf

lemma prod {s : Finset ι} {f : ι → MvPowerSeries σ ℂ}
    (hf : ∀ i ∈ s, Adm K (f i)) :
    Adm K (∏ i ∈ s, f i) :=
  (ring K σ).prod_mem hf

end Adm

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/AdmArc.lean -/
/-!
# Admissible arcs

The key point for stability is that regular functions can be evaluated
using polynomial fractions. The chosen presentation might have arbitrary
complex coefficients; nevertheless, if the input is admissible and the
result is rational, then the result is admissible. We show this by applying
a linear functional into the ground field to a cross-multiplied identity.
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {K : Amb} {X : PV} {σ τ : Type}

lemma Adm.rat {p : X.Arc σ} (hp : p.Adm K) : p.Rat K :=
  fun i => (hp.coord i).mem

lemma Adm.base {p : X.Arc σ} (hp : p.Adm K) : X.Rat K p.base :=
  hp.rat.base

private def project (l : ℂ →ₗ[K] K) :
    MvPowerSeries σ ℂ →+ MvPowerSeries σ ℂ where
  toFun f d := l (coeff d f)
  map_zero' := MvPowerSeries.ext fun d => by
    change (l 0 : ℂ) = 0
    simp
  map_add' f g := MvPowerSeries.ext fun d => by
    change (l (coeff d (f + g)) : ℂ) = l (coeff d f) + (l (coeff d g) : ℂ)
    simp

private lemma coeff_project (l : ℂ →ₗ[K] K) (d : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    coeff d (project l f) = l (coeff d f) := rfl

private lemma project_C (l : ℂ →ₗ[K] K) (c : ℂ) :
    project l (C (σ := σ) c) = C (l c : ℂ) := by
  classical
  ext d
  rw [coeff_project, coeff_C, coeff_C]
  split <;> simp

private lemma project_mul (l : ℂ →ₗ[K] K) (f g : MvPowerSeries σ ℂ)
    (hg : ∀ d, coeff d g ∈ K) :
    project l (f * g) = project l f * g := by
  classical
  ext d
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  change algebraMap K ℂ _ = _
  rw [map_sum]
  simp only [coeff_project]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  change (l ((⟨_, hg i.2⟩ : K) • coeff i.1 f) : ℂ) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

variable [AdmKit] [NumberField K] [Finite σ] {p : X.Arc σ}

private lemma project_adm (l : ℂ →ₗ[K] K) (hp : p.Adm K)
    (P : MvPolynomial X.ι ℂ) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (project l (MvPolynomial.aeval p.coord P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, project_C]
    exact Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm.C (l _).property
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add]; exact h₁.add h₂
  | mul_X _ i ih =>
    rw [map_mul, MvPolynomial.aeval_X, project_mul _ _ _ (hp.rat i)]
    exact ih.mul (hp.coord i)

/-- If an evaluation on an admissible arc has coefficients in K, it is
admissible. Thus no height control is needed on a fraction witness. -/
lemma Adm.eval_of_rat (hp : p.Adm K) (f : X → ℂ)
    (h : ∀ d, coeff d (p.eval f) ∈ K) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.eval f) := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨_, P, Q, hP, hQ, hx, he⟩ := exists_fraction hf
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
    let d := project l (MvPolynomial.aeval p.coord Q)
    have hu : IsUnit d := Aug.unit (by
      rw [Aug.res_series, ← coeff_zero_eq_constantCoeff_apply, coeff_project,
        coeff_zero_eq_constantCoeff_apply, ← Aug.res_series, res_aeval_coord, hl]
      simp)
    have hr : d * p.eval f = project l (MvPolynomial.aeval p.coord P) := by
      rw [← mul_eval_eq p hf hP hQ he, project_mul _ _ _ h]
    rw [← one_mul (p.eval f), ← Ring.inverse_mul_cancel d hu, mul_assoc, hr]
    exact (project_adm l hp Q).inverse.mul (project_adm l hp P)
  · have hc := h 0
    rw [coeff_zero_eq_constantCoeff_apply, ← Aug.res_series, res_eval] at hc
    rw [eval_of_not_regAt _ hf, MvPowerSeries.algebraMap_apply]
    exact Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm.C hc

lemma Adm.form_of_rat (hp : p.Adm K) (n : ℕ) (f : X → ℂ)
    (h : ∀ d, coeff d (p.form n f) ∈ K) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.form n f) :=
  hp.eval_of_rat _ h

lemma adm_lift {x : X} (hx : X.Rat K x) : (X.lift x : X.Arc σ).Adm K :=
  ⟨fun i => by rw [lift_coord, MvPowerSeries.algebraMap_apply]; exact Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm.C (hx i)⟩

lemma Adm.aff (hp : p.Adm K) (i j : X.ι) : Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.aff i j) :=
  (hp.coord j).mul (hp.coord i).inverse

lemma Adm.pair (hp : p.Adm K) {Y : PV} {q : Y.Arc σ} (hq : q.Adm K) :
    (p.pair q).Adm K :=
  ⟨fun _ => (hp.coord _).mul (hq.coord _)⟩

lemma Adm.subst (hp : p.Adm K) [Finite τ] {a : σ → MvPowerSeries τ ℂ}
    (ha : HasSubst a) (hadm : ∀ i, Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (a i)) :
    (p.subst a).Adm K :=
  ⟨fun i => by rw [subst_coord _ ha]; exact (hp.coord i).subst ha hadm⟩

lemma Adm.rename (hp : p.Adm K) [Finite τ] (f : σ → τ) :
    (p.rename f).Adm K :=
  ⟨fun i => (hp.coord i).rename f⟩

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Add.lean -/
/-!
# Group operations on admissible arcs
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable [AdmKit] {K : Amb} [NumberField K] {σ : Type} [Finite σ]

section
variable {X Y : PV} {p : X.Arc σ} {f : X → ℂ}

lemma Adm.eval (hp : p.Adm K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.eval f) :=
  hp.eval_of_rat _ (hp.rat.eval h hf)

lemma Adm.form (hp : p.Adm K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) (n : ℕ) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Adm K (p.form n f) :=
  hp.form_of_rat _ _ (hp.rat.form h hf n)

lemma Adm.push_of_rat (hp : p.Adm K) {φ : X → Y} (h : X.Reg Y φ)
    (hr : (p.push h).Rat K) : (p.push h).Adm K :=
  ⟨fun i => hp.eval_of_rat _ (hr i)⟩

end

variable {X : AV} {p q : X.Arc σ}

lemma adm_zero (hX : X.Defined K) : (0 : X.Arc σ).Adm K :=
  adm_lift (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz])

lemma Adm.add (hp : p.Adm K) (hq : q.Adm K) (h : X.Defined K) : (p+q).Adm K :=
  (hp.pair hq).push_of_rat X.reg_add (hp.rat.add hq.rat h)


lemma Adm.neg (hp : p.Adm K) (h : X.Defined K) : (-p).Adm K :=
  hp.push_of_rat X.reg_neg (hp.rat.neg h)

variable (σ) in
def admGroup (h : X.Defined K) : AddSubgroup (X.Arc σ) :=
  { carrier := {p | p.Adm K}, add_mem' := fun hp hq => Adm.add hp hq h,
    zero_mem' := adm_zero h, neg_mem' := fun hp => Adm.neg hp h }

lemma Adm.sub (hp : p.Adm K) (hq : q.Adm K) (h : X.Defined K) : (p-q).Adm K :=
  (admGroup σ h).sub_mem hp hq

lemma Adm.nsmul (hp : p.Adm K) (n : ℕ) (h : X.Defined K) : (n • p).Adm K :=
  (admGroup σ h).nsmul_mem hp n

lemma Adm.zsmul (hp : p.Adm K) (n : ℤ) (h : X.Defined K) : (n • p).Adm K :=
  (admGroup σ h).zsmul_mem hp n

lemma adm_sum {ι : Type*} {s : Finset ι} {p : ι → X.Arc σ}
    (h : X.Defined K) (hp : ∀ i ∈ s, (p i).Adm K) :
    (∑ i ∈ s, p i).Adm K :=
  (admGroup σ h).sum_mem hp

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Center.lean -/
/-!
# Centered arcs in parameters
-/

section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params

variable {X : AV} (p : X.Params) {σ τ : Type}
variable {y z : X.Arc σ}

lemma cc_center (hy : y.base = 0) (i) :
    constantCoeff (p.evalInf y i) = 0 := by
  rw [← Aug.res_series, res_evalInf, hy, eval_zero]
  rfl

lemma hs_center (hy : y.base = 0) : HasSubst (p.evalInf y) :=
  hasSubst_of_constantCoeff_zero (p.cc_center hy)

lemma ext_center (hy : y.base = 0) (hz : z.base = 0)
    (h : ∀ i, p.evalInf y i = p.evalInf z i) : y = z :=
  p.ext_inf p.reg_zero hy hz h

lemma evalInf_subst (y : X.Arc σ) {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a) (i) :
    p.evalInf (y.subst a) i = subst a (p.evalInf y i) := by
  rw [PV.Inf.subst_eq_map _ ha, evalInf_map, substAlgHom_apply]

lemma evalInf_rename [Finite σ] (y : X.Arc σ) (f : σ → τ) (i) :
    p.evalInf (y.rename f) i = rename f (p.evalInf y i) :=
  p.evalInf_map y (rename f) i

lemma arc_center [SmoothKit] (hy : y.base = 0) :
    (p.arc 0).subst (p.evalInf y) = y := by
  refine p.ext_center (by simp) hy fun i => ?_
  have h := p.hs_center hy
  rw [evalInf_subst _ _ h, evalInf_arc_zero, subst_X h]

lemma adm_evalInf [AdmKit] {K : Amb} [NumberField K] [Finite σ] (hp : p.Defined K)
    (hy : y.Adm K) (i) : Adm K (p.evalInf y i) := by
  simp only [evalInf, MvPowerSeries.algebraMap_apply]
  exact Adm.sum fun j _ => (Adm.C (hp i j)).mul (hy.aff _ _)

lemma lin_center_add (hy : y.base = 0) (hz : z.base = 0) (i j) :
    coeff (Finsupp.single j 1) (p.evalInf (y+z) i) =
      coeff (Finsupp.single j 1) (p.evalInf y i) +
        coeff (Finsupp.single j 1) (p.evalInf z i) := by
  rw [← p.lin_velocity _ (by simp [hy, hz]), ← p.lin_velocity _ hy, ← p.lin_velocity _ hz,
    PV.Inf.velocity_add hy hz, Pi.add_apply, map_add, Pi.add_apply]

lemma lin_center_zero (i : Fin X.g) (j : σ) :
    coeff (Finsupp.single j 1) (p.evalInf (0 : X.Arc σ) i) = 0 := by
  rw [← p.lin_velocity _ (by simp), PV.Inf.velocity_zero, Pi.zero_apply, map_zero, Pi.zero_apply]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params
end
