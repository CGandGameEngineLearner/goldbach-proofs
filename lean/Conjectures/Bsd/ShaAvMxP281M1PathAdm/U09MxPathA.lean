import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U06SmoothCoreB
import Conjectures.Bsd.ClosureShaAvBgKitsV1.S04Discharge
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U01TaylorPure
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Rename

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! Reuses `MvPowerSeries.{Unipotent, revert, revertIter, ...}` from `ClosureShaAvBgKitsV1.S04Discharge`. -/

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Arc.lean -/
/-!
# Substitutions in formal arcs
-/

section
noncomputable section

open Filter MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {σ τ υ : Type*} {X : PV} (p : X.Arc σ)

open Classical in
/-- Homomorphism used in arc substitution. If not substitutable, we fall
back to substituting zero. -/
def substHom (a : σ → MvPowerSeries τ ℂ) :
    MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries τ ℂ :=
  if h : HasSubst a then substAlgHom h else substAlgHom .zero

/-- Composition of a formal arc with a change of variables. -/
def subst (a : σ → MvPowerSeries τ ℂ) : X.Arc τ :=
  p.map (substHom a)

@[simp] lemma subst_base (a : σ → MvPowerSeries τ ℂ) :
    (p.subst a).base = p.base := rfl

@[simp] lemma subst_lift (x : X) (a : σ → MvPowerSeries τ ℂ) :
    (X.lift x).subst a = X.lift x :=
  lift_map _ _

variable {a : σ → MvPowerSeries τ ℂ}

lemma subst_eq_map (ha : HasSubst a) :
    p.subst a = p.map (substAlgHom ha) := by
  simp [subst, substHom, ha]

lemma subst_coord (ha : HasSubst a) (i : X.ι) :
    (p.subst a).coord i = (p.coord i).subst a := by
  rw [subst_eq_map _ ha, map_coord, substAlgHom_apply]

lemma subst_aff (ha : HasSubst a) (i j : X.ι) :
    (p.subst a).aff i j = (p.aff i j).subst a := by
  rw [subst_eq_map _ ha, map_aff, substAlgHom_apply]

lemma subst_subst (ha : HasSubst a)
    {b : τ → MvPowerSeries υ ℂ} (hb : HasSubst b) :
    (p.subst a).subst b = p.subst (fun i => (a i).subst b) := by
  have h : HasSubst (fun i => (a i).subst b) := by
    simpa using ha.comp hb
  refine ext fun i => ?_
  rw [subst_coord _ hb, subst_coord _ ha, subst_coord _ h, subst_comp_subst_apply ha hb]

@[simp] lemma subst_X : p.subst MvPowerSeries.X = p := by
  refine ext fun i => ?_
  rw [subst_coord _ .X, subst_self]
  rfl

@[simp] lemma subst_zero :
    (p.subst 0 : X.Arc τ) = X.lift p.base := by
  refine ext fun i => ?_
  have h : HasSubst (0 : σ → MvPowerSeries τ ℂ) := HasSubst.zero
  rw [subst_coord _ h, subst_zero_eq_C_constantCoeff]
  simp [MvPowerSeries.algebraMap_apply]

variable (f : σ → τ) (g : τ → υ) [TendstoCofinite f] [TendstoCofinite g]

def rename : X.Arc τ :=
  p.map (MvPowerSeries.rename f)

@[simp] lemma rename_base : (p.rename f).base = p.base := rfl

@[simp] lemma rename_lift (x : X) : (X.lift x).rename f = X.lift x :=
  lift_map _ _

@[simp] lemma rename_coord (i : X.ι) :
    (p.rename f).coord i = MvPowerSeries.rename f (p.coord i) := rfl

@[simp] lemma rename_aff (i j : X.ι) :
    (p.rename f).aff i j = MvPowerSeries.rename f (p.aff i j) :=
  map_aff ..

lemma rename_rename : (p.rename f).rename g = p.rename (g ∘ f) :=
  ext fun i => MvPowerSeries.rename_rename f g (p.coord i)

lemma rename_eq_subst : p.rename f = p.subst (MvPowerSeries.X ∘ f) := by
  refine ext fun i => ?_
  rw [rename_coord, subst_coord _ (.X_comp _), MvPowerSeries.rename_eq_subst]

lemma subst_rename {b : τ → MvPowerSeries υ ℂ} (hb : HasSubst b) :
    (p.rename f).subst b = p.subst (b ∘ f) := by
  rw [rename_eq_subst, subst_subst _ (.X_comp _) hb]
  simp only [Function.comp_apply, MvPowerSeries.subst_X hb]
  rfl

lemma rename_subst (ha : HasSubst a) :
    (p.subst a).rename g = p.subst (fun i => MvPowerSeries.rename g (a i)) := by
  simp only [rename_eq_subst, MvPowerSeries.rename_eq_subst]
  exact subst_subst _ ha (.X_comp _)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Rat.lean -/
/-!
# Rationality under change of variables
-/

section

open Filter OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {σ τ : Type*} {K : Amb} {X : PV} {p : X.Arc σ}

lemma coeff_subst_mem {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (ham : ∀ i d, coeff d (a i) ∈ K) {f : MvPowerSeries σ ℂ}
    (hf : ∀ d, coeff d f ∈ K) :
    ∀ d, coeff d (f.subst a) ∈ K := by
  refine coeff_mem_iff_fixed.mpr fun g hg => ?_
  rw [map_subst ha, coeff_mem_iff_fixed.mp hf g hg,
    funext (fun i => coeff_mem_iff_fixed.mp (ham i) g hg)]

lemma Rat.subst (hp : p.Rat K) {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (ham : ∀ i d, coeff d (a i) ∈ K) :
    (p.subst a).Rat K := by
  intro i
  rw [subst_coord _ ha]
  exact coeff_subst_mem ha ham (hp i)

lemma Rat.rename (hp : p.Rat K) (f : σ → τ) [TendstoCofinite f] :
    (p.rename f).Rat K := by
  classical
  rw [rename_eq_subst]
  apply hp.subst (.X_comp _)
  intro i d
  rw [Function.comp_apply, coeff_X]
  split <;> simp

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/ArcGroup.lean -/
/-!
# Reparametrization of sums of arcs
-/

section

open Filter MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ}
variable (f : σ → τ) [TendstoCofinite f]

section
variable {X : PV} (p : X.Arc σ) (g : X → ℂ)

lemma subst_eval (ha : HasSubst a) :
    (p.subst a).eval g = (p.eval g).subst a := by
  rw [subst_eq_map _ ha, map_eval, substAlgHom_apply]

lemma subst_form (ha : HasSubst a) (d : ℕ) :
    (p.subst a).form d g = (p.form d g).subst a := by
  rw [subst_eq_map _ ha, map_form, substAlgHom_apply]

lemma rename_eval : (p.rename f).eval g = (p.eval g).rename f :=
  map_eval ..

lemma rename_form (d : ℕ) : (p.rename f).form d g = (p.form d g).rename f :=
  map_form ..

end

variable {X : AV} (p q : X.Arc σ) (a : σ → MvPowerSeries τ ℂ)

lemma zero_subst : (0 : X.Arc σ).subst a = 0 :=
  zero_map (substHom a)

lemma add_subst :
    (p + q).subst a = p.subst a + q.subst a :=
  by exact add_map p q (substHom a)

lemma neg_subst : (-p).subst a = -(p.subst a) :=
  neg_map p (substHom a)

lemma sub_subst :
    (p - q).subst a = p.subst a - q.subst a :=
  sub_map p q (substHom a)

lemma nsmul_subst (n : ℕ) :
    (n • p).subst a = n • p.subst a :=
  nsmul_map n p (substHom a)

lemma sum_subst {ι : Type*} (s : Finset ι) (p : ι → X.Arc σ) :
    (∑ i ∈ s, p i).subst a = ∑ i ∈ s, (p i).subst a :=
  map_sum (Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf.infMapAux X (substHom a)) p s

lemma zero_rename : (0 : X.Arc σ).rename f = 0 :=
  zero_map (MvPowerSeries.rename f)

lemma add_rename :
    (p + q).rename f = p.rename f + q.rename f :=
  by exact add_map p q (MvPowerSeries.rename f)

lemma neg_rename : (-p).rename f = -(p.rename f) :=
  neg_map p (MvPowerSeries.rename f)

lemma sub_rename :
    (p - q).rename f = p.rename f - q.rename f :=
  sub_map p q (MvPowerSeries.rename f)

lemma nsmul_rename (n : ℕ) :
    (n • p).rename f = n • p.rename f :=
  nsmul_map n p (MvPowerSeries.rename f)

lemma sum_rename {ι : Type*} (s : Finset ι) (p : ι → X.Arc σ) :
    (∑ i ∈ s, p i).rename f = ∑ i ∈ s, (p i).rename f :=
  map_sum (Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf.infMapAux X (MvPowerSeries.rename f)) p s

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Axis.lean -/
/-!
# Coordinate axis arcs

The probes that go into formal tests of the ordinary transfer use the
individual coordinate axes of the chosen chart.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params

variable {X : AV} (p : X.Params)

/-- Restrict the formal chart to a single variable. -/
def axis (i : Fin X.g) : X.Arc Unit :=
  (p.arc 0).subst fun j => if j = i then MvPowerSeries.X () else 0

@[simp] lemma axis_base (i : Fin X.g) : (p.axis i).base = 0 := by
  simp [axis]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params
end
end
