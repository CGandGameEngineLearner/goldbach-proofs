import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M06CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.ProdMap ====
section
/-! # Morphisms into products -/

section
noncomputable section


namespace SAV.PV

variable (X Y : PV)

theorem reg_fst : (X.prod Y).Reg X Prod.fst := by
  intro z
  refine ⟨1,Y.var (Y.lead z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · change Y.coord z.2 (Y.lead z.2) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero
  · rw [mul_comm]; exact SAV.PV.var_mem (X.prod Y) (toLex (i,Y.lead z.2))

theorem reg_snd : (X.prod Y).Reg Y Prod.snd := by
  intro z
  refine ⟨1,X.var (X.lead z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · change X.coord z.1 (X.lead z.1) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero
  · exact SAV.PV.var_mem (X.prod Y) (toLex (X.lead z.1,i))

variable {X Y} {Z : PV}

theorem Reg.pair {φ : Z → X} {ψ : Z → Y} (h : Z.Reg X φ) (k : Z.Reg Y ψ) :
    Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d,g,hx,hg⟩ := h z
  obtain ⟨e,t,kx,ht⟩ := k z
  refine ⟨d+e,g*t,mul_ne_zero hx kx,fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact Z.mul_mem (hg _) (ht _)


theorem Reg.fst {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg X (fun z => (φ z).1) :=
  SAV.PV.Reg.comp (X.reg_fst Y) h

theorem Reg.snd {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg Y (fun z => (φ z).2) :=
  SAV.PV.Reg.comp (X.reg_snd Y) h

theorem Reg.isClosed_graph {φ : X → Y} (h : X.Reg Y φ) :
    (X.prod Y).IsClosed {z | φ z.1 = z.2} :=
  SAV.PV.Reg.isClosed_eq (SAV.PV.Reg.comp h (X.reg_fst Y)) (X.reg_snd Y)
end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.Velocity ====
section
/-!
# Velocities

The velocity vectors of an arc come from the associated multi-dual point.
-/

section
noncomputable section


namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf
variable {X : PV} {σ : Type*}

open MvPolynomial

/-- Direction vectors of a multi-dual point. -/
def dirs (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)) (j : σ) (i : X.ι) : ℂ :=
  (p.coord i).snd j

lemma dual_fst_coord (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)) (i : X.ι) :
    (p.coord i).fst = X.coord p.base i :=
  p.reduce i

lemma dPol_dirs (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord p.base) (SAV.PV.Inf.dirs p j) = (aeval p.coord f).snd j := by
  rw [MultiDual.snd_aeval]
  simp_rw [dual_fst_coord]
  rfl

lemma dirs_mem_tangent (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)) (j : σ) :
    SAV.PV.Inf.dirs p j ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X p.base (X.lead p.base) := by
  rw [show ∀ v, v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X p.base (X.lead p.base) ↔ v (X.lead p.base) = 0 ∧ ∀ d (f : MvPolynomial X.ι ℂ), f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord p.base) v = 0 from fun _ => Iff.rfl]
  refine ⟨by dsimp only [dirs]; rw [p.norm]; rfl, fun d f hf hv => ?_⟩
  rw [dPol_dirs, p.vanish hf hv]
  simp

/-- Linear coefficients of an arc. -/
def velocity (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ) (j : σ) (i : X.ι) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single j 1) (ξ.coord i)

lemma dirs_map_trunc (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ) :
    SAV.PV.Inf.dirs (ξ.map MultiDual.trunc) = (SAV.PV.Inf.velocity ξ) :=
  rfl

lemma dPol_velocity (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ) (j : σ) (f : MvPolynomial X.ι ℂ) :
    dPol f (X.coord ξ.base) (SAV.PV.Inf.velocity ξ j) =
      MvPowerSeries.coeff (Finsupp.single j 1) (aeval ξ.coord f) := by
  have h := SAV.PV.Inf.dPol_dirs (ξ.map MultiDual.trunc) j f
  change _ = (aeval (fun i => MultiDual.trunc (ξ.coord i)) f).snd j at h
  rw [← comp_aeval_apply] at h
  exact h

lemma velocity_mem_tangent (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ) (j : σ) :
    SAV.PV.Inf.velocity ξ j ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X ξ.base (X.lead ξ.base) :=
  SAV.PV.Inf.dirs_mem_tangent (ξ.map MultiDual.trunc) j

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Arc ====
section
/-!
# Test transversality on a regular arc
-/

section

namespace SAV.AV

open MvPowerSeries

variable [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit] (X : AV) {ι : Type*} {d : ℕ} {f : ι → X → ℂ}

/-- Linear coefficients test with formal form evaluation. -/
lemma transverseAt_iff_form
    (hf : ∀ i, f i ∈ X.toPV.forms d) {x : X}
    (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))) (hb : ξ.base = x) (hv : LinearIndependent ℂ (SAV.PV.Inf.velocity ξ)) :
    Conjectures.Bsd.ShaAvApproxBaseV1.TransverseAt X.toPV x d f ↔
      ∀ h : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ,
        (∀ i, ∑ j, h j * coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form ξ d (f i)) = 0) → h = 0 := by
  subst x
  choose P hP he using fun i => (SAV.PV.mem_forms X.toPV).mp (hf i)
  have hspan : Submodule.span ℂ (Set.range (SAV.PV.Inf.velocity ξ)) =
      Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV ξ.base (X.lead ξ.base) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (SAV.PV.Inf.velocity_mem_tangent ξ))
    · rw [finrank_span_eq_card hv, Fintype.card_fin, Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit.dim X ξ.base (X.lead ξ.base) (by change X.coord ξ.base (X.lead ξ.base) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero)]
  have ht (h : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ) (i : ι) :
      ∑ j, h j * coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form ξ d (f i)) =
        dPol (P i) (X.coord ξ.base) (∑ j, h j • (SAV.PV.Inf.velocity ξ) j) := by
    simp only [← he i, SAV.PV.Inf.form_ev ξ (hP i), map_sum, map_smul, SAV.PV.Inf.dPol_velocity ξ, smul_eq_mul]
  rw [SAV.PV.transverseAt_iff (X := X.toPV) hP he, ← hspan]
  simp_rw [ht]
  simp_rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro H h hh
    exact funext (Fintype.linearIndependent_iff.mp hv h (H _ ⟨h,rfl⟩ hh))
  · rintro H _ ⟨h,rfl⟩ hh
    simp [H h hh]

/-- Linear coefficients test with evaluation in a coordinate chart. -/
lemma transverseAt_iff_velocity
    (hf : ∀ i, f i ∈ X.toPV.forms d) {x : X} (hx : x ∈ zeros f)
    (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))) (hb : ξ.base = x) (hv : LinearIndependent ℂ (SAV.PV.Inf.velocity ξ))
    {k : X.ι} (hk : X.coord x k ≠ 0) :
    Conjectures.Bsd.ShaAvApproxBaseV1.TransverseAt X.toPV x d f ↔
      ∀ h : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ,
        (∀ i, ∑ j, h j * coeff (Finsupp.single j 1)
          (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.eval ξ fun y => f i y / X.coord y k ^ d) = 0) → h = 0 := by
  subst x
  rw [SAV.AV.transverseAt_iff_form X hf ξ rfl hv]
  refine forall_congr' fun h => imp_congr (forall_congr' fun i => ?_) Iff.rfl
  have hz : constantCoeff (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.eval ξ fun y => f i y / X.coord y k ^ d) = 0 := by
    rw [show constantCoeff _ = Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res _ from rfl, SAV.PV.Inf.res_eval ξ, hx i, zero_div]
  simp only [← SAV.PV.Inf.form_coord ξ (hf i) hk, MultiDual.coeff_linear_mul, hz, zero_mul, zero_add,
    map_pow, (show constantCoeff (ξ.coord k) = X.coord ξ.base k from ξ.reduce k)]
  simp_rw [mul_left_comm (h _) (X.coord ξ.base k ^ d)]
  rw [← Finset.mul_sum, mul_eq_zero_iff_left (pow_ne_zero _ hk)]

end SAV.AV
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Product ====
section
section
noncomputable section
namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf (X.prod Y) R)

def fst : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R :=
  Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p (SAV.PV.reg_fst X Y)
def snd : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R :=
  Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p (SAV.PV.reg_snd X Y)

lemma fst_base : (fst p).base = p.base.1 := rfl
lemma snd_base : (snd p).base = p.base.2 := rfl

lemma fst_coord (i : X.ι) :
    (fst p).coord i = p.coord (toLex (α := X.ι × Y.ι) (i, Y.lead p.base.2)) := by
  let j := Y.lead p.base.2
  let g := Y.var j ∘ Prod.snd (α := X)
  have he (a : X.ι) :
      g * (X.var a ∘ Prod.fst) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (a,j)) :=
    funext fun z => mul_comm _ _
  have hg : SAV.PV.Presents (X.prod Y) X Prod.fst 1 g := fun a =>
    (he a).symm ▸ SAV.PV.var_mem (X.prod Y) (toLex (α := X.ι × Y.ι) (a, j))
  have h := SAV.PV.Inf.form_presents p (SAV.PV.reg_fst X Y) hg i
  have hL : p.form (1 * 1) (g * (X.var i ∘ Prod.fst)) = p.coord (toLex (α := X.ι × Y.ι) (i, j)) := by
    rw [one_mul]
    exact (congrArg (p.form 1) (he i)).trans (SAV.PV.Inf.form_var p _)
  have hR : SAV.PV.Inf.factor p X Prod.fst 1 g = 1 := by
    change p.form 1 (g * (X.var (X.lead p.base.1) ∘ Prod.fst)) = 1
    have := (congrArg (p.form 1) (he (X.lead p.base.1))).trans (SAV.PV.Inf.form_var p _)
    rw [show toLex (α := X.ι × Y.ι) (X.lead p.base.1, j) = (X.prod Y).lead p.base from (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.prod_lead X Y _).symm, p.norm] at this
    exact this
  rw [hR, one_mul] at h
  exact h.symm.trans hL

lemma snd_coord (j : Y.ι) :
    (snd p).coord j = p.coord (toLex (α := X.ι × Y.ι) (X.lead p.base.1, j)) := by
  let i := X.lead p.base.1
  let g := X.var i ∘ Prod.fst (β := Y)
  have he (b : Y.ι) :
      g * (Y.var b ∘ Prod.snd) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i,b)) := rfl
  have hg : SAV.PV.Presents (X.prod Y) Y Prod.snd 1 g := fun b =>
    (he b).symm ▸ SAV.PV.var_mem (X.prod Y) (toLex (α := X.ι × Y.ι) (i, b))
  have h := SAV.PV.Inf.form_presents p (SAV.PV.reg_snd X Y) hg j
  have hL : p.form (1 * 1) (g * (Y.var j ∘ Prod.snd)) = p.coord (toLex (α := X.ι × Y.ι) (i, j)) := by
    rw [one_mul]
    exact (congrArg (p.form 1) (he j)).trans (SAV.PV.Inf.form_var p _)
  have hR : SAV.PV.Inf.factor p Y Prod.snd 1 g = 1 := by
    change p.form 1 (g * (Y.var (Y.lead p.base.2) ∘ Prod.snd)) = 1
    have := (congrArg (p.form 1) (he (Y.lead p.base.2))).trans (SAV.PV.Inf.form_var p _)
    rw [show toLex (α := X.ι × Y.ι) (i, Y.lead p.base.2) = (X.prod Y).lead p.base from (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.prod_lead X Y _).symm, p.norm] at this
    exact this
  rw [hR, one_mul] at h
  exact h.symm.trans hL

lemma pair_fst (a : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) (b : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) :
    fst (SAV.PV.Inf.pair a b) = a :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr ⟨rfl, funext fun i => by
    change (fst (SAV.PV.Inf.pair a b)).coord i = a.coord i
    rw [fst_coord]; change a.coord i * b.coord (Y.lead b.base) = a.coord i; rw [b.norm, mul_one]⟩

lemma pair_snd (a : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) (b : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) :
    snd (SAV.PV.Inf.pair a b) = b :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr ⟨rfl, funext fun j => by
    change (snd (SAV.PV.Inf.pair a b)).coord j = b.coord j
    rw [snd_coord]; change a.coord (X.lead a.base) * b.coord j = b.coord j; rw [a.norm, one_mul]⟩

lemma fst_pair_snd : SAV.PV.Inf.pair (fst p) (snd p) = p := by
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr
  refine ⟨rfl, funext fun ij => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  change (fst p).coord i * (snd p).coord j = p.coord (toLex (i, j))
  rw [fst_coord, snd_coord, SAV.PV.Inf.prod_coord_mul p,
    show toLex (α := X.ι × Y.ι) (X.lead p.base.1, Y.lead p.base.2) = (X.prod Y).lead p.base from
      (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.prod_lead X Y _).symm, p.norm, mul_one]
  rfl

lemma ext_prod {p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf (X.prod Y) R} (h : fst p = fst q) (k : snd p = snd q) :
    p = q := by rw [← fst_pair_snd p, h, k, fst_pair_snd q]

lemma push_pair {f : Z → X} {g : Z → Y} (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) (h : Z.Reg X f) (k : Z.Reg Y g) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p (SAV.PV.Reg.pair h k) =
      SAV.PV.Inf.pair (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p h) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p k) := by
  apply ext_prod
  · rw [pair_fst]
    exact SAV.PV.Inf.push_push p (SAV.PV.Reg.pair h k) (SAV.PV.reg_fst X Y)
  · rw [pair_snd]
    exact SAV.PV.Inf.push_push p (SAV.PV.Reg.pair h k) (SAV.PV.reg_snd X Y)

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.DirsAff ====
section
/-!
# Chart-independent tangent tests

In each chart at a point the lifts over multi-dual numbers are just families of
tangent vectors. Linear independence can be tested intrinsically by the action
of linear combinations on the algebra of definition.
-/

section
noncomputable section


namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X : PV} {σ : Type*} (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)) {i : X.ι}
open MvPolynomial

/-- Directions in affine coordinates. -/
def dirsAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff p i k).snd j

lemma dirsAff_lead : dirsAff p (X.lead p.base) = SAV.PV.Inf.dirs p := by
  funext j k; dsimp only [dirsAff, dirs, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff]; rw [p.norm, Ring.inverse_one, mul_one]

lemma dual_fst_aff (i k : X.ι) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff p i k).fst = X.aff p.base i k :=
  SAV.PV.Inf.res_aff p i k

lemma ext_dirsAff {q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ)} (hi : X.coord p.base i ≠ 0)
    (hb : p.base = q.base) (he : dirsAff p i = dirsAff q i) : p = q := by
  apply SAV.PV.Inf.ext_aff p hb hi
  funext k
  exact TrivSqZeroExt.ext (by simp [dual_fst_aff, hb]) (funext fun j => congrFun (congrFun he j) k)

lemma dirsAff_mem_tangent (hi : X.coord p.base i ≠ 0) (j : σ) :
    dirsAff p i j ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X p.base i := by
  rw [SAV.PV.mem_tangent_aff X hi]
  refine ⟨by simp [dirsAff, SAV.PV.Inf.aff_self p hi], fun d f hf hv => ?_⟩
  have h := MultiDual.snd_aeval f (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff p i) j
  rw [SAV.PV.Inf.aeval_aff p hf, p.vanish hf hv, mul_zero] at h
  simp_rw [dual_fst_aff] at h
  exact h.symm

lemma exists_dirsAff {x : X} (hi : X.coord x i ≠ 0)
    {v : σ → X.ι → ℂ} (hv : ∀ j, v j ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i) :
    ∃ p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X (MultiDual σ), p.base = x ∧ dirsAff p i = v := by
  simp_rw [SAV.PV.mem_tangent_aff X hi] at hv
  let z : X.ι → MultiDual σ := fun k => (X.aff x i k, fun j => v j k)
  have hzi : z i = 1 := by
    exact TrivSqZeroExt.ext (by dsimp only [z, Conjectures.Bsd.ShaAvApproxBaseV1.PVH.aff]; exact div_self hi) (funext fun j => (hv j).1)
  have hz {d : ℕ} {f : MvPolynomial X.ι ℂ}
      (hf : f.IsHomogeneous d) (h : ∀ y, f.eval (X.coord y) = 0) : aeval z f = 0 := by
    apply TrivSqZeroExt.ext
    · rw [MultiDual.fst_aeval]
      exact SAV.PV.eval_aff_eq_zero X hf h x i
    · funext j
      rw [MultiDual.snd_aeval]
      exact (hv j).2 d f hf h
  obtain ⟨q, hq, he⟩ := SAV.PV.exists_inf_aff X x hi z hzi (fun _ => rfl) hz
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
    dirsAff (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p (testDir c)) i u = ∑ j, c j • dirsAff p i j := by
  funext k
  dsimp only [dirsAff, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map]; rw [← Conjectures.Bsd.ShaAvApproxBaseV1.Aug.map_inverse (testDir c), ← map_mul]; change TrivSqZeroExt.snd (testDir c (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff p i k)) u = (∑ j, c j • dirsAff p i j) k; rw [testDir, TrivSqZeroExt.snd_map, Finset.sum_apply]
  rfl

lemma linearIndependent_dirsAff_iff (hi : X.coord p.base i ≠ 0) :
    LinearIndependent ℂ (dirsAff p i) ↔
      ∀ c, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p (testDir c) = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p (testDir 0) → ∀ j, c j = 0 := by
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
    LinearIndependent ℂ (SAV.PV.Inf.dirs p) ↔ LinearIndependent ℂ (dirsAff p i) := by
  rw [← dirsAff_lead, linearIndependent_dirsAff_iff p (by change X.coord p.base (X.lead p.base) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero), linearIndependent_dirsAff_iff p hi]

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Lower ====
section
/-!
# Lower Hilbert bound from a transverse intersection

At each point of the intersection we can use linear combinations of the
equations as local parameters. Their monomials times separators contribute
to a lower bound for the Hilbert function, via triangularity in formal arcs
based at all points of the intersection.
-/

namespace SAV.CI

open MvPowerSeries

private lemma single_induction {σ : Type*}
    {motive : (σ →₀ ℕ) → Prop} (a : σ →₀ ℕ)
    (zero : motive 0)
    (step : ∀ i b, motive b → motive (b + Finsupp.single i 1)) :
    motive a := by
  refine Finsupp.induction₂ a zero (fun i n b _ hn ih => ?_)
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih => rw [Finsupp.single_add, ← add_assoc]; exact step _ _ ih

variable [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit] {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV} {M d : ℕ} {f : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → X.pts → ℂ}
  (hf : ∀ i, f i ∈ X.toPV.forms d) (ht : Conjectures.Bsd.ShaAvApproxBaseV1.Transverse X.toPV d f)
  (hM : ∀ n, Conjectures.Bsd.ShaAvApproxBaseV1.CI.Interp X.toPV d f (M+n*d))

variable (ξ : zeros f → Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)))
  (hb : ∀ x, (ξ x).base = x)
  (hv : ∀ x, LinearIndependent ℂ (SAV.PV.Inf.velocity (ξ x)))

include hf ht hb hv

/-- A degree `d` form vanishing everywhere on the intersection,
with prescribed linear component at one of its points. -/
private lemma exists_linear (x : zeros f) (goal : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ) :
    ∃ q ∈ X.toPV.forms d,
      (∀ y, constantCoeff (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form (ξ y) d q) = 0) ∧
      ∀ j, coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form (ξ x) d q) = goal j := by
  let A := Matrix.of fun i (j : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) =>
    coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form (ξ x) d (f i))
  have hinv : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne,
      ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hne, h⟩
    apply hne
    refine (SAV.AV.transverseAt_iff_form X hf (ξ x) (hb x) (hv x)).mp
      (ht _ x.property) v (fun i => ?_)
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrFun h i
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hinv goal
  have hm (i : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) : c i • f i ∈ X.toPV.forms d := (X.toPV.forms d).smul_mem _ (hf i)
  refine ⟨∑ i, c i • f i, Submodule.sum_mem _ (fun i _ => hm i), ?_, ?_⟩
  · intro y
    rw [show constantCoeff _ = Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res _ from rfl, SAV.PV.Inf.res_form (ξ y), hb, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by change c i * f i y = 0; rw [y.property i, mul_zero]
  · intro j
    rw [SAV.PV.Inf.form_sum (ξ x) _ (fun i _ => hm i), map_sum]
    simp_rw [SAV.PV.Inf.form_smul (ξ x) _ (hf _), map_smul]
    exact congrFun hc j

include hM

open Classical in
private lemma exists_initial (x : zeros f) {a : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) →₀ ℕ} {n : ℕ} (hn : a.degree ≤ n) :
    ∃ w : X.toPV.forms (M+n*d), ∀ y, Initial (SAV.PV.Inf.formLinear (ξ y) _ w) a (if y = x then 1 else 0) := by
  induction a using single_induction generalizing n with
  | zero =>
    obtain ⟨w, hw, he⟩ := (hM n).surj (fun y => if y = x then 1 else 0)
    refine ⟨⟨w, hw⟩, fun y => Initial.of_constant ?_⟩
    rw [SAV.PV.Inf.formLinear_apply (ξ y), show constantCoeff _ = Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res _ from rfl, SAV.PV.Inf.res_form (ξ y), hb]
    exact he y
  | step i b ih =>
    rw [map_add, Finsupp.degree_single] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le_succ hn)
    obtain ⟨q, hq, hz, hlin⟩ := exists_linear hf ht ξ hb hv x
      (fun j => if j = i then 1 else 0)
    rw [Nat.succ_mul, ← add_assoc]
    refine ⟨⟨_, SAV.PV.mul_mem X.toPV w.property hq⟩, fun y => ?_⟩
    rw [SAV.PV.Inf.formLinear_apply (ξ y), Subtype.coe_mk, SAV.PV.Inf.form_mul (ξ y) w.property hq]
    refine (hw y).mul_linear (hz y) i (fun hne => ?_)
    have : y = x := by simpa using hne
    exact this ▸ hlin

lemma lower (n : ℕ) :
    (zeros f).ncard * (n + (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)).choose (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) ≤ Module.finrank ℂ (X.toPV.forms (M+n*d)) := by
  classical
  let I := zeros f × {a : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) →₀ ℕ // a.degree ≤ n}
  choose w hw using fun i : I => exists_initial hf ht hM ξ hb hv i.1 i.2.property
  have li : LinearIndependent ℂ w := by
    refine triangular (fun i => i.2.val.degree)
      (fun i => (coeff i.2.val).comp (SAV.PV.Inf.formLinear (ξ i.1) _)) w ?_ ?_
    · intro i
      rw [LinearMap.comp_apply, (hw i i.1).coeff_eq _ le_rfl]
      simp
    · intro i j hle hne
      rw [LinearMap.comp_apply, (hw j i.1).coeff_eq _ hle]
      split
      · rename_i h
        rw [if_neg (show i.1 ≠ j.1 from fun h' => hne (Prod.ext h' (Subtype.ext h)))]
      · rfl
  letI : Finite I := li.finite
  letI := Fintype.ofFinite I
  have hc := li.fintype_card_le_finrank
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_coe_set_eq,
    Taylor.card_degree_le, Nat.card_fin] at hc
  exact hc

end SAV.CI
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
