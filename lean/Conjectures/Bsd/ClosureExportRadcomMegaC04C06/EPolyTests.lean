import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.ZonalCoords

/-!
Faithful plain-term signature export for `Eul.Poly`, `Eul.DiffOp`, `Eul.Test`,
`Eul.gram`, `Pen.ep`, `Tests.Valid`, `Tests.Good`, and `Tests.Tagged` over
`TowerUnified.{Pen, Tests}` and `SeedC06.Eul.{Edge, Batch, footprint}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
QMat/Analysis.lean, HMat/Analysis.lean, C06/EPoly/{Poly,Line,DiffOp,Along,Shell}.lean,
C06/QGram/Defs.lean, C06/Euler/Defs.lean, C06/Tagged.lean, Cat/Tensor/Extra.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open scoped Quaternion RealInnerProductSpace BigOperators
open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC06.Eul Conjectures.Bsd.TowerUnified

/-! ## 1. Frobenius norm & inner product on `SeedC03.HMat` (`{QMat,HMat}/Analysis.lean`) -/

private lemma quat_re_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (⟨⟨fun q : ℍ => q.re, rfl⟩, fun _ _ => rfl⟩ : ℍ →+ ℝ) f s

private lemma qmat_inner_eq_sum {ι κ : Type} {A : QMat ι κ} {s : Finset ι} {t : Finset κ}
    (hs : A.Rows s) (ht : A.Cols t) (B : QMat ι κ) :
    (A * B.adj).tr = ∑ i ∈ s, ∑ j ∈ t, ⟪A i j, B i j⟫ := by
  rw [QMat.tr]
  have hfin : ∀ i, i ∉ s → ((A * B.adj) i i).re = 0 := by
    intro i hi
    have hz : (A * B.adj) i i = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]
      intro j
      have h0 : A i j = 0 := by
        by_contra hne
        exact hi (hs hne)
      rw [h0, zero_mul]
    simp [hz]
  rw [finsum_eq_sum_of_support_subset _ (fun i hi => by
    by_contra hni; exact hi (hfin i hni))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QMat.mul_apply]
  rw [finsum_eq_sum_of_support_subset _ (fun j hj => by
    by_contra hnj
    have h0 : A i j = 0 := by by_contra hne; exact hnj (ht hne)
    exact hj (by dsimp only; rw [h0, zero_mul]))]
  rw [quat_re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QMat.adj_apply, Quaternion.inner_def]

private lemma qmat_exists_rows {ι κ : Type} (A : QMat ι κ) : ∃ s : Finset ι, A.Rows s := by
  obtain ⟨s, _, h⟩ := A.isFinite
  exact ⟨s, fun _ _ hz => (h hz).1⟩

private lemma qmat_exists_cols {ι κ : Type} (A : QMat ι κ) : ∃ t : Finset κ, A.Cols t := by
  obtain ⟨_, t, h⟩ := A.isFinite
  exact ⟨t, fun _ _ hz => (h hz).2⟩

private lemma qmat_tr_comm {ι κ : Type} (A : QMat ι κ) (B : QMat κ ι) :
    (A * B).tr = (B * A).tr := by
  obtain ⟨s, hs⟩ := qmat_exists_rows A
  obtain ⟨t, ht⟩ := qmat_exists_cols A
  have hL : (A * B).tr = ∑ i ∈ s, ∑ j ∈ t, (A i j * B j i).re := by
    rw [QMat.tr, finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hni
      have hz : (A * B) i i = 0 := by
        rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]
        intro j
        have h0 : A i j = 0 := by by_contra h; exact hni (hs h)
        rw [h0, zero_mul]
      simp [hz] at hi)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (fun j hj => by
      by_contra hnj
      have h0 : A i j = 0 := by by_contra h; exact hnj (ht h)
      exact hj (by dsimp only; rw [h0, zero_mul]))]
    exact quat_re_sum t _
  have hR : (B * A).tr = ∑ j ∈ t, ∑ i ∈ s, (B j i * A i j).re := by
    rw [QMat.tr, finsum_eq_sum_of_support_subset _ (fun j hj => by
      by_contra hnj
      have hz : (B * A) j j = 0 := by
        rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]
        intro i
        have h0 : A i j = 0 := by by_contra h; exact hnj (ht h)
        rw [h0, mul_zero]
      simp [hz] at hj)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (fun i hi => by
      by_contra hni
      have h0 : A i j = 0 := by by_contra h; exact hni (hs h)
      exact hi (by dsimp only; rw [h0, mul_zero]))]
    exact quat_re_sum s _
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring

private lemma qmatAddLeft {ι κ : Type} [DecidableEq ι] (A B C : QMat ι κ) :
    ((A + B) * C.adj).tr = (A * C.adj).tr + (B * C.adj).tr := by
  rw [QMat.add_mul]
  obtain ⟨s, hs⟩ := qmat_exists_rows A
  obtain ⟨s', hs'⟩ := qmat_exists_rows B
  have hmul_rows : ∀ M : QMat ι κ, M.Rows (s ∪ s') → (M * C.adj).Rows (s ∪ s') := by
    intro M hM i j hne; by_contra hi
    have hz : (M * C.adj) i j = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]
      intro k
      have h0 : M i k = 0 := by by_contra h; exact hi (hM h)
      rw [h0, zero_mul]
    exact hne hz
  have hA := hs.mono (Finset.subset_union_left (s₂ := s'))
  have hB := hs'.mono (Finset.subset_union_right (s₁ := s))
  rw [QMat.tr, QMat.tr, QMat.tr]
  have hsum : ∀ (M : QMat ι ι), M.Rows (s ∪ s') →
      (∑ᶠ i, (M i i).re) = ∑ i ∈ s ∪ s', (M i i).re := by
    intro M hM
    exact finsum_eq_sum_of_support_subset _ fun i hi => by
      by_contra hni
      have h0 : M i i = 0 := by by_contra h; exact hni (hM h)
      exact hi (by dsimp only; rw [h0]; rfl)
  rw [hsum _ (fun i j h => by
    by_contra hni
    have hz1 : (A * C.adj) i j = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
      have h0 : A i k = 0 := by by_contra hk; exact hni (hA hk)
      rw [h0, zero_mul]
    have hz2 : (B * C.adj) i j = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
      have h0 : B i k = 0 := by by_contra hk; exact hni (hB hk)
      rw [h0, zero_mul]
    exact h (by simp [QMat.add_apply, hz1, hz2])), hsum _ (hmul_rows A hA), hsum _ (hmul_rows B hB)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [QMat.add_apply]

private def qmatInnerCore (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    InnerProductSpace.Core ℝ (QMat ι κ) := {
  inner := fun A B => (A * B.adj).tr
  conj_inner_symm := fun A B => by
    change (B * A.adj).tr = (A * B.adj).tr
    obtain ⟨s, hs⟩ := qmat_exists_rows A
    obtain ⟨t, ht⟩ := qmat_exists_cols A
    obtain ⟨s', hs'⟩ := qmat_exists_rows B
    obtain ⟨t', ht'⟩ := qmat_exists_cols B
    have ha := qmat_inner_eq_sum (hs.mono (Finset.subset_union_left (s₂ := s')))
      (ht.mono (Finset.subset_union_left (s₂ := t'))) B
    have hb := qmat_inner_eq_sum (hs'.mono (Finset.subset_union_right (s₁ := s)))
      (ht'.mono (Finset.subset_union_right (s₁ := t))) A
    rw [hb, ha]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  smul_left := fun A B r => by
    change ((r • A) * B.adj).tr = r * (A * B.adj).tr
    rw [QMat.smul_mul]
    simp only [QMat.tr, QMat.smul_apply, Quaternion.re_smul, smul_eq_mul]
    exact (mul_finsum _ _).symm, add_left := qmatAddLeft
  re_inner_nonneg := fun A => by
    obtain ⟨s, hs⟩ := qmat_exists_rows A
    obtain ⟨t, ht⟩ := qmat_exists_cols A
    change 0 ≤ (A * A.adj).tr
    rw [qmat_inner_eq_sum hs ht]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  definite := fun A h => by
    obtain ⟨s, hs⟩ := qmat_exists_rows A
    obtain ⟨t, ht⟩ := qmat_exists_cols A
    change (A * A.adj).tr = 0 at h
    rw [qmat_inner_eq_sum hs ht] at h
    apply QMat.ext; intro i j
    by_cases hne : A i j = 0
    · exact hne
    have hi := hs hne
    have hj := ht hne
    have h0 : ⟪A i j, A i j⟫ = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => real_inner_self_nonneg).mp h i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => real_inner_self_nonneg).mp h1 j hj
    exact inner_self_eq_zero.mp h0 }

instance : NormedAddCommGroup (QMat ℕ ℕ) := (qmatInnerCore ℕ ℕ).toNormedAddCommGroup
instance : InnerProductSpace ℝ (QMat ℕ ℕ) := .ofCore (qmatInnerCore ℕ ℕ).toCore

instance : NormedAddCommGroup (HMat ℕ) :=
  NormedAddCommGroup.induced _ _ HMat.matLinear HMat.mat_injective

instance : InnerProductSpace ℝ (HMat ℕ) :=
  InnerProductSpace.induced HMat.matLinear

/-! ## 2. Real polynomials, differential operators, and shells (`C06/EPoly/*.lean`) -/

namespace Eul

private def polySA (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Subalgebra ℝ (X → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun L : X →L[ℝ] ℝ => ⇑L)

/-- Real-valued polynomial functions generated by continuous linear forms (`C06/EPoly/Poly.lean:28`). -/
def Poly (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := ↥(polySA X)

namespace Poly

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : CommRing (Poly X) := inferInstanceAs (CommRing (polySA X))
instance : Algebra ℝ (Poly X) := inferInstanceAs (Algebra ℝ (polySA X))
instance : FunLike (Poly X) X ℝ where
  coe p := (p : polySA X).val
  coe_injective := Subtype.val_injective

def lin (L : X →L[ℝ] ℝ) : Poly X := ⟨⇑L, Algebra.subset_adjoin ⟨L, rfl⟩⟩

def ev (x : X) : Poly X →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : X => ℝ) x).comp (polySA X).val

end Poly

/-- Constant-coefficient differential operators (`C06/EPoly/DiffOp.lean:24`). -/
def DiffOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  SymmetricAlgebra ℝ X

namespace DiffOp

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance : CommRing (DiffOp X) := inferInstanceAs (CommRing (SymmetricAlgebra ℝ X))
instance : Algebra ℝ (DiffOp X) := inferInstanceAs (Algebra ℝ (SymmetricAlgebra ℝ X))

def d : X →ₗ[ℝ] DiffOp X := SymmetricAlgebra.ι ℝ X

def lift {R : Type*} [CommSemiring R] [Algebra ℝ R] (f : X →ₗ[ℝ] R) : DiffOp X →ₐ[ℝ] R :=
  SymmetricAlgebra.lift f

def push (L : X →L[ℝ] Y) : DiffOp X →ₐ[ℝ] DiffOp Y := lift (d.comp L.toLinearMap)

def On (A : DiffOp (HMat ℕ)) (s : Finset ℕ) : Prop :=
  ∀ ⦃f : HMat ℕ →L[ℝ] HMat ℕ⦄, (∀ x : HMat ℕ, x.On s → f x = x) → push f A = A

end DiffOp

/-- Polynomial directional derivative via coefficient 1 of line restriction (`C06/EPoly/Line.lean`). -/
def directional (v : HMat ℕ) (p : Poly (HMat ℕ)) (x : HMat ℕ) : ℝ :=
  deriv (fun t : ℝ => p (x + t • v)) 0

/-- Differential-operator action on polynomials via `SymmetricAlgebra.lift` (`C06/EPoly/DiffOp.lean`). -/
def diffOpApply (A : DiffOp (HMat ℕ)) (p : Poly (HMat ℕ)) (x : HMat ℕ) : ℝ :=
  letI := Classical.propDecidable
  if h : ∃ f : DiffOp (HMat ℕ) →ₐ[ℝ] Module.End ℝ (Poly (HMat ℕ)),
      ∀ (v : HMat ℕ) (q : Poly (HMat ℕ)) (y : HMat ℕ), f (DiffOp.d v) q y = directional v q y
  then h.choose A p x
  else 0

/-- Affinity along a direction (`C06/EPoly/Along.lean:22`). -/
def PolyAlong (p : Poly (HMat ℕ)) (v : HMat ℕ) : Prop :=
  diffOpApply (DiffOp.d v ^ 2) p = 0

/-- Depends only on projection to tinted matrices supported on `s` (`C06/EPoly/Shell.lean:15`). -/
structure PolyPins (p : Poly (HMat ℕ)) (s : Finset ℕ) : Prop where
  same {W V : HMat ℕ} : (∀ X : HMat ℕ, X.Tint → X.On s → ⟪W, X⟫ = ⟪V, X⟫) → p W = p V

/-- Shell polynomial (`C06/EPoly/Shell.lean:19`). -/
structure PolyShell (p : Poly (HMat ℕ)) (s : Finset ℕ) : Prop extends PolyPins p s where
  along {x : QRow ℕ} {c : Color} : x.TintRay c → PolyAlong p x.sq

/-- Nonnegative on the future PSD cone from `W` (`C06/EPoly/Shell.lean:23`). -/
def PolySunny (p : Poly (HMat ℕ)) (W : HMat ℕ) : Prop :=
  ∀ ⦃V : HMat ℕ⦄, W ≤ V → 0 ≤ p V

/-- Shell polynomial fitting prescribed values, when possible (`C06/EPoly/Shell.lean:119`). -/
def fit (s : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Poly (HMat ℕ) :=
  Classical.epsilon fun p => PolyShell p s ∧ Set.EqOn p f D

/-- Square derivative (`C06/EPoly/Shell.lean:169`). -/
def ux (x : QRow ℕ) : DiffOp (HMat ℕ) := DiffOp.d x.sq

/-- Bracket on rows (`C06/EPoly/Shell.lean:172`). -/
def bra (x y : QRow ℕ) : DiffOp (HMat ℕ) := ux (x - y) - ux x - ux y

/-- Bracket on coordinates (`C06/EPoly/Shell.lean:175`). -/
abbrev br (i j : ℕ) : DiffOp (HMat ℕ) := bra (QMat.unitRow i) (QMat.unitRow j)

/-! ## 3. Quaternionic test systems & Gram (`C06/QGram/Defs.lean`) -/

/-- Polynomial system indexed by edge batches (`C06/QGram/Defs.lean:13`). -/
abbrev PSys := Finset Edge → Poly (HMat ℕ)

/-- Tensorial polynomial system (`C06/QGram/Defs.lean:17`). -/
structure Tensorial (J : PSys) (s : Finset ℕ) (P : PSys) : Prop where
  shell {S : Finset Edge} (h : Fresh s S) : PolyShell (P S) (s ∪ footprint S)
  split {S T : Finset Edge} {W U : HMat ℕ} :
    Fresh s S → Fresh (s ∪ footprint S) T →
    W.On (s ∪ footprint S) → U.On (footprint T) →
    P (S ∪ T) (W + U) = P S W * J T U

/-- Moments of a quaternionic test system (`C06/QGram/Defs.lean:25`). -/
structure Moments (J : PSys) : Prop where
  diag (e : Edge) (r t : ℝ) :
    J {e} (r • HMat.diagId {e.a} + t • HMat.diagId {e.b}) = r + t
  one {e E : Edge} :
    e.Reads E → color E.b = color E.a →
    diffOpApply (br E.b E.a) (J {e}) 0 = -2 * E.q.re
  two {e f E F : Edge} :
    Disjoint e.supp f.supp →
    e.Reads E → f.Reads F →
    color E.b = color F.a → color F.b = color E.a →
    diffOpApply (br E.b F.a * br F.b E.a) (J {e, f}) 0 = -2 * (F.q * E.q).re
  three {e f g E F G : Edge} :
    Disjoint e.supp f.supp → Disjoint e.supp g.supp → Disjoint f.supp g.supp →
    e.Reads E → f.Reads F → g.Reads G →
    color E.b = color F.a → color F.b = color G.a → color G.b = color E.a →
    diffOpApply (br E.b F.a * br F.b G.a * br G.b E.a) (J {e, f, g}) 0 =
      -2 * (G.q * F.q * E.q).re

/-- Quaternionic test system (`C06/QGram/Defs.lean:42`). -/
structure EulTest (J : PSys) : Prop extends Tensorial J ∅ J, Moments J where
  emp : J ∅ = 1

/-- Positivity on extension at width `W` (`C06/QGram/Defs.lean:46`). -/
structure PositiveAt (s : Finset ℕ) (P : PSys) (W : HMat ℕ) : Prop where
  on : W.On s
  sunny {S : Finset Edge} (h : Fresh s S) : PolySunny (P S) W

end Eul

/-! ## 4. Unified pencil predicates & `Tests.{Valid, Good, Tagged}` (`C06/Euler/Defs.lean`, `C06/Tagged.lean`) -/

/-- Exactness & domain predicates on `TowerUnified.Pen` (`Pencil/{Core,ProdDefs,Sound}.lean`). -/
structure PenWidths {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C) : Prop where
  width {u : SeedEcTower.HMat ℕ} : u ∈ F.dom → u.Width F.supp

structure PenDomain {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C) : Prop extends PenWidths F where
  upper {u v : SeedEcTower.HMat ℕ} : u ∈ F.dom → v.Width F.supp → u ≤ v → v ∈ F.dom
  lower {u : SeedEcTower.HMat ℕ} : u ∈ F.dom →
    ∃ q : ℚ, 0 < q ∧ u - (q : ℝ) • SeedEcTower.HMat.diagId F.supp ∈ F.dom

structure PenLexAt {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C)
    (u d : SeedEcTower.HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Exact (F.col u d s t) (F.row u d s t)

structure PenLex {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C) : Prop
    extends PenDomain F, F.Act where
  lexAt {u d : SeedEcTower.HMat ℕ} {s t : T.A} :
    u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → PenLexAt F u d s t

structure PenEx {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C) : Prop extends PenLex F where
  epi {u d : SeedEcTower.HMat ℕ} {s t : T.A} :
    u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

structure PenLinear {T : SeedEcTower.Tower} {C : Sheet} [C.Linear KB] (F : Pen T C) : Prop where
  map_sca {u : SeedEcTower.HMat ℕ} : u ∈ F.dom → ∀ a : KB,
    F.map u u (algebraMap KB T.A a) = (F.obj u).sca a

structure PenFine {T : SeedEcTower.Tower} {C : Sheet} [C.Linear KB] (F : Pen T C) : Prop
    extends PenEx F, PenLinear F where
  nonempty : F.dom.Nonempty

structure PenIsOne {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] [C.Linear KB] (F : Pen T C) : Prop
    extends PenEx F, PenLinear F where
  supp : F.supp = ∅
  dom : F.dom = {0}
  obj : F.obj 0 = 1

def penBoxDom (D E : Set (SeedEcTower.HMat ℕ)) : Set (SeedEcTower.HMat ℕ) :=
  {w | ∃ u ∈ D, ∃ v ∈ E, w = u + v}

structure PenJoint {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] (H F G : Pen T C) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v : SeedEcTower.HMat ℕ} : u ∈ F.dom → v ∈ G.dom → u + v ∈ H.dom
  obj {u v : SeedEcTower.HMat ℕ} : u ∈ F.dom → v ∈ G.dom → H.obj (u + v) = F.obj u * G.obj v
  map {u u' v v' : SeedEcTower.HMat ℕ} {s t : T.A} :
    u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u' - u) → t ∈ T.H (v' - v) →
    H.map (u + v) (u' + v') (s * t) = F.map u u' s * G.map v v' t

structure PenProduct {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] (H F G : Pen T C) : Prop
    extends PenJoint H F G where
  dom : H.dom = Pen.hull (F.supp ∪ G.supp) (penBoxDom F.dom G.dom)

/-- Euler polynomial of a pencil module with respect to an additive invariant (`C06/Euler/Defs.lean:20`). -/
def penEp {T : SeedEcTower.Tower} {C : Sheet} (F : Pen T C) (ν : C.Ob → ℝ) :
    Eul.Poly (HMat ℕ) :=
  Eul.fit F.supp ((HMatEquiv ℕ) ⁻¹' F.dom) (fun w => ν (F.obj (HMatEquiv ℕ w)))

/-- Test Euler system (`C06/Euler/Defs.lean:43`). -/
def testsEp {T : SeedEcTower.Tower} {C : Sheet} (Y : Tests T C) (ν : C.Ob → ℝ) : Eul.PSys :=
  fun S => penEp (Y S) ν

/-- Rank Euler system of a test family (`C06/Euler/Defs.lean:47`). -/
abbrev testsJ {T : SeedEcTower.Tower} {C : Sheet} [C.Length] (Y : Tests T C) : Eul.PSys :=
  testsEp Y Ob.rk

/-- Valid quaternionic test family (`C06/Euler/Defs.lean:52`). -/
structure TestsValid {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] [C.Linear KB]
    (Y : Tests T C) : Prop where
  fine {S : Finset Edge} : Batch S → PenFine (Y S)
  supp {S : Finset Edge} : Batch S → (Y S).supp = footprint S
  diag (e : Edge) {a b : ℚ} : 0 < a + b →
    a • SeedEcTower.HMat.diagId {e.a} + b • SeedEcTower.HMat.diagId {e.b} ∈ (Y {e}).dom
  product {S S' : Finset Edge} : Batch S → Batch S' → Disjoint (footprint S) (footprint S') →
    PenProduct (Y (S ∪ S')) (Y S) (Y S')
  emp : PenIsOne (Y ∅)

/-- Good quaternionic test family (`C06/Euler/Defs.lean:62`). -/
structure TestsGood {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length]
    (Y : Tests T C) : Prop extends TestsValid Y where
  test : Eul.EulTest (testsJ Y)

/-- Object color predicate (`Cat/Tensor/Extra.lean:24`). -/
inductive ObColors {C : Sheet} [C.Tensor] [C.Tag] : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → ObColors (X.tag r) s
  | one (s : Set ℝ) : ObColors 1 s
  | of_zero (h : ∀ Z : C.Ob, (0 : C.Ob).Apart Z) (s : Set ℝ) : ObColors 0 s
  | mul {X Y : C.Ob} {s : Set ℝ} : ObColors X s → ObColors Y s → ObColors (X * Y) s

/-- Tagged quaternionic test family (`C06/Tagged.lean:14`). -/
def TestsTagged {T : SeedEcTower.Tower} {C : Sheet} [C.Tensor] [C.Tag]
    (Y : Tests T C) : Prop :=
  ∀ ⦃S : Finset Edge⦄, Batch S → (Y S).All (fun X => ObColors X (⋃ e ∈ S, {(e.a : ℝ)}))

end Conjectures.Bsd.RadcomMegaC04C06
