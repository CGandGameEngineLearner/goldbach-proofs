import Conjectures.Bsd.S3P761CommonSupply.M05OriCompass
import Conjectures.Bsd.S3P761CommonSupply.M08EPolySubstHomog

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Skeleton.lean (`Skeleton`) and
   RADCOM/C06/Orientation/Skeleton/Thread.lean (`Skeleton.traced`). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion RealInnerProductSpace
open Equiv (Perm)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul
  (DiffOp PolyShell PolySunny ux bra diffOpApply diffOpApply_eq_smul)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop

/-! ## Bridge between `SeedEcTower.Color` and `SeedC03.Color` -/

def toC03Color : Conjectures.Bsd.SeedEcTower.Color → Conjectures.Bsd.SeedC03.Color
  | .E => .E
  | .M => .M

lemma toC03Color_color (i : ℕ) :
    toC03Color (Conjectures.Bsd.SeedEcTower.color i) = Conjectures.Bsd.SeedC03.color i := by
  by_cases h : i % 2 = 0 <;>
    simp [Conjectures.Bsd.SeedEcTower.color, Conjectures.Bsd.SeedC03.color, toC03Color, h]

/-! ## Permutation renaming on `QRow ℕ` and `HMat ℕ` -/

/-- Permute the column indices of a row vector by `σ`. -/
def renR (x : QRow ℕ) (σ : Perm ℕ) : QRow ℕ where
  toMatrix u j := x u (σ.symm j)
  isFinite := by
    obtain ⟨s, t, hst⟩ := x.isFinite
    refine ⟨s, t.image σ, fun {u j} h => ?_⟩
    have hm := hst h
    exact ⟨hm.1, Finset.mem_image.mpr ⟨σ.symm j, hm.2, Equiv.apply_symm_apply σ j⟩⟩

@[simp] lemma renR_apply (x : QRow ℕ) (σ : Perm ℕ) (u : Unit) (j : ℕ) :
    renR x σ u j = x u (σ.symm j) := rfl

/-- Permute both row and column indices of a Hermitian matrix by `σ`. -/
def hmatRen (W : HMat ℕ) (σ : Perm ℕ) : HMat ℕ where
  mat :=
    { toMatrix := fun i j => W.mat (σ.symm i) (σ.symm j)
      isFinite := by
        obtain ⟨s, t, hst⟩ := W.mat.isFinite
        refine ⟨s.image σ, t.image σ, fun {i j} h => ?_⟩
        have hm := hst h
        exact ⟨Finset.mem_image.mpr ⟨σ.symm i, hm.1, Equiv.apply_symm_apply σ i⟩,
               Finset.mem_image.mpr ⟨σ.symm j, hm.2, Equiv.apply_symm_apply σ j⟩⟩ }
  adj_mat := by
    apply QMat.ext; intro i j
    change star (W.mat (σ.symm j) (σ.symm i)) = W.mat (σ.symm i) (σ.symm j)
    have h := congrArg (fun M : QMat ℕ ℕ => M (σ.symm i) (σ.symm j)) W.adj_mat
    exact h

@[simp] lemma hmatRen_apply (W : HMat ℕ) (σ : Perm ℕ) (i j : ℕ) :
    (hmatRen W σ).mat i j = W.mat (σ.symm i) (σ.symm j) := rfl

private lemma renR_unitRow (σ : Perm ℕ) (i : ℕ) :
    renR (QMat.unitRow i) σ = QMat.unitRow (σ i) := by
  apply QMat.ext; intro u j
  rw [renR_apply]
  by_cases h : j = σ i
  · subst h; simp [QMat.unitRow, QMat.single_apply]
  · have h2 : σ.symm j ≠ i := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
    simp [QMat.unitRow, QMat.single_apply, h, h2]

private lemma renR_scalar_mul (σ : Perm ℕ) (q : ℍ) (x : QRow ℕ) :
    renR (QMat.scalar q * x) σ = QMat.scalar q * renR x σ := by
  apply QMat.ext; intro u j
  rw [renR_apply, QMat.mul_apply, QMat.mul_apply]
  have h1 : ∀ y : QRow ℕ, ∀ k : ℕ, (∑ᶠ r : Unit, QMat.scalar q u r * y r k) = q * y u k := by
    intro y k
    rw [finsum_eq_single _ u (fun r hr => by cases u; cases r; exact (hr rfl).elim)]
    simp [QMat.scalar]
  rw [h1, h1, renR_apply]

private lemma renR_sub (σ : Perm ℕ) (x y : QRow ℕ) :
    renR (x - y) σ = renR x σ - renR y σ := by
  apply QMat.ext; intro u j; rfl

private lemma renR_zero (σ : Perm ℕ) : renR 0 σ = 0 := by
  apply QMat.ext; intro u j; rfl

private lemma sq_renR (σ : Perm ℕ) (x : QRow ℕ) :
    (renR x σ).sq = hmatRen x.sq σ := by
  apply HMat.ext; apply QMat.ext; intro i j
  rw [hmatRen_apply]
  change ((renR x σ).adj * renR x σ) i j = (x.adj * x) (σ.symm i) (σ.symm j)
  rw [QMat.mul_apply, QMat.mul_apply]
  rw [finsum_eq_single _ () (fun k hk => by cases k; exact (hk rfl).elim)]
  rw [finsum_eq_single _ () (fun k hk => by cases k; exact (hk rfl).elim)]
  rfl

private lemma hmatRen_norm_le (σ : Perm ℕ) (W : HMat ℕ) : ‖hmatRen W σ‖ ≤ ‖W‖ := by
  obtain ⟨s, t, hst⟩ := W.mat.isFinite
  let u := s ∪ t
  have huR : W.mat.Rows u := fun _ _ h => Finset.mem_union_left _ (hst h).1
  have huC : W.mat.Cols u := fun _ _ h => Finset.mem_union_right _ (hst h).2
  let v := u.image σ
  have hvR : (hmatRen W σ).mat.Rows v := fun i j h => by
    rw [hmatRen_apply] at h
    exact Finset.mem_image.mpr ⟨σ.symm i, huR h, Equiv.apply_symm_apply σ i⟩
  have hvC : (hmatRen W σ).mat.Cols v := fun i j h => by
    rw [hmatRen_apply] at h
    exact Finset.mem_image.mpr ⟨σ.symm j, huC h, Equiv.apply_symm_apply σ j⟩
  have hnorm_sq : ∀ A : HMat ℕ, ∀ w : Finset ℕ, A.mat.Rows w → A.mat.Cols w →
      ‖A‖ ^ 2 = ∑ i ∈ w, ∑ j ∈ w, ‖A.mat i j‖ ^ 2 := by
    intro A w hR hC
    change ‖A.mat‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    change (A.mat * A.mat.adj).tr = _
    have htr : (A.mat * A.mat.adj).tr = ∑ i ∈ w, ((A.mat * A.mat.adj) i i).re := by
      unfold QMat.tr
      rw [finsum_eq_sum_of_support_subset _ (s := w)]
      intro i hi; by_contra hni; apply hi
      have h0 : (A.mat * A.mat.adj) i i = 0 := by
        rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
        have hk : A.mat i k = 0 := by by_contra hne; exact hni (hR hne)
        simp [hk]
      change ((A.mat * A.mat.adj) i i).re = 0
      rw [h0]; rfl
    rw [htr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (s := w)]
    · have hre : ∀ (z : Finset ℕ) (f : ℕ → ℍ), (∑ j ∈ z, f j).re = ∑ j ∈ z, (f j).re := by
        intro z f; classical
        induction z using Finset.induction_on with
        | empty => simp
        | insert a z ha ih => simp [Finset.sum_insert ha, ih]
      rw [hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (A.mat i j * star (A.mat i j)).re = ‖A.mat i j‖ ^ 2
      rw [← Quaternion.inner_def, real_inner_self_eq_norm_sq]
    · intro j hj; by_contra hnj; apply hj
      have h0 : A.mat i j = 0 := by by_contra hne; exact hnj (hC hne)
      simp [h0]
  have heq : ‖hmatRen W σ‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [hnorm_sq (hmatRen W σ) v hvR hvC, hnorm_sq W u huR huC]
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmatRen_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact le_of_sq_le_sq heq.le (norm_nonneg _)

/-- Continuous linear map `W ↦ hmatRen W σ` on `HMat ℕ`. -/
private def cl (σ : Perm ℕ) : HMat ℕ →L[ℝ] HMat ℕ :=
  LinearMap.mkContinuous
    { toFun := fun W => hmatRen W σ
      map_add' := fun W V => by apply HMat.ext; apply QMat.ext; intro i j; rfl
      map_smul' := fun r W => by apply HMat.ext; apply QMat.ext; intro i j; rfl }
    1 (fun W => by simpa using hmatRen_norm_le σ W)

private lemma push_ux (σ : Perm ℕ) (x : QRow ℕ) :
    DiffOp.push (cl σ) (ux x) = ux (renR x σ) := by
  rw [ux, ux, DiffOp.push_d, sq_renR]
  rfl

private lemma push_bra (σ : Perm ℕ) (x y : QRow ℕ) :
    DiffOp.push (cl σ) (bra x y) = bra (renR x σ) (renR y σ) := by
  rw [bra, bra, map_sub, map_sub, push_ux, push_ux, push_ux, renR_sub]

/-! ## `Skeleton` structure (`Skeleton.lean`) -/

section
variable {κ : Type*} [Deck κ]

/-- A coherent page of shell polynomials on patterns. -/
structure Skeleton (P : Page κ) : Prop where
  shell {l} : Pattern l → PolyShell (P l) (foot l)
  sunny {l} : Pattern l → PolySunny (P l) 0
  perm {l m} : Pattern l → l.Perm m → P l = P m
  change {e f l} : Pattern (e :: l) → Pattern (f :: l) → Disjoint e.supp f.supp →
    e.kind = f.kind →
    ∃ σ : Perm ℕ, e.face.Maps f.face σ ∧
      (∀ x ∈ l, x.face.Maps x.face σ) ∧
      (∀ W, P (f :: l) (hmatRen W σ) = P (e :: l) W)
  split {l m} : Pattern (l ++ m) → ∀ {U V : HMat ℕ}, U.On (foot l) → V.On (foot m) →
    P (l ++ m) (U + V) = P l U * P m V
  diag (x : Tile κ) (s t : ℝ) : P [x] (x.face.diag s t) = s + t

end

/-! ## `Thread.lean`: cyclic brackets & `Skeleton.traced` -/

variable {κ : Type*} [Deck κ]

namespace Pick

lemma cols (p : Pick) (e : Face) : (p.row e).Cols e.supp := by
  unfold row
  have hu : (QMat.unitRow (p.axis e)).Cols e.supp := fun i j hij => by
    have heq : j = p.axis e := by
      by_contra hne
      apply hij
      simp [QMat.unitRow, QMat.single_apply]
      exact hne
    rw [heq]; exact p.axis_mem e
  split
  · intro i j hij
    have hmul : (turn (QMat.unitRow (p.axis e))) i j = qi * QMat.unitRow (p.axis e) i j := by
      rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
      simp [QMat.scalar]
    rw [hmul] at hij
    exact hu (right_ne_zero_of_mul hij)
  · exact hu

lemma tintRay (p : Pick) (e : Face) : (p.row e).TintRay (toC03Color (p.col e.shape)) := by
  have hcol : Conjectures.Bsd.SeedC03.color (p.axis e) = toC03Color (p.col e.shape) := by
    rw [← toC03Color_color, p.axis_color e]
  have hu : (QMat.unitRow (p.axis e)).TintRay (toC03Color (p.col e.shape)) := by
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have heq : j = p.axis e := by
        by_contra hne; apply hij
        simp [QMat.unitRow, QMat.single_apply]
        exact hne
      rw [heq, hcol]
    · by_cases hj : j = p.axis e
      · subst hj; simp [QMat.unitRow, QMat.single_apply]
      · simp only [QMat.unitRow, QMat.single_apply, hj, and_false, ↓reduceIte]
        exact zero_mem _
  unfold row
  split
  next h =>
    have hq : qi ∈ (toC03Color (p.col e.shape)).tintCoeff := by
      have hM : toC03Color (p.col e.shape) = Conjectures.Bsd.SeedC03.Color.M := by
        rw [← p.axis_color e, h.2]; rfl
      rw [hM]
      exact ⟨rfl, rfl⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have hmul : (turn (QMat.unitRow (p.axis e))) i j = qi * QMat.unitRow (p.axis e) i j := by
        rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
        simp [QMat.scalar]
      rw [hmul] at hij
      exact hu.color (right_ne_zero_of_mul hij)
    · have hmul : (turn (QMat.unitRow (p.axis e))) i j = qi * QMat.unitRow (p.axis e) i j := by
        rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
        simp [QMat.scalar]
      rw [hmul]
      exact mul_mem hq (hu.mem i j)
  next => exact hu

lemma axis_map {e f : Face} {σ : Perm ℕ} (h : e.Maps f σ) (p : Pick) :
    σ (p.axis e) = p.axis f := by
  cases p <;> first | exact h.a | exact h.b

lemma row_map {e f : Face} {σ : Perm ℕ} (h : e.Maps f σ) (hs : e.shape = f.shape) (p : Pick) :
    renR (p.row e) σ = p.row f := by
  simp only [row, axis_color, hs, turn]
  split
  · rw [renR_scalar_mul, renR_unitRow, p.axis_map h]
  · rw [renR_unitRow, p.axis_map h]

end Pick

open Moves Shapes

variable {l m : List (Mark κ)}

@[simp] lemma rev_ne_nil : rev l ≠ [] ↔ l ≠ [] := by simp [rev]
@[simp] lemma tiles_cons (x : Mark κ) (l) : tiles (x :: l) = x.edge :: tiles l := rfl
@[simp] lemma tiles_append (l m : List (Mark κ)) : tiles (l ++ m) = tiles l ++ tiles m :=
  List.map_append
@[simp] lemma tiles_rev (l : List (Mark κ)) : tiles (rev l) = (tiles l).reverse := by
  simp [tiles, rev, Function.comp_def]
@[simp] lemma blue_cons (x : Mark κ) (l) : blue (x :: l) = x.blue :: blue l := rfl
@[simp] lemma blue_append (l m : List (Mark κ)) : blue (l ++ m) = blue l ++ blue m :=
  List.map_append
@[simp] lemma blue_rev (l : List (Mark κ)) : blue (rev l) = rev (blue l) := by
  simp [blue, rev, Function.comp_def, ← List.map_reverse]

lemma walk_blue {a b} : Walk b (blue l) a ↔ Walk b l a := by
  induction l generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [blue_cons, walk_cons, walk_cons, Move.tgt_blue, Move.src_blue, ih]

@[simp] lemma upper_rev (l : List (Mark κ)) : upper (rev l) = lower l := rfl
@[simp] lemma lower_rev (l : List (Mark κ)) : lower (rev l) = upper l := by rw [lower, rev_rev]

lemma upper_append (h : l ≠ []) : upper (l ++ m) = upper l := by
  cases l
  · exact (h rfl).elim
  · rfl

lemma lower_append (h : m ≠ []) : lower (l ++ m) = lower m := by
  rw [lower, rev_append, upper_append (rev_ne_nil.mpr h)]
  rfl

lemma upper_ray {a b} (h : Walk b l a) : (upper l).TintRay (toC03Color b) := by
  cases l with
  | nil => exact ⟨fun _ _ hz => (hz rfl).elim, fun _ _ => zero_mem _⟩
  | cons x _ =>
    rw [(walk_cons.mp h).1]
    have t := x.pout.tintRay x.edge.face
    rw [x.edge.shape_face] at t
    exact t

lemma lower_ray {a b} (h : Walk b l a) : (lower l).TintRay (toC03Color a) :=
  upper_ray h.rev

lemma upper_cols (l : List (Mark κ)) : (upper l).Cols (foot (tiles l)) := by
  cases l with
  | nil => exact fun _ _ h => (h rfl).elim
  | cons x _ =>
    rw [tiles_cons, foot_cons]
    exact fun _ _ h => Finset.mem_union_left _ (x.pout.cols x.edge.face h)

lemma lower_cols (l : List (Mark κ)) : (lower l).Cols (foot (tiles l)) := by
  have t := upper_cols (rev l)
  rw [tiles_rev, foot_perm (List.reverse_perm _)] at t
  exact t

lemma thread_on (l : List (Mark κ)) : (thread l).On (foot (tiles l)) := by
  induction l with
  | nil => exact .one
  | cons x l ih =>
    rw [thread, tiles_cons, foot_cons]
    split
    · exact .one
    · exact .mul
        (Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_on
          (fun _ _ h => Finset.mem_union_left _ (x.pin.cols _ h))
          (fun _ _ h => Finset.mem_union_right _ (upper_cols _ h)))
        (ih.mono Finset.subset_union_right)

lemma necklace_on (l : List (Mark κ)) : (necklace l).On (foot (tiles l)) :=
  .mul (Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_on (lower_cols _) (upper_cols _)) (thread_on _)

lemma thread_cons (x) (h : l ≠ []) : thread (x :: l) = bra x.inRow (upper l) * thread l := by
  simp [thread, h]

lemma thread_append (h : l ≠ []) (g : m ≠ []) :
    thread (l ++ m) = bra (lower l) (upper m) * (thread l * thread m) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    have ne : l ++ m ≠ [] := by simp [g]
    rw [List.cons_append, thread_cons x ne]
    by_cases t : l = []
    · subst l
      have htr : thread ([x] : List (Mark κ)) = 1 := by simp [thread]
      have hlow : lower [x] = x.inRow := rfl
      rw [htr, hlow, one_mul, List.nil_append]
    · have low : lower (x :: l) = lower l := lower_append (l := [x]) t
      rw [low, ih t, thread_cons x t, upper_append t]
      rw [mul_left_comm (bra x.inRow (upper l)), mul_assoc]

lemma thread_rev (l : List (Mark κ)) : thread (rev l) = thread l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : l = []
    · subst l; simp [thread, rev]
    have htr : thread ([Moves.rv x] : List (Mark κ)) = 1 := by simp [thread]
    have hup : upper [Moves.rv x] = x.inRow := rfl
    rw [rev_cons, thread_append (rev_ne_nil.mpr h) (by simp), thread_cons _ h,
      lower_rev, ih, htr, hup, mul_one, Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm]

lemma necklace_append (h : l ≠ []) (g : m ≠ []) :
    necklace (l ++ m) = (bra (lower m) (upper l) * bra (lower l) (upper m)) *
      (thread l * thread m) := by
  rw [necklace, thread_append h g, upper_append h, lower_append g, ← mul_assoc]

lemma necklace_cyc (l m : List (Mark κ)) :
    necklace (l ++ m) = necklace (m ++ l) := by
  by_cases h : l = []
  · simp [h]
  by_cases g : m = []
  · simp [g]
  rw [necklace_append h g, necklace_append g h]
  rw [mul_comm (bra (lower m) (upper l)), mul_comm (thread l)]

lemma necklace_rev (l : List (Mark κ)) : necklace (rev l) = necklace l := by
  rw [necklace, necklace, thread_rev, upper_rev, lower_rev,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm]

lemma readout_eq (P : Page κ) (h : l ≠ []) :
    readout P l = -((necklace l • P (tiles l)) 0) := by
  simp [readout, h, diffOpApply_eq_smul]

variable {P : Page κ}

lemma Skeleton.read_cyc (h : Skeleton P) (q : Pattern (tiles (l ++ m))) :
    readout P (l ++ m) = readout P (m ++ l) := by
  rw [readout, readout, necklace_cyc,
    h.perm q ((List.perm_append_comm ..).map _)]
  simp [and_comm]

lemma Skeleton.read_rev (h : Skeleton P) (q : Pattern (tiles l)) :
    readout P (rev l) = readout P l := by
  rw [readout, readout, necklace_rev, tiles_rev, ← h.perm q (List.reverse_perm _).symm]
  simp [rev]

/-! ### Renaming -/

section Rename
variable {κ' : Type*} [Deck κ'] {σ : Perm ℕ}

def Move.Maps (σ : Perm ℕ) (x : Mark κ) (x' : Mark κ') : Prop :=
  renR x.inRow σ = x'.inRow ∧ renR x.outRow σ = x'.outRow

lemma Move.Maps.of_face {x : Tile κ} {x' : Tile κ'}
    (hm : x.face.Maps x'.face σ) (hs : shape x.kind = shape x'.kind) (i o) :
    Maps σ (mk x i o) (mk x' i o) := by
  have he := x.shape_face.trans (hs.trans x'.shape_face.symm)
  exact ⟨i.row_map hm he, o.row_map hm he⟩

lemma Move.Maps.self {x : Mark κ} (hm : x.edge.face.Maps x.edge.face σ) :
    Maps σ x x :=
  of_face hm rfl x.pin x.pout

variable {l' : List (Mark κ')}

private lemma rename_parts (h : List.Forall₂ (Move.Maps σ) l l') :
    renR (upper l) σ = upper l' ∧ renR (lower l) σ = lower l' ∧
      DiffOp.push (cl σ) (thread l) = thread l' := by
  induction h with
  | nil => simp [thread, lower, upper, renR_zero]
  | @cons x y l l' hxy hp ih =>
    refine ⟨hxy.2, ?_⟩
    by_cases n : l = []
    · subst l; cases hp; exact ⟨hxy.1, map_one _⟩
    have n' : l' ≠ [] := by rintro rfl; cases hp; exact n rfl
    have low : lower (x :: l) = lower l := lower_append (l := [x]) n
    have low' : lower (y :: l') = lower l' := lower_append (l := [y]) n'
    rw [low, low', thread_cons _ n, thread_cons _ n', map_mul, push_bra,
      hxy.1, ih.1, ih.2.2]
    exact ⟨ih.2.1, rfl⟩

lemma rename_read {P' : Page κ'}
    (h : List.Forall₂ (Move.Maps σ) l l')
    (hp : ∀ W, P' (tiles l') (hmatRen W σ) = P (tiles l) W) :
    readout P' l' = readout P l := by
  by_cases n : l = []
  · subst l; cases h; rfl
  have n' : l' ≠ [] := by rintro rfl; cases h; exact n rfl
  rw [readout_eq _ n, readout_eq _ n']
  obtain ⟨a, b, c⟩ := rename_parts h
  have e : DiffOp.push (cl σ) (necklace l) = necklace l' := by
    rw [necklace, necklace, map_mul, push_bra, a, b, c]
  have pc : ∀ W, P' (tiles l') (0 + cl σ W) = P (tiles l) W := by
    intro W; rw [zero_add]; exact hp _
  have z := Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.push_smul_eval (cl σ) 0 pc (necklace l) 0
  rw [map_zero, zero_add, e] at z
  rw [z]

end Rename

/-! ### Independence of marking & Skein -/

private lemma map_self {σ : Perm ℕ} (h : ∀ x ∈ tiles l, x.face.Maps x.face σ) :
    List.Forall₂ (Move.Maps σ) l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [tiles_cons] at h
    exact .cons (.self (h _ (.head _))) (ih fun y hy => h y (.tail _ hy))

private lemma Skeleton.rehead (hp : Skeleton P) {x y : Mark κ} (e : x.blue = y.blue)
    (p : Pattern (tiles (x :: l)))
    (d : Disjoint y.edge.supp (foot (tiles (x :: l)))) :
    Pattern (tiles (y :: l)) ∧ readout P (y :: l) = readout P (x :: l) := by
  rw [tiles_cons, foot_cons, Finset.disjoint_union_right] at d
  rw [tiles_cons] at p ⊢
  have q := pattern_cons.mpr ⟨d.2, (pattern_cons.mp p).2⟩
  have k : x.edge.kind = y.edge.kind := congrArg Move.edge e
  obtain ⟨σ, a, b, c⟩ := hp.change p q d.1.symm k
  refine ⟨q, rename_read (.cons ?_ (map_self b)) c⟩
  have yy : y = ⟨y.edge, x.pin, x.pout⟩ := by
    rw [show x.pin = y.pin from congrArg (@Move.pin κ) e,
        show x.pout = y.pout from congrArg (@Move.pout κ) e]
  rw [yy]
  exact Move.Maps.of_face a (congrArg shape k) x.pin x.pout

lemma Move.fresh (m : Move κ) (s : Finset ℕ) :
    ∃ x : Mark κ, x.blue = m ∧ Disjoint x.edge.supp s := by
  obtain ⟨k, i, o⟩ := m
  obtain ⟨e, rfl, d⟩ := Tile.fresh k s
  exact ⟨⟨e, i, o⟩, rfl, d⟩

lemma Pattern.rot (h : Pattern (tiles (l ++ m))) : Pattern (tiles (m ++ l)) :=
  h.perm ((List.perm_append_comm ..).map _)

private lemma Skeleton.last (hp : Skeleton P) {x y : Mark κ} (e : x.blue = y.blue)
    (p : Pattern (tiles (x :: (l ++ m))))
    (d : Disjoint y.edge.supp (foot (tiles (x :: (l ++ m))))) :
    Pattern (tiles (l ++ (m ++ [y]))) ∧
      readout P (x :: (l ++ m)) = readout P (l ++ (m ++ [y])) := by
  obtain ⟨q, r⟩ := hp.rehead e p d
  have z : Pattern (tiles ([y] ++ (l ++ m))) := q
  rw [← r, ← List.append_assoc]
  exact ⟨z.rot, hp.read_cyc z⟩

private lemma Skeleton.read_same_aux (hp : Skeleton P) {c : List (Mark κ)}
    (e : blue l = blue m) (h : Pattern (tiles (l ++ c))) (g : Pattern (tiles (m ++ c))) :
    readout P (l ++ c) = readout P (m ++ c) := by
  induction l generalizing m c with
  | nil =>
    cases m
    · rfl
    · cases e
  | cons x l ih =>
    cases m with
    | nil => cases e
    | cons y m =>
      rw [blue_cons, blue_cons, List.cons.injEq] at e
      obtain ⟨z, u, d⟩ := x.blue.fresh (foot (tiles ((x :: l) ++ c)) ∪ foot (tiles ((y :: m) ++ c)))
      rw [Finset.disjoint_union_right] at d
      simp only [List.cons_append] at h g ⊢
      obtain ⟨h₁, e₁⟩ := hp.last u.symm h d.1
      obtain ⟨h₂, e₂⟩ := hp.last (u.trans e.1).symm g d.2
      rw [e₁, e₂]
      exact ih e.2 h₁ h₂

lemma Skeleton.read_same (hp : Skeleton P)
    (e : blue l = blue m) (h : Pattern (tiles l)) (g : Pattern (tiles m)) :
    readout P l = readout P m := by
  simpa using hp.read_same_aux (c := []) e (by simpa) (by simpa)

lemma exists_fresh (u : List (Move κ)) (s : Finset ℕ) :
    ∃ l, blue l = u ∧ Pattern (tiles l) ∧ Disjoint (foot (tiles l)) s := by
  induction u with
  | nil => exact ⟨[], rfl, pattern_nil, by simp [tiles]⟩
  | cons x u ih =>
    obtain ⟨l, rfl, p, d⟩ := ih
    obtain ⟨y, rfl, e⟩ := x.fresh (foot (tiles l) ∪ s)
    rw [Finset.disjoint_union_right] at e
    refine ⟨y :: l, rfl, ?_, ?_⟩
    · exact pattern_cons.mpr ⟨e.1, p⟩
    · exact Finset.disjoint_union_left.mpr ⟨e.2, d⟩

lemma draw_spec (u : List (Move κ)) : blue (draw u) = u ∧ Pattern (tiles (draw u)) :=
  Classical.epsilon_spec (show ∃ l, blue l = u ∧ Pattern (tiles l) from by
    obtain ⟨l, e, p, _⟩ := exists_fresh u ∅; exact ⟨l, e, p⟩)

lemma mark_pair (u v : List (Move κ)) :
    ∃ l m, blue l = u ∧ blue m = v ∧ Pattern (tiles (l ++ m)) := by
  obtain ⟨m, e, p, d⟩ := exists_fresh v (foot (tiles (draw u)))
  refine ⟨draw u, m, (draw_spec u).1, e, ?_⟩
  rw [tiles_append, pattern_append]
  exact ⟨(draw_spec u).2, p, d.symm⟩

lemma Skeleton.trace_eq (hp : Skeleton P) (h : Pattern (tiles l)) :
    trace P (blue l) = readout P l :=
  hp.read_same (draw_spec _).1 (draw_spec _).2 h

private lemma skein_op {a} (hl : Walk a l a) (hm : Walk a m a) (nl : l ≠ []) (nm : m ≠ [])
    {p : Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly (HMat ℕ)} {s} (hp : PolyShell p s) :
    (necklace (l ++ m) + necklace (l ++ rev m) + necklace l * necklace m) • p = 0 := by
  rw [necklace_append nl nm, necklace_append nl (rev_ne_nil.mpr nm),
      lower_rev, upper_rev, thread_rev, necklace, necklace,
      mul_mul_mul_comm (bra (lower l) (upper l)), ← add_mul, ← add_mul, mul_smul]
  rw [Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm (lower m) (upper l),
      Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm (lower l) (upper m),
      Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm (upper m) (upper l),
      Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm (lower l) (lower m),
      Conjectures.Bsd.RadcomMegaC04C06.Eul.bra_comm (lower l) (upper l)]
  exact (hp.op _).plucker (upper_ray hl) (lower_ray hm) (upper_ray hm) (lower_ray hl)

lemma Skeleton.split_eval (hp : Skeleton P) {x y} (q : Pattern (x ++ y)) {a b : DiffOp (HMat ℕ)}
    (ha : a.On (foot x)) (hb : b.On (foot y)) :
    ((a * b) • P (x ++ y)) 0 = (a • P x) 0 * (b • P y) 0 := by
  have hz : ∀ s : Finset ℕ, (0 : HMat ℕ).On s := fun _ =>
    ⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  simpa only [add_zero] using
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.split_on (fun _ _ => hp.split q) ha hb (hz _) (hz _)

private lemma perm_rev_right (l m : List (Mark κ)) :
    (tiles (l ++ m)).Perm (tiles (l ++ rev m)) := by
  rw [tiles_append, tiles_append, tiles_rev]
  exact (List.reverse_perm _).symm.append_left _

lemma Skeleton.read_skein (hp : Skeleton P) {a} (hl : Walk a l a) (hm : Walk a m a)
    (q : Pattern (tiles (l ++ m))) :
    readout P (l ++ m) + readout P (l ++ rev m) = readout P l * readout P m := by
  by_cases nl : l = []
  · subst l
    simp only [List.nil_append] at *
    rw [hp.read_rev q]
    exact (two_mul _).symm
  by_cases nm : m = []
  · subst m
    simp only [List.append_nil, rev_nil]
    exact (mul_two _).symm
  rw [readout_eq P (l := l ++ m) (by simp [nl]),
      readout_eq P (l := l ++ rev m) (by simp [nl]),
      readout_eq _ nl, readout_eq _ nm, neg_mul_neg,
      ← hp.perm q (perm_rev_right ..)]
  have h := skein_op hl hm nl nm (hp.shell q)
  rw [tiles_append] at q
  rw [add_smul, add_smul, tiles_append] at h
  rw [tiles_append, ← hp.split_eval q (necklace_on _) (necklace_on _)]
  rw [← neg_add, ← Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply]
  apply neg_eq_of_add_eq_zero_right
  rw [← Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply, h,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.zero_apply]

theorem Skeleton.traced (hp : Skeleton P) : Traced P where
  read := hp.trace_eq
  nil := hp.trace_eq (l := []) pattern_nil
  cyc {a b u v} _ _ := by
    obtain ⟨l, m, rfl, rfl, q⟩ := mark_pair u v
    rw [← blue_append, ← blue_append, hp.trace_eq q, hp.trace_eq q.rot]
    exact hp.read_cyc q
  skein {a u v} hu hv := by
    obtain ⟨l, m, rfl, rfl, q⟩ := mark_pair u v
    obtain ⟨pl, pm, -⟩ := pattern_append.mp (tiles_append l m ▸ q)
    rw [← blue_rev, ← blue_append, ← blue_append,
      hp.trace_eq q, hp.trace_eq (q.perm (perm_rev_right ..)), hp.trace_eq pl, hp.trace_eq pm]
    exact hp.read_skein (walk_blue.mp hu) (walk_blue.mp hv) q

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
