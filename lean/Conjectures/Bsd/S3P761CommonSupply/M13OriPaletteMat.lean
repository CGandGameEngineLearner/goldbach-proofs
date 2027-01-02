import Conjectures.Bsd.S3P761CommonSupply.M12OriBasis

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Syn/Palette.lean (matrix algebra & rational approximation). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedEcTower (Color)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul (qmat_sq_mul)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Filter Topology

/-- Column unit vector `e_i` as a `QMat ℕ Unit`. -/
def unitCol (i : ℕ) : QMat ℕ Unit := QMat.single i () 1

/-- Palette pullback matrix on face `e` with real coefficients `r : Pick → ℝ`. -/
def paletteMat (e : Face) (r : Pick → ℝ) : QMat ℕ ℕ :=
  unitCol e.a * QMat.unitRow e.a + unitCol e.b * ∑ i : Pick, r i • i.row e

private lemma unitRow_mul_unitCol (i j : ℕ) :
    QMat.unitRow i * unitCol j = if i = j then (1 : QMat Unit Unit) else 0 := by
  apply QMat.ext; intro u v
  cases u; cases v
  rw [QMat.mul_apply]
  have h1 : (∑ᶠ k : ℕ, QMat.unitRow i () k * unitCol j k ()) =
      QMat.unitRow i () j * unitCol j j () := by
    apply finsum_eq_single _ j
    intro k hkj
    have hz : unitCol j k () = 0 := by
      simp [unitCol, QMat.single_apply, hkj]
    simp [hz]
  rw [h1]
  by_cases hij : i = j
  · subst hij
    simp [QMat.unitRow, unitCol, QMat.single_apply, QMat.one_apply]
  · simp [QMat.unitRow, unitCol, QMat.single_apply, hij, Ne.symm hij]

lemma paletteMat_rows (e : Face) (r : Pick → ℝ) : (paletteMat e r).Rows e.supp := by
  intro i j hij
  by_contra hi
  apply hij
  have huc : ∀ a ∈ e.supp, ∀ M : QRow ℕ, (unitCol a * M) i j = 0 := by
    intro a ha M
    rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]
    intro u; cases u
    have hne : i ≠ a := fun heq => hi (heq ▸ ha)
    have hz : unitCol a i () = 0 := by simp [unitCol, QMat.single_apply, hne]
    simp [hz]
  change (unitCol e.a * QMat.unitRow e.a) i j +
    (unitCol e.b * ∑ k : Pick, r k • k.row e) i j = 0
  rw [huc e.a (a_mem e), huc e.b (b_mem e), add_zero]

lemma paletteMat_cols (e : Face) (r : Pick → ℝ) : (paletteMat e r).Cols e.supp := by
  have hsum : (∑ k : Pick, r k • k.row e).Cols e.supp := by
    intro u j hij
    by_contra hj
    apply hij
    have hz : ∀ k : Pick, (r k • k.row e) u j = 0 := fun k => by
      have hk : k.row e u j = 0 := by by_contra hne; exact hj (k.cols e hne)
      change r k • k.row e u j = 0
      rw [hk, smul_zero]
    have hsum_apply : ∀ (s : Finset Pick) (f : Pick → QRow ℕ),
        (∑ k ∈ s, f k) u j = ∑ k ∈ s, f k u j := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f x) u j + (∑ k ∈ s, f k) u j = _
        rw [ih]
    rw [hsum_apply]
    exact Finset.sum_eq_zero fun k _ => hz k
  intro i j hij
  by_contra hj
  apply hij
  have h1 : (unitCol e.a * QMat.unitRow e.a) i j = 0 := by
    rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro u
    have hne : j ≠ e.a := fun heq => hj (heq ▸ a_mem e)
    have hz : QMat.unitRow e.a u j = 0 := by simp [QMat.unitRow, QMat.single_apply, hne]
    simp [hz]
  have h2 : (unitCol e.b * ∑ k : Pick, r k • k.row e) i j = 0 := by
    rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro u
    have hz : (∑ k : Pick, r k • k.row e) u j = 0 := by by_contra hne; exact hj (hsum hne)
    simp [hz]
  change (unitCol e.a * QMat.unitRow e.a) i j +
    (unitCol e.b * ∑ k : Pick, r k • k.row e) i j = 0
  rw [h1, h2, add_zero]

lemma paletteMat_a (e : Face) (r : Pick → ℝ) :
    Pick.a.row e * paletteMat e r = Pick.a.row e := by
  simp only [Pick.row_a, paletteMat, QMat.mul_add, ← QMat.mul_assoc, unitRow_mul_unitCol,
    ↓reduceIte, ite_eq_right, e.ne, QMat.one_mul, QMat.zero_mul, add_zero]

lemma paletteMat_b (e : Face) (r : Pick → ℝ) :
    Pick.b.row e * paletteMat e r = ∑ i : Pick, r i • i.row e := by
  simp only [Pick.row_b, paletteMat, QMat.mul_add, ← QMat.mul_assoc, unitRow_mul_unitCol,
    ↓reduceIte, ite_eq_right, e.ne.symm, QMat.one_mul, QMat.zero_mul, zero_add]

lemma paletteMat_diag (e : Face) (r : Pick → ℝ) (s t : ℝ) :
    (e.diag s t).pull (paletteMat e r) =
      s • (Pick.a.row e).sq + t • (∑ i : Pick, r i • i.row e).sq := by
  have hadd : ∀ (A B : HMat ℕ) (P : QMat ℕ ℕ), (A + B).pull P = A.pull P + B.pull P := by
    intro A B P; apply HMat.ext
    change P.adj * (A.mat + B.mat) * P = P.adj * A.mat * P + P.adj * B.mat * P
    rw [QMat.mul_add, QMat.add_mul]
  have hsmul : ∀ (c : ℝ) (A : HMat ℕ) (P : QMat ℕ ℕ), (c • A).pull P = c • A.pull P := by
    intro c A P; apply HMat.ext
    change P.adj * (c • A.mat) * P = c • (P.adj * A.mat * P)
    rw [QMat.mul_smul, QMat.smul_mul]
  have ha : HMat.diagId {e.a} = (Pick.a.row e).sq := (Pick.a.sq e).symm
  have hb : HMat.diagId {e.b} = (Pick.b.row e).sq := (Pick.b.sq e).symm
  rw [Face.diag, ha, hb, hadd, hsmul, hsmul, ← qmat_sq_mul, ← qmat_sq_mul,
    paletteMat_a, paletteMat_b]

lemma paletteMat_left {e f : Face} (d : Disjoint e.supp f.supp) (r : Pick → ℝ) (i : Pick) :
    i.row e * (paletteMat e r + QMat.diagId f.supp) = i.row e * paletteMat e r := by
  rw [QMat.mul_add]
  have hz : i.row e * QMat.diagId f.supp = 0 := by
    apply QMat.ext; intro u j
    change (i.row e * QMat.diagId f.supp) u j = 0
    rw [QMat.mul_apply]
    apply finsum_eq_zero_of_forall_eq_zero; intro k
    by_cases hk : k ∈ f.supp
    · have hne : k ∉ e.supp := Finset.disjoint_right.mp d hk
      have h0 : i.row e u k = 0 := by by_contra h; exact hne (i.cols e h)
      simp [h0]
    · have h0 : QMat.diagId f.supp k j = 0 := by simp [QMat.diagId, hk]
      simp [h0]
  rw [hz, add_zero]

lemma paletteMat_right {e f : Face} (d : Disjoint e.supp f.supp) (r : Pick → ℝ) (i : Pick) :
    i.row f * (paletteMat e r + QMat.diagId f.supp) = i.row f := by
  rw [QMat.mul_add]
  have hz : i.row f * paletteMat e r = 0 := by
    apply QMat.ext; intro u j
    change (i.row f * paletteMat e r) u j = 0
    rw [QMat.mul_apply]
    apply finsum_eq_zero_of_forall_eq_zero; intro k
    by_cases hk : k ∈ e.supp
    · have hne : k ∉ f.supp := Finset.disjoint_left.mp d hk
      have h0 : i.row f u k = 0 := by by_contra h; exact hne (i.cols f h)
      simp [h0]
    · have h0 : paletteMat e r k j = 0 := by by_contra h; exact hk (paletteMat_rows e r h)
      simp [h0]
  have hid : i.row f * QMat.diagId f.supp = i.row f := by
    apply QMat.ext; intro u j
    rw [QMat.mul_apply, finsum_eq_single _ j]
    · by_cases hj : j ∈ f.supp
      · simp [QMat.diagId, hj]
      · have h0 : i.row f u j = 0 := by by_contra h; exact hj (i.cols f h)
        simp [h0]
    · intro k hkj
      have h0 : QMat.diagId f.supp k j = 0 := by simp [QMat.diagId, hkj]
      simp [h0]
  rw [hz, zero_add, hid]

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
