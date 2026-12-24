import Mathlib

/-!
Faithful plain-term signature export for RADCOM QMat subtree
(QMat/{Defs,Algebra,Entries,Coords,Cast,Mask,Primitive,Split,Complex,Borel,Analysis}
and QMat/{Rank,Ren,Tactic}/*; 27 source files).
All definitions live inside Conjectures.Bsd.MegaEcMrp for union safety.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

open scoped Quaternion

/-- Quaternionic coefficient subfield carrier used by QMat/HMat/Region. -/
abbrev QField := Subfield ℍ

/-- Finitary quaternion matrices indexed by arbitrary small types with finite support. -/
structure QMat (ι κ : Type) where
  toMatrix : Matrix ι κ ℍ
  isFinite : ∃ s : Finset ι, ∃ t : Finset κ,
    ∀ ⦃i j⦄, toMatrix i j ≠ 0 → i ∈ s ∧ j ∈ t

/-- Row vectors. -/
abbrev QRow (ι : Type) := QMat Unit ι

/-- Column vectors. -/
abbrev QCol (ι : Type) := QMat ι Unit

namespace QMat

variable {ι κ γ η : Type}

instance : CoeFun (QMat ι κ) (fun _ => ι → κ → ℍ) := ⟨fun A => A.toMatrix⟩

theorem toMatrix_injective :
    Function.Injective (toMatrix : QMat ι κ → Matrix ι κ ℍ) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

theorem ext {A B : QMat ι κ} (h : ∀ i j, A i j = B i j) : A = B :=
  toMatrix_injective (Matrix.ext h)

/-- Rows with nonzero entries lie in `s`. -/
def Rows (A : QMat ι κ) (s : Finset ι) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s

/-- Columns with nonzero entries lie in `t`. -/
def Cols (A : QMat ι κ) (t : Finset κ) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ t

/-- Supported on axes `s`. -/
def On (A : QMat ι ι) (s : Finset ι) : Prop := A.Rows s ∧ A.Cols s

/-- All entries lie in `s`. -/
def EntriesIn (A : QMat ι κ) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  ∀ i j, A i j ∈ s

theorem exists_rows (A : QMat ι κ) : ∃ s, A.Rows s :=
  let ⟨s, _, h⟩ := A.isFinite; ⟨s, fun _ _ p => (h p).1⟩

theorem exists_cols (A : QMat ι κ) : ∃ t, A.Cols t :=
  let ⟨_, t, h⟩ := A.isFinite; ⟨t, fun _ _ p => (h p).2⟩

/-- Constructor from a function vanishing outside a finite rectangle. -/
def of (f : ι → κ → ℍ)
    (h : ∃ s : Finset ι, ∃ t : Finset κ, ∀ ⦃i j⦄, f i j ≠ 0 → i ∈ s ∧ j ∈ t) :
    QMat ι κ := ⟨Matrix.of f, h⟩

/-- Constructor in finite dimensions. -/
def ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) : QMat ι κ :=
  ⟨M, by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    exact ⟨Finset.univ, Finset.univ, by simp⟩⟩

/-- Matrix unit scaled by `q`. -/
def single (i : ι) (j : κ) (q : ℍ) : QMat ι κ := by
  classical
  exact of (fun k l => if k = i ∧ l = j then q else 0)
    ⟨{i}, {j}, by intro k l; split <;> simp_all⟩

/-- Quaternion as a one-by-one matrix. -/
def scalar (q : ℍ) : QMat Unit Unit := ofMatrix (Matrix.of fun _ _ => q)

/-- Basis row vector. -/
def unitRow (i : ι) : QRow ι := single () i 1

/-- Basis column vector. -/
def unitCol (i : ι) : QCol ι := single i () 1

/-- Coordinate selection matrix. -/
def select [Finite ι] (f : ι → κ) : QMat ι κ := by
  classical
  let := Fintype.ofFinite ι
  exact of (fun i j => if f i = j then 1 else 0)
    ⟨Finset.univ, Finset.univ.image f, by
      intro i j
      split
      · next h =>
        rintro -
        exact ⟨Finset.mem_univ _, h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      · simp⟩

/-- Partial coordinate-selection matrix on a finite row set. -/
def selectOn (s : Finset ι) (f : ι → κ) : QMat ι κ := by
  classical
  exact of (fun i j => if i ∈ s ∧ f i = j then 1 else 0)
    ⟨s, s.image f, by
      intro i j
      split
      · next h =>
        rintro -
        exact ⟨h.1, h.2 ▸ Finset.mem_image_of_mem f h.1⟩
      · simp⟩

/-- Local identity on finitely many axes. -/
def diagId (s : Finset ι) : QMat ι ι := by
  classical
  exact of (fun i j => if i ∈ s ∧ i = j then 1 else 0)
    ⟨s, s, by
      intro i j
      split
      · next h => rintro -; exact ⟨h.1, h.2 ▸ h.1⟩
      · simp⟩

/-- Diagonal quaternion matrix. -/
def diag [Finite ι] (d : ι → ℍ) : QMat ι ι := by
  classical
  exact ofMatrix (Matrix.of fun i j => if i = j then d i else 0)

/-- Entrywise map preserving zero. -/
def map (A : QMat ι κ) (f : ℍ → ℍ) (hf : f 0 = 0) : QMat ι κ :=
  of (fun i j => f (A i j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t, fun _ _ p => h fun hp => p ((congrArg f hp).trans hf)⟩

/-- Entrywise real part projection. -/
def rePart (M : QMat ι κ) : QMat ι κ :=
  M.map (fun q => (q.re : ℍ)) (by simp)

instance : Zero (QMat ι κ) := ⟨of (fun _ _ => 0) ⟨∅, ∅, by simp⟩⟩

instance : Add (QMat ι κ) where
  add A B := of (fun i j => A i j + B i j) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t ∪ t', ?_⟩
    intro i j p
    by_cases ha : A i j = 0
    · rw [ha, zero_add] at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.mem_union_right _ (h' p).2⟩
    · exact ⟨Finset.mem_union_left _ (h ha).1, Finset.mem_union_left _ (h ha).2⟩)

instance : Neg (QMat ι κ) := ⟨fun A => A.map Neg.neg neg_zero⟩
instance : Sub (QMat ι κ) := ⟨fun A B => A + (-B)⟩
instance : SMul ℕ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩
instance : SMul ℤ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩
instance : SMul ℚ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩
instance : SMul ℝ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

theorem zero_apply (i : ι) (j : κ) : (0 : QMat ι κ) i j = 0 := rfl
theorem add_apply (A B : QMat ι κ) (i j) : (A + B) i j = A i j + B i j := rfl
theorem neg_apply (A : QMat ι κ) (i j) : (-A) i j = -A i j := rfl
theorem nsmul_apply (x : ℕ) (A : QMat ι κ) (i j) : (x • A) i j = x • A i j := rfl
theorem zsmul_apply (x : ℤ) (A : QMat ι κ) (i j) : (x • A) i j = x • A i j := rfl
theorem rat_smul_apply (x : ℚ) (A : QMat ι κ) (i j) : (x • A) i j = x • A i j := rfl
theorem smul_apply (x : ℝ) (A : QMat ι κ) (i j) : (x • A) i j = x • A i j := rfl

instance : AddCommGroup (QMat ι κ) :=
  toMatrix_injective.addCommGroup toMatrix rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def toMatrixAddHom : QMat ι κ →+ Matrix ι κ ℍ := ⟨⟨toMatrix, rfl⟩, fun _ _ => rfl⟩

instance : Module ℚ (QMat ι κ) :=
  Function.Injective.module ℚ toMatrixAddHom toMatrix_injective (fun _ _ => rfl)

instance : Module ℝ (QMat ι κ) :=
  Function.Injective.module ℝ toMatrixAddHom toMatrix_injective (fun _ _ => rfl)

/-- Rectangular multiplication. -/
def mul (A : QMat ι κ) (B : QMat κ γ) : QMat ι γ :=
  of (fun i j => ∑ᶠ k, A i k * B k j) (by
    obtain ⟨s, hA⟩ := A.exists_rows
    obtain ⟨t, hB⟩ := B.exists_cols
    refine ⟨s, t, ?_⟩
    intro i j p
    obtain ⟨k, hk⟩ : ∃ k, A i k * B k j ≠ 0 := by
      by_contra! h
      exact p (by simp only [h, finsum_zero])
    exact ⟨hA (left_ne_zero_of_mul hk), hB (right_ne_zero_of_mul hk)⟩)

instance : HMul (QMat ι κ) (QMat κ γ) (QMat ι γ) := ⟨mul⟩
instance : Mul (QMat ι ι) := ⟨mul⟩
instance [Finite ι] : One (QMat ι ι) := ⟨select id⟩

/-- Conjugate transpose. -/
def adj (A : QMat ι κ) : QMat κ ι :=
  of (fun i j => star (A j i)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨t, s, fun _ _ p => (h (star_ne_zero.mp p)).symm⟩

instance : Star (QMat ι ι) := ⟨adj⟩

/-- Real trace. -/
def tr (A : QMat ι ι) : ℝ := ∑ᶠ i, (A i i).re

/-- Horizontal concatenation of matrices with matching rows. -/
def hcat (A : QMat ι κ) (B : QMat ι γ) : QMat ι (κ ⊕ γ) :=
  of (fun i j => Sum.elim (A i) (B i) j) (by
    classical
    obtain ⟨s1, t1, h1⟩ := A.isFinite
    obtain ⟨s2, t2, h2⟩ := B.isFinite
    refine ⟨s1 ∪ s2, t1.disjSum t2, ?_⟩
    intro i j p
    cases j with
    | inl k =>
      have hk := h1 p
      exact ⟨Finset.mem_union_left _ hk.1, Finset.mem_disjSum.mpr (Or.inl ⟨k, hk.2, rfl⟩)⟩
    | inr k =>
      have hk := h2 p
      exact ⟨Finset.mem_union_right _ hk.1, Finset.mem_disjSum.mpr (Or.inr ⟨k, hk.2, rfl⟩)⟩)

/-- Inverse (zero for non-units) on finite square matrices. -/
def inv [Finite ι] (A : QMat ι ι) : QMat ι ι := by
  classical
  exact if h : ∃ B : QMat ι ι, A * B = 1 ∧ B * A = 1 then Classical.choose h else 0

instance [Finite ι] : Inv (QMat ι ι) := ⟨inv⟩

/-- Frobenius inner product (real part of trace of adjoint product). -/
def frobInner (A B : QMat ι κ) : ℝ := (A.adj * B).tr

/-- Frobenius norm. -/
def frobNorm (A : QMat ι κ) : ℝ := Real.sqrt (frobInner A A)

/-- Row multiplication as a real-linear map. -/
def rowMap (A : QMat ι κ) : QRow ι →ₗ[ℝ] QRow κ where
  toFun x := x * A
  map_add' x y := ext fun i j => by
    change ∑ᶠ k, (x i k + y i k) * A k j = (∑ᶠ k, x i k * A k j) + (∑ᶠ k, y i k * A k j)
    obtain ⟨t1, ht1⟩ := x.exists_cols
    obtain ⟨t2, ht2⟩ := y.exists_cols
    classical
    let s := t1 ∪ t2
    have h1 : ∀ k ∉ s, x i k * A k j = 0 := fun k hk => by
      have : x i k = 0 := by_contra fun h => hk (Finset.mem_union_left _ (ht1 h))
      rw [this, zero_mul]
    have h2 : ∀ k ∉ s, y i k * A k j = 0 := fun k hk => by
      have : y i k = 0 := by_contra fun h => hk (Finset.mem_union_right _ (ht2 h))
      rw [this, zero_mul]
    have h12 : ∀ k ∉ s, (x i k + y i k) * A k j = 0 := fun k hk => by
      have hx : x i k = 0 := by_contra fun h => hk (Finset.mem_union_left _ (ht1 h))
      have hy : y i k = 0 := by_contra fun h => hk (Finset.mem_union_right _ (ht2 h))
      rw [hx, hy, zero_add, zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h12 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h1 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h2 k h)),
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => RightDistribClass.right_distrib (x i k) (y i k) (A k j)
  map_smul' r x := ext fun i j => by
    change ∑ᶠ k, (r • x i k) * A k j = r • ∑ᶠ k, x i k * A k j
    obtain ⟨s, hs⟩ := x.exists_cols
    have h1 : ∀ k ∉ s, x i k * A k j = 0 := fun k hk => by
      have : x i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    have h2 : ∀ k ∉ s, (r • x i k) * A k j = 0 := fun k hk => by
      have : x i k = 0 := by_contra fun h => hk (hs h)
      rw [this, smul_zero, zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h2 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h1 k h)),
        Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_mul_assoc r (x i k) (A k j)

/-- Column multiplication as a real-linear map. -/
def colMap (A : QMat ι κ) : QCol κ →ₗ[ℝ] QCol ι where
  toFun x := A * x
  map_add' x y := ext fun i j => by
    change ∑ᶠ k, A i k * (x k j + y k j) = (∑ᶠ k, A i k * x k j) + (∑ᶠ k, A i k * y k j)
    obtain ⟨s, hs⟩ := A.exists_cols
    have h1 : ∀ k ∉ s, A i k * x k j = 0 := fun k hk => by
      have : A i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    have h2 : ∀ k ∉ s, A i k * y k j = 0 := fun k hk => by
      have : A i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    have h12 : ∀ k ∉ s, A i k * (x k j + y k j) = 0 := fun k hk => by
      have : A i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h12 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h1 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h2 k h)),
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => LeftDistribClass.left_distrib (A i k) (x k j) (y k j)
  map_smul' r x := ext fun i j => by
    change ∑ᶠ k, A i k * (r • x k j) = r • ∑ᶠ k, A i k * x k j
    obtain ⟨s, hs⟩ := A.exists_cols
    have h1 : ∀ k ∉ s, A i k * x k j = 0 := fun k hk => by
      have : A i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    have h2 : ∀ k ∉ s, A i k * (r • x k j) = 0 := fun k hk => by
      have : A i k = 0 := by_contra fun h => hk (hs h)
      rw [this, zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h2 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h1 k h)),
        Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_smul_comm r (A i k) (x k j)

/-- Row space as a real subspace. -/
def rowSpace (A : QMat ι κ) : Submodule ℝ (QRow κ) := LinearMap.range A.rowMap

/-- Column space as a real subspace. -/
def colSpace (A : QMat ι κ) : Submodule ℝ (QCol ι) := LinearMap.range A.colMap

/-- Row containment via left factorization. -/
def RowLE (A : QMat ι κ) (B : QMat η κ) : Prop := ∃ C : QMat ι η, A = C * B

/-- Column containment via right factorization. -/
def ColLE (A : QMat ι κ) (B : QMat ι η) : Prop := ∃ C : QMat η κ, A = B * C

/-- Quaternion rank. -/
def rank (A : QMat ι κ) : ℕ := Module.finrank ℝ A.rowSpace / 4

/-- Full row rank predicate. -/
def IsFullRow (A : QMat ι κ) : Prop := ∀ x : QRow ι, x * A = 0 → x = 0

/-- Full column rank predicate. -/
def IsFullCol (A : QMat ι κ) : Prop := ∀ x : QCol κ, A * x = 0 → x = 0

/-- Moore-Penrose pseudoinverse specification. -/
structure IsPinv (A : QMat ι κ) (B : QMat κ ι) : Prop where
  aba : A * B * A = A
  bab : B * A * B = B
  adj_ab : (A * B).adj = A * B
  adj_ba : (B * A).adj = B * A

/-- Moore-Penrose pseudoinverse (plain classical choice). -/
def pinv (A : QMat ι κ) : QMat κ ι := by
  classical
  exact if h : ∃ B, A.IsPinv B then Classical.choose h else 0

/-- Orthogonal projection onto row space. -/
def rowProj (A : QMat ι κ) : QMat κ κ := A.pinv * A

/-- Orthogonal projection onto column space. -/
def colProj (A : QMat ι κ) : QMat ι ι := A * A.pinv

/-- Coordinate renaming of a finitary quaternion matrix along `f` and `g`. -/
def ren (A : QMat ι κ) (f : ι → γ) (g : κ → η) : QMat γ η := by
  classical
  let s := Classical.choose A.isFinite
  let t := Classical.choose (Classical.choose_spec A.isFinite)
  exact (selectOn s f).adj * A * selectOn t g

/-- Graded coefficient membership across colors. -/
def Graded {S C : Type} [SetLike S ℍ] (A : QMat ι κ) (K : C → S) (c : ι → C) (d : κ → C) : Prop :=
  ∀ i j, (A i j ≠ 0 → c i = d j) ∧ A i j ∈ K (c i)

/-- Rank-one ray predicate on row vectors. -/
def Ray {C : Type} (u : QRow ι) (c : ι → C) (col : C) : Prop :=
  ∀ j, u () j ≠ 0 → c j = col

/-- Foundational algebraic laws for QMat (corresponds to QMat/{Algebra,Coords,Mask,Split,Ren}). -/
class FieldLaws : Prop where
  mul_assoc {α β γ δ : Type} (A : QMat α β) (B : QMat β γ) (C : QMat γ δ) :
    (A * B) * C = A * (B * C)
  adj_mul {α β γ : Type} (A : QMat α β) (B : QMat β γ) :
    (A * B).adj = B.adj * A.adj
  adj_adj {α β : Type} (A : QMat α β) : A.adj.adj = A
  adj_add {α β : Type} (A B : QMat α β) : (A + B).adj = A.adj + B.adj
  adj_smul {α β : Type} (r : ℝ) (A : QMat α β) : (r • A).adj = r • A.adj
  mul_add {α β γ : Type} (A : QMat α β) (B C : QMat β γ) :
    A * (B + C) = A * B + A * C
  right_distrib_mul {α β γ : Type} (A B : QMat α β) (C : QMat β γ) :
    (A + B) * C = A * C + B * C
  zero_mul {α β γ : Type} (A : QMat β γ) : (0 : QMat α β) * A = 0
  mul_zero {α β γ : Type} (A : QMat α β) : A * (0 : QMat β γ) = 0
  one_mul {α β : Type} [Finite α] (A : QMat α β) : (1 : QMat α α) * A = A
  mul_one {α β : Type} [Finite β] (A : QMat α β) : A * (1 : QMat β β) = A
  adj_one {α : Type} [Finite α] : (1 : QMat α α).adj = 1
  tr_mul_comm {α β : Type} (A : QMat α β) (B : QMat β α) : (A * B).tr = (B * A).tr
  tr_adj {α : Type} (A : QMat α α) : A.adj.tr = A.tr
  frob_nonneg {α β : Type} (A : QMat α β) : 0 ≤ frobInner A A
  frob_eq_zero {α β : Type} (A : QMat α β) : frobInner A A = 0 ↔ A = 0

/-- Quaternionic rank and Moore-Penrose pseudoinverse theory (QMat/Rank/*.lean, Primitive, Ren). -/
class RankTheory : Prop where
  exists_pinv {α β : Type} (A : QMat α β) : ∃ B : QMat β α, A.IsPinv B
  isPinv_unique {α β : Type} {A : QMat α β} {B C : QMat β α} :
    A.IsPinv B → A.IsPinv C → B = C
  pinv_in {α β : Type} (A : QMat α β) {K : QField} :
    A.EntriesIn K → A.pinv.EntriesIn K
  rank_adj {α β : Type} (A : QMat α β) : A.adj.rank = A.rank
  rank_eq_col {α β : Type} (A : QMat α β) : 4 * A.rank = Module.finrank ℝ A.colSpace
  rank_mul_le_left {α β γ : Type} (A : QMat α β) (B : QMat β γ) :
    (A * B).rank ≤ A.rank
  rank_mul_le_right {α β γ : Type} (A : QMat α β) (B : QMat β γ) :
    (A * B).rank ≤ B.rank
  rank_add_le {α β : Type} (A B : QMat α β) : (A + B).rank ≤ A.rank + B.rank
  rowLE_iff_rowSpace {α β γ : Type} (A : QMat α β) (B : QMat γ β) :
    A.RowLE B ↔ A.rowSpace ≤ B.rowSpace
  colLE_iff_colSpace {α β γ : Type} (A : QMat α β) (B : QMat α γ) :
    A.ColLE B ↔ A.colSpace ≤ B.colSpace
  rowProj_mul_eq {α β : Type} (A : QMat α β) : A * A.rowProj = A
  colProj_mul_eq {α β : Type} (A : QMat α β) : A.colProj * A = A
  rowLE_in {α β γ : Type} {A : QMat α β} {B : QMat γ β} {K : QField} :
    A.EntriesIn K → B.EntriesIn K → A.RowLE B →
      ∃ C : QMat α γ, A = C * B ∧ C.EntriesIn K
  isFullRow_iff_rank {α β : Type} [Finite α] (A : QMat α β) :
    A.IsFullRow ↔ A.rank = Nat.card α
  isFullCol_iff_rank {α β : Type} [Finite β] (A : QMat α β) :
    A.IsFullCol ↔ A.rank = Nat.card β
  rank_hcat_disjoint {α β γ : Type} (A : QMat α β) (B : QMat α γ) :
    Disjoint A.colSpace B.colSpace → (A.hcat B).rank = A.rank + B.rank
  rank_fin_bound {α β : Type} [Finite α] (A : QMat α β) : A.rank ≤ Nat.card α
  rowSpace_fin_dim {α β : Type} (A : QMat α β) : Module.Finite ℝ A.rowSpace

end QMat

end Conjectures.Bsd.MegaEcMrp
