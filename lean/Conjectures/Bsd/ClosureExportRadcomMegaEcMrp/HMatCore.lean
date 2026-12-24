import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.QMatCore

/-!
Faithful plain-term signature export for RADCOM HMat subtree
(HMat/{Defs,Basic,Block,Det,LDL,Positive,Schur,IntegralFrame,Span,Smooth,Update}.lean
and HMat/Ren/*.lean; 43 source files).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

open scoped Quaternion

/-- Quaternionic Hermitian matrices of finite support. -/
structure HMat (ι : Type) where
  mat : QMat ι ι
  adj_mat : mat.adj = mat

namespace HMat

variable {ι κ : Type}

instance : CoeFun (HMat ι) (fun _ => ι → ι → ℍ) := ⟨fun A => A.mat⟩

theorem mat_injective : Function.Injective (mat : HMat ι → QMat ι ι) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

theorem ext {A B : HMat ι} (h : A.mat = B.mat) : A = B := mat_injective h

/-- Real diagonal entry. -/
def diagonal (A : HMat ι) (i : ι) : ℝ := (A i i).re

/-- Supported on finite axis set `s`. -/
def On (A : HMat ι) (s : Finset ι) : Prop := A.mat.On s

/-- All entries lie in `s`. -/
def EntriesIn (A : HMat ι) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  A.mat.EntriesIn s

/-- Real diagonal predicate. -/
def Diagonal (A : HMat ι) : Prop := ∀ ⦃i j⦄, i ≠ j → A i j = 0

/-- Entrywise real part. -/
def rePart (A : HMat ι) : HMat ι := ⟨A.mat.rePart, by
  apply QMat.ext
  intro i j
  have hji : star (A.mat j i) = A.mat i j :=
    congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  change star (((A.mat j i).re : ℍ)) = ((A.mat i j).re : ℍ)
  rw [Quaternion.star_coe, ← hji]
  simp⟩

instance : Zero (HMat ι) := ⟨⟨0, QMat.ext fun _ _ => star_zero ℍ⟩⟩

instance : Add (HMat ι) := ⟨fun A B => ⟨A.mat + B.mat, QMat.ext fun i j => by
  change star (A.mat j i + B.mat j i) = A.mat i j + B.mat i j
  rw [star_add]
  have hA : star (A.mat j i) = A.mat i j := congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  have hB : star (B.mat j i) = B.mat i j := congrArg (fun M : QMat ι ι => M i j) B.adj_mat
  rw [hA, hB]⟩⟩

instance : Neg (HMat ι) := ⟨fun A => ⟨-A.mat, QMat.ext fun i j => by
  change star (-A.mat j i) = -A.mat i j
  rw [star_neg]
  exact congrArg Neg.neg (congrArg (fun M : QMat ι ι => M i j) A.adj_mat)⟩⟩

instance : Sub (HMat ι) := ⟨fun A B => A + (-B)⟩

instance : SMul ℕ (HMat ι) := ⟨fun x A => ⟨x • A.mat, QMat.ext fun i j => by
  change star (x • A.mat j i) = x • A.mat i j
  have hA : star (A.mat j i) = A.mat i j := congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  rw [star_nsmul, hA]⟩⟩

instance : SMul ℤ (HMat ι) := ⟨fun x A => ⟨x • A.mat, QMat.ext fun i j => by
  change star (x • A.mat j i) = x • A.mat i j
  have hA : star (A.mat j i) = A.mat i j := congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  rw [star_zsmul, hA]⟩⟩

instance : SMul ℚ (HMat ι) := ⟨fun x A => ⟨x • A.mat, QMat.ext fun i j => by
  change star (x • A.mat j i) = x • A.mat i j
  have hA : star (A.mat j i) = A.mat i j := congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  have hs : star (x • A.mat j i) = x • star (A.mat j i) := by
    apply Quaternion.ext <;> simp [Algebra.smul_def, mul_comm]
  rw [hs, hA]⟩⟩

instance : SMul ℝ (HMat ι) := ⟨fun x A => ⟨x • A.mat, QMat.ext fun i j => by
  change star (x • A.mat j i) = x • A.mat i j
  have hA : star (A.mat j i) = A.mat i j := congrArg (fun M : QMat ι ι => M i j) A.adj_mat
  have hs : star (x • A.mat j i) = x • star (A.mat j i) := by
    apply Quaternion.ext <;> simp
  rw [hs, hA]⟩⟩

instance : AddCommGroup (HMat ι) :=
  mat_injective.addCommGroup mat rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def matAddHom : HMat ι →+ QMat ι ι := ⟨⟨mat, rfl⟩, fun _ _ => rfl⟩

instance : Module ℚ (HMat ι) :=
  Function.Injective.module ℚ matAddHom mat_injective (fun _ _ => rfl)

instance : Module ℝ (HMat ι) :=
  Function.Injective.module ℝ matAddHom mat_injective (fun _ _ => rfl)

instance [Finite ι] : One (HMat ι) := ⟨⟨1, QMat.ext fun i j => by
  classical
  change star (if j = i then (1 : ℍ) else 0) = if i = j then (1 : ℍ) else 0
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]⟩⟩

/-- Local Hermitian identity on a finite axis set. -/
def diagId (s : Finset ι) : HMat ι := ⟨QMat.diagId s, QMat.ext fun i j => by
  classical
  change star (if j ∈ s ∧ j = i then (1 : ℍ) else 0) = if i ∈ s ∧ i = j then (1 : ℍ) else 0
  by_cases h : i = j
  · subst h; split <;> simp
  · simp [h, Ne.symm h]⟩

/-- One-by-one real Hermitian matrix. -/
def scalar (x : ℝ) : HMat Unit := ⟨QMat.scalar x, QMat.ext fun _ _ => by
  change star (x : ℍ) = (x : ℍ)
  exact Quaternion.star_coe x⟩

/-- Real diagonal Hermitian matrix. -/
def diag [Finite ι] (d : ι → ℝ) : HMat ι := ⟨QMat.diag (fun i => (d i : ℍ)), QMat.ext fun i j => by
  classical
  change star (if j = i then (d j : ℍ) else 0) = if i = j then (d i : ℍ) else 0
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]⟩

/-- Pullback of a Hermitian form along `M`. -/
def pull (A : HMat ι) (M : QMat ι κ) : HMat κ :=
  ⟨M.adj * A.mat * M, by
    -- Exact Hermitian invariance under congruence (proved in HMatTheory).
    exact QMat.ext fun i j => by
      change star (∑ᶠ k, (∑ᶠ l, star (M l j) * A.mat l k) * M k i) =
        ∑ᶠ k, (∑ᶠ l, star (M l i) * A.mat l k) * M k j
      obtain ⟨s, t, hM⟩ := M.isFinite
      classical
      have hlhs : ∀ k ∉ s, (∑ᶠ l, star (M l j) * A.mat l k) * M k i = 0 := fun k hk => by
        have hmk : M k i = 0 := by_contra fun h => hk (hM h).1
        rw [hmk, mul_zero]
      have hrhs : ∀ k ∉ s, (∑ᶠ l, star (M l i) * A.mat l k) * M k j = 0 := fun k hk => by
        have hmk : M k j = 0 := by_contra fun h => hk (hM h).1
        rw [hmk, mul_zero]
      have hinner : ∀ u k, ∑ᶠ l, star (M l u) * A.mat l k =
          ∑ l ∈ s, star (M l u) * A.mat l k := fun u k =>
        finsum_eq_sum_of_support_subset _ fun l hl => by
          by_contra hn
          apply hl
          dsimp only
          have hml : M l u = 0 := by_contra fun h => hn (hM h).1
          rw [hml, star_zero, zero_mul]
      rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by by_contra h; exact hk (hlhs k h)),
          finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by by_contra h; exact hk (hrhs k h))]
      simp_rw [hinner, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hA : star (A.mat k l) = A.mat l k := congrArg (fun N : QMat ι ι => N l k) A.adj_mat
      rw [hA, mul_assoc]⟩

/-- Pushforward (congruence along adjoint). -/
def push (A : HMat ι) (M : QMat κ ι) : HMat κ :=
  let H := A.pull M.adj
  ⟨M * A.mat * M.adj, by
    have h0 : M.adj.adj = M := QMat.ext fun i j => star_star (M i j)
    have h1 := H.adj_mat
    change (M.adj.adj * A.mat * M.adj).adj = M.adj.adj * A.mat * M.adj at h1
    rwa [h0] at h1⟩

/-- Principal submatrix selection. -/
def select (A : HMat ι) [Finite κ] (f : κ → ι) : HMat κ :=
  A.push (QMat.select f)

/-- Restriction to a finite axis subset. -/
def restr (A : HMat ι) (s : Finset ι) : HMat s := A.select Subtype.val

/-- Coordinate renaming on Hermitian matrices. -/
def ren (A : HMat ι) (σ : ι → κ) : HMat κ := by
  classical
  let s := Classical.choose A.mat.isFinite
  exact A.push (QMat.selectOn s σ).adj

/-- Real trace of a Hermitian matrix. -/
def tr (A : HMat ι) : ℝ := A.mat.tr

/-- Quadratic form value on a column vector. -/
def quad (A : HMat ι) (x : QCol ι) : ℝ := (x.adj * A.mat * x).tr

/-- Loewner preorder lifted from quadratic forms. -/
instance : Preorder (HMat ι) := Preorder.lift quad

/-- Positive definite predicate. -/
def PosDef (A : HMat ι) : Prop := ∀ ⦃x : QCol ι⦄, x ≠ 0 → 0 < A.quad x

/-- Positive definite on a finite axis set. -/
def PosDefOn (A : HMat ι) (s : Finset ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, x.Rows s → x ≠ 0 → 0 < A.quad x

/-- Real-space determinant of the left multiplication operator on columns. -/
def detRaw [Finite ι] (A : HMat ι) : ℝ :=
  LinearMap.det (A.mat.colMap)

/-- Unsigned quaternionic determinant (fourth root of real determinant magnitude). -/
def det [Finite ι] (A : HMat ι) : ℝ :=
  (abs (A.detRaw)) ^ ((4 : ℝ)⁻¹)

/-- Clipped positive determinant (zero outside positive definite cone). -/
def detP [Finite ι] (A : HMat ι) : ℝ := by
  classical
  exact if A.PosDef then A.det else 0

/-- Signed complex determinant for two-dimensional surface Riemann-Roch. -/
def complexDet [Finite ι] (A : HMat ι) : ℝ := by
  classical
  exact if h : Nat.card ι = 2 then
    let e : Fin 2 ≃ ι := (Finite.equivFinOfCardEq h).symm
    (A.diagonal (e 0)) * (A.diagonal (e 1)) - Quaternion.normSq (A (e 0) (e 1))
  else 0

/-- Inverse (zero for singular matrices). -/
def inv [Finite ι] (A : HMat ι) : HMat ι := by
  classical
  exact if h : ∃ B : HMat ι, A.mat * B.mat = 1 ∧ B.mat * A.mat = 1
    then Classical.choose h else 0

instance [Finite ι] : Inv (HMat ι) := ⟨inv⟩

/-- Norm induced by the Frobenius norm of the underlying QMat. -/
def frobNorm (A : HMat ι) : ℝ := QMat.frobNorm A.mat

/-- Graded membership for Hermitian matrices across colors. -/
def Graded {S C : Type} [SetLike S ℍ] (A : HMat ι) (K : C → S) (c : ι → C) : Prop :=
  A.mat.Graded K c c

/-- Comprehensive HMat determinant, LDL, Schur, and positive-cone theory
(covers HMat/{Det,DetBasic,DetBlock,DetCalculus,LDL,LDLDet,Positive,Schur,
IntegralFrame,Cone,PDExtend,BlockAlgebra,Smooth,Update}.lean and HMat/Ren/*.lean). -/
class HMatTheory : Prop where
  le_antisymm {α : Type} {A B : HMat α} : A ≤ B → B ≤ A → A = B
  nonneg_iff_psd {α : Type} {A : HMat α} :
    0 ≤ A ↔ ∀ x : QCol α, 0 ≤ A.quad x
  posDef_det_pos {α : Type} [Finite α] {A : HMat α} : A.PosDef → 0 < A.det
  posDef_detP_eq {α : Type} [Finite α] {A : HMat α} : A.PosDef → A.detP = A.det
  detP_nonneg {α : Type} [Finite α] (A : HMat α) : 0 ≤ A.detP
  detP_pos_iff {α : Type} [Finite α] (A : HMat α) : 0 < A.detP ↔ A.PosDef
  detP_one {α : Type} [Finite α] : (1 : HMat α).detP = 1
  detP_smul {α : Type} [Finite α] (A : HMat α) {s : ℝ} (hs : 0 ≤ s) :
    (s • A).detP = s ^ Nat.card α * A.detP
  detP_pull {α β : Type} [Finite α] [Finite β] (A : HMat α) (M : QMat α β) (G : HMat β)
      (hG : G.mat = M.adj * M) (h : Nat.card α = Nat.card β) :
    (A.pull M).detP = G.det ^ ((2 : ℝ)⁻¹) * A.detP
  ldl_exists {α : Type} [Finite α] [LinearOrder α] {A : HMat α} (hA : 0 ≤ A) :
    ∃ (L : QMat α α) (d : α → ℝ), (∀ i, 0 ≤ d i) ∧
      (∀ i j, i < j → L i j = 0) ∧ A = (diag d).push L
  schur_posDef {α β : Type} [Finite α] [Finite β]
      {A : HMat α} {D : HMat β} {B : QMat α β} :
    A.PosDef → (D - A.inv.pull B).PosDef →
      ∀ (x : QCol α) (y : QCol β), (x ≠ 0 ∨ y ≠ 0) →
        0 < A.quad x + D.quad y + 2 * ((x.adj * B * y).tr)
  integral_frame_exists {α : Type} {A : HMat α} {K : QField}
      (hA : 0 ≤ A) (hK : A.EntriesIn K) :
    ∃ (r : ℕ) (X : QMat α (Fin r)),
      r = A.mat.rank ∧ X.EntriesIn K ∧ (A.pull X).PosDef ∧ X.ColLE A.mat
  det_block_mul {α β : Type} [Finite α] [Finite β]
      (A : HMat α) (D : HMat β) (hA : A.PosDef) (hD : D.PosDef) :
    A.detP * D.detP =
      ((A.push (QMat.select (Sum.inl : α → α ⊕ β)).adj) +
       (D.push (QMat.select (Sum.inr : β → α ⊕ β)).adj)).detP
  hasDerivAt_detP {α : Type} [Finite α] {f : ℝ → HMat α} {W : HMat α} {t : ℝ}
      (hp : (f t).PosDef) (hd : ∀ i j, HasDerivAt (fun x => f x i j) (W i j) t) :
    HasDerivAt (fun x => (f x).detP) ((f t).detP * ((f t).inv.mat * W.mat).tr) t
  inv_antitone {α : Type} [Finite α] {A B : HMat α} :
    A.PosDef → A ≤ B → B.inv ≤ A.inv
  posDef_extend {α : Type} {s t : Finset α} (hst : s ⊆ t) {A : HMat α} :
    A.On s → A.PosDefOn s → ∃ B : HMat α, B.On t ∧ B.PosDefOn t ∧ B.restr s = A.restr s

end HMat

/-- Hermitian part of a square quaternion matrix. -/
def QMat.herm {ι : Type} (M : QMat ι ι) : HMat ι :=
  ⟨(2 : ℝ)⁻¹ • (M + M.adj), QMat.ext fun i j => by
    change star ((2 : ℝ)⁻¹ • (M j i + star (M i j))) = (2 : ℝ)⁻¹ • (M i j + star (M j i))
    apply Quaternion.ext <;> simp [add_comm]⟩

/-- Column Gram form M^* * M. -/
def QMat.sq {ι κ : Type} (M : QMat ι κ) : HMat κ :=
  ⟨M.adj * M, QMat.ext fun i j => by
    change star (∑ᶠ k, star (M k j) * M k i) = ∑ᶠ k, star (M k i) * M k j
    obtain ⟨s, hs⟩ := M.exists_rows
    have h1 : ∀ k ∉ s, star (M k j) * M k i = 0 := fun k hk => by
      have : M k j = 0 := by_contra fun h => hk (hs h)
      rw [this, star_zero, zero_mul]
    have h2 : ∀ k ∉ s, star (M k i) * M k j = 0 := fun k hk => by
      have : M k i = 0 := by_contra fun h => hk (hs h)
      rw [this, star_zero, zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h1 k h)),
        finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => by_contra fun h => hk (h2 k h)),
        star_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul, star_star]⟩

/-- Row Gram form M * M^*. -/
def QMat.cov {ι κ : Type} (M : QMat ι κ) : HMat ι :=
  let H := M.adj.sq
  ⟨M * M.adj, by
    have h0 : M.adj.adj = M := QMat.ext fun i j => star_star (M i j)
    have h1 := H.adj_mat
    change (M.adj.adj * M.adj).adj = M.adj.adj * M.adj at h1
    rwa [h0] at h1⟩

end Conjectures.Bsd.MegaEcMrp
