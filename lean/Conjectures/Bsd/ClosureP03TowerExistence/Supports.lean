import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.MatrixNorm
import Conjectures.Bsd.ClosureP03TowerExistence.MatrixBlocks

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


private theorem mulRealAddB {R : Type} [Ring R] (x y z : R) : (x+y)*z = x*z+y*z := add_mul x y z
private theorem sqRealNonnegB (x : ℝ) : 0 ≤ x^2 := sq_nonneg x
/- Adapted from HMat/Support.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

open Filter

variable {ι κ : Type}

namespace HMat

section Entries

variable {S : Type} [SetLike S ℍ] {R : S} {A B : HMat ι}

theorem EntriesIn.mat (h : A.EntriesIn R) : A.mat.EntriesIn R := h

theorem EntriesIn.mono {T : Type} [SetLike T ℍ] {R' : T}
    (h : A.EntriesIn R) (hs : (R : Set ℍ) ⊆ R') : A.EntriesIn R' :=
  fun i j => hs (h i j)

@[simp] theorem entriesIn_scalar {x : ℝ} :
    (scalar x).EntriesIn R ↔ (x : ℍ) ∈ R :=
  QMat.entriesIn_scalar

theorem EntriesIn.diagonal (h : A.EntriesIn R) (i) : (A.diagonal i : ℍ) ∈ R := by
  rw [coe_diagonal]; exact h _ _

theorem EntriesIn.select (h : A.EntriesIn R) [Finite κ] (f : κ → ι) :
    (A.select f).EntriesIn R :=
  fun i j => by rw [select_apply]; exact h _ _

theorem EntriesIn.restr (h : A.EntriesIn R) (s : Finset ι) :
    (A.restr s).EntriesIn R := h.select _

section Subring

variable [SubringClass S ℍ]

@[simp] theorem entriesIn_zero (R : S) : (0 : HMat ι).EntriesIn R :=
  QMat.entriesIn_zero _

@[simp] theorem entriesIn_one [Finite ι] (R : S) : (1 : HMat ι).EntriesIn R :=
  QMat.entriesIn_one _

@[simp] theorem entriesIn_diagId (R : S) (s : Finset ι) : (diagId s).EntriesIn R :=
  QMat.entriesIn_diagId _ _

theorem EntriesIn.add (ha : A.EntriesIn R) (hb : B.EntriesIn R) :
    (A+B).EntriesIn R := ha.mat.add hb.mat

theorem EntriesIn.sub (ha : A.EntriesIn R) (hb : B.EntriesIn R) :
    (A-B).EntriesIn R := ha.mat.sub hb.mat

theorem EntriesIn.neg (ha : A.EntriesIn R) : (-A).EntriesIn R := ha.mat.neg

theorem EntriesIn.smul (ha : A.EntriesIn R) {t : ℝ} (ht : (t : ℍ) ∈ R) :
    (t • A).EntriesIn R := ha.mat.smul ht

theorem entriesIn_sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).EntriesIn R) : (∑ i ∈ s, f i).EntriesIn R := by
  rw [EntriesIn, mat_sum]
  exact QMat.entriesIn_sum fun i hi => (h i hi).mat

variable [StarMemClass S ℍ]

theorem EntriesIn.pull (ha : A.EntriesIn R) {M : QMat ι κ} (hm : M.EntriesIn R) :
    (A.pull M).EntriesIn R := (hm.adj.mul ha.mat).mul hm

theorem EntriesIn.push (ha : A.EntriesIn R) {M : QMat κ ι} (hm : M.EntriesIn R) :
    (A.push M).EntriesIn R := (hm.mul ha.mat).mul hm.adj





end Subring

theorem EntriesIn.rat_smul [SubfieldClass S ℍ] (ha : A.EntriesIn R) (t : ℚ) :
    (t • A).EntriesIn R := ha.mat.rat_smul t

end Entries

variable {A B : HMat ι} {s t : Finset ι}

section Support

theorem On.mat (h : A.On s) : A.mat.On s := h

theorem On.rows (h : A.On s) : A.mat.Rows s := h.1

theorem On.cols (h : A.On s) : A.mat.Cols s := h.2

theorem on_of_rows (h : A.mat.Rows s) : A.On s :=
  ⟨h, by simpa only [adj_mat] using h.adj⟩

theorem on_of_cols (h : A.mat.Cols s) : A.On s :=
  ⟨by simpa only [adj_mat] using h.adj, h⟩

theorem exists_on (A : HMat ι) : ∃ s, A.On s := A.mat.exists_on

theorem eventually_on (A : HMat ι) : ∀ᶠ s in atTop, A.On s := A.mat.eventually_on

theorem On.mono (h : A.On s) (hs : s ⊆ t) : A.On t := h.mat.mono hs

@[simp] theorem on_zero (s : Finset ι) : (0 : HMat ι).On s := QMat.on_zero _

@[simp] theorem on_univ [Fintype ι] (A : HMat ι) : A.On Finset.univ := QMat.on_univ _

theorem On.add (ha : A.On s) (hb : B.On s) : (A+B).On s := ha.mat.add hb.mat

theorem On.sub (ha : A.On s) (hb : B.On s) : (A-B).On s := ha.mat.sub hb.mat

@[simp] theorem on_neg : (-A).On s ↔ A.On s := QMat.on_neg

theorem On.neg (ha : A.On s) : (-A).On s := on_neg.mpr ha

theorem On.smul (ha : A.On s) (t : ℝ) : (t • A).On s := ha.mat.smul t

theorem On.rat_smul (ha : A.On s) (t : ℚ) : (t • A).On s := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]; exact ha.smul _

theorem on_sum {α : Type*} {u : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ u, (f i).On s) : (∑ i ∈ u, f i).On s :=
  (supported s).sum_mem h

theorem on_pull (A : HMat κ) {M : QMat κ ι} (h : M.Cols s) : (A.pull M).On s :=
  on_of_cols (h.mul _)

theorem on_push (A : HMat κ) {M : QMat ι κ} (h : M.Rows s) : (A.push M).On s :=
  on_of_cols (h.adj.mul _)





@[simp] theorem on_diagId (s : Finset ι) : (diagId s).On s := QMat.on_diagId _

theorem On.tr (h : A.On s) : A.tr = ∑ i ∈ s, A.diagonal i :=
  QMat.tr_of_rows h.rows

theorem On.diagonal_eq_zero (h : A.On s) {i} (hi : i ∉ s) :
    A.diagonal i = 0 := by
  simp [diagonal, h.rows.eq_zero hi]

theorem ext_on (ha : A.On s) (hb : B.On s)
    (h : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) : A = B := by
  apply ext_apply; intro i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · exact h i hi j hj
    rw [ha.cols.eq_zero hj, hb.cols.eq_zero hj]
  rw [ha.rows.eq_zero hi, hb.rows.eq_zero hi]

end Support

section Projection

theorem pull_diagId_apply [DecidableEq ι] (A : HMat ι) (s : Finset ι) (i j) :
    A.pull (.diagId s) i j = if i ∈ s ∧ j ∈ s then A i j else 0 := by
  simp only [mat_pull, QMat.adj_diagId, QMat.mul_diagId_apply, QMat.diagId_mul_apply]
  by_cases hi : i ∈ s <;> simp [hi]

@[simp] theorem on_pull_diagId (A : HMat ι) (s : Finset ι) :
    (A.pull (.diagId s)).On s := on_pull A (QMat.cols_diagId s)

theorem On.pull_diagId (ha : A.On s) : A.pull (.diagId s) = A := by
  apply ext
  rw [mat_pull, QMat.adj_diagId, ha.rows.diagId_mul, ha.cols.mul_diagId]

theorem pull_diagId_eq_self : A.pull (.diagId s) = A ↔ A.On s :=
  ⟨fun h => h ▸ on_pull_diagId A s, On.pull_diagId⟩

@[simp] theorem pull_diagId_self (A : HMat ι) (s : Finset ι) :
    (A.pull (.diagId s)).pull (.diagId s) = A.pull (.diagId s) :=
  (on_pull_diagId A s).pull_diagId

theorem norm_pull_diagId_le (A : HMat ι) (s : Finset ι) :
    ‖A.pull (.diagId s)‖ ≤ ‖A‖ := by
  have h : ‖A.pull (.diagId s)‖^2 ≤ ‖A‖ * ‖A.pull (.diagId s)‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_pull, ← pull_adj, QMat.adj_diagId, pull_diagId_self]
    exact real_inner_le_norm _ _
  nlinarith [norm_nonneg A]

end Projection

section Coisometry

variable [Finite ι] {M : QMat ι κ}

theorem pull_push_eq (A : HMat ι) (h : M * M.adj = 1) :
    (A.pull M).push M = A := by
  rw [← pull_adj, ← pull_mul, h, pull_one]

theorem pull_le_pull_iff (h : M * M.adj = 1) :
    A.pull M ≤ B.pull M ↔ A ≤ B := by
  refine ⟨fun e => ?_, fun e => pull_mono M e⟩
  rw [← pull_push_eq A h, ← pull_push_eq B h]
  exact push_mono M e

theorem norm_pull_eq (A : HMat ι) (h : M * M.adj = 1) :
    ‖A.pull M‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_pull, pull_push_eq _ h, real_inner_self_eq_norm_sq]

theorem tr_pull_eq (A : HMat ι) (h : M * M.adj = 1) :
    (A.pull M).tr = A.tr := by
  rw [tr, mat_pull, QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc, h, QMat.mul_one]
  rfl

theorem norm_push_le (A : HMat κ) (h : M * M.adj = 1) :
    ‖A.push M‖ ≤ ‖A‖ := by
  have e : ‖A.push M‖ ^ 2 ≤ ‖A.push M‖ * ‖A‖ := by
    calc
      _ = inner ℝ ((A.push M).pull M) A := by rw [inner_pull, real_inner_self_eq_norm_sq]
      _ ≤ ‖(A.push M).pull M‖ * ‖A‖ := real_inner_le_norm ..
      _ = ‖A.push M‖ * ‖A‖ := by rw [norm_pull_eq _ h]
  nlinarith [norm_nonneg A]

theorem norm_select_le (A : HMat κ) {f : ι → κ} (hf : Function.Injective f) :
    ‖A.select f‖ ≤ ‖A‖ :=
  norm_push_le A (QMat.select_mul_adj hf)

end Coisometry

section

variable (s : Finset ι)

def restrL : HMat ι →L[ℝ] HMat s := selectL Subtype.val

@[simp] theorem restrL_apply (A : HMat ι) :
    restrL s A = restr A s := rfl

@[simp] theorem zero_restr :
    restr (0 : HMat ι) s = 0 := map_zero (restrL s)

@[simp] theorem add_restr (A B : HMat ι) :
    restr (A+B) s = restr A s + restr B s := map_add (restrL s) A B

@[simp] theorem neg_restr (A : HMat ι) :
    restr (-A) s = -restr A s := map_neg (restrL s) A

@[simp] theorem sub_restr (A B : HMat ι) :
    restr (A-B) s = restr A s - restr B s := map_sub (restrL s) A B

@[simp] theorem smul_restr (t : ℝ) (A : HMat ι) :
    restr (t • A) s = t • restr A s := map_smul (restrL s) t A

theorem sum_restr {α : Type*} (u : Finset α) (a : α → HMat ι) :
    restr (∑ i ∈ u, a i) s = ∑ i ∈ u, restr (a i) s := map_sum (restrL s) _ _

end

section Restriction

theorem restr_eq (A : HMat ι) (s : Finset ι) :
    A.restr s = A.push (.pick s) := rfl

@[simp] theorem mat_restr (A : HMat ι) (s : Finset ι) :
    (A.restr s).mat = QMat.pick s * A.mat * (QMat.pick s).adj := rfl

theorem restr_apply (A : HMat ι) (s : Finset ι) (i j) :
    A.restr s i j = A i j := select_apply ..

@[simp] theorem diagonal_restr (A : HMat ι) (s : Finset ι) (i) :
    (A.restr s).diagonal i = A.diagonal i := diagonal_select ..

theorem restr_mono (s : Finset ι) : Monotone (fun A => restr A s) :=
  select_mono _

theorem restr_nonneg (h : 0 ≤ A) (s : Finset ι) : 0 ≤ A.restr s :=
  select_nonneg h _

theorem norm_restr_le (A : HMat ι) (s : Finset ι) : ‖A.restr s‖ ≤ ‖A‖ :=
  norm_select_le _ Subtype.val_injective

@[simp] theorem pull_pick_restr (A : HMat s) : (A.pull (.pick s)).restr s = A :=
  pull_push_eq _ (QMat.pick_mul_adj s)

theorem restr_pull_pick (A : HMat ι) (s : Finset ι) :
    (A.restr s).pull (.pick s) = A.pull (.diagId s) := by
  rw [restr_eq, ← pull_adj, ← pull_mul, QMat.adj_mul_pick]

theorem On.restr_pull_pick (ha : A.On s) :
    (A.restr s).pull (.pick s) = A :=
  (HMat.restr_pull_pick ..).trans ha.pull_diagId

theorem On.restr_le_restr_iff (ha : A.On s) (hb : B.On s) :
    A.restr s ≤ B.restr s ↔ A ≤ B := by
  constructor
  · intro h
    rw [← ha.restr_pull_pick, ← hb.restr_pull_pick]
    exact pull_mono _ h
  exact fun h => restr_mono s h

theorem On.restr_nonneg_iff (ha : A.On s) :
    0 ≤ A.restr s ↔ 0 ≤ A := by
  rw [← zero_restr, (on_zero s).restr_le_restr_iff ha]

theorem On.norm_restr (ha : A.On s) : ‖A.restr s‖ = ‖A‖ := by
  rw [← norm_pull_eq _ (QMat.pick_mul_adj s), ha.restr_pull_pick]

theorem On.tr_restr (ha : A.On s) :
    (A.restr s).tr = A.tr := by
  rw [← tr_pull_eq _ (QMat.pick_mul_adj s), ha.restr_pull_pick]

@[simp] theorem on_pull_pick (A : HMat s) : (A.pull (.pick s)).On s :=
  on_pull _ (QMat.cols_pick _)

def supportedEquiv (s : Finset ι) : HMat s ≃ₗᵢ[ℝ] supported s where
  toFun A := ⟨A.pull (.pick s), on_pull_pick _⟩
  invFun A := A.val.restr s
  left_inv := pull_pick_restr
  right_inv A := Subtype.ext (On.restr_pull_pick A.property)
  map_add' _ _ := Subtype.ext (add_pull ..)
  map_smul' _ _ := Subtype.ext (smul_pull ..)
  norm_map' _ := norm_pull_eq _ (QMat.pick_mul_adj s)

@[simp] theorem supportedEquiv_apply_val (A : HMat s) :
    (supportedEquiv s A).val = A.pull (.pick s) := rfl

@[simp] theorem supportedEquiv_symm_apply (A : supported s) :
    (supportedEquiv s).symm A = A.val.restr s := rfl

theorem posDef_restr_iff : (A.restr s).PosDef ↔ A.PosDefOn s := by
  rw [restr_eq]
  constructor
  · intro h x hx hn
    have e : (QMat.pick s).adj * (QMat.pick s * x) = x := by
      rw [← QMat.mul_assoc, QMat.adj_mul_pick, hx.diagId_mul]
    have ne : QMat.pick s * x ≠ 0 := by
      intro h'
      apply hn
      rw [← e, h', QMat.mul_zero]
    rw [← e, ← push_quad]
    exact h ne
  · intro h x hn
    rw [push_quad]
    apply h ((QMat.cols_pick s).adj.mul x)
    intro h'
    apply hn
    calc
      x = QMat.pick s * ((QMat.pick s).adj * x) := by
        rw [← QMat.mul_assoc, QMat.pick_mul_adj, QMat.one_mul]
      _ = 0 := by rw [h', QMat.mul_zero]

end Restriction

section Identity

@[simp] theorem restr_diagId (s : Finset ι) :
    (diagId s).restr s = 1 := by
  apply ext
  rw [mat_restr, mat_diagId, (QMat.cols_pick s).mul_diagId,
    QMat.pick_mul_adj, mat_one]

@[simp] theorem one_pull_pick (s : Finset ι) :
    (1 : HMat s).pull (.pick s) = diagId s := by
  rw [← restr_diagId, (on_diagId _).restr_pull_pick]

theorem posDefOn_diagId (s : Finset ι) : (diagId s).PosDefOn s := by
  rw [← posDef_restr_iff, restr_diagId]
  exact posDef_one

theorem PosDefOn.nonneg (h : A.PosDefOn s) (hs : A.On s) : 0 ≤ A :=
  hs.restr_nonneg_iff.mp (posDef_restr_iff.mpr h).nonneg

@[simp] theorem diagId_nonneg (s : Finset ι) : 0 ≤ diagId s :=
  (posDefOn_diagId s).nonneg (on_diagId s)

@[simp] theorem tr_diagId (s : Finset ι) : (diagId s).tr = s.card :=
  QMat.tr_diagId _

theorem diagonal_diagId [DecidableEq ι] (s : Finset ι) (i) :
    (diagId s).diagonal i = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s <;> simp [diagonal, QMat.diagId_apply, hi]

@[simp] theorem diagId_univ [Fintype ι] : diagId (Finset.univ : Finset ι) = 1 :=
  ext QMat.diagId_univ

theorem diagId_eq_sum (s : Finset ι) :
    diagId s = ∑ i ∈ s, (QMat.unitCol i).cov := by
  apply ext; simp [QMat.diagId_eq_sum]

@[simp] theorem diagId_empty : diagId (∅ : Finset ι) = 0 := ext QMat.diagId_empty

theorem diagId_union [DecidableEq ι] (h : Disjoint s t) :
    diagId (s ∪ t) = diagId s + diagId t := by
  simp_rw [diagId_eq_sum]
  exact Finset.sum_union h

theorem diagId_sdiff [DecidableEq ι] (h : s ⊆ t) :
    diagId (t \ s) = diagId t - diagId s := by
  rw [eq_sub_iff_add_eq, ← diagId_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

theorem diagId_mono (h : s ⊆ t) : diagId s ≤ diagId t := by
  classical
  rw [← sub_nonneg, ← diagId_sdiff h]
  exact diagId_nonneg _

theorem On.le_norm_smul_diagId (h : A.On s) : A ≤ ‖A‖ • diagId s := by
  rw [← h.restr_le_restr_iff ((on_diagId _).smul _), smul_restr,
    restr_diagId, ← h.norm_restr]
  exact le_norm_smul_one _

end Identity

section PosDefOn

theorem PosDefOn.restr (h : A.PosDefOn s) : (A.restr s).PosDef :=
  posDef_restr_iff.mpr h

theorem PosDefOn.mono (h : A.PosDefOn t) (hs : s ⊆ t) : A.PosDefOn s :=
  fun _ hx => h (hx.mono hs)

theorem PosDefOn.of_le (h : A.PosDefOn s) (hab : A ≤ B) : B.PosDefOn s :=
  fun _ hx hn => (h hx hn).trans_le (hab _)

theorem PosDefOn.smul (h : A.PosDefOn s) {t : ℝ} (ht : 0 < t) :
    (t • A).PosDefOn s := by
  rw [← posDef_restr_iff, smul_restr]
  exact h.restr.smul ht

theorem PosDefOn.rat_smul (h : A.PosDefOn s) {t : ℚ} (ht : 0 < t) :
    (t • A).PosDefOn s := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact h.smul (by exact_mod_cast ht)

theorem PosDefOn.diagonal_pos (h : A.PosDefOn s) {i} (hi : i ∈ s) :
    0 < A.diagonal i := by
  simpa using h.restr.diagonal_pos ⟨i, hi⟩

theorem PosDef.posDefOn (h : A.PosDef) (s : Finset ι) : A.PosDefOn s :=
  fun _ _ hn => h hn

@[simp] theorem posDefOn_univ [Fintype ι] :
    A.PosDefOn Finset.univ ↔ A.PosDef :=
  ⟨fun h _ => h (QMat.rows_univ _), fun h => h.posDefOn _⟩

end PosDefOn

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.HMat
open scoped Quaternion
variable {ι κ : Type} {s : Finset ι} {S : Type} [SetLike S ℍ] {R : S} [SubringClass S ℍ] [StarMemClass S ℍ]
theorem Conjectures.Bsd.SeedEcTower.QMat.EntriesIn.sq {M : QMat ι κ} (hm : M.EntriesIn R) :
    M.sq.EntriesIn R := hm.adj.mul hm

theorem Conjectures.Bsd.SeedEcTower.QMat.EntriesIn.cov {M : QMat ι κ} (hm : M.EntriesIn R) :
    M.cov.EntriesIn R := hm.mul hm.adj

theorem Conjectures.Bsd.SeedEcTower.QMat.Cols.sq {M : QMat κ ι} (h : M.Cols s) : M.sq.On s :=
  on_of_cols (h.mul _)

theorem Conjectures.Bsd.SeedEcTower.QMat.Rows.cov {M : QMat ι κ} (h : M.Rows s) : M.cov.On s :=
  on_of_rows (h.mul _)

end
/- Adapted from HMat/Cross.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ : Type} (X Y Z : QMat ι κ)

def QMat.cross (X Y : QMat ι κ) : HMat κ :=
  (X + Y).sq - X.sq - Y.sq

theorem HMat.mat_cross :
    (X.cross Y).mat = X.adj * Y + Y.adj * X := by
  simp only [QMat.cross, mat_sub, mat_sq, QMat.adj_add, QMat.add_mul, QMat.mul_add]
  abel

namespace QMat

theorem cross_eq_herm :
    X.cross Y = (2 : ℝ) • (X.adj * Y).herm := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_smul, HMat.mat_herm, adj_mul, adj_adj]
  module

theorem sq_add : (X + Y).sq = X.sq + Y.sq + X.cross Y := by
  unfold cross
  abel

theorem cross_comm : X.cross Y = Y.cross X := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_cross, add_comm]

@[simp] theorem zero_cross : (0 : QMat ι κ).cross X = 0 := by simp [cross]

@[simp] theorem cross_zero : X.cross 0 = 0 := by simp [cross]

theorem cross_self : X.cross X = (2 : ℝ) • X.sq := by
  apply HMat.ext
  simp [HMat.mat_cross, two_smul]

theorem add_cross : (X + Y).cross Z = X.cross Z + Y.cross Z := by
  apply HMat.ext
  simp only [HMat.mat_cross, HMat.mat_add, adj_add, add_mul, mul_add]
  exact add_add_add_comm ..

theorem cross_add : X.cross (Y + Z) = X.cross Y + X.cross Z := by
  rw [cross_comm, add_cross, cross_comm Y, cross_comm Z]

@[simp] theorem neg_cross : (-X).cross Y = -X.cross Y := by
  exact eq_neg_of_add_eq_zero_left (by rw [← add_cross, neg_add_cancel, zero_cross])

@[simp] theorem cross_neg : X.cross (-Y) = -X.cross Y := by
  rw [cross_comm, neg_cross, cross_comm]

theorem sub_cross : (X - Y).cross Z = X.cross Z - Y.cross Z := by
  simp only [sub_eq_add_neg, add_cross, neg_cross]

theorem cross_sub : X.cross (Y - Z) = X.cross Y - X.cross Z := by
  simp only [sub_eq_add_neg, cross_add, cross_neg]

theorem sq_sub : (X - Y).sq = X.sq + Y.sq - X.cross Y := by
  simp only [sub_eq_add_neg, sq_add, sq_neg, cross_neg]

@[simp] theorem smul_cross (s : ℝ) : (s • X).cross Y = s • X.cross Y := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_smul, HMat.mat_cross, adj_smul, smul_mul, mul_smul, smul_add]

@[simp] theorem cross_smul (s : ℝ) : X.cross (s • Y) = s • X.cross Y := by
  rw [cross_comm, smul_cross, cross_comm]

@[simp] theorem rat_smul_cross (s : ℚ) : (s • X).cross Y = s • X.cross Y := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_cross]

@[simp] theorem cross_rat_smul (s : ℚ) : X.cross (s • Y) = s • X.cross Y := by
  rw [cross_comm, rat_smul_cross, cross_comm]

theorem sq_rat_smul (s : ℚ) : (s • X).sq = (s^2) • X.sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, sq_smul, Rat.cast_pow]

def crossLinear : QMat ι κ →ₗ[ℝ] QMat ι κ →ₗ[ℝ] HMat κ where
  toFun X :=
    { toFun := X.cross
      map_add' := cross_add _
      map_smul' := fun _ _ => cross_smul .. }
  map_add' _ _ := LinearMap.ext fun _ => add_cross ..
  map_smul' _ _ := LinearMap.ext fun _ => smul_cross ..

@[simp] theorem crossLinear_apply : crossLinear X Y = X.cross Y := rfl

theorem cross_sum {α : Type*} (s : Finset α) (f : α → QMat ι κ) :
    X.cross (∑ i ∈ s, f i) = ∑ i ∈ s, X.cross (f i) :=
  map_sum (crossLinear X) _ _

theorem sum_cross {α : Type*} (s : Finset α) (f : α → QMat ι κ) :
    (∑ i ∈ s, f i).cross X = ∑ i ∈ s, (f i).cross X :=
  map_sum (crossLinear.flip X) _ _

theorem mul_cross_mul {γ : Type} (A : QMat κ γ) :
    (X * A).cross (Y * A) = (X.cross Y).pull A := by
  unfold cross
  rw [← add_mul, sq_mul, sq_mul, sq_mul, HMat.sub_pull, HMat.sub_pull]

theorem cross_le : X.cross Y ≤ X.sq + Y.sq := by
  rw [← sub_nonneg, ← sq_sub]
  exact sq_nonneg _

theorem cross_le_weighted {s : ℝ} (hs : 0 < s) :
    X.cross Y ≤ s • X.sq + s⁻¹ • Y.sq := by
  have h := smul_le_smul_of_nonneg_left ((s • X).cross_le Y) (inv_nonneg.mpr hs.le)
  rwa [smul_cross, sq_smul, smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    smul_smul, pow_two, inv_mul_cancel_left₀ hs.ne'] at h

theorem cross_le_rat {s : ℚ} (hs : 0 < s) :
    X.cross Y ≤ s • X.sq + s⁻¹ • Y.sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv]
  exact cross_le_weighted X Y (by exact_mod_cast hs)

theorem Cols.cross {X Y : QMat ι κ} {s : Finset κ} (h : X.Cols s) (h' : Y.Cols s) :
    (X.cross Y).On s :=
  ((h.add h').sq.sub h.sq).sub h'.sq

end QMat

theorem HMat.onSet_cross (s : Set κ) :
    (X.cross Y).onSet s = (X.colsOn s).cross (Y.colsOn s) := by
  simp [QMat.cross, onSet_sq]

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/Ren/Basic.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.HMat

variable {ι κ γ : Type}

variable {s : Finset ι} {t : Finset κ} {f : ι → κ}

variable {A B : HMat ι}

theorem EntriesIn.ren {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}
    (h : A.EntriesIn u) (f : ι → κ) :
    (A.ren f).EntriesIn u :=
  QMat.EntriesIn.ren h f f

theorem ren_diagId [DecidableEq κ] (hf : Set.InjOn f s) :
    (diagId s).ren f = diagId (s.image f) :=
  ext (QMat.ren_diagId hf)

theorem ren_one [Finite ι] [Finite κ] (hf : Function.Bijective f) :
    (1 : HMat ι).ren f = 1 :=
  ext (QMat.ren_one hf)

theorem On.tr_ren (h : A.On s) (hf : Set.InjOn f s) :
    (A.ren f).tr = A.tr :=
  QMat.On.tr_ren h hf

theorem tr_ren (A : HMat ι) (hf : Function.Injective f) :
    (A.ren f).tr = A.tr :=
  QMat.tr_ren _ hf

theorem On.ren_apply (h : A.On s) (hf : Set.InjOn f s) {i j}
    (hi : i ∈ s) (hj : j ∈ s) :
    A.ren f (f i) (f j) = A i j :=
  QMat.On.ren_apply h hf hi hj

theorem ren_apply (A : HMat ι) (hf : Function.Injective f) (i j) :
    A.ren f (f i) (f j) = A i j :=
  QMat.ren_apply _ hf hf i j

theorem ren_equiv_apply (A : HMat ι) (f : ι ≃ κ) (i j) :
    A.ren f i j = A (f.symm i) (f.symm j) :=
  QMat.ren_equiv_apply _ _ _ i j

theorem ren_equiv_symm [Finite ι] (B : HMat κ) (f : ι ≃ κ) :
    B.ren f.symm = B.select f :=
  ext_apply fun i j => by rw [ren_equiv_apply, select_apply]; rfl

theorem ren_injective (hf : Function.Injective f) :
    Function.Injective (fun A : HMat ι => A.ren f) :=
  fun _ _ h => ext (QMat.ren_injective hf hf (congrArg mat h))

theorem On.push_ren (h : A.On s) (hf : Set.InjOn f s) :
    (A.ren f).push (QMat.selectOn s f) = A :=
  ext (QMat.selectOn_mul_ren_mul_adj_selectOn h.1 h.2 hf hf)

theorem ren_mono (f : ι → κ) : Monotone (fun A : HMat ι => A.ren f) := by
  intro A B h
  obtain ⟨s, ha, hb⟩ := (A.eventually_on.and B.eventually_on).exists
  change A.ren f ≤ B.ren f
  rw [ha.ren_eq, hb.ren_eq]
  exact pull_mono _ h

theorem ren_nonneg (h : 0 ≤ A) (f : ι → κ) :
    0 ≤ A.ren f :=
  (ren_zero f).ge.trans (ren_mono f h)

theorem On.ren_le_ren (ha : A.On s) (hb : B.On s) (hf : Set.InjOn f s) :
    A.ren f ≤ B.ren f ↔ A ≤ B := by
  refine ⟨fun h => ?_, fun h => ren_mono f h⟩
  rw [← ha.push_ren hf, ← hb.push_ren hf]
  exact push_mono _ h

theorem ren_le_ren (hf : Function.Injective f) :
    A.ren f ≤ B.ren f ↔ A ≤ B := by
  obtain ⟨s, ha, hb⟩ := (A.eventually_on.and B.eventually_on).exists
  exact ha.ren_le_ren hb hf.injOn

theorem On.ren_nonneg_iff (h : A.On s) (hf : Set.InjOn f s) :
    0 ≤ A.ren f ↔ 0 ≤ A := by
  simpa only [ren_zero] using (on_zero s).ren_le_ren h hf

theorem ren_nonneg_iff (hf : Function.Injective f) :
    0 ≤ A.ren f ↔ 0 ≤ A := by
  obtain ⟨s, ha⟩ := A.exists_on
  exact ha.ren_nonneg_iff hf.injOn

theorem On.pull_ren (ha : A.On s) {M : QMat ι γ} (hM : M.Rows s)
    (hf : Set.InjOn f s) :
    (A.ren f).pull (M.renL f) = A.pull M := by
  rw [ha.ren_eq, ← pull_mul, hM.selectOn_mul_renL hf]

theorem On.quad_ren (ha : A.On s) {x : QCol ι} (hx : x.Rows s)
    (hf : Set.InjOn f s) :
    (A.ren f).quad (x.renL f) = A.quad x := by
  rw [ha.ren_eq, pull_quad, hx.selectOn_mul_renL hf]

theorem pull_ren (A : HMat ι) (M : QMat ι γ) (hf : Function.Injective f) :
    (A.ren f).pull (M.renL f) = A.pull M := by
  obtain ⟨s, ha, hM⟩ := (A.eventually_on.and M.eventually_rows).exists
  exact ha.pull_ren hM hf.injOn

theorem quad_ren (A : HMat ι) (x : QCol ι) (hf : Function.Injective f) :
    (A.ren f).quad (x.renL f) = A.quad x := by
  obtain ⟨s, ha, hx⟩ := (A.eventually_on.and x.eventually_rows).exists
  exact ha.quad_ren hx hf.injOn

theorem posDef_of_ren (h : (A.ren f).PosDef) (hf : Function.Injective f) :
    A.PosDef := by
  intro x hx
  rw [← quad_ren _ _ hf]
  exact h ((QMat.renL_eq_zero hf).not.mpr hx)

theorem posDef_ren (hf : Function.Bijective f) :
    (A.ren f).PosDef ↔ A.PosDef := by
  refine ⟨fun h => posDef_of_ren h hf.injective, fun h => ?_⟩
  let e := Equiv.ofBijective f hf
  apply posDef_of_ren _ e.symm.injective
  change ((A.ren e).ren _).PosDef
  simpa

theorem PosDef.ren (h : A.PosDef) (hf : Function.Bijective f) :
    (A.ren f).PosDef :=
  (posDef_ren hf).mpr h

theorem posDef_select_of_bijective [Finite ι] {B : HMat κ}
    (hf : Function.Bijective f) :
    (B.select f).PosDef ↔ B.PosDef := by
  let e := Equiv.ofBijective f hf
  change (B.select e).PosDef ↔ _
  rw [← ren_equiv_symm, posDef_ren e.symm.bijective]

section Restr

variable {C : HMat κ}

theorem ren_restr_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, C (f i) (f j) = A i j) :
    (A.restr s).ren (hf.equiv : s ≃ t) = C.restr t := by
  let e : s ≃ t := hf.equiv
  apply ext_apply
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  erw [ren_apply _ e.injective, restr_apply, restr_apply]
  exact (h _ i.prop _ j.prop).symm

theorem posDefOn_iff_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, C (f i) (f j) = A i j) :
    C.PosDefOn t ↔ A.PosDefOn s := by
  rw [← posDef_restr_iff, ← ren_restr_of_bijOn hf h,
    posDef_ren (hf.equiv : s ≃ t).bijective, posDef_restr_iff]

variable [DecidableEq κ]

theorem bijOn_finsetImage (hf : Set.InjOn f s) :
    Set.BijOn f s (s.image f : Finset κ) := by
  rw [Finset.coe_image]
  exact hf.bijOn_image

theorem On.posDefOn_ren_of_subset (ha : A.On s) (hf : Set.InjOn f s)
    {s' : Finset ι} (hs : s' ⊆ s) :
    (A.ren f).PosDefOn (s'.image f) ↔ A.PosDefOn s' :=
  posDefOn_iff_of_bijOn (bijOn_finsetImage (hf.mono hs)) fun _ hi _ hj =>
    ha.ren_apply hf (hs hi) (hs hj)

theorem On.posDefOn_ren (ha : A.On s) (hf : Set.InjOn f s) :
    (A.ren f).PosDefOn (s.image f) ↔ A.PosDefOn s :=
  ha.posDefOn_ren_of_subset hf (Finset.Subset.refl _)

theorem posDefOn_ren (hf : Function.Injective f) :
    (A.ren f).PosDefOn (s.image f) ↔ A.PosDefOn s :=
  posDefOn_iff_of_bijOn (bijOn_finsetImage hf.injOn) fun _ _ _ _ =>
    ren_apply _ hf _ _

theorem PosDefOn.ren (h : A.PosDefOn s) (hf : Function.Injective f) :
    (A.ren f).PosDefOn (s.image f) :=
  (posDefOn_ren hf).mpr h

end Restr

theorem On.ren_restr_subtype (ha : A.On s) :
    (A.restr s).ren Subtype.val = A := by
  rw [ren_eq_pull]
  exact ha.restr_pull_pick

theorem On.ren_restr (ha : A.On s) (f : ι → κ) :
    (A.restr s).ren (f ∘ Subtype.val) = A.ren f := by
  rw [← ren_ren, ha.ren_restr_subtype]

theorem On.norm_ren (ha : A.On s) (hf : Set.InjOn f s) :
    ‖A.ren f‖ = ‖A‖ := by
  have hinj : Function.Injective (f ∘ (Subtype.val : s → ι)) :=
    fun i j h => Subtype.ext (hf i.prop j.prop h)
  rw [← ha.ren_restr, ren_eq_pull, norm_pull_eq _ (QMat.select_mul_adj hinj), ha.norm_restr]

theorem norm_ren (A : HMat ι) (hf : Function.Injective f) :
    ‖A.ren f‖ = ‖A‖ := by
  obtain ⟨s, ha⟩ := A.exists_on
  exact ha.norm_ren hf.injOn

theorem isometry_ren (hf : Function.Injective f) :
    Isometry (fun A : HMat ι => A.ren f) := by
  apply Isometry.of_dist_eq
  intro A B
  rw [dist_eq_norm, dist_eq_norm, ← ren_sub, norm_ren _ hf]

theorem continuousOn_ren (f : ι → κ) (s : Finset ι) :
    ContinuousOn (fun A : HMat ι => A.ren f) {A | A.On s} :=
  (pullL (QMat.selectOn s f)).continuous.continuousOn.congr fun _ h =>
    On.ren_eq h f

def renEquiv (f : ι ≃ κ) : HMat ι ≃ₗᵢ[ℝ] HMat κ where
  __ := renLinear f
  invFun B := B.ren f.symm
  left_inv A := by
    change (A.ren f).ren _ = _
    simp
  right_inv B := by
    change (B.ren _).ren f = _
    simp
  norm_map' A := norm_ren A f.injective

@[simp] theorem renEquiv_apply (f : ι ≃ κ) (A) :
    renEquiv f A = A.ren f := rfl

@[simp] theorem symm_renEquiv (f : ι ≃ κ) :
    (renEquiv f).symm = renEquiv f.symm :=
  LinearIsometryEquiv.ext fun _ => rfl

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from QMat/Complex.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

open scoped Matrix

def complexProj : ℍ →ₗ[ℝ] ℂ where
  toFun q := ⟨q.re, q.imI⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

@[simp] theorem complexProj_re (q : ℍ) : (complexProj q).re = q.re := rfl

@[simp] theorem complexProj_im (q : ℍ) : (complexProj q).im = q.imI := rfl

@[simp] theorem complexProj_coe (z : ℂ) : complexProj (z : ℍ) = z := rfl

@[simp] theorem complexProj_zero : complexProj 0 = 0 := rfl

@[simp] theorem complexProj_one : complexProj 1 = 1 := rfl

@[simp] theorem complexProj_star (q : ℍ) :
    complexProj (star q) = star (complexProj q) := by
  apply Complex.ext <;> simp

theorem complexProj_mul_of_left {p : ℍ} (hp : p ∈ qComplex) (q : ℍ) :
    complexProj (p * q) = complexProj p * complexProj q := by
  obtain ⟨z,rfl⟩ := mem_qComplex.mp hp
  apply Complex.ext <;> simp

theorem complexProj_mul_of_right (p : ℍ) {q : ℍ} (hq : q ∈ qComplex) :
    complexProj (p * q) = complexProj p * complexProj q := by
  obtain ⟨z,rfl⟩ := mem_qComplex.mp hq
  apply Complex.ext <;> simp

def real (A : QMat ι κ) : Matrix ι κ ℝ := Matrix.of fun i j => (A i j).re

def complex (A : QMat ι κ) : Matrix ι κ ℂ := Matrix.of fun i j => complexProj (A i j)

@[simp] theorem real_apply (A : QMat ι κ) (i j) :
    A.real i j = (A i j).re := rfl

@[simp] theorem complex_apply (A : QMat ι κ) (i j) :
    A.complex i j = complexProj (A i j) := rfl

@[simp] theorem real_zero : (0 : QMat ι κ).real = 0 := rfl

@[simp] theorem real_one [Finite ι] [DecidableEq ι] : (1 : QMat ι ι).real = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, one_apply, Matrix.one_apply]
  split <;> rfl

@[simp] theorem real_add (A B : QMat ι κ) :
    (A+B).real = A.real + B.real := rfl

@[simp] theorem real_neg (A : QMat ι κ) : (-A).real = -A.real := rfl

@[simp] theorem real_sub (A B : QMat ι κ) :
    (A-B).real = A.real - B.real := by
  simp only [sub_eq_add_neg, real_add, real_neg]

@[simp] theorem real_smul (r : ℝ) (A : QMat ι κ) :
    (r • A).real = r • A.real := rfl

@[simp] theorem real_adj (A : QMat ι κ) : A.adj.real = A.realᵀ :=
  Matrix.ext fun _ _ => by simp

section

variable [Finite ι] [Finite κ]

@[simp] theorem real_ofReal (A : Matrix ι κ ℝ) : (ofReal A).real = A := rfl

@[simp] theorem ofReal_real_eq_self {A : QMat ι κ} :
    ofReal A.real = A ↔ A.EntriesIn qReal := by
  rw [← exists_ofReal_iff]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨M,rfl⟩
  rw [real_ofReal]

theorem EntriesIn.ofReal_real {A : QMat ι κ} (h : A.EntriesIn qReal) :
    ofReal A.real = A :=
  ofReal_real_eq_self.mpr h

end

@[simp] theorem complex_zero : (0 : QMat ι κ).complex = 0 := rfl

@[simp] theorem complex_one [Finite ι] [DecidableEq ι] : (1 : QMat ι ι).complex = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, one_apply, Matrix.one_apply]
  split <;> rfl

@[simp] theorem complex_add (A B : QMat ι κ) :
    (A+B).complex = A.complex + B.complex := rfl

@[simp] theorem complex_neg (A : QMat ι κ) : (-A).complex = -A.complex := rfl

@[simp] theorem complex_sub (A B : QMat ι κ) :
    (A-B).complex = A.complex - B.complex := by
  simp only [sub_eq_add_neg, complex_add, complex_neg]

@[simp] theorem complex_smul (r : ℝ) (A : QMat ι κ) :
    (r • A).complex = r • A.complex :=
  Matrix.ext fun i j => map_smul complexProj r (A i j)

@[simp] theorem complex_adj (A : QMat ι κ) : A.adj.complex = A.complexᴴ :=
  Matrix.ext fun _ _ => complexProj_star _

section

variable [Finite ι] [Finite κ]

@[simp] theorem complex_ofComplex (A : Matrix ι κ ℂ) : (ofComplex A).complex = A := rfl

@[simp] theorem ofComplex_complex_eq_self {A : QMat ι κ} :
    ofComplex A.complex = A ↔ A.EntriesIn qComplex := by
  rw [← exists_ofComplex_iff]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨M,rfl⟩
  rw [complex_ofComplex]

theorem EntriesIn.ofComplex_complex {A : QMat ι κ} (h : A.EntriesIn qComplex) :
    ofComplex A.complex = A :=
  ofComplex_complex_eq_self.mpr h

end

@[simp] theorem complex_ofReal [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) :
    (ofReal A).complex = A.map (↑) := rfl

theorem complex_of_real {A : QMat ι κ} (h : A.EntriesIn qReal) :
    A.complex = A.real.map (↑) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h i j)
  rw [complex_apply, Matrix.map_apply, real_apply, ← hx]
  rfl

section Mul

variable [Fintype κ] {A : QMat ι κ} {B : QMat κ γ}

theorem complex_mul_of_left (h : A.EntriesIn qComplex) (B : QMat κ γ) :
    (A * B).complex = A.complex * B.complex := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, mul_apply_fintype, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => complexProj_mul_of_left (h i k) _

theorem complex_mul_of_right (A : QMat ι κ) (h : B.EntriesIn qComplex) :
    (A * B).complex = A.complex * B.complex := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, mul_apply_fintype, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => complexProj_mul_of_right _ (h k j)

theorem real_mul_of_left (h : A.EntriesIn qReal) (B : QMat κ γ) :
    (A * B).real = A.real * B.real := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, mul_apply_fintype, re_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h i k)
  simp [← hx]

theorem real_mul_of_right (A : QMat ι κ) (h : B.EntriesIn qReal) :
    (A * B).real = A.real * B.real := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, mul_apply_fintype, re_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h k j)
  simp [← hx]

end Mul

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from HMat/Complex.lean -/

section

noncomputable section

open scoped Quaternion Matrix

namespace Conjectures.Bsd.SeedEcTower

variable {ι : Type}

namespace QMat

section Definition

def complexDet [Finite ι] (A : QMat ι ι) : ℂ :=
  @Matrix.det ι (Classical.typeDecidableEq ι) (Fintype.ofFinite ι) _ _ A.complex

theorem complexDet_eq [f : Fintype ι] [d : DecidableEq ι] (A : QMat ι ι) :
    A.complexDet = A.complex.det :=
  congrArg₂ (fun d f => @Matrix.det ι d f _ _ A.complex)
    (Subsingleton.elim (Classical.typeDecidableEq ι) d)
    (Subsingleton.elim (Fintype.ofFinite ι) f)

variable [Finite ι]

@[simp] theorem complexDet_one : (1 : QMat ι ι).complexDet = 1 := by
  classical
  let := Fintype.ofFinite ι
  simp [complexDet_eq]

theorem complexDet_adj (A : QMat ι ι) : A.adj.complexDet = star A.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complex_adj, Matrix.det_conjTranspose]

theorem complexDet_mul_of_left {A : QMat ι ι} (h : A.EntriesIn qComplex)
    (B : QMat ι ι) :
    (A * B).complexDet = A.complexDet * B.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complexDet_eq, complex_mul_of_left h, Matrix.det_mul]

theorem complexDet_mul_of_right (A : QMat ι ι) {B : QMat ι ι}
    (h : B.EntriesIn qComplex) :
    (A * B).complexDet = A.complexDet * B.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complexDet_eq, complex_mul_of_right _ h, Matrix.det_mul]

end Definition

section Bridge

variable [Fintype ι]

private def halves : QCol ι ≃ₗ[ℝ] (ι → ℂ) × (ι → ℂ) where
  toFun x := ⟨fun i => complexProj (x i ()), fun i => complexProj (x i () * (-qj))⟩
  invFun y := ofMatrix (Matrix.of fun i _ => (y.1 i : ℍ) + (y.2 i : ℍ) * qj)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [mulRealAddB]
    exact add_comm _ _
  map_smul' r x := by
    apply Prod.ext <;> funext i <;> simp
  left_inv x := by
    refine ext fun i _ => ?_
    rw [ofMatrix_apply, Matrix.of_apply]
    ext <;> simp
  right_inv y := by
    apply Prod.ext <;> funext i <;> apply Complex.ext <;> simp [ofMatrix_apply]

private theorem halves_mul [DecidableEq ι] {A : QMat ι ι} (h : A.EntriesIn qComplex)
    (x : QCol ι) :
    halves (A * x) =
      LinearMap.prodMap (A.complex.toLin'.restrictScalars ℝ)
        (A.complex.toLin'.restrictScalars ℝ) (halves x) := by
  change _ = (A.complex.toLin' (halves x).1, A.complex.toLin' (halves x).2)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  apply Prod.ext <;> funext i
  · change complexProj ((A * x) i ()) = ∑ j, A.complex i j * complexProj (x j ())
    rw [mul_apply_fintype, map_sum]
    exact Finset.sum_congr rfl fun j _ => complexProj_mul_of_left (h i j) _
  · change complexProj ((A * x) i () * (-qj)) =
      ∑ j, A.complex i j * complexProj (x j () * (-qj))
    rw [mul_apply_fintype, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [root_mul_assoc]
    exact complexProj_mul_of_left (h i j) _

private theorem det_colMap_complex [DecidableEq ι] {A : QMat ι ι}
    (h : A.EntriesIn qComplex) :
    LinearMap.det A.colMap = (‖A.complex.det‖ ^ 2) ^ 2 := by
  let f := A.complex.toLin'.restrictScalars ℝ
  have hsplit :
      halves.toLinearMap.comp (A.colMap.comp halves.symm.toLinearMap) =
        LinearMap.prodMap f f := by
    apply LinearMap.ext
    intro y
    change halves (A * halves.symm y) = _
    rw [halves_mul h, LinearEquiv.apply_symm_apply]
  have hf : LinearMap.det f = ‖A.complex.det‖ ^ 2 := by
    unfold f
    rw [LinearMap.det_restrictScalars,
      LinearMap.det_toLin', Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  rw [← LinearMap.det_conj _ halves, hsplit, LinearMap.det_prodMap, hf, ← pow_two]

end Bridge

theorem gdet_complex [Finite ι] {A : QMat ι ι} (h : A.EntriesIn qComplex) :
    A.gdet = ‖A.complexDet‖ := by
  classical
  let := Fintype.ofFinite ι
  rw [gdet, complexDet_eq, det_colMap_complex h, abs_of_nonneg (sqRealNonnegB _),
    Real.sqrt_sq (sqRealNonnegB _), Real.sqrt_sq (norm_nonneg _)]

theorem vol_complex [Finite ι] {A : QMat ι ι} (h : A.EntriesIn qComplex) :
    A.vol = ‖A.complexDet‖ ^ 2 := by
  rw [vol, HMat.det, HMat.mat_sq, gdet_complex (h.adj.mul h),
    complexDet_mul_of_right _ h, complexDet_adj, norm_mul, norm_star, pow_two]

section Cast

variable [Fintype ι] [DecidableEq ι]

theorem complexDet_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).complexDet = A.det := by
  rw [complexDet_eq, complex_ofComplex]

theorem gdet_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).gdet = ‖A.det‖ := by
  rw [gdet_complex (entriesIn_ofComplex _), complexDet_ofComplex]

theorem vol_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).vol = ‖A.det‖ ^ 2 := by
  rw [vol_complex (entriesIn_ofComplex _), complexDet_ofComplex]

private theorem det_map_real (A : Matrix ι ι ℝ) :
    (A.map fun x => (x : ℂ)).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

theorem complexDet_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).complexDet = (A.det : ℂ) := by
  rw [← ofComplex_map_real, complexDet_ofComplex, det_map_real]

theorem gdet_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).gdet = |A.det| := by
  rw [← ofComplex_map_real, gdet_ofComplex, det_map_real, Complex.norm_real, Real.norm_eq_abs]

theorem vol_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).vol = A.det ^ 2 := by
  rw [← ofComplex_map_real, vol_ofComplex, det_map_real, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem det_map_int (A : Matrix ι ι ℤ) :
    (A.map fun x => (x : ℝ)).det = (A.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) A).symm

theorem complexDet_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).complexDet = (A.det : ℂ) := by
  rw [← ofReal_map_int, complexDet_ofReal, det_map_int, Complex.ofReal_intCast]

theorem gdet_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).gdet = |(A.det : ℝ)| := by
  rw [← ofReal_map_int, gdet_ofReal, det_map_int]

theorem vol_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).vol = (A.det : ℝ) ^ 2 := by
  rw [← ofReal_map_int, vol_ofReal, det_map_int]

private theorem det_map_rat (A : Matrix ι ι ℚ) :
    (A.map fun x => (x : ℝ)).det = (A.det : ℝ) :=
  (RingHom.map_det (Rat.castHom ℝ) A).symm

theorem complexDet_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).complexDet = (A.det : ℂ) := by
  rw [← ofReal_map_rat, complexDet_ofReal, det_map_rat, Complex.ofReal_ratCast]

theorem gdet_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).gdet = |(A.det : ℝ)| := by
  rw [← ofReal_map_rat, gdet_ofReal, det_map_rat]

theorem vol_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).vol = (A.det : ℝ) ^ 2 := by
  rw [← ofReal_map_rat, vol_ofReal, det_map_rat]

end Cast

end QMat

namespace HMat

section

variable [Finite ι]

def complexDet (W : HMat ι) : ℝ := W.mat.complexDet.re

theorem coe_complexDet (W : HMat ι) :
    (W.complexDet : ℂ) = W.mat.complexDet := by
  apply Complex.conj_eq_iff_re.mp
  change star W.mat.complexDet = _
  rw [← QMat.complexDet_adj, W.adj_mat]

end

theorem complexDet_eq [Fintype ι] [DecidableEq ι] (W : HMat ι) :
    (W.complexDet : ℂ) = W.mat.complex.det := by
  rw [coe_complexDet, QMat.complexDet_eq]

variable [Finite ι]

theorem det_eq_abs_complexDet {W : HMat ι} (h : W.EntriesIn qComplex) :
    W.det = |W.complexDet| := by
  rw [det, QMat.gdet_complex h, ← coe_complexDet, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem complexDet_one : (1 : HMat ι).complexDet = 1 := by
  simp [complexDet]

theorem complexDet_pull (W : HMat ι) {B : QMat ι ι} (h : B.EntriesIn qComplex) :
    (W.pull B).complexDet = W.complexDet * B.vol := by
  apply Complex.ofReal_injective
  rw [coe_complexDet, mat_pull, QMat.complexDet_mul_of_right _ h,
    QMat.complexDet_mul_of_left h.adj, QMat.complexDet_adj, QMat.vol_complex h,
    Complex.ofReal_mul, coe_complexDet, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  rw [mul_comm _ W.mat.complexDet, mul_assoc]
  rfl

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/Positive.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

open Filter Topology

variable {ι κ : Type}

namespace HMat

variable {A B : HMat ι} {M : QMat ι κ}

theorem isFullCol_of_posDef_pull (h : (A.pull M).PosDef) : M.IsFullCol := by
  intro x hx
  by_contra hn
  have := h hn
  rw [pull_quad, hx, quad_zero] at this
  exact (lt_irrefl _ this)

theorem PosDef.pull (h : A.PosDef) (hm : M.IsFullCol) : (A.pull M).PosDef := by
  intro x hx
  rw [pull_quad]
  exact h (mt (hm x) hx)

theorem PosDef.pull_iff (h : A.PosDef) :
    (A.pull M).PosDef ↔ M.IsFullCol :=
  ⟨isFullCol_of_posDef_pull, h.pull⟩

theorem PosDef.push (h : A.PosDef) {N : QMat κ ι} (hn : N.IsFullRow) :
    (A.push N).PosDef := by
  rw [← pull_adj]; exact h.pull hn.adj

theorem PosDef.select (h : A.PosDef) [Finite κ] {f : κ → ι}
    (hf : Function.Injective f) : (A.select f).PosDef := by
  apply h.push
  intro x hx
  rw [← QMat.mul_one x, ← QMat.select_mul_adj hf, ← QMat.mul_assoc, hx, QMat.zero_mul]

theorem posDef_sq_iff : M.sq.PosDef ↔ M.IsFullCol := by
  constructor
  · intro h x hx
    by_contra hn
    have := h hn
    simp [hx] at this
  · intro h x hx
    rw [QMat.sq_quad]
    exact pow_pos (norm_pos_iff.mpr (mt (h x) hx)) _

theorem posDef_cov_iff : M.cov.PosDef ↔ M.IsFullRow := by
  rw [← QMat.sq_adj, posDef_sq_iff, QMat.isFullCol_adj]

theorem posDef_iff_nonneg_and_isFullCol :
    A.PosDef ↔ 0 ≤ A ∧ A.mat.IsFullCol := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun x hx => ?_⟩
    by_contra hn
    exact (h hn).ne' ((quad_eq_zero h.nonneg).mpr hx)
  · rintro ⟨ha, hc⟩ x hx
    exact (quad_nonneg ha x).lt_of_ne fun e =>
      hx (hc x ((quad_eq_zero ha).mp e.symm))

theorem PosDef.convex_combo (ha : A.PosDef) (hb : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) :
    (s • A + t • B).PosDef := by
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [zero_smul, zero_add]
    exact hb.smul (by simpa using hst)
  exact (ha.smul h).of_le (le_add_of_nonneg_right (smul_nonneg ht hb.nonneg))

theorem convex_posDef : Convex ℝ {A : HMat ι | A.PosDef} :=
  fun _ ha _ hb _ _ hs ht h => PosDef.convex_combo ha hb hs ht (h.symm ▸ zero_lt_one)

section Finite

variable [Finite ι]

theorem posDef_iff_nonneg_and_isUnit :
    A.PosDef ↔ 0 ≤ A ∧ IsUnit A.mat := by
  rw [posDef_iff_nonneg_and_isFullCol, QMat.isUnit_iff_isFullCol]

theorem posDef_iff_nonneg_and_det_pos :
    A.PosDef ↔ 0 ≤ A ∧ 0 < A.det := by
  rw [posDef_iff_nonneg_and_isUnit, det_pos]

theorem pull_inv (h : IsUnit A.mat) : A.pull A⁻¹.mat = A⁻¹ := by
  apply ext
  rw [mat_pull, adj_mat, mat_inv, QMat.inv_mul h, QMat.one_mul]

theorem PosDef.inv (h : A.PosDef) : A⁻¹.PosDef := by
  rw [← pull_inv h.isUnit]
  exact h.pull (QMat.isUnit_iff_isFullCol.mp (QMat.isUnit_inv h.isUnit))

open scoped RealInnerProductSpace

theorem PosDef.inner_sq_le (h : A.PosDef) (x y : QCol ι) :
    ⟪x, y⟫ ^ 2 ≤ A.quad x * A⁻¹.quad y := by
  rw [← pull_inv h.isUnit, pull_quad]
  simpa only [← QMat.mul_assoc, h.mul_inv, QMat.one_mul] using
    inner_mul_sq_le h.nonneg x (A⁻¹.mat * y)

theorem PosDef.two_inner_le (h : A.PosDef) (x y : QCol ι) :
    2 * ⟪x, y⟫ ≤ A.quad x + A⁻¹.quad y := by
  have hx := quad_nonneg h.nonneg x
  have hy := quad_nonneg h.inv.nonneg y
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  linarith only [h.inner_sq_le x y, sq_nonneg (A.quad x - A⁻¹.quad y)]

theorem PosDef.inv_le_iff (h : A.PosDef) :
    A⁻¹ ≤ B ↔ ∀ x y, 2 * ⟪x, y⟫ ≤ A.quad x + B.quad y := by
  constructor
  · exact fun hb x y => (h.two_inner_le x y).trans
      (add_le_add (le_refl _) (hb y))
  intro hb y
  have e := hb (A⁻¹.mat * y) y
  rw [← pull_quad, pull_inv h.isUnit, real_inner_comm, ← quad_eq_inner] at e
  linarith only [e]

theorem PosDef.inv_anti (ha : A.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  rw [(ha.of_le hab).inv_le_iff]
  exact fun x y => (ha.two_inner_le x y).trans
    (add_le_add (hab x) (le_refl _))

theorem PosDef.inv_norm_lower (h : A.PosDef) :
    (‖A⁻¹‖ + 1)⁻¹ • (1 : HMat ι) ≤ A := by
  intro x
  rw [smul_quad, one_quad, inv_mul_le_iff₀ (by positivity)]
  by_cases hx : x = 0
  · simp [hx]
  have hy : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = ⟪x, x⟫ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
    _ ≤ A.quad x * A⁻¹.quad x := h.inner_sq_le _ _
    _ ≤ A.quad x * ((‖A⁻¹‖ + 1) * ‖x‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (quad_nonneg h.nonneg _)
      rw [add_mul, one_mul]
      exact ((le_abs_self _).trans (abs_quad_le ..)).trans (le_add_of_nonneg_right hy.le)
    _ = _ := by ring

theorem PosDef.exists_pos_lower (h : A.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ε • (1 : HMat ι) ≤ A :=
  ⟨_, inv_pos.mpr (by positivity), h.inv_norm_lower⟩

theorem PosDef.exists_rat_pos_lower (h : A.PosDef) :
    ∃ ε : ℚ, 0 < ε ∧ ε • (1 : HMat ι) ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, le_trans ?_ hle⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_le_smul_of_nonneg_right hqr.le zero_le_one

theorem isOpen_posDef : IsOpen {A : HMat ι | A.PosDef} := by
  apply Metric.isOpen_iff.mpr
  intro A h
  obtain ⟨r, hr, hle⟩ := PosDef.exists_pos_lower h
  refine ⟨r, hr, fun B hB => ?_⟩
  have h' : 0 < r - ‖A-B‖ := by
    rw [sub_pos, ← dist_eq_norm, dist_comm]; exact hB
  refine (posDef_one.smul h').of_le ?_
  rw [sub_smul, sub_le_iff_le_add]
  exact hle.trans (le_add_norm A B)

theorem PosDef.eventually (h : A.PosDef) : ∀ᶠ B in 𝓝 A, B.PosDef :=
  isOpen_posDef.mem_nhds h

theorem PosDef.exists_le_smul (h : A.PosDef) (B : HMat ι) :
    ∃ t : ℝ, 0 < t ∧ B ≤ t • A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower
  let t := (‖B‖ + 1) / r
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, (le_norm_smul_one B).trans ?_⟩
  refine le_trans ?_ (smul_le_smul_of_nonneg_left hle ht.le)
  rw [smul_smul, show t * r = ‖B‖ + 1 from div_mul_cancel₀ _ hr.ne']
  exact smul_le_smul_of_nonneg_right (by simp) zero_le_one

theorem posDef_add_smul_one (h : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : HMat ι)).PosDef :=
  (posDef_one.smul ht).of_le (le_add_of_nonneg_left h)

theorem closure_posDef :
    closure {A : HMat ι | A.PosDef} = Set.Ici 0 := by
  refine le_antisymm (closure_minimal (fun _ h => PosDef.nonneg h) isClosed_Ici) ?_
  intro A hA
  have t : Tendsto (fun t : ℝ => A + t • (1 : HMat ι)) (𝓝[>] 0) (𝓝 A) := by
    have c : Continuous (fun t : ℝ => A + t • (1 : HMat ι)) := by fun_prop
    simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact mem_closure_of_tendsto t
    (eventually_nhdsWithin_of_forall fun _ ht => posDef_add_smul_one hA ht)

theorem interior_nonneg :
    interior (Set.Ici (0 : HMat ι)) = {A | A.PosDef} := by
  refine le_antisymm ?_ (interior_maximal (fun _ h => PosDef.nonneg h) isOpen_posDef)
  intro A h
  have c : Continuous (fun t : ℝ => A - t • (1 : HMat ι)) := by fun_prop
  have t : Tendsto (fun t : ℝ => A - t • (1 : HMat ι)) (𝓝[>] 0) (𝓝 A) := by
    simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨r, hr, hle⟩ :=
    ((eventually_mem_nhdsWithin).and (t.eventually (mem_interior_iff_mem_nhds.mp h))).exists
  exact (posDef_one.smul hr).of_le (sub_nonneg.mp hle)

theorem qmatInvContinuous {M : QMat ι ι} (h : IsUnit M) :
    ContinuousAt Inv.inv M :=
  NormedRing.inverse_continuousAt h.unit

theorem continuousAt_inv (h : IsUnit A.mat) : ContinuousAt Inv.inv A :=
  tendsto_iff_mat.mpr ((qmatInvContinuous h).tendsto.comp continuous_mat.continuousAt)

theorem PosDef.continuousAt_inv (h : A.PosDef) : ContinuousAt Inv.inv A :=
  HMat.continuousAt_inv h.isUnit

end Finite

section PosDefOn

variable {s : Finset ι}

theorem isOpen_posDefOn (s : Finset ι) :
    IsOpen {A : HMat ι | A.PosDefOn s} := by
  simp_rw [← posDef_restr_iff]
  exact isOpen_posDef.preimage (continuous_restr s)

theorem PosDefOn.eventually (h : A.PosDefOn s) :
    ∀ᶠ B in 𝓝 A, B.PosDefOn s :=
  (isOpen_posDefOn s).mem_nhds h

theorem PosDefOn.exists_pos_lower (h : A.PosDefOn s) (ha : A.On s) :
    ∃ ε : ℝ, 0 < ε ∧ ε • diagId s ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.restr.exists_pos_lower
  refine ⟨r, hr, ((on_diagId _).smul r).restr_le_restr_iff ha |>.mp ?_⟩
  rw [smul_restr, restr_diagId]
  exact hle

theorem posDefOn_iff_exists_pos_lower (ha : A.On s) :
    A.PosDefOn s ↔ ∃ ε : ℝ, 0 < ε ∧ ε • diagId s ≤ A :=
  ⟨fun h => h.exists_pos_lower ha, fun ⟨_, hr, hle⟩ =>
    ((posDefOn_diagId _).smul hr).of_le hle⟩

theorem PosDefOn.exists_rat_pos_lower (h : A.PosDefOn s) (ha : A.On s) :
    ∃ ε : ℚ, 0 < ε ∧ ε • diagId s ≤ A := by
  obtain ⟨r, hr, hle⟩ := h.exists_pos_lower ha
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, le_trans ?_ hle⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_le_smul_of_nonneg_right hqr.le (diagId_nonneg _)

theorem posDefOn_iff_exists_rat_pos_lower (ha : A.On s) :
    A.PosDefOn s ↔ ∃ ε : ℚ, 0 < ε ∧ ε • diagId s ≤ A :=
  ⟨fun h => h.exists_rat_pos_lower ha, fun ⟨_, hr, hle⟩ =>
    ((posDefOn_diagId _).rat_smul hr).of_le hle⟩

theorem PosDefOn.exists_sub_rat_smul (h : A.PosDefOn s) (B : HMat ι) :
    ∃ ε : ℚ, 0 < ε ∧ (A - ε • B).PosDefOn s := by
  have c : Continuous (fun t : ℝ => A - t • B) := by fun_prop
  have t : Tendsto (fun t : ℝ => A - t • B) (𝓝 0) (𝓝 A) := by
    simpa using (c.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp (t.eventually h.eventually)
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine ⟨q, by exact_mod_cast hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hs (by rwa [Real.dist_eq, sub_zero, abs_of_pos hq])

theorem PosDefOn.exists_le_rat_smul (h : A.PosDefOn s) (ha : A.On s) (hb : B.On s) :
    ∃ t : ℚ, 0 < t ∧ B ≤ t • A := by
  obtain ⟨r, hr, hle⟩ := h.restr.exists_le_smul (B.restr s)
  obtain ⟨q, hq⟩ := exists_rat_gt r
  refine ⟨q, by exact_mod_cast hr.trans hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← hb.restr_le_restr_iff (ha.smul _), smul_restr]
  exact hle.trans (smul_le_smul_of_nonneg_right hq.le h.restr.nonneg)

theorem posDefOn_add_smul_diagId (h : 0 ≤ A) (s : Finset ι) {t : ℝ} (ht : 0 < t) :
    (A + t • diagId s).PosDefOn s :=
  ((posDefOn_diagId _).smul ht).of_le (le_add_of_nonneg_left h)

end PosDefOn

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/DetBasic.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

open scoped Topology

open Filter

variable {ι κ γ : Type}

instance [IsEmpty ι] : Subsingleton (QMat ι κ) :=
  ⟨by intro _ _; apply QMat.ext; intro i; exact isEmptyElim i⟩

instance [IsEmpty κ] : Subsingleton (QMat ι κ) :=
  ⟨by intro _ _; apply QMat.ext; intro i j; exact isEmptyElim j⟩

instance [IsEmpty ι] : Subsingleton (HMat ι) :=
  ⟨fun _ _ => HMat.ext (Subsingleton.elim _ _)⟩

namespace QMat

theorem colMap_mul (X : QMat ι κ) (Y : QMat κ γ) :
    (X * Y).colMap = X.colMap ∘ₗ Y.colMap :=
  LinearMap.ext fun _ => mul_assoc ..

variable [Finite ι]

theorem continuous_gdet : Continuous (gdet (γ := ι)) := by
  change Continuous (fun X => Real.sqrt (Real.sqrt |(mulL (γ := Unit) X).det|))
  exact ((ContinuousLinearMap.continuous_det.comp mulL.continuous).abs.sqrt).sqrt

@[simp] theorem gdet_adj (X : QMat ι ι) : X.adj.gdet = X.gdet := by
  let b := stdOrthonormalBasis ℝ (QCol ι)
  have h : LinearMap.toMatrix b.toBasis b.toBasis X.adj.colMap =
      (LinearMap.toMatrix b.toBasis b.toBasis X.colMap).transpose := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, colMap_apply]
    rw [← inner_mul_left, real_inner_comm]
  unfold gdet
  rw [← LinearMap.det_toMatrix b.toBasis, h, Matrix.det_transpose,
    LinearMap.det_toMatrix]

theorem gdet_mul_comm [Finite κ] (X : QMat ι κ) (Y : QMat κ ι)
    (h : Nat.card ι = Nat.card κ) :
    (X * Y).gdet = (Y * X).gdet := by
  have e : Module.finrank ℝ (QCol ι) = Module.finrank ℝ (QCol κ) := by
    simp [QCol, finrank, h]
  let b := Module.finBasisOfFinrankEq ℝ (QCol ι) e
  let c := Module.finBasis ℝ (QCol κ)
  rw [gdet, gdet, colMap_mul, colMap_mul,
    ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c,
    LinearMap.toMatrix_comp _ c, LinearMap.toMatrix_comp _ b,
    Matrix.det_mul, Matrix.det_mul, root_mul_comm]

theorem gdet_smul (t : ℝ) (X : QMat ι ι) :
    (t • X).gdet = |t| ^ Nat.card ι * X.gdet := by
  have e : (t • X).colMap = t • X.colMap := LinearMap.ext fun _ => smul_mul ..
  have d : Module.finrank ℝ (QCol ι) = Nat.card ι * 2 * 2 := by
    simp [QCol, finrank]; ring
  rw [gdet, gdet, e, LinearMap.det_smul, d, abs_mul, abs_pow,
    pow_mul, pow_mul, Real.sqrt_mul (sqRealNonnegB _),
    Real.sqrt_sq (sqRealNonnegB _), Real.sqrt_mul (sqRealNonnegB _),
    Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)]

@[simp] theorem gdet_zero [Nonempty ι] : (0 : QMat ι ι).gdet = 0 := by
  simpa [Nat.card_pos.ne'] using gdet_smul 0 (1 : QMat ι ι)

theorem gdet_of_isEmpty [IsEmpty ι] (X : QMat ι ι) : X.gdet = 1 := by
  rw [Subsingleton.elim X 1, gdet_one]

@[simp] theorem gdet_inv (X : QMat ι ι) : X⁻¹.gdet = X.gdet⁻¹ := by
  cases isEmpty_or_nonempty ι
  · simp [gdet_of_isEmpty]
  by_cases h : IsUnit X
  · apply eq_inv_of_mul_eq_one_left
    rw [← gdet_mul, inv_mul h, gdet_one]
  · simp [inv_eq_zero_of_not_isUnit h, gdet_eq_zero.mpr h]

theorem vol_eq (X : QMat ι ι) : X.vol = X.gdet ^ 2 := by
  change (X.adj * X).gdet = _
  rw [gdet_mul, gdet_adj, pow_two]

@[simp] theorem vol_pos {X : QMat κ ι} : 0 < X.vol ↔ X.IsFullCol := by
  rw [← HMat.posDef_sq_iff, HMat.posDef_iff_nonneg_and_det_pos,
    and_iff_right X.sq_nonneg]
  rfl

theorem vol_eq_zero {X : QMat κ ι} : X.vol = 0 ↔ ¬ X.IsFullCol := by
  rw [← vol_pos, not_lt, le_antisymm_iff, and_iff_left X.vol_nonneg]

theorem vol_adj [Finite κ] (X : QMat ι κ)
    (h : Nat.card ι = Nat.card κ) :
    X.adj.vol = X.vol := by
  change (X.adj.adj * X.adj).gdet = _
  rw [adj_adj, gdet_mul_comm X X.adj h]; rfl

@[simp] theorem vol_one : (1 : QMat ι ι).vol = 1 := by simp [vol_eq]

end QMat

namespace HMat

variable [Finite ι] {A : HMat ι}

theorem det_eq_zero : A.det = 0 ↔ ¬ IsUnit A.mat := QMat.gdet_eq_zero

theorem detP_le_det (A : HMat ι) : A.detP ≤ A.det := by
  rw [detP]; split
  · exact le_rfl
  exact A.det_nonneg

theorem detP_of_nonneg (ha : 0 ≤ A) : A.detP = A.det := by
  by_cases h : A.PosDef
  · exact h.detP_eq
  rw [detP_of_not_posDef h, eq_comm, det_eq_zero]
  simpa [posDef_iff_nonneg_and_isUnit, ha] using h

@[simp] theorem detP_one : (1 : HMat ι).detP = 1 := by
  rw [posDef_one.detP_eq, det_one]

@[simp] theorem det_zero [Nonempty ι] : (0 : HMat ι).det = 0 := QMat.gdet_zero

@[simp] theorem detP_zero [Nonempty ι] : (0 : HMat ι).detP = 0 := by
  rw [detP_of_nonneg le_rfl, det_zero]

theorem det_of_isEmpty [IsEmpty ι] (A : HMat ι) : A.det = 1 :=
  QMat.gdet_of_isEmpty _

theorem detP_of_isEmpty [IsEmpty ι] (A : HMat ι) : A.detP = 1 := by
  rw [Subsingleton.elim A 1, detP_one]

theorem continuous_det : Continuous (det (ι := ι)) := by
  exact QMat.continuous_gdet.comp continuous_mat

theorem continuous_detP : Continuous (detP (ι := ι)) := by

  have h₁ : ContinuousOn detP {A : HMat ι | 0 ≤ A} :=
    continuous_det.continuousOn.congr (fun _ h => detP_of_nonneg h)
  have h₂ : ContinuousOn detP {A : HMat ι | A.PosDef}ᶜ :=
    continuousOn_const.congr (fun _ h => detP_of_not_posDef h)
  rw [← continuousOn_univ]
  refine (h₁.union_of_isClosed h₂ isClosed_Ici isOpen_posDef.isClosed_compl).mono ?_
  intro A _
  by_cases h : A.PosDef
  · exact .inl h.nonneg
  · exact .inr h

theorem det_smul (t : ℝ) (A : HMat ι) :
    (t • A).det = |t| ^ Nat.card ι * A.det := QMat.gdet_smul t _

theorem detP_smul {t : ℝ} (ht : 0 ≤ t) (A : HMat ι) :
    (t • A).detP = t ^ Nat.card ι * A.detP := by
  by_cases h : A.PosDef
  · rw [detP_of_nonneg (smul_nonneg ht h.nonneg), h.detP_eq, det_smul,
      abs_of_nonneg ht]
  rw [detP_of_not_posDef h, mul_zero, detP_eq_zero]
  intro h'
  apply h
  intro x hx
  have hx' := h' hx
  rw [smul_quad] at hx'
  exact pos_of_mul_pos_right hx' ht

@[simp] theorem det_inv (A : HMat ι) : A⁻¹.det = A.det⁻¹ := QMat.gdet_inv _

theorem posDef_inv : A⁻¹.PosDef ↔ A.PosDef := by
  refine ⟨fun h => ?_, PosDef.inv⟩
  have hu : IsUnit A.mat := det_pos.mp (by simpa using h.det_pos)
  have he : A⁻¹⁻¹ = A := ext (QMat.inv_inv hu)
  rw [← he]
  exact h.inv

@[simp] theorem detP_inv (A : HMat ι) : A⁻¹.detP = A.detP⁻¹ := by
  by_cases h : A.PosDef
  · rw [h.inv.detP_eq, h.detP_eq, det_inv]
  · rw [detP_of_not_posDef (posDef_inv.not.mpr h), detP_of_not_posDef h, inv_zero]

variable [Finite κ]

theorem posDef_pull_iff_of_card {X : QMat ι κ} (h : Nat.card ι = Nat.card κ) :
    (A.pull X).PosDef ↔ A.PosDef ∧ X.IsFullCol := by
  constructor
  · intro hp
    have hx := isFullCol_of_posDef_pull hp
    have he : Module.finrank ℝ (QCol κ) = Module.finrank ℝ (QCol ι) := by
      simp [QCol, QMat.finrank, h]
    have hs : Function.Surjective X.colMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hx.injective
    refine ⟨?_,hx⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    rw [QMat.colMap_apply, ← pull_quad]
    exact hp (fun h => hy (by rw [h, map_zero]))
  · exact fun h => h.1.pull h.2

theorem det_pull (A : HMat ι) (X : QMat ι κ) (h : Nat.card ι = Nat.card κ) :
    (A.pull X).det = A.det * X.vol := by
  rw [det, mat_pull, QMat.mul_assoc, QMat.gdet_mul_comm _ _ h.symm,
    QMat.mul_assoc, QMat.gdet_mul, QMat.gdet_mul_comm X _ h]
  rfl

theorem detP_pull (A : HMat ι) (X : QMat ι κ) (h : Nat.card ι = Nat.card κ) :
    (A.pull X).detP = A.detP * X.vol := by
  by_cases ha : A.PosDef
  · rw [ha.detP_eq, detP_of_nonneg (pull_nonneg ha.nonneg _), det_pull _ _ h]
  · rw [detP_of_not_posDef ha, zero_mul, detP_eq_zero, posDef_pull_iff_of_card h]
    exact fun h => ha h.1

theorem det_push (A : HMat ι) (X : QMat κ ι) (h : Nat.card ι = Nat.card κ) :
    (A.push X).det = A.det * X.vol := by
  rw [← pull_adj, det_pull _ _ h, QMat.vol_adj X h.symm]

theorem detP_push (A : HMat ι) (X : QMat κ ι) (h : Nat.card ι = Nat.card κ) :
    (A.push X).detP = A.detP * X.vol := by
  rw [← pull_adj, detP_pull _ _ h, QMat.vol_adj X h.symm]

theorem det_pull_square (A : HMat ι) (X : QMat ι ι) :
    (A.pull X).det = A.det * X.gdet ^ 2 := by rw [det_pull _ _ rfl, QMat.vol_eq]

theorem detP_pull_square (A : HMat ι) (X : QMat ι ι) :
    (A.pull X).detP = A.detP * X.gdet ^ 2 := by rw [detP_pull _ _ rfl, QMat.vol_eq]

end HMat

namespace QMat

variable [Finite ι]

theorem continuous_vol : Continuous (vol (κ := κ) (ι := ι)) := by
  exact HMat.continuous_det.comp continuous_sq

theorem det_sq (X : QMat κ ι) : X.sq.det = X.vol := rfl

@[simp] theorem detP_sq (X : QMat κ ι) : X.sq.detP = X.vol :=
  HMat.detP_of_nonneg X.sq_nonneg

theorem vol_mul [Finite γ] (X : QMat κ ι) (Y : QMat ι γ)
    (h : Nat.card ι = Nat.card γ) :
    (X * Y).vol = X.vol * Y.vol := by
  rw [vol, sq_mul, HMat.det_pull _ _ h]
  rfl

end QMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from HMat/Diag.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

variable {ι κ : Type}

section Finite

variable [Finite ι]

namespace QMat

@[simp] theorem diag_apply_same (d : ι → ℍ) (i) : diag d i i = d i := by
  classical
  simp [diag_apply]

@[simp] theorem diag_zero : diag (0 : ι → ℍ) = 0 := by
  classical
  exact ext (by simp [diag_apply])

@[simp] theorem diag_one : diag (1 : ι → ℍ) = 1 := by
  classical
  exact ext (by simp [diag_apply, one_apply])

theorem diag_add (d e : ι → ℍ) : diag (d+e) = diag d + diag e := by
  classical
  apply ext; intro i j
  by_cases h : i = j <;> simp [diag_apply, h]

theorem diag_smul (t : ℝ) (d : ι → ℍ) : diag (t • d) = t • diag d := by
  classical
  apply ext; intro i j
  by_cases h : i = j <;> simp [diag_apply, h]

theorem diag_mul_apply (d : ι → ℍ) (M : QMat ι κ) (i j) :
    (diag d * M) i j = d i * M i j := by
  classical
  let := Fintype.ofFinite ι
  simp [mul_apply_fintype, diag_apply]

theorem mul_diag_apply (M : QMat κ ι) (d : ι → ℍ) (i j) :
    (M * diag d) i j = M i j * d j := by
  classical
  let := Fintype.ofFinite ι
  simp [mul_apply_fintype, diag_apply]

theorem diag_mul_diag (d e : ι → ℍ) :
    diag d * diag e = diag (fun i => d i * e i) := by
  classical
  apply ext; intro i j
  rw [diag_mul_apply]
  by_cases h : i = j <;> simp [diag_apply, h]

@[simp] theorem adj_diag (d : ι → ℍ) :
    (diag d).adj = diag (fun i => star (d i)) := by
  classical
  apply ext; intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [diag_apply, h, Ne.symm h]

theorem diag_mul_unitCol (d : ι → ℍ) (i) :
    diag d * unitCol i = unitCol i * scalar (d i) := by
  classical
  apply ext; intro j u
  rw [diag_mul_apply, mul_scalar_apply]
  by_cases h : j = i <;> simp [unitCol_apply, h]

theorem diag_mul_inv_diag {d : ι → ℍ} (h : ∀ i, d i ≠ 0) :
    diag d * diag (fun i => (d i)⁻¹) = 1 := by
  rw [diag_mul_diag, ← diag_one]
  congr
  ext1 i
  exact mul_inv_cancel₀ (h i)

theorem inv_diag {d : ι → ℍ} (h : ∀ i, d i ≠ 0) :
    (diag d)⁻¹ = diag (fun i => (d i)⁻¹) :=
  inv_eq_of_mul_eq_one (diag_mul_inv_diag h)

theorem isUnit_diag {d : ι → ℍ} : IsUnit (diag d) ↔ ∀ i, d i ≠ 0 := by
  constructor
  · intro h i hi
    have hh := isUnit_iff_isFullCol.mp h (unitCol i) (by rw [diag_mul_unitCol, hi]; simp)
    have := congrArg norm hh
    simp at this
  · exact fun h => isUnit_of_mul_eq_one (diag_mul_inv_diag h)

theorem entriesIn_diag {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {R : S} {d : ι → ℍ} :
    (diag d).EntriesIn R ↔ ∀ i, d i ∈ R := by
  classical
  constructor
  · intro h i; simpa using h i i
  · intro h i j
    rw [diag_apply]
    split
    · exact h _
    · exact zero_mem _

end QMat

namespace HMat

@[simp] theorem diagonal_diag (d : ι → ℝ) (i) : (diag d).diagonal i = d i := by
  simp [diagonal]

section

def diagL : (ι → ℝ) →L[ℝ] HMat ι where
  toFun := diag
  map_add' d e := by
    classical
    apply ext_apply; intro i j
    by_cases h : i = j <;> simp [QMat.diag_apply, h]
  map_smul' t d := by
    classical
    apply ext_apply; intro i j
    by_cases h : i = j <;> simp [QMat.diag_apply, h]
    rw [Algebra.smul_def]; rfl
  cont := continuous_diag

@[simp] theorem diagL_apply (A : (ι → ℝ)) :
    diagL A = diag A := rfl

@[simp] theorem diag_zero :
    diag (0 : (ι → ℝ)) = 0 := map_zero diagL

@[simp] theorem diag_add (A B : (ι → ℝ)) :
    diag (A+B) = diag A + diag B := map_add diagL A B

@[simp] theorem diag_neg (A : (ι → ℝ)) :
    diag (-A) = -diag A := map_neg diagL A

@[simp] theorem diag_sub (A B : (ι → ℝ)) :
    diag (A-B) = diag A - diag B := map_sub diagL A B

@[simp] theorem diag_smul (t : ℝ) (A : (ι → ℝ)) :
    diag (t • A) = t • diag A := map_smul diagL t A

theorem diag_sum {α : Type*} (s : Finset α) (a : α → (ι → ℝ)) :
    diag (∑ i ∈ s, a i) = ∑ i ∈ s, diag (a i) := map_sum diagL _ _

end

@[simp] theorem diag_one : diag (1 : ι → ℝ) = 1 := by
  classical
  apply ext_apply; intro i j
  simp [QMat.diag_apply, QMat.one_apply]

theorem diag_const (x : ℝ) : diag (fun _ : ι => x) = x • (1 : HMat ι) := by
  rw [show (fun _ : ι => x) = x • (1 : ι → ℝ) from funext fun i => by simp,
    diag_smul, diag_one]

theorem inv_diag {d : ι → ℝ} (h : ∀ i, d i ≠ 0) :
    (diag d)⁻¹ = diag (fun i => (d i)⁻¹) := by
  apply ext
  have hn : ∀ i, (d i : ℍ) ≠ 0 :=
    fun i e => h i (congrArg (fun q : ℍ => q.re) e)
  rw [mat_inv, mat_diag, QMat.inv_diag hn, mat_diag]
  simp

theorem entriesIn_diag {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {R : S} {d : ι → ℝ} :
    (diag d).EntriesIn R ↔ ∀ i, (d i : ℍ) ∈ R := QMat.entriesIn_diag

theorem select_diag (d : ι → ℝ) [Finite κ] {f : κ → ι} (hf : Function.Injective f) :
    (diag d).select f = diag (fun i => d (f i)) := by
  classical
  exact ext_apply fun i j => by simp [QMat.diag_apply, hf.eq_iff]

end HMat

end Finite

namespace HMat

theorem diag_eq_sum [Fintype ι] (d : ι → ℝ) :
    diag d = ∑ i, d i • (QMat.unitCol i).cov := by
  classical
  apply ext_apply; intro i j
  rw [mat_diag, QMat.diag_apply, mat_sum, QMat.sum_apply, Finset.sum_eq_single i]
  · rw [mat_smul, mat_cov, QMat.smul_apply, QMat.col_mul_row_apply]
    by_cases h : i = j
    · subst j; simp [QMat.unitRow_apply, QMat.unitCol_apply]
      rw [Algebra.smul_def, mul_one]; rfl
    · simp [QMat.unitRow_apply, h, Ne.symm h]
  · intro k _ hk
    rw [mat_smul, mat_cov, QMat.smul_apply, QMat.col_mul_row_apply,
      QMat.unitCol_apply, ite_eq_right (Ne.symm hk)]
    simp
  · simp

theorem tr_diag [Fintype ι] (d : ι → ℝ) : (diag d).tr = ∑ i, d i := by
  simp [tr_fintype]

theorem diag_nonneg [Finite ι] {d : ι → ℝ} :
    0 ≤ diag d ↔ ∀ i, 0 ≤ d i := by
  constructor
  · intro h i; simpa using diagonal_nonneg h i
  · intro h
    let := Fintype.ofFinite ι
    rw [diag_eq_sum]
    exact Finset.sum_nonneg fun i _ => smul_nonneg (h i) (QMat.cov_nonneg _)

theorem diag_le_diag [Finite ι] {d e : ι → ℝ} :
    diag d ≤ diag e ↔ ∀ i, d i ≤ e i := by
  rw [← sub_nonneg, ← diag_sub, diag_nonneg]
  simp only [Pi.sub_apply, sub_nonneg]

theorem posDef_diag [Finite ι] {d : ι → ℝ} :
    (diag d).PosDef ↔ ∀ i, 0 < d i := by
  constructor
  · intro h i; simpa using h.diagonal_pos i
  · intro h
    rw [posDef_iff_nonneg_and_isUnit, diag_nonneg, mat_diag, QMat.isUnit_diag]
    exact ⟨fun i => (h i).le, fun i e => (h i).ne' (congrArg (fun q : ℍ => q.re) e)⟩

def diagOn (s : Finset ι) (d : ι → ℝ) : HMat ι :=
  (diag fun i : s => d i).pull (.pick s)

@[simp] theorem on_diagOn (s : Finset ι) (d : ι → ℝ) :
    (diagOn s d).On s := on_pull_pick _

@[simp] theorem restr_diagOn (s : Finset ι) (d : ι → ℝ) :
    (diagOn s d).restr s = diag (fun i : s => d i) :=
  pull_pick_restr _

theorem diagOn_apply [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) (i j) :
    diagOn s d i j = if i ∈ s ∧ i = j then (d i : ℍ) else 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [← restr_apply _ s ⟨i, hi⟩ ⟨j, hj⟩, restr_diagOn, mat_diag, QMat.diag_apply]
      simp [hi]
    · rw [(on_diagOn s d).cols.eq_zero hj]
      simp [show i ≠ j from fun e => hj (e ▸ hi)]
  · rw [(on_diagOn s d).rows.eq_zero hi]; simp [hi]

theorem diagonal_diagOn [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) (i) :
    (diagOn s d).diagonal i = if i ∈ s then d i else 0 := by
  by_cases hi : i ∈ s <;> simp [diagonal, diagOn_apply, hi]

section

variable (s : Finset ι)

def diagOnL : (ι → ℝ) →L[ℝ] HMat ι where
  toFun := diagOn s
  map_add' d e := by
    change (diag ((fun i : s => d i) + (fun i : s => e i))).pull _ = _
    rw [diag_add, add_pull]; rfl
  map_smul' t d := by
    change (diag (t • (fun i : s => d i))).pull _ = _
    rw [diag_smul, smul_pull]; rfl
  cont := by
    have hr : Continuous (fun d : ι → ℝ => fun i : s => d i) := continuous_pi fun i => continuous_apply i.val
    have ht := (continuous_pull (ι := ↥s) (κ := ι)).comp ((continuous_diag.comp hr).prodMk (continuous_const (y := QMat.pick s)))
    exact ht

@[simp] theorem diagOnL_apply (A : (ι → ℝ)) :
    diagOnL s A = diagOn s A := rfl

@[simp] theorem diagOn_zero :
    diagOn s (0 : (ι → ℝ)) = 0 := map_zero (diagOnL s)

@[simp] theorem diagOn_add (A B : (ι → ℝ)) :
    diagOn s (A+B) = diagOn s A + diagOn s B := map_add (diagOnL s) A B

@[simp] theorem diagOn_neg (A : (ι → ℝ)) :
    diagOn s (-A) = -diagOn s A := map_neg (diagOnL s) A

@[simp] theorem diagOn_sub (A B : (ι → ℝ)) :
    diagOn s (A-B) = diagOn s A - diagOn s B := map_sub (diagOnL s) A B

@[simp] theorem diagOn_smul (t : ℝ) (A : (ι → ℝ)) :
    diagOn s (t • A) = t • diagOn s A := map_smul (diagOnL s) t A

theorem diagOn_sum {α : Type*} (u : Finset α) (a : α → (ι → ℝ)) :
    diagOn s (∑ i ∈ u, a i) = ∑ i ∈ u, diagOn s (a i) := map_sum (diagOnL s) _ _

end

theorem continuous_diagOn (s : Finset ι) : Continuous (diagOn s) :=
  (diagOnL s).continuous

theorem diagOn_nonneg {s : Finset ι} {d : ι → ℝ} :
    0 ≤ diagOn s d ↔ ∀ i ∈ s, 0 ≤ d i := by
  rw [← (on_diagOn s d).restr_nonneg_iff, restr_diagOn, diag_nonneg]
  simp

theorem posDefOn_diagOn {s : Finset ι} {d : ι → ℝ} :
    (diagOn s d).PosDefOn s ↔ ∀ i ∈ s, 0 < d i := by
  rw [← posDef_restr_iff, restr_diagOn, posDef_diag]
  simp

end HMat

end Conjectures.Bsd.SeedEcTower

end

end
