import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from QMat/Coords.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

section Linear

theorem finrank [Finite ι] [Finite κ] :
    Module.finrank ℝ (QMat ι κ) = 4 * Nat.card ι * Nat.card κ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [toMatrixLinearEquiv.finrank_eq, Module.finrank_matrix, Quaternion.finrank_eq_four,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, root_mul_comm _ 4,
    ← root_mul_assoc]

theorem toMatrix_mul [Fintype κ] (A : QMat ι κ) (B : QMat κ γ) :
    (A * B).toMatrix = A.toMatrix * B.toMatrix :=
  Matrix.ext (fun i j => mul_apply_fintype _ _ i j)

@[simp] theorem mulLinear_apply (A : QMat ι κ) (B : QMat κ γ) :
    mulLinear A B = A * B := rfl

@[simp] theorem adjLinearEquiv_apply (A : QMat ι κ) :
    adjLinearEquiv A = A.adj := rfl

@[simp] theorem entry_apply (i : ι) (j : κ) (A : QMat ι κ) :
    entry i j A = A i j := rfl

@[simp] theorem trLinear_apply (A : QMat ι ι) :
    trLinear A = A.tr := rfl

variable {α : Type*}

@[simp] theorem sum_apply (s : Finset α) (f : α → QMat ι κ) (i j) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j :=
  map_sum (entry i j) _ _

@[simp] theorem adj_sum (s : Finset α) (f : α → QMat ι κ) :
    (∑ x ∈ s, f x).adj = ∑ x ∈ s, (f x).adj :=
  map_sum adjLinearEquiv _ _

@[simp] theorem tr_sum (s : Finset α) (f : α → QMat ι ι) :
    (∑ x ∈ s, f x).tr = ∑ x ∈ s, (f x).tr :=
  map_sum trLinear _ _

theorem mul_sum (A : QMat ι κ) (s : Finset α) (f : α → QMat κ γ) :
    A * (∑ x ∈ s, f x) = ∑ x ∈ s, A * f x :=
  map_sum (mulLinear A) _ _

theorem sum_mul (s : Finset α) (f : α → QMat ι κ) (B : QMat κ γ) :
    (∑ x ∈ s, f x) * B = ∑ x ∈ s, f x * B :=
  map_sum (mulLinear.flip B) _ _

end Linear

section LocalId

theorem diagId_mul_apply [DecidableEq ι] (s : Finset ι) (A : QMat ι κ) (i j) :
    (diagId s * A) i j = if i ∈ s then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ i]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk.symm]

theorem mul_diagId_apply [DecidableEq κ] (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * diagId t) i j = if j ∈ t then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ j]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk]

@[simp] theorem adj_diagId (s : Finset ι) : (diagId s).adj = diagId s := by
  classical
  refine ext fun i j => ?_
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ s <;> simp [diagId_apply, hi]
  · simp [diagId_apply, h, Ne.symm h]

@[simp] theorem rows_diagId (s : Finset ι) : (diagId s).Rows s := by
  classical
  intro i j p
  by_contra hi
  exact p (by simp [diagId_apply, hi])

@[simp] theorem cols_diagId (s : Finset ι) : (diagId s).Cols s := by
  rw [← adj_diagId]
  exact (rows_diagId s).adj

@[simp] theorem on_diagId (s : Finset ι) : (diagId s).On s :=
  ⟨rows_diagId s, cols_diagId s⟩

@[simp] theorem tr_diagId (s : Finset ι) : (diagId s).tr = s.card := by
  classical
  rw [tr_of_rows (rows_diagId s)]
  trans ∑ _ ∈ s, (1 : ℝ)
  · exact Finset.sum_congr rfl fun i hi => by simp [diagId_apply, hi]
  · simp

@[simp] theorem diagId_univ [Fintype ι] :
    diagId (Finset.univ : Finset ι) = 1 := by
  classical
  exact ext fun _ _ => by simp [diagId_apply, one_apply]

@[simp] theorem tr_one [Finite ι] : (1 : QMat ι ι).tr = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [← diagId_univ, tr_diagId, Finset.card_univ, Nat.card_eq_fintype_card]

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Rows.diagId_mul (hA : A.Rows s) : diagId s * A = A := by
  classical
  refine ext fun i j => ?_
  rw [diagId_mul_apply]
  split
  · rfl
  · next hi => exact (hA.eq_zero hi j).symm

theorem Cols.mul_diagId (hA : A.Cols t) : A * diagId t = A := by
  classical
  refine ext fun i j => ?_
  rw [mul_diagId_apply]
  split
  · rfl
  · next hj => exact (hA.eq_zero hj i).symm

@[simp] theorem diagId_mul_eq_self : diagId s * A = A ↔ A.Rows s :=
  ⟨fun h => by rw [← h]; exact (rows_diagId s).mul _, Rows.diagId_mul⟩

@[simp] theorem mul_diagId_eq_self : A * diagId t = A ↔ A.Cols t :=
  ⟨fun h => by rw [← h]; exact (cols_diagId t).mul _, Cols.mul_diagId⟩

theorem diagId_mul_diagId [DecidableEq ι] (s t : Finset ι) :
    diagId s * diagId t = diagId (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [diagId_mul_apply, diagId_apply, h]

@[simp] theorem diagId_self (s : Finset ι) : diagId s * diagId s = diagId s :=
  (rows_diagId s).diagId_mul

@[simp] theorem diagId_empty : diagId (∅ : Finset ι) = 0 := by
  classical
  exact ext fun _ _ => by simp [diagId_apply]

theorem mul_eq_zero_of_disjoint_support {u : Finset κ} {B : QMat κ γ}
    (hA : A.Cols t) (hB : B.Rows u) (hd : Disjoint t u) :
    A * B = 0 := by
  classical
  rw [← hA.mul_diagId, ← hB.diagId_mul, mul_assoc, ← mul_assoc (diagId _),
    diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp hd, diagId_empty,
    zero_mul, mul_zero]

end LocalId

section Support

variable {A B : QMat ι κ} {C D : QMat ι ι}

variable {s : Finset ι} {t : Finset κ}

@[simp] theorem rows_zero (s : Finset ι) : (0 : QMat ι κ).Rows s :=
  fun _ _ p => (p rfl).elim

@[simp] theorem cols_zero (t : Finset κ) : (0 : QMat ι κ).Cols t :=
  fun _ _ p => (p rfl).elim

@[simp] theorem rows_neg : (-A).Rows s ↔ A.Rows s := by
  simp [Rows]

@[simp] theorem cols_neg : (-A).Cols t ↔ A.Cols t := by
  simp [Cols]

theorem Rows.sub (hA : A.Rows s) (hB : B.Rows s) : (A-B).Rows s := by
  rw [sub_eq_add_neg]
  exact hA.add (rows_neg.mpr hB)

theorem Cols.sub (hA : A.Cols t) (hB : B.Cols t) : (A-B).Cols t := by
  rw [sub_eq_add_neg]
  exact hA.add (cols_neg.mpr hB)

@[simp] theorem on_zero (s : Finset ι) : (0 : QMat ι ι).On s :=
  ⟨rows_zero s, cols_zero s⟩

@[simp] theorem on_univ [Fintype ι] (A : QMat ι ι) : A.On Finset.univ :=
  ⟨rows_univ _, cols_univ _⟩

@[simp] theorem on_neg : (-C).On s ↔ C.On s := by simp [On]

theorem On.sub (hC : C.On s) (hD : D.On s) : (C-D).On s :=
  ⟨hC.1.sub hD.1, hC.2.sub hD.2⟩

open Filter

theorem eventually_rows (A : QMat ι κ) : ∀ᶠ s in atTop, A.Rows s := by
  obtain ⟨s, h⟩ := A.exists_rows
  exact (eventually_ge_atTop s).mono fun _ hs => h.mono hs

theorem eventually_on (C : QMat ι ι) : ∀ᶠ s in atTop, C.On s :=
  (eventually_rows C).and (eventually_cols C)

end Support

section Select

@[simp] theorem select_mul [Finite ι] [Finite κ] (f : ι → κ) (g : κ → γ) :
    select f * select g = select (g ∘ f) :=
  ext fun _ _ => by rw [select_mul_apply]; rfl

@[simp] theorem select_id [Finite ι] :
    select (id : ι → ι) = 1 := rfl

theorem adj_mul_select [Finite ι] {f : ι → κ} {t : Finset κ} (hf : Function.Injective f)
    (ht : Set.range f = t) :
    (select f).adj * select f = diagId t := by
  classical
  have hs : (select f).Cols t :=
    cols_select fun i => show f i ∈ (t : Set κ) from ht ▸ Set.mem_range_self (f := f) i
  refine ext fun i j => ?_
  by_cases hi : i ∈ t
  · obtain ⟨k, rfl⟩ : i ∈ Set.range f := ht.symm ▸ hi
    rw [← select_mul_apply, ← mul_assoc, select_mul_adj hf, one_mul,
      diagId_apply, select_apply]
    simp [hi]
  · rw [diagId_apply, ite_eq_right (fun h => hi h.1)]
    exact (hs.adj.mul _).eq_zero hi _

@[simp] theorem mul_adj_pick_apply (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * (pick t).adj) i j = A i j :=
  mul_adj_select_apply _ _ _ _

@[simp] theorem adj_mul_pick (s : Finset ι) :
    (pick s).adj * pick s = diagId s :=
  adj_mul_select Subtype.val_injective Subtype.range_val

end Select

section Scalar

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl

@[simp] theorem scalar_one : scalar 1 = 1 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  simp [one_apply]

@[simp] theorem scalar_add (p q : ℍ) : scalar (p+q) = scalar p + scalar q := rfl

@[simp] theorem scalar_neg (p : ℍ) : scalar (-p) = -scalar p := rfl

@[simp] theorem scalar_sub (p q : ℍ) : scalar (p-q) = scalar p - scalar q := by
  simp only [sub_eq_add_neg, scalar_add, scalar_neg]

theorem scalar_mul (p q : ℍ) : scalar (p*q) = scalar p * scalar q :=
  ext fun _ _ => by simp [mul_apply_fintype]

@[simp] theorem scalar_smul (r : ℝ) (q : ℍ) : scalar (r • q) = r • scalar q := rfl

@[simp] theorem scalar_real (r : ℝ) : scalar (r : ℍ) = r • 1 := by
  have h : (r : ℍ) = r • (1 : ℍ) := by simp [← Quaternion.coe_mul_eq_smul]
  rw [h, scalar_smul, scalar_one]

@[simp] theorem adj_scalar (p : ℍ) : (scalar p).adj = scalar (star p) := rfl

theorem scalar_injective : Function.Injective scalar :=
  fun _ _ h => congrArg (fun A => A () ()) h

@[simp] theorem scalar_inj {p q : ℍ} : scalar p = scalar q ↔ p = q :=
  scalar_injective.eq_iff

@[simp] theorem scalar_eq_zero {p : ℍ} : scalar p = 0 ↔ p = 0 :=
  scalar_inj (q := 0)

@[simp] theorem scalar_entry_self (A : QMat Unit Unit) :
    scalar (A () ()) = A := ext fun | (), () => rfl

@[simp] theorem scalar_mul_apply (p : ℍ) (v : QRow ι) (i j) :
    (scalar p * v) i j = p * v () j := by
  simp [mul_apply_fintype]

@[simp] theorem mul_scalar_apply (v : QCol ι) (p : ℍ) (i j) :
    (v * scalar p) i j = v i () * p := by
  simp [mul_apply_fintype]

theorem col_mul_row_apply (u : QCol ι) (v : QRow κ) (i j) :
    (u * v) i j = u i () * v () j := by
  simp [mul_apply_fintype]

end Scalar

section Units

@[simp] theorem adj_single (i : ι) (j : κ) (q : ℍ) :
    (single i j q).adj = single j i (star q) := by
  classical
  refine ext fun _ _ => ?_
  rw [adj_apply, single_apply, single_apply]
  simp [and_comm, apply_ite star]

@[simp] theorem single_eq_zero {i : ι} {j : κ} {q : ℍ} :
    single i j q = 0 ↔ q = 0 := by

  classical
  constructor
  · intro h; simpa [single_apply] using congrArg (fun A => A i j) h
  · rintro rfl; exact ext fun _ _ => by simp [single_apply]

theorem rows_single {s : Finset ι} {i} (hi : i ∈ s) (j : κ) (q : ℍ) :
    (single i j q).Rows s := by
  classical
  intro k l h
  rw [single_apply] at h
  split at h
  · next e => exact e.1.symm ▸ hi
  · contradiction

theorem cols_single {t : Finset κ} (i : ι) {j} (hj : j ∈ t) (q : ℍ) :
    (single i j q).Cols t := by
  rw [← rows_adj, adj_single]
  exact rows_single hj _ _

theorem unitCol_apply [DecidableEq ι] (i : ι) (k l) :
    unitCol i k l = if k = i then 1 else 0 := by
  cases l; simp [unitCol, single_apply]

@[simp] theorem adj_unitRow (i : ι) : (unitRow i).adj = unitCol i := by
  simp [unitRow, unitCol]

@[simp] theorem adj_unitCol (i : ι) : (unitCol i).adj = unitRow i := by
  simp [unitRow, unitCol]

theorem rows_unitCol {s : Finset ι} {i} (hi : i ∈ s) : (unitCol i).Rows s :=
  rows_single hi _ _

theorem cols_unitRow {s : Finset ι} {i} (hi : i ∈ s) : (unitRow i).Cols s :=
  cols_single _ hi _

@[simp] theorem mul_unitCol_apply (A : QMat ι κ) (j : κ) (i k) :
    (A * unitCol j) i k = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ j]
  · simp [unitCol_apply]
  · intro l hl; simp [unitCol_apply, hl]

theorem unitRow_mul_unitCol [DecidableEq ι] (i j : ι) :
    unitRow i * unitCol j = if i = j then 1 else 0 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  rw [unitRow_mul_apply, unitCol_apply]
  split <;> simp [one_apply]

@[simp] theorem unitRow_mul_unitCol_self (i : ι) :
    unitRow i * unitCol i = 1 := by
  classical
  simp [unitRow_mul_unitCol]

theorem unitCol_mul_unitRow (i : ι) (j : κ) :
    unitCol i * unitRow j = single i j 1 := by
  classical
  refine ext fun k l => ?_
  by_cases h : k = i <;>
    simp [col_mul_row_apply, unitCol_apply, unitRow_apply, single_apply, h]

theorem single_eq (i : ι) (j : κ) (q : ℍ) :
    single i j q = unitCol i * scalar q * unitRow j := by
  classical
  refine ext fun k l => ?_
  rw [col_mul_row_apply, mul_scalar_apply]
  by_cases h : k = i <;>
    simp [single_apply, unitCol_apply, unitRow_apply, h]

theorem scalar_entry (A : QMat ι κ) (i j) :
    scalar (A i j) = unitRow i * A * unitCol j :=
  ext fun _ _ => by rw [mul_unitCol_apply, unitRow_mul_apply, scalar_apply]

theorem ext_row {A B : QMat ι κ}
    (h : ∀ i : ι, unitRow i * A = unitRow i * B) : A = B :=
  ext fun i j => by rw [← unitRow_mul_apply _ _ () j, h, unitRow_mul_apply]

theorem ext_col {A B : QMat ι κ}
    (h : ∀ j : κ, A * unitCol j = B * unitCol j) : A = B :=
  ext fun i j => by rw [← mul_unitCol_apply _ _ i (), h, mul_unitCol_apply]

theorem diagId_eq_sum_single (s : Finset ι) : diagId s = ∑ i ∈ s, single i i 1 := by
  classical
  refine ext fun i j => ?_
  rw [diagId_apply, sum_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [single_apply, hi, eq_comm]
    · intro k _ hk; simp [single_apply, hk.symm]
  · rw [ite_eq_right (fun h => hi h.1)]
    refine (Finset.sum_eq_zero ?_).symm
    intro k hk
    have : i ≠ k := by rintro rfl; contradiction
    simp [single_apply, this]

theorem diagId_eq_sum (s : Finset ι) : diagId s = ∑ i ∈ s, unitCol i * unitRow i := by
  simp only [diagId_eq_sum_single, unitCol_mul_unitRow]

theorem sum_single {A : QMat ι κ} {s : Finset ι} {t : Finset κ}
    (hA : A.Rows s) (hB : A.Cols t) :
    ∑ i ∈ s, ∑ j ∈ t, single i j (A i j) = A := by
  calc
    _ = diagId s * A * diagId t := by
      rw [diagId_eq_sum s, diagId_eq_sum t, sum_mul, sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [single_eq, scalar_entry]
      simp only [mul_assoc]
    _ = A := by rw [hA.diagId_mul, hB.mul_diagId]

end Units

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from QMat/Mask.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.QMat

open scoped Quaternion Classical

variable {ι κ γ : Type}

section

def rowsOn (s : Set ι) (A : QMat ι κ) : QMat ι κ :=
  QMat.of (fun i j => if i ∈ s then A i j else 0) <| by
    obtain ⟨a,b,h⟩ := A.isFinite
    refine ⟨a,b, ?_⟩
    intro i j
    split
    · exact fun p => h p
    · simp

variable (s : Set ι) (A B : QMat ι κ)

theorem rowsOn_apply (i : ι) (j : κ) [Decidable (i ∈ s)] :
    A.rowsOn s i j = if i ∈ s then A i j else 0 := by
  rw [rowsOn, of_apply]; split <;> rfl

theorem rowsOn_ne_zero_iff (i : ι) (j : κ) :
    A.rowsOn s i j ≠ 0 ↔ i ∈ s ∧ A i j ≠ 0 := by
  simp [rowsOn_apply]

@[simp] theorem rowsOn_univ : A.rowsOn Set.univ = A := by
  exact ext fun _ _ => by simp [rowsOn_apply]

@[simp] theorem rowsOn_empty : A.rowsOn ∅ = 0 := by
  exact ext fun _ _ => by simp [rowsOn_apply]

theorem rowsOn_rowsOn (t : Set ι) :
    (A.rowsOn s).rowsOn t = A.rowsOn (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : i ∈ t <;> simp [rowsOn_apply, h]

@[simp] theorem rowsOn_idem : (A.rowsOn s).rowsOn s = A.rowsOn s := by
  rw [rowsOn_rowsOn, Set.inter_self]

theorem rowsOn_add_rowsOn_compl : A.rowsOn s + A.rowsOn sᶜ = A := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

@[simp] theorem rowsOn_add : (A+B).rowsOn s = A.rowsOn s + B.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

@[simp] theorem rowsOn_smul (r : ℝ) : (r • A).rowsOn s = r • A.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

def rowsOnLinear : QMat ι κ →ₗ[ℝ] QMat ι κ where
  toFun := rowsOn s
  map_add' := rowsOn_add s
  map_smul' r A := rowsOn_smul s A r

@[simp] theorem rowsOnLinear_apply : rowsOnLinear s A = A.rowsOn s := rfl

@[simp] theorem rowsOn_zero : (0 : QMat ι κ).rowsOn s = 0 :=
  map_zero (rowsOnLinear s)

@[simp] theorem rowsOn_neg : (-A).rowsOn s = -A.rowsOn s :=
  map_neg (rowsOnLinear s) _

@[simp] theorem rowsOn_sub : (A-B).rowsOn s = A.rowsOn s - B.rowsOn s :=
  map_sub (rowsOnLinear s) _ _

@[simp] theorem rowsOn_rat_smul (r : ℚ) : (r • A).rowsOn s = r • A.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

@[simp] theorem rowsOn_sum {α : Type*} (t : Finset α) (a : α → QMat ι κ) :
    (∑ i ∈ t, a i).rowsOn s = ∑ i ∈ t, (a i).rowsOn s :=
  map_sum (rowsOnLinear s) _ _

theorem rowsOn_eq_self : A.rowsOn s = A ↔ ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s := by
  constructor
  · intro h i j p
    rw [← h] at p
    exact ((rowsOn_ne_zero_iff ..).mp p).1
  · intro h
    refine ext fun i j => ?_
    rw [rowsOn_apply]
    split
    · rfl
    · next hn => exact (not_ne_iff.mp fun p => hn (h p)).symm

@[simp] theorem rowsOn_eq_self_coe (t : Finset ι) :
    A.rowsOn ↑t = A ↔ A.Rows t :=
  rowsOn_eq_self ..

@[simp] theorem rows_rowsOn_coe (t : Finset ι) : (A.rowsOn ↑t).Rows t :=
  (rowsOn_eq_self_coe ..).mp (rowsOn_idem ..)

variable {A}

theorem Rows.rowsOn {a} (h : A.Rows a) : (A.rowsOn s).Rows a :=
  fun _ _ p => h ((rowsOn_ne_zero_iff ..).mp p).2

theorem Cols.rowsOn {b} (h : A.Cols b) : (A.rowsOn s).Cols b :=
  fun _ _ p => h ((rowsOn_ne_zero_iff ..).mp p).2

theorem EntriesIn.rowsOn {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.rowsOn s).EntriesIn U := by
  intro i j
  rw [rowsOn_apply]
  split
  · exact h _ _
  · exact zero_mem _

theorem Rows.rowsOn_eq_filter {t : Finset ι} (h : A.Rows t)
    [DecidablePred (· ∈ s)] :
    A.rowsOn s = A.rowsOn (t.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.rowsOn (↑t ∩ s)
  rw [← rowsOn_rowsOn, (rowsOn_eq_self_coe ..).mpr h]

end

section

def colsOn (s : Set κ) (A : QMat ι κ) : QMat ι κ :=
  QMat.of (fun i j => if j ∈ s then A i j else 0) <| by
    obtain ⟨a,b,h⟩ := A.isFinite
    refine ⟨a,b, ?_⟩
    intro i j
    split
    · exact fun p => h p
    · simp

variable (s : Set κ) (A B : QMat ι κ)

theorem colsOn_apply (i : ι) (j : κ) [Decidable (j ∈ s)] :
    A.colsOn s i j = if j ∈ s then A i j else 0 := by
  rw [colsOn, of_apply]; split <;> rfl

theorem colsOn_ne_zero_iff (i : ι) (j : κ) :
    A.colsOn s i j ≠ 0 ↔ j ∈ s ∧ A i j ≠ 0 := by
  simp [colsOn_apply]

@[simp] theorem colsOn_univ : A.colsOn Set.univ = A := by
  exact ext fun _ _ => by simp [colsOn_apply]

@[simp] theorem colsOn_empty : A.colsOn ∅ = 0 := by
  exact ext fun _ _ => by simp [colsOn_apply]

theorem colsOn_colsOn (t : Set κ) :
    (A.colsOn s).colsOn t = A.colsOn (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : j ∈ t <;> simp [colsOn_apply, h]

@[simp] theorem colsOn_idem : (A.colsOn s).colsOn s = A.colsOn s := by
  rw [colsOn_colsOn, Set.inter_self]

theorem colsOn_add_colsOn_compl : A.colsOn s + A.colsOn sᶜ = A := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

@[simp] theorem colsOn_add : (A+B).colsOn s = A.colsOn s + B.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

@[simp] theorem colsOn_smul (r : ℝ) : (r • A).colsOn s = r • A.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

def colsOnLinear : QMat ι κ →ₗ[ℝ] QMat ι κ where
  toFun := colsOn s
  map_add' := colsOn_add s
  map_smul' r A := colsOn_smul s A r

@[simp] theorem colsOnLinear_apply : colsOnLinear s A = A.colsOn s := rfl

@[simp] theorem colsOn_zero : (0 : QMat ι κ).colsOn s = 0 :=
  map_zero (colsOnLinear s)

@[simp] theorem colsOn_neg : (-A).colsOn s = -A.colsOn s :=
  map_neg (colsOnLinear s) _

@[simp] theorem colsOn_sub : (A-B).colsOn s = A.colsOn s - B.colsOn s :=
  map_sub (colsOnLinear s) _ _

@[simp] theorem colsOn_rat_smul (r : ℚ) : (r • A).colsOn s = r • A.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

@[simp] theorem colsOn_sum {α : Type*} (t : Finset α) (a : α → QMat ι κ) :
    (∑ i ∈ t, a i).colsOn s = ∑ i ∈ t, (a i).colsOn s :=
  map_sum (colsOnLinear s) _ _

theorem colsOn_eq_self : A.colsOn s = A ↔ ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ s := by
  constructor
  · intro h i j p
    rw [← h] at p
    exact ((colsOn_ne_zero_iff ..).mp p).1
  · intro h
    refine ext fun i j => ?_
    rw [colsOn_apply]
    split
    · rfl
    · next hn => exact (not_ne_iff.mp fun p => hn (h p)).symm

@[simp] theorem colsOn_eq_self_coe (t : Finset κ) :
    A.colsOn ↑t = A ↔ A.Cols t :=
  colsOn_eq_self ..

@[simp] theorem cols_colsOn_coe (t : Finset κ) : (A.colsOn ↑t).Cols t :=
  (colsOn_eq_self_coe ..).mp (colsOn_idem ..)

variable {A}

theorem Rows.colsOn {a} (h : A.Rows a) : (A.colsOn s).Rows a :=
  fun _ _ p => h ((colsOn_ne_zero_iff ..).mp p).2

theorem Cols.colsOn {b} (h : A.Cols b) : (A.colsOn s).Cols b :=
  fun _ _ p => h ((colsOn_ne_zero_iff ..).mp p).2

theorem EntriesIn.colsOn {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.colsOn s).EntriesIn U := by
  intro i j
  rw [colsOn_apply]
  split
  · exact h _ _
  · exact zero_mem _

theorem Cols.colsOn_eq_filter {t : Finset κ} (h : A.Cols t)
    [DecidablePred (· ∈ s)] :
    A.colsOn s = A.colsOn (t.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.colsOn (↑t ∩ s)
  rw [← colsOn_colsOn, (colsOn_eq_self_coe ..).mpr h]

end

section

variable (s : Set ι) (t : Set κ) (A : QMat ι κ)

@[simp] theorem adj_rowsOn : (A.rowsOn s).adj = A.adj.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [rowsOn_apply, colsOn_apply, h]

@[simp] theorem adj_colsOn : (A.colsOn t).adj = A.adj.rowsOn t := by
  rw [← adj_eq_iff, adj_rowsOn, adj_adj, adj_adj]

theorem colsOn_rowsOn :
    (A.rowsOn s).colsOn t = (A.colsOn t).rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ t <;> simp [rowsOn_apply, colsOn_apply, h]

theorem rowsOn_coe (u : Finset ι) : A.rowsOn u = diagId u * A :=
  ext fun i j => by rw [rowsOn_apply, diagId_mul_apply]; simp

theorem colsOn_coe (v : Finset κ) : A.colsOn v = A * diagId v :=
  ext fun i j => by rw [colsOn_apply, mul_diagId_apply]; simp

theorem rowsOn_mul (B : QMat κ γ) :
    (A * B).rowsOn s = A.rowsOn s * B := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [mul_apply, rowsOn_apply, h]

theorem colsOn_mul (B : QMat κ γ) (u : Set γ) :
    (A * B).colsOn u = A * B.colsOn u := by
  rw [← adj_eq_iff, adj_colsOn, adj_mul, rowsOn_mul, adj_mul, adj_colsOn]

theorem mul_rowsOn (B : QMat κ γ) :
    A * B.rowsOn t = A.colsOn t * B := by
  refine ext fun i j => ?_
  rw [mul_apply, mul_apply]
  congr 1
  ext1 k
  by_cases h : k ∈ t <;> simp [rowsOn_apply, colsOn_apply, h]

theorem tr_rowsOn (B : QMat ι ι) :
    (B.rowsOn s).tr = (B.colsOn s).tr := by
  simp [tr, rowsOn_apply, colsOn_apply]

end

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from QMat/Ren/Defs.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

section SelectOn

variable {s : Finset ι}

theorem selectOn_mul_apply {i} (hi : i ∈ s) (f : ι → κ) (A : QMat κ γ) (j) :
    (selectOn s f * A) i j = A (f i) j := by
  rw [← unitRow_mul_apply _ _ () j, ← mul_assoc, unitRow_mul_selectOn hi, unitRow_mul_apply]

@[simp] theorem selectOn_id (s : Finset ι) : selectOn s id = diagId s :=
  adj_mul_pick s

@[simp] theorem selectOn_univ [Fintype ι] (f : ι → κ) :
    selectOn Finset.univ f = select f := by
  classical
  exact ext fun _ _ => by simp [selectOn_apply, select_apply]

theorem selectOn_mul {f : ι → κ} {t : Finset κ} (hf : Set.MapsTo f s t) (g : κ → γ) :
    selectOn s f * selectOn t g = selectOn s (g ∘ f) := by
  classical
  refine ext fun i j => ?_
  by_cases hi : i ∈ s
  · have hi' : f i ∈ t := hf hi
    rw [selectOn_mul_apply hi]
    simp [selectOn_apply, hi, hi']
  · rw [((rows_selectOn s f).mul _).eq_zero hi, (rows_selectOn ..).eq_zero hi]

theorem selectOn_congr {f g : ι → κ} (hf : Set.EqOn f g s) :
    selectOn s f = selectOn s g := by
  have : (fun i : s => f i) = (fun i : s => g i) := funext fun i => hf i.prop
  unfold selectOn
  rw [this]

end SelectOn

section OneSide

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Rows.renL_eq (h : A.Rows s) (f : ι → γ) :
    A.renL f = (selectOn s f).adj * A := by
  rw [QMat.renL, h.adj.renR_eq, adj_mul, adj_adj]

theorem renR_eq_mul_select [Finite κ] (A : QMat ι κ) (g : κ → γ) :
    A.renR g = A * select g := by
  let := Fintype.ofFinite κ
  rw [(cols_univ A).renR_eq, selectOn_univ]

theorem renL_eq_adj_select_mul [Finite ι] (A : QMat ι κ) (f : ι → γ) :
    A.renL f = (select f).adj * A := by
  rw [renL, renR_eq_mul_select, adj_mul, adj_adj]

theorem Rows.renL_of_mapsTo (h : A.Rows s) {f : ι → γ} {s' : Finset γ}
    (hf : Set.MapsTo f s s') : (A.renL f).Rows s' :=
  (h.adj.renR_of_mapsTo hf).adj

theorem Cols.renR_congr (h : A.Cols t) {f g : κ → γ} (hf : Set.EqOn f g t) :
    A.renR f = A.renR g := by
  rw [h.renR_eq, h.renR_eq, selectOn_congr hf]

theorem Rows.renL_congr (h : A.Rows s) {f g : ι → γ} (hf : Set.EqOn f g s) :
    A.renL f = A.renL g :=
  congrArg QMat.adj (h.adj.renR_congr hf)

@[simp] theorem renR_id (A : QMat ι κ) : A.renR id = A := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [h.renR_eq, selectOn_id, h.mul_diagId]

@[simp] theorem renL_id (A : QMat ι κ) : A.renL id = A := by
  rw [renL, renR_id, adj_adj]

@[simp] theorem renR_renR (A : QMat ι κ) (g : κ → γ) (g' : γ → δ) :
    (A.renR g).renR g' = A.renR (g' ∘ g) := by
  classical
  obtain ⟨s, h⟩ := A.exists_cols
  rw [(h.renR g).renR_eq, h.renR_eq, h.renR_eq, mul_assoc, selectOn_mul]
  exact fun _ => Finset.mem_image_of_mem _

@[simp] theorem renL_renL (A : QMat ι κ) (f : ι → γ) (f' : γ → δ) :
    (A.renL f).renL f' = A.renL (f' ∘ f) := by
  simp only [renL, adj_adj, renR_renR]

@[simp] theorem renR_unitRow (i : ι) (g : ι → κ) :
    (unitRow i).renR g = unitRow (g i) := by
  have hi := Finset.mem_singleton_self i
  rw [(cols_unitRow hi).renR_eq, unitRow_mul_selectOn hi]

@[simp] theorem renL_unitCol (i : ι) (f : ι → κ) :
    (unitCol i).renL f = unitCol (f i) := by
  rw [renL, adj_unitCol, renR_unitRow, adj_unitRow]

open Filter

end OneSide

section Both

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem ren_eq (h : A.Rows s) (k : A.Cols t) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (selectOn s f).adj * A * selectOn t g := by
  rw [ren, (k.renL f).renR_eq, h.renL_eq]

theorem On.ren_eq {A : QMat ι ι} (h : A.On s) (f : ι → γ) :
    A.ren f f = (selectOn s f).adj * A * selectOn s f :=
  QMat.ren_eq h.1 h.2 f f

theorem ren_eq_select [Finite ι] [Finite κ] (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    A.ren f g = (select f).adj * A * select g := by
  rw [ren, renR_eq_mul_select, renL_eq_adj_select_mul]

theorem renR_renL (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A.renL f).renR g = A.ren f g := rfl

theorem ren_congr (h : A.Rows s) (k : A.Cols t) {f f' : ι → γ} {g g' : κ → δ}
    (hf : Set.EqOn f f' s) (hg : Set.EqOn g g' t) : A.ren f g = A.ren f' g' := by
  rw [ren_eq h k, ren_eq h k, selectOn_congr hf, selectOn_congr hg]

theorem On.ren_congr {A : QMat ι ι} (h : A.On s) {f f' : ι → γ}
    (hf : Set.EqOn f f' s) : A.ren f f = A.ren f' f' :=
  QMat.ren_congr h.1 h.2 hf hf

theorem ren_id_left (A : QMat ι κ) (g : κ → γ) :
    A.ren id g = A.renR g := by rw [ren, renL_id]

theorem ren_id_right (A : QMat ι κ) (f : ι → γ) :
    A.ren f id = A.renL f := by rw [ren, renR_id]

@[simp] theorem ren_id (A : QMat ι κ) : A.ren id id = A := by simp [ren]

@[simp] theorem ren_ren {ε ζ : Type} (A : QMat ι κ) (f : ι → γ) (g : κ → δ)
    (f' : γ → ε) (g' : δ → ζ) :
    (A.ren f g).ren f' g' = A.ren (f' ∘ f) (g' ∘ g) := by
  unfold ren
  rw [← renR_renL_comm, renL_renL, renR_renR]

theorem ren_mul {ε : Type} (A : QMat ι κ) (B : QMat κ γ)
    (f : ι → δ) (g : γ → ε) :
    (A * B).ren f g = A.renL f * B.renR g := by rw [ren, renL_mul, renR_mul]

@[simp] theorem ren_single (i : ι) (j : κ) (q : ℍ) (f : ι → γ) (g : κ → δ) :
    (single i j q).ren f g = single (f i) (g j) q := by
  simp only [single_eq, ren_mul, renL_mul, renL_unitCol, renR_unitRow]

end Both

@[simp] theorem renRLinear_apply (g : κ → δ) (A : QMat ι κ) :
    renRLinear g A = A.renR g := rfl

@[simp] theorem renR_zero (g : κ → δ) :
    (0 : QMat ι κ).renR g = 0 :=
  map_zero (renRLinear (ι := ι) g)

@[simp] theorem renR_neg (A : QMat ι κ) (g : κ → δ) :
    (-A).renR g = - A.renR g :=
  map_neg (renRLinear g) A

@[simp] theorem renR_sub (A B : QMat ι κ) (g : κ → δ) :
    (A-B).renR g = A.renR g - B.renR g :=
  map_sub (renRLinear g) A B

@[simp] theorem renR_rat_smul (q : ℚ) (A : QMat ι κ) (g : κ → δ) :
    (q • A).renR g = q • A.renR g :=
  map_rat_smul (renRLinear g) q A

@[simp] theorem renR_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (g : κ → δ) :
    (∑ i ∈ s, A i).renR g = ∑ i ∈ s, (A i).renR g :=
  map_sum (renRLinear g) A s

@[simp] theorem renLLinear_apply (f : ι → γ) (A : QMat ι κ) :
    renLLinear f A = A.renL f := rfl

@[simp] theorem renL_zero (f : ι → γ) :
    (0 : QMat ι κ).renL f = 0 :=
  map_zero (renLLinear (κ := κ) f)

@[simp] theorem renL_neg (A : QMat ι κ) (f : ι → γ) :
    (-A).renL f = - A.renL f :=
  map_neg (renLLinear f) A

@[simp] theorem renL_sub (A B : QMat ι κ) (f : ι → γ) :
    (A-B).renL f = A.renL f - B.renL f :=
  map_sub (renLLinear f) A B

@[simp] theorem renL_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) :
    (q • A).renL f = q • A.renL f :=
  map_rat_smul (renLLinear f) q A

@[simp] theorem renL_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) :
    (∑ i ∈ s, A i).renL f = ∑ i ∈ s, (A i).renL f :=
  map_sum (renLLinear f) A s

@[simp] theorem renLinear_apply (f : ι → γ) (g : κ → δ) (A : QMat ι κ) :
    renLinear f g A = A.ren f g := rfl

@[simp] theorem ren_zero (f : ι → γ) (g : κ → δ) :
    (0 : QMat ι κ).ren f g = 0 :=
  map_zero (renLinear f g)

@[simp] theorem ren_neg (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (-A).ren f g = - A.ren f g :=
  map_neg (renLinear f g) A

@[simp] theorem ren_sub (A B : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (A-B).ren f g = A.ren f g - B.ren f g :=
  map_sub (renLinear f g) A B

@[simp] theorem ren_rat_smul (q : ℚ) (A : QMat ι κ) (f : ι → γ) (g : κ → δ) :
    (q • A).ren f g = q • A.ren f g :=
  map_rat_smul (renLinear f g) q A

@[simp] theorem ren_sum {α : Type*} (s : Finset α) (A : α → QMat ι κ)
    (f : ι → γ) (g : κ → δ) :
    (∑ i ∈ s, A i).ren f g = ∑ i ∈ s, (A i).ren f g :=
  map_sum (renLinear f g) A s

end Conjectures.Bsd.SeedEcTower.QMat

end

end
