import Conjectures.Langlands.ClassicalSplitSp2mSatakeAndMacdonald.Foundation

/- The flag construction and Laurent-series factorization here are adapted from
   Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika, 2837b08a75. -/
noncomputable section
namespace SpFlag
open Finset
open Matrix hiding zpow_neg zpow_neg_one single
variable {F : Type} [Field F] {n : ℕ} {O : Subring F} {π : F}
abbrev GroupOf (a : ℕ) (L : Type) [Field L] := SpLocal.GroupOf a L
abbrev Mat (a : ℕ) (L : Type) := SpLocal.Mat a L

/-- Integral entries. -/
def integral (O : Subring F) (g : GroupOf n F) : Prop :=
  ∀ i j, g.val i j ∈ O

theorem integral_mul {O : Subring F} {g h : GroupOf n F}
    (hg : integral O g) (hh : integral O h) : integral O (g * h) :=
  fun i j => O.sum_mem (t := univ) fun k _ => O.mul_mem (hg i k) (hh k j)

set_option maxHeartbeats 2400000 in
/-- Both the matrix and its inverse have integral entries. -/
def compact (O : Subring F) (n : ℕ) : Subgroup (GroupOf n F) where
  carrier := {g | integral O g ∧ integral O g⁻¹}
  mul_mem' := by
    intro g h hg hh
    refine ⟨integral_mul hg.1 hh.1, ?_⟩
    rw [DivisionMonoid.mul_inv_rev]
    exact integral_mul hh.2 hg.2
  one_mem' := by
    have h : integral O (1 : GroupOf n F) := by
      intro i j
      change (1 : Matrix (Fin n) (Fin n) F) i j ∈ O
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨h, by rwa [inv_one]⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem zpow_mem {π : F} {O : Subring F} (hO : π ∈ O) {k : ℤ} (hk : 0 ≤ k) :
    π ^ k ∈ O := by
  rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  exact O.pow_mem hO _
def lattice (O : Subring F) (g : GroupOf n F) (x : Fin n → F) : Prop :=
  ∀ i, (g.inv *ᵥ x) i ∈ O

theorem lattice_mul (g : GroupOf n F) (x : Fin n → F) :
    lattice O g (g.val *ᵥ x) ↔ ∀ i, x i ∈ O := by
  simp [lattice, mulVec_mulVec]

theorem lattice_sub {g : GroupOf n F} {x y : Fin n → F}
    (hx : lattice O g x) (hy : lattice O g y) : lattice O g (x - y) := by
  intro i
  rw [mulVec_sub, Pi.sub_apply]
  exact O.sub_mem (hx i) (hy i)

theorem lattice_smul {g : GroupOf n F} {x : Fin n → F}
    {a : F} (ha : a ∈ O) (hx : lattice O g x) : lattice O g (a • x) := by
  intro i
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact O.mul_mem ha (hx i)

theorem lattice_column (g : GroupOf n F) (i : Fin n) :
    lattice O g (g.val.col i) := by
  rw [← mulVec_single_one, lattice_mul]
  intro k
  rw [Pi.single_apply]
  split <;> simp
/-- Every nonzero scalar is a unit times a uniformizer power. -/
def discrete (O : Subring F) (π : F) : Prop :=
  ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (a : F), x = a * π ^ k ∧ a ∈ O ∧ a⁻¹ ∈ O

theorem clear_denominators {ι : Type*} [Finite ι] (hπ : π ≠ 0) (hO : π ∈ O)
    (hd : discrete O π) (f : ι → F) : ∃ d : ℤ, ∀ i, π ^ d * f i ∈ O := by
  have aux (i : ι) : ∃ k : ℤ, π ^ k * f i ∈ O := by
    by_cases hi : f i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨k,a,he,ha,_⟩ := hd _ hi
    exact ⟨-k, by rw [he, mul_left_comm, ← zpow_add₀ hπ, neg_add_cancel, zpow_zero, mul_one]; exact ha⟩
  choose k hk using aux
  obtain ⟨d, hd⟩ := Finite.bddAbove_range k
  refine ⟨d, fun i => ?_⟩
  have he := O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hd (Set.mem_range_self i)))) (hk i)
  rwa [← mul_assoc, ← zpow_add₀ hπ, sub_add_cancel] at he

theorem nonnegative_power (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    {k : ℤ} (h : π ^ k ∈ O) : 0 ≤ k := by
  by_contra hneg
  have hc := O.mul_mem (zpow_mem hO (show 0 ≤ -1 - k by omega)) h
  rw [← zpow_add₀ hπ, sub_add_cancel, zpow_neg_one] at hc
  exact hn hc

def flag (O : Subring F) (g : GroupOf n F) (j : Fin n) (x : Fin n → F) : Prop :=
  lattice O g x ∧ ∀ i, j < i → x i = 0

set_option maxHeartbeats 2400000 in
theorem least_column (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) (j : Fin n) :
    ∃ (m : ℤ) (x : Fin n → F), flag O g j x ∧ x j = π ^ m ∧
      ∀ y, flag O g j y → (π ^ m)⁻¹ * y j ∈ O := by
  let P (k : ℤ) := ∃ x, flag O g j x ∧ x j = π ^ k
  have hne : ∃ k, P k := by
    obtain ⟨d, h⟩ := clear_denominators hπ hO hd (fun i => g.inv i j)
    refine ⟨d, Pi.single j (π ^ d), ⟨?_, ?_⟩, by simp⟩
    · intro i
      change (∑ k, g.inv i k * (Pi.single j (π ^ d) : Fin n → F) k) ∈ O
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · rw [Pi.single_eq_same, mul_comm]
        exact h i
      · intro k _ hk
        simp [hk]
    · intro i hi
      simp [hi.ne']
  have hb : ∃ b, ∀ k, P k → b ≤ k := by
    obtain ⟨d,h⟩ := clear_denominators hπ hO hd (fun i => g.val j i)
    refine ⟨-d, ?_⟩
    rintro k ⟨x, hx, he⟩
    have H : π ^ d * (g.val *ᵥ g.inv *ᵥ x) j ∈ O := by
      change π ^ d * (∑ i, g.val j i * (g.inv *ᵥ x) i) ∈ O
      rw [Finset.mul_sum]
      exact O.sum_mem fun i _ => by rw [← mul_assoc]; exact O.mul_mem (h i) (hx.1 i)
    rw [mulVec_mulVec, Units.val_inv, one_mulVec, he, ← zpow_add₀ hπ] at H
    have := nonnegative_power hπ hO hn H
    omega
  obtain ⟨m, ⟨x,hx,he⟩, hm⟩ := Int.exists_least_of_bdd hb hne
  refine ⟨m,x,hx,he,?_⟩
  intro y hy
  by_cases hz : y j = 0
  · simp [hz]
  obtain ⟨k,a,ha,hi,hu⟩ := hd _ hz
  have hane : a ≠ 0 := by intro h; exact hz (by simp [ha, h])
  have hmk : m ≤ k := by
    refine hm k ⟨a⁻¹ • y, ⟨lattice_smul hu hy.1, ?_⟩, ?_⟩
    · intro i hij
      simp [hy.2 i hij]
    · simp [ha, inv_mul_cancel_left₀ hane]
  rw [ha, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ]
  exact O.mul_mem hi (zpow_mem hO (by omega))

set_option maxHeartbeats 2400000 in
/-- A triangular collection of minimal columns spans integrally. -/
theorem span_columns (hπ : π ≠ 0) (g : GroupOf n F)
    (m : Fin n → ℤ) (A : Mat n F)
    (hA : ∀ j, flag O g j (A.col j)) (he : ∀ j, A j j = π ^ m j)
    (hmin : ∀ j y, flag O g j y → (π ^ m j)⁻¹ * y j ∈ O)
    (y : Fin n → F) (hy : lattice O g y) :
    ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = y := by
  have aux (d : ℕ) (hd : d ≤ n) (v : Fin n → F) (hv : lattice O g v)
      (hvan : ∀ i : Fin n, d ≤ i.val → v i = 0) :
      ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = v := by
    induction d generalizing v with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [mulVec_zero]
      exact funext fun i => (hvan i (Nat.zero_le _)).symm
    | succ d ih =>
      let j : Fin n := ⟨d, hd⟩
      let a := (π ^ m j)⁻¹ * v j
      have ha : a ∈ O := hmin j v ⟨hv, fun i hi => hvan i hi⟩
      have hz : ∀ i : Fin n, d ≤ i.val → (v - a • A.col j) i = 0 := by
        intro i hi
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply]
        by_cases h : i = j
        · subst i
          rw [he, show a = (π ^ m j)⁻¹ * v j from rfl, mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ hπ),
            one_mul, sub_self]
        · have hij : j < i := by have : j.val = d := rfl; omega
          rw [hvan i hij, show A i j = 0 from (hA j).2 i hij, mul_zero, sub_self]
      obtain ⟨x,hx,heq⟩ := ih (by omega) (v - a • A.col j)
        (lattice_sub hv (lattice_smul ha (hA j).1)) hz
      refine ⟨x + a • Pi.single j 1, ?_, ?_⟩
      · intro i
        apply O.add_mem (hx i)
        by_cases h : i = j <;> simp [h, ha]
      · rw [mulVec_add, mulVec_smul, mulVec_single_one, heq, sub_add_cancel]
  exact aux n le_rfl y hy fun i hi => by omega


set_option maxHeartbeats 2400000 in
theorem triangular (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) :
    ∃ (m : Fin n → ℤ) (k : GroupOf n F), k ∈ compact O n ∧
      (g * k).val.IsUpperTriangular ∧ ∀ i, (g*k).val i i = π ^ (m i) := by
  choose m x hx he hmin using least_column hπ hO hn hd g
  let A : Mat n F := Matrix.of fun i j => x j i
  have hspan := span_columns hπ g m A hx he hmin
  choose b hb hAb using fun j => hspan (g.val.col j) (lattice_column g j)
  let B : Mat n F := Matrix.of fun i j => b j i
  have hAB : A * B = g.val := Matrix.ext fun i j => congrFun (hAb j) i
  have hinv : (g.inv * A) * B = 1 := by
    rw [Matrix.mul_assoc, hAB, Units.inv_val]
  let k : GroupOf n F := ⟨B, g.inv * A, mul_eq_one_comm.mp hinv, hinv⟩
  have hk : k ∈ compact O n := ⟨fun i j => hb j i, fun i j => (hx j).1 i⟩
  have hgk : (g * k⁻¹).val = A := by
    change g.val * (g.inv * A) = A
    rw [← Matrix.mul_assoc, Units.val_inv, Matrix.one_mul]

  refine ⟨m,k⁻¹,(compact O n).inv_mem hk,?_⟩
  rw [hgk]
  exact ⟨fun i j h => (hx j).2 i h,he⟩
section
open HahnSeries
variable {k : Type} [Field k]
abbrev PS (k : Type) [Field k] := LaurentSeries.powerSeries_as_subring k
abbrev X (k : Type) [Field k] : LaurentSeries k := single 1 1
abbrev inc (k : Type) [Field k] := ofPowerSeries ℤ k

theorem Xne : X k ≠ 0 := by simp [X]
theorem image_mem (f : PowerSeries k) : inc k f ∈ PS k := ⟨f, trivial, rfl⟩
theorem inv_integral (f : PowerSeries k) (hf : IsUnit f) : (inc k f)⁻¹ ∈ PS k := by
  obtain ⟨u, rfl⟩ := hf
  have h := image_mem (u⁻¹).val
  have he : (inc k u.val)⁻¹ = inc k (u⁻¹).val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, Units.mul_inv, map_one]
  rwa [he]

theorem ps_disc : discrete (PS k) (X k) := by
  intro x hx
  refine ⟨x.order, inc k x.powerSeriesPart, ?_, image_mem _, inv_integral _ ?_⟩
  · rw [mul_comm, show X k ^ x.order = single x.order 1 from (RatFunc.single_zpow x.order).symm]
    exact x.single_order_mul_powerSeriesPart.symm
  · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact mt coeff_order_eq_zero.mp hx


end
end SpFlag
end

noncomputable section
namespace SpFlag
open Matrix hiding mul_inv_rev zpow_neg
open scoped Classical
open SpLocal hiding GroupOf Mat integral inc

variable {k : Type} [Field k] {m : ℕ}
abbrev Idx (m : ℕ) := Fin (2*m)
abbrev Sq (k : Type) [Field k] (m : ℕ) := Mat (2*m) (LaurentSeries k)
def sign (k : Type) [Field k] (i : Idx m) : LaurentSeries k := if i.val < m then 1 else -1
def form (k : Type) [Field k] (m : ℕ) : Sq k m :=
  Matrix.of fun i j => if i.val + j.val + 1 = 2*m then sign k i else 0

lemma sg (i : Idx m) : sign k i * sign k i = 1 := by
  unfold sign; split <;> simp
set_option maxHeartbeats 2400000 in
lemma sgr (i : Idx m) : sign k i.rev = -sign k i := by
  unfold sign
  have h := i.isLt
  simp only [Fin.val_rev]
  split_ifs <;> first | omega | simp
lemma sgO (i : Idx m) : sign k i ∈ O k := by
  unfold sign; split <;> simp
lemma form_entry (i j : Idx m) :
    form k m i j = if i.rev = j then sign k i else 0 := by
  have : i.val + j.val + 1 = 2*m ↔ i.rev = j := by
    simp only [Fin.ext_iff,Fin.val_rev]; omega
  simp only [form,Matrix.of_apply,this]
lemma form_mul (M : Sq k m) (i j : Idx m) :
    (form k m * M) i j = sign k i * M i.rev j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · rw [form_entry,ite_eq_left rfl]
  intro l _ hl
  rw [form_entry,ite_eq_right hl.symm,zero_mul]

lemma form_sq : form k m * form k m = -1 := by
  apply Matrix.ext
  intro i j
  rw [form_mul,form_entry,Fin.rev_rev,sgr, Matrix.neg_apply,Matrix.one_apply]
  split <;> simp [sg]

def gram (M : Sq k m) := M.transpose * form k m * M
def symp (k : Type) [Field k] (m : ℕ) : Subgroup (LGroup k (2*m)) :=
  Subgroup.closure {g | gram g.val = form k m}

lemma gram_mul (M B : Sq k m) : gram (M*B) = B.transpose * gram M * B := by
  simp only [gram,Matrix.transpose_mul, Matrix.mul_assoc]
set_option maxHeartbeats 2400000 in
lemma gram_symp (g : symp k m) : gram g.val.val = form k m := by
  let T : Subgroup (LGroup k (2*m)) :=
    { carrier := {g | gram g.val = form k m}
      one_mem' := by change gram (1 : Sq k m) = _;simp [gram]
      mul_mem' := by
        intro x y hx hy
        change gram (x.val*y.val) = _
        rw [gram_mul,show gram x.val = form k m from hx]
        exact hy
      inv_mem' := by
        intro x hx
        have hh := gram_mul x.val x.inv
        rw [Units.val_inv,show gram x.val = form k m from hx] at hh
        exact hh.symm.trans (by simp [gram]) }
  have h : symp k m = T := Subgroup.closure_eq T
  exact (show g.val ∈ T by rw [← h];exact g.property)

set_option maxHeartbeats 2400000 in
lemma gram_alt (M : Sq k m) : ∃ Y : Sq k m, gram M = Y - Y.transpose := by
  let X : Sq k m := Matrix.of fun i j =>
    if i.val < m ∧ i.rev = j then 1 else 0
  have h : form k m = X - X.transpose := by
    apply Matrix.ext
    intro i j
    rw [form_entry,Matrix.sub_apply,Matrix.transpose_apply]
    by_cases he : i.rev = j
    · subst j
      by_cases hi : i.val < m
      · have hj : ¬i.rev.val < m := by rw [Fin.val_rev];omega
        simp [X,sign,hi,hj,-Fin.val_rev]
      · have hj : i.rev.val < m := by rw [Fin.val_rev];omega
        simp [X,sign,hi,hj,-Fin.val_rev]
    · have hn : j.rev ≠ i := fun e => he (Fin.rev_eq_iff.mpr e.symm)
      simp [X,he,hn]
  refine ⟨M.transpose * X * M,?_⟩
  rw [gram,h,Matrix.mul_sub,Matrix.sub_mul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc M.transpose X.transpose]
lemma gram_diag (M : Sq k m) (i : Idx m) : gram M i i = 0 := by
  obtain ⟨Y,h⟩ := gram_alt M
  rw [h, Matrix.sub_apply,Matrix.transpose_apply,sub_self]
lemma gram_flip (M : Sq k m) (i j : Idx m) : gram M j i = - gram M i j := by
  obtain ⟨Y,h⟩ := gram_alt M
  simp only [h,Matrix.sub_apply,Matrix.transpose_apply,neg_sub]

lemma gram_entry (M : Sq k m) (i j : Idx m) :
    gram M i j = ∑ p, M p i * (sign k p * M p.rev j) := by
  rw [gram,Matrix.mul_assoc,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [form_mul,Matrix.transpose_apply]

lemma gram_edge {M : Sq k m} (h : M.IsUpperTriangular) (i j : Idx m) (hj : j ≤ i.rev) :
    gram M i j = M i i * (sign k i * M i.rev j) := by
  rw [gram_entry,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro p _ hp
  rcases hp.lt_or_gt with hl|hl
  · have hl' : j < p.rev := hj.trans_lt (Fin.rev_lt_rev.mpr hl)
    rw [show M p.rev j = 0 from h hl',mul_zero,mul_zero]
  · rw [h hl,zero_mul]

lemma prod_mem {M B : Sq k m} (hM : ∀ i j, M i j ∈ O k)
    (hB : ∀ i j, B i j ∈ O k) : ∀ i j, (M*B) i j ∈ O k :=
  fun i j => (O k).sum_mem (t := Finset.univ) fun p _ => (O k).mul_mem (hM i p) (hB p j)
lemma gram_mem {g : symp k m} {u : LGroup k (2*m)} (hu : u ∈ compact (O k) (2*m)) :
    ∀ i j, gram (g.val*u).val i j ∈ O k := by
  rw [Units.val_mul,gram_mul,gram_symp]
  exact prod_mem (prod_mem (fun i j => hu.1 j i) (fun i j => by
    rw [form_entry];split;exact sgO _;exact (O k).zero_mem)) hu.1

lemma det_mem {M : Sq k m} (hM : ∀ i j, M i j ∈ O k) : M.det ∈ O k := by
  let B := Matrix.of fun i j => (⟨M i j,hM i j⟩ : O k)
  have e : (O k).subtype.mapMatrix B = M := rfl
  rw [← e, ← RingHom.map_det]
  exact B.det.property

lemma det_sq (g : symp k m) : g.val.val.det * g.val.val.det = 1 := by
  have hn : (form k m).det ≠ 0 := by
    obtain ⟨B,hB⟩ : ∃ B, form k m * B = 1 := ⟨-form k m,by rw [Matrix.mul_neg,form_sq,neg_neg]⟩
    have hh := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_one] at hh
    exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  have h := congrArg Matrix.det (gram_symp g)
  rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

set_option maxHeartbeats 2400000 in
lemma balanced {g : symp k m} {u : LGroup k (2*m)} (hu : u ∈ compact (O k) (2*m))
    {a : Wt (2*m)} (ht : (g.val*u).val.IsUpperTriangular)
    (hd : ∀ i, (g.val*u).val i i = t k (a i)) :
    ∀ i, a i + a i.rev = 0 := by
  have hpos (i : Idx m) : 0 ≤ a i + a i.rev := by
    have h := gram_mem (g := g) hu i i.rev
    rw [gram_edge ht i i.rev le_rfl,hd,hd,mul_left_comm,tm] at h
    have h' := (O k).mul_mem (sgO i) h
    rwa [← mul_assoc,sg,one_mul,tmem] at h'
  have sum : (∑ i, a i) ≤ 0 := by
    have he : (g.val*u).val.det = t k (∑ i, a i) := by
      rw [Matrix.det_of_isUpperTriangular ht,Finset.prod_congr rfl (fun i _ => hd i),tp]
    have hinv : (t k (∑ i, a i))⁻¹ = u.inv.det * g.val.val.det := by
      apply inv_eq_of_mul_eq_one_right
      rw [← he,Units.val_mul,Matrix.det_mul,← mul_assoc,mul_assoc g.val.val.det,
        ← Matrix.det_mul,Units.val_inv,Matrix.det_one,mul_one,det_sq]
    have hz : (t k (∑ i, a i))⁻¹ * (t k (∑ i, a i))⁻¹ ∈ O k := by
      rw [hinv,mul_mul_mul_comm,det_sq,mul_one]
      exact (O k).mul_mem (det_mem hu.2) (det_mem hu.2)
    have hh : (t k (∑ i, a i))⁻¹ = t k (-(∑ i, a i)) := by
      apply inv_eq_of_mul_eq_one_right
      rw [tm,add_neg_cancel];rfl
    rw [hh,tm,tmem] at hz
    omega
  have he : ∑ i, (a i + a i.rev) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hpos i)
    rw [Finset.sum_add_distrib,show (∑ i : Idx m, a i.rev) = ∑ i, a i from Equiv.sum_comp Fin.revPerm a]
    exact add_nonpos sum sum
  exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp he i (Finset.mem_univ _)

end SpFlag
end



noncomputable section
namespace SpFlag
open Matrix hiding mul_inv_rev zpow_neg
open scoped Classical
open SpLocal hiding GroupOf Mat integral inc
variable {k : Type} [Field k] {m : ℕ}

def shear (i j : Idx m) (h : i ≠ j) (r : LaurentSeries k) : LGroup k (2*m) where
  val := transvection i j r
  inv := transvection i j (-r)
  val_inv := by rw [transvection_mul_transvection_same i j h,add_neg_cancel,transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same i j h,neg_add_cancel,transvection_zero]

lemma shear_mem (i j : Idx m) (h : i ≠ j) {r : LaurentSeries k} (hr : r ∈ O k) :
    shear i j h r ∈ compact (O k) (2*m) := by
  have hh (z : LaurentSeries k) (hz : z ∈ O k) (p q) : transvection i j z p q ∈ O k := by
    rw [transvection,Matrix.add_apply,Matrix.one_apply]
    apply (O k).add_mem
    · split <;> simp
    · by_cases he : i = p ∧ j = q
      · obtain ⟨rfl,rfl⟩ := he
        rw [Matrix.single_apply_same]
        exact hz
      · rw [Matrix.single_apply,ite_eq_right he]
        exact (O k).zero_mem
  exact ⟨hh r hr,hh _ ((O k).neg_mem hr)⟩

lemma shear_gram (B : Sq k m) (i j : Idx m) (c : LaurentSeries k)
    (p q : Idx m) (hp : p ≠ j) :
    gram (B * transvection i j c) p q =
    if q = j then gram B p j + c * gram B p i else gram B p q := by
  have he : (transvection i j c).transpose = transvection j i c := by
    rw [transvection,transpose_add,transpose_one,transpose_single,transvection]
  rw [gram_mul,he,Matrix.mul_assoc,transvection_mul_apply_of_ne j i _ _ hp]
  by_cases hq : q = j
  · subst q
    rw [mul_transvection_apply_same,ite_eq_left rfl]
  · rw [mul_transvection_apply_of_ne i j _ _ hq,ite_eq_right hq]

structure Frame (g : symp k m) (a : Wt (2*m)) where
  u : LGroup k (2*m)
  int : u ∈ compact (O k) (2*m)
  upper : (g.val * u).val.IsUpperTriangular
  diag : ∀ i, (g.val * u).val i i = t k (a i)

namespace Frame
variable {g : symp k m} {a : Wt (2*m)}
abbrev B (f : Frame g a) := (g.val*f.u).val
lemma off (f : Frame g a) (p q : Idx m) (h : q < p.rev) : gram f.B p q = 0 := by
  rw [gram_edge (M := f.B) f.upper p q h.le,show f.B p.rev q = 0 from f.upper h,mul_zero,mul_zero]
lemma edge (f : Frame g a) (p : Idx m) : gram f.B p p.rev = sign k p := by
  rw [gram_edge (M := f.B) f.upper p p.rev le_rfl,show f.B p p = _ from f.diag p,show f.B p.rev p.rev = _ from f.diag p.rev,mul_left_comm,tm,
    balanced (g := g) f.int f.upper f.diag p]
  exact mul_one _

set_option maxHeartbeats 2400000 in
def amend (f : Frame g a) (i j : Idx m) (h : i < j) (c : LaurentSeries k)
    (hc : c ∈ O k) : Frame g a where
  u := f.u * shear i j h.ne c
  int := (compact (O k) (2*m)).mul_mem f.int (shear_mem i j h.ne hc)
  upper := by
    rw [← mul_assoc,Units.val_mul]
    intro p q hpq
    change (f.B * transvection i j c) p q = 0
    by_cases hq : q = j
    · subst q
      rw [mul_transvection_apply_same,show f.B p j = 0 from f.upper hpq,show f.B p i = 0 from f.upper (h.trans hpq),mul_zero,add_zero]
    rw [mul_transvection_apply_of_ne i j _ _ hq]
    exact f.upper hpq
  diag := by
    rw [← mul_assoc,Units.val_mul]
    intro p
    change (f.B * transvection i j c) p p = _
    by_cases hp : p = j
    · subst p
      rw [mul_transvection_apply_same,show f.B j i = 0 from f.upper h,mul_zero,add_zero];exact f.diag _
    rw [mul_transvection_apply_of_ne i j _ _ hp]
    exact f.diag p

lemma amend_B (f : Frame g a) (i j : Idx m) (h : i < j) (c : LaurentSeries k)
    (hc : c ∈ O k) : (f.amend i j h c hc).B = f.B * transvection i j c := by
  change (g.val * (f.u * shear i j h.ne c)).val = _
  rw [← mul_assoc]
  rfl

def done (f : Frame g a) (r : ℕ) :=
  ∀ p q : Idx m, p.val < r → p < q → gram f.B p q = form k m p q

set_option maxHeartbeats 2400000 in
lemma advance (i : Idx m) (f : Frame g a) (hf : f.done i.val) (S : Finset (Idx m)) :
    ∃ v : Frame g a, v.done i.val ∧ ∀ j ∈ S, i < j → gram v.B i j = form k m i j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨v,hv,hs⟩ := ih
    by_cases h : i < j ∧ i.rev < j
    · let c := -(gram v.B i j) * sign k i
      have hc : c ∈ O k := (O k).mul_mem ((O k).neg_mem (gram_mem (g := g) v.int i j)) (sgO i)
      let y := v.amend i.rev j h.2 c hc
      have changeB (p q : Idx m) (hp : p ≠ j) :
          gram y.B p q = if q = j then gram v.B p j + c * gram v.B p i.rev else gram v.B p q := by
        unfold y
        rw [amend_B,shear_gram _ _ _ _ _ _ hp]
      refine ⟨y,?_,?_⟩
      · intro p q hp hpq
        have hp' : p < i := hp
        rw [changeB p q (hp'.trans h.1).ne]
        split
        · next eq =>
          subst q
          rw [v.off p i.rev (Fin.rev_lt_rev.mpr hp'),mul_zero,add_zero,hv p j hp hpq]
        · exact hv p q hp hpq
      · intro q hq hiq
        rw [changeB i q h.1.ne]
        rcases Finset.mem_insert.mp hq with hqj|hq
        · subst q
          rw [ite_eq_left rfl,v.edge,form_entry,ite_eq_right h.2.ne]
          unfold c
          rw [mul_assoc,sg,mul_one,add_neg_cancel]
        · rw [ite_eq_right (show q ≠ j from fun e => hj (e ▸ hq))]
          exact hs q hq hiq
    · refine ⟨v,hv,?_⟩
      intro q hq hiq
      rcases Finset.mem_insert.mp hq with hqj|hq
      · subst j
        rcases lt_or_eq_of_le (not_lt.mp (fun hl => h ⟨hiq,hl⟩)) with hl|he
        · rw [v.off i q hl,form_entry,ite_eq_right hl.ne']
        rw [he,v.edge,form_entry,ite_eq_left rfl]
      exact hs _ hq hiq

set_option maxHeartbeats 2400000 in
lemma clear (f : Frame g a) : ∃ v : Frame g a, gram v.B = form k m := by
  have aux (r : ℕ) (hr : r ≤ 2*m) : ∃ v : Frame g a, v.done r := by
    induction r with
    | zero => exact ⟨f,fun p q hp => by omega⟩
    | succ r ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      let i : Idx m := ⟨r,hr⟩
      obtain ⟨z,hz,hp⟩ := advance i v hv Finset.univ
      refine ⟨z,?_⟩
      intro p q hlt hpq
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
      · exact hz p q h hpq
      have he : p = i := Fin.ext h
      subst p
      exact hp q (Finset.mem_univ _) hpq
  obtain ⟨v,hv⟩ := aux (2*m) le_rfl
  have ff : gram (1 : Sq k m) = form k m := by simp [gram]
  refine ⟨v,Matrix.ext fun p q => ?_⟩
  rcases lt_trichotomy p q with h|h|h
  · exact hv _ _ p.isLt h
  · subst q
    rw [← ff,gram_diag,gram_diag]
  · rw [gram_flip,hv q p q.isLt h,← ff,gram_flip (1 : Sq k m) q p]

end Frame

lemma exps {a : Wt (2*m)} (h : ∀ i, a i + a i.rev = 0) :
    ∃ μ : Wt m, a = expand μ := by
  let μ := fun i : Fin m => a ⟨i.val,by omega⟩
  refine ⟨μ,?_⟩
  funext i
  unfold expand
  split
  · rfl
  · next hi =>
    have he : (⟨2*m-1-i.val,by omega⟩ : Idx m) = i.rev := by
      simp only [Fin.ext_iff,Fin.val_rev];omega
    change a i = -a ⟨2*m - 1 - i.val,by omega⟩
    rw [he]
    exact eq_neg_of_add_eq_zero_left (h i)

set_option maxHeartbeats 2400000 in
theorem iwasawa {d : Wt m → symp k m}
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) : Ih d := by
  intro x
  let g := Quotient.out x
  have hx : X k ∈ O k := tmem.mpr (by norm_num : (0 : ℤ) ≤ 1)
  have hn : (X k)⁻¹ ∉ O k := by
    have h : (X k)⁻¹ = t k (-1) := by
      apply inv_eq_of_mul_eq_one_right
      change t k 1 * t k (-1) = 1
      rw [tm];rfl
    rw [h,tmem];omega
  obtain ⟨a,u,hu,ht,ha⟩ := triangular Xne hx hn ps_disc g.val
  have hd (i) : (g.val*u).val i i = t k (a i) :=
    (ha i).trans (RatFunc.single_zpow (a i)).symm
  obtain ⟨μ,he⟩ := exps (balanced (g := g) hu ht hd)
  subst a
  let f : Frame g (expand μ) := ⟨u,hu,ht,hd⟩
  obtain ⟨v,hv⟩ := f.clear
  let y : symp k m := ⟨g.val * v.u, Subgroup.subset_closure (show gram (g.val*v.u).val = form k m from hv)⟩
  have eu : (g⁻¹*y).val = v.u := inv_mul_cancel_left _ _
  have hk : g⁻¹*y ∈ K (symp k m) := by
    apply integral_iff
    · intro i j
      unfold A
      rw [eu]
      exact v.int.1 i j
    · intro i j
      change ((g⁻¹*y).val⁻¹).val i j ∈ O k
      rw [eu]
      exact v.int.2 i j
  let w := (d μ)⁻¹ * y
  have hw : w ∈ N (symp k m) := by
    apply Subgroup.subset_closure
    have hm : A w = tor k (-(expand μ)) * v.B := by
      unfold w
      rw [SpLocal.prod, hi]
    constructor
    · intro i
      change A w i i = 1
      rw [hm,tor,Matrix.diagonal_mul,Pi.neg_apply,show v.B i i = _ from v.diag i,tm,neg_add_cancel]
      rfl
    · intro i j h
      change A w i j = 0
      rw [hm,tor,Matrix.diagonal_mul,show v.B i j = 0 from v.upper h,mul_zero]
  let z : N (symp k m) := ⟨w,hw⟩
  let b := SatakeGen.q (NO (symp k m)) z
  have hq : (Quotient.out b)⁻¹ * z ∈ NO (symp k m) :=
    QuotientGroup.eq.mp (show SatakeGen.q _ (Quotient.out b) = SatakeGen.q (NO (symp k m)) z from SatakeGen.qr b)
  refine ⟨(μ,b),?_⟩
  have e : SatakeGen.q (K (symp k m)) (d μ * (Quotient.out b).val) =
      SatakeGen.q (K (symp k m)) (d μ * z.val) := by
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact hq
  have hy : d μ * z.val = y := mul_inv_cancel_left _ _
  rw [hy] at e
  exact e.trans ((QuotientGroup.eq.mpr hk).symm.trans (Quotient.out_eq x))

end SpFlag
end

namespace SpResults
theorem fromCartanAndFormula :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
SpLocal.CartanExists diagPow →
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
    (∀ μ : Fin m → ℤ, Dom μ →
      SpLocal.sph diagPow z (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) →
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by

  intro k _ _ m hm F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  intro hc hmac
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  exact SpResults.fromDecompositionsAndFormula k m hm hc (SpFlag.iwasawa (d := d) hi) hmac

end SpResults

/- Symplectic Cartan decomposition by successive minimization of trailing
   pivots among triangular representatives of a compact double coset. -/
noncomputable section
namespace SpCartan
open Matrix hiding gram mul_inv_rev zpow_neg
open scoped Classical
open SpFlag
open SpLocal hiding GroupOf Mat integral inc
variable {k : Type} [Field k] {m : ℕ}
abbrev C (k : Type) [Field k] (m : ℕ) := K (symp k m)

lemma revne (i : Idx m) : i ≠ i.rev := by
  simp only [Ne, Fin.ext_iff, Fin.val_rev]
  omega

set_option maxHeartbeats 2400000 in
lemma adjoint (i j : Idx m) (c : LaurentSeries k) :
    (transvection i j c).transpose * form k m =
    form k m * transvection j.rev i.rev (c * sign k i * sign k j) := by
  have e : (transvection i j c).transpose = transvection j i c := by
    rw [transvection,transpose_add,transpose_one,transpose_single,transvection]
  rw [e]
  apply Matrix.ext
  intro p q
  by_cases h : p = j
  · subst p
    rw [transvection_mul_apply_same]
    by_cases hq : q = i.rev
    · subst q
      rw [mul_transvection_apply_same, form_entry i, ite_eq_left rfl, form_entry j j.rev,
        ite_eq_left rfl, mul_assoc (c * sign k i),sg,mul_one]
    rw [mul_transvection_apply_of_ne _ _ _ _ hq,form_entry i,ite_eq_right (Ne.symm hq),mul_zero,add_zero]
  rw [transvection_mul_apply_of_ne _ _ _ _ h]
  by_cases hq : q = i.rev
  · subst q
    have hne : p.rev ≠ j.rev := fun w => h (by simpa using congrArg Fin.rev w)
    rw [mul_transvection_apply_same,form_entry p j.rev,ite_eq_right hne,mul_zero,add_zero]
  rw [mul_transvection_apply_of_ne _ _ _ _ hq]

lemma tcomm (i j : Idx m) (c d : LaurentSeries k) :
    transvection i j c * transvection j.rev i.rev d =
    transvection j.rev i.rev d * transvection i j c := by
  simp [transvection,Matrix.add_mul,Matrix.mul_add,revne,(revne i).symm,
    (revne j).symm,add_assoc,add_comm,add_left_comm]

lemma single_root (i : Idx m) (c : LaurentSeries k) :
    gram (transvection i i.rev c) = form k m := by
  rw [gram, adjoint,Fin.rev_rev,sgr,mul_neg,mul_assoc c,sg,mul_one,
    Matrix.mul_assoc,transvection_mul_transvection_same i i.rev (revne i),
    neg_add_cancel,transvection_zero,Matrix.mul_one]

lemma double_root (i j : Idx m) (h : i ≠ j) :
    gram (transvection i j (1 : LaurentSeries k) *
      transvection j.rev i.rev (-(sign k i * sign k j))) = form k m := by
  have he : -(sign k i * sign k j) * sign k j.rev * sign k i.rev = -1 := by
    rw [sgr,sgr,neg_mul_neg, mul_assoc (sign k i) (sign k j),sg,mul_one,mul_neg,sg]
  have h' : j.rev ≠ i.rev := fun w => h (by simpa using congrArg Fin.rev w.symm)
  rw [gram,transpose_mul,Matrix.mul_assoc _ _ (form k m),adjoint,one_mul,
    ← Matrix.mul_assoc _ (form k m), adjoint, he, Fin.rev_rev, Fin.rev_rev,
    tcomm i j (1 : LaurentSeries k),Matrix.mul_assoc _ (transvection j.rev i.rev (sign k i * sign k j)) (_ * _),
    ← Matrix.mul_assoc (transvection _ _ (sign k i * sign k j)),
    transvection_mul_transvection_same _ _ h',add_neg_cancel,transvection_zero,
    Matrix.one_mul, Matrix.mul_assoc,transvection_mul_transvection_same _ _ h,
    neg_add_cancel,transvection_zero,Matrix.mul_one]

set_option maxHeartbeats 2400000 in
lemma root_op (j p : Idx m) (hp : p < j) (h : j.rev ≤ p) :
    ∃ e ∈ C k m, ∀ Y : Sq k m,
      (∀ i, j < i → ∀ l, (A e * Y) i l = Y i l) ∧
      (∀ l, (A e * Y) j l = Y j l + Y p l) := by
  rcases h.eq_or_lt with h|h
  · subst p
    let u := shear j j.rev hp.ne' (1 : LaurentSeries k)
    let e : symp k m := ⟨u,Subgroup.subset_closure (single_root j 1)⟩
    have hu : u ∈ compact (O k) (2*m) := shear_mem _ _ _ (O k).one_mem
    refine ⟨e,integral_iff (x := e) hu.1 hu.2,fun Y => ?_⟩
    change (∀ i, j < i → ∀ l, (transvection j j.rev (1 : LaurentSeries k) * Y) i l = Y i l) ∧
      (∀ l, (transvection j j.rev (1 : LaurentSeries k) * Y) j l = _)
    exact ⟨fun i hi l => transvection_mul_apply_of_ne _ _ _ _ hi.ne' _ _,
      fun l => by rw [transvection_mul_apply_same,one_mul]⟩
  have hv : p.rev < j := by simpa using Fin.rev_lt_rev.mpr h
  have hh : p.rev ≠ j.rev := (Fin.rev_lt_rev.mpr hp).ne'
  let c := -(sign k j * sign k p)
  let u := shear j p hp.ne' (1 : LaurentSeries k) * shear p.rev j.rev hh c
  let e : symp k m := ⟨u,Subgroup.subset_closure (double_root j p hp.ne')⟩
  have hu : u ∈ compact (O k) (2*m) := (compact (O k) (2*m)).mul_mem
    (shear_mem _ _ _ (O k).one_mem) (shear_mem _ _ _ ((O k).neg_mem ((O k).mul_mem (sgO _) (sgO _))))
  refine ⟨e,integral_iff (x := e) hu.1 hu.2,fun Y => ?_⟩
  have he : A e * Y = transvection j p 1 * (transvection p.rev j.rev c * Y) :=
    Matrix.mul_assoc _ _ _
  rw [he]
  constructor
  · intro i hi l
    rw [transvection_mul_apply_of_ne _ _ _ _ hi.ne',transvection_mul_apply_of_ne _ _ _ _ (hv.trans hi).ne']
  · intro l
    rw [transvection_mul_apply_same,one_mul,transvection_mul_apply_of_ne _ _ _ _ hv.ne',
      transvection_mul_apply_of_ne _ _ _ _ (revne p)]

set_option maxHeartbeats 2400000 in
/-- Minimize a nonempty family from the last coordinate down. -/
theorem choose_tail {n : ℕ} (P : Wt n → Prop) (hne : ∃ a, P a)
    (hb : ∃ d : ℤ, ∀ a, P a → ∀ i, d ≤ a i) :
    ∃ a, P a ∧ ∀ b, P b → ∀ j : Fin n, (∀ i, j < i → b i = a i) → a j ≤ b j := by
  obtain ⟨d,hd⟩ := hb
  have aux (r : ℕ) (hr : r ≤ n) :
      ∃ a, P a ∧ ∀ b, P b → ∀ j : Fin n, r ≤ j.val → (∀ i, j < i → b i = a i) → a j ≤ b j := by
    induction hr using Nat.decreasingInduction with
    | self =>
      obtain ⟨a,h⟩ := hne
      exact ⟨a,h,fun b _ j hj => by omega⟩
    | of_succ r hr ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      let j : Fin n := ⟨r,hr⟩
      let Q (z : ℤ) := ∃ c, P c ∧ (∀ i, j < i → c i = a i) ∧ c j = z
      have low : ∃ D, ∀ z, Q z → D ≤ z := by
        refine ⟨d,?_⟩
        rintro _ ⟨c,hc,_,rfl⟩
        exact hd c hc j
      obtain ⟨z,⟨c,hc,he,hz⟩,hl⟩ := Int.exists_least_of_bdd low ⟨a j,a,ha,fun _ _ => rfl,rfl⟩
      refine ⟨c,hc,?_⟩
      intro b hb i hi ht
      rcases (show j ≤ i from hi).eq_or_lt with h|h
      · subst i
        rw [hz]
        exact hl _ ⟨b,hb,fun p hp => (ht p hp).trans (he p hp),rfl⟩
      rw [he i h]
      exact ha' b hb i h fun p hp => (ht p hp).trans (he p (h.trans hp))
  obtain ⟨a,ha,hh⟩ := aux 0 (Nat.zero_le _)
  exact ⟨a,ha,fun b hb i => hh b hb i (Nat.zero_le _)⟩

structure Tri (Y : Sq k m) (a : Wt (2*m)) : Prop where
  upper : Y.IsUpperTriangular
  diag : ∀ i, Y i i = t k (a i)

lemma tne (n : ℤ) : t k n ≠ 0 := by simp [t]

lemma tail_mul {B R : Sq k m} {b : Wt (2*m)} (hB : Tri B b)
    {i l : Idx m} (hR : ∀ r, i < r → R r l = 0) :
    (B*R) i l = t k (b i) * R i l := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hB.diag]
  intro r _ hr
  rcases hr.lt_or_gt with h|h
  · rw [hB.upper h,zero_mul]
  · rw [hR r h,mul_zero]

lemma tail_rows {B R Y : Sq k m} {a b : Wt (2*m)} (hB : Tri B b) (hY : Tri Y a)
    (j : Idx m) (he : ∀ i, j < i → ∀ l, (B*R) i l = Y i l) :
    ∀ i, j < i → ∀ l, l < i → R i l = 0 := by
  have aux (s : ℕ) (hs : s ≤ 2*m) :
      ∀ i, j < i → s ≤ i.val → ∀ l, l < i → R i l = 0 := by
    induction hs using Nat.decreasingInduction with
    | self => intro i _ hi;omega
    | of_succ s hs ih =>
      intro i hi h l hl
      have e := he i hi l
      rw [tail_mul hB (fun r hr => ih r (hi.trans hr) (Nat.lt_of_le_of_lt h (Fin.lt_def.mp hr)) l (hl.trans hr)),hY.upper hl] at e
      exact (mul_eq_zero.mp e).resolve_left (tne _)
  exact fun i hi => aux 0 (Nat.zero_le _) i hi (Nat.zero_le _)

lemma tail_le {B R Y : Sq k m} {a b : Wt (2*m)} (hB : Tri B b) (hY : Tri Y a)
    (j : Idx m) (he : ∀ i, j < i → ∀ l, (B*R) i l = Y i l)
    (hR : ∀ i l, R i l ∈ O k) (i : Idx m) (hi : j < i) : b i ≤ a i := by
  have hz := tail_rows hB hY j he
  have e := he i hi i
  rw [tail_mul hB (fun r hr => hz r (hi.trans hr) i hr),hY.diag] at e
  have H : t k (-b i) * t k (a i) ∈ O k := by
    rw [← e,← mul_assoc,tm,neg_add_cancel,show t k 0 = 1 from rfl,one_mul]
    exact hR i i
  rw [tm,tmem] at H
  omega

set_option maxHeartbeats 2400000 in
/-- A trailing block unchanged under a compact column operation has unchanged
    normalized pivots. Row j of the new upper factor controls the first j entries. -/
lemma control {B Y : Sq k m} {a b : Wt (2*m)} (hB : Tri B b) (hY : Tri Y a)
    {u : symp k m} (hu : u ∈ C k m)
    (j : Idx m) (he : ∀ i, j < i → ∀ l, (B*A u) i l = Y i l) :
    (∀ i, j < i → b i = a i) ∧
    ∀ l, l ≤ j → t k (-b j) * (B*A u) j l ∈ O k := by
  have he' (i) (hi : j < i) (l) : (Y*A u⁻¹) i l = B i l := by
    calc
      _ = (B * A u * A u⁻¹) i l := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ => by rw [he i hi r]
      _ = _ := by rw [Matrix.mul_assoc,← SpLocal.prod,mul_inv_cancel,show A (1 : symp k m) = 1 from rfl,Matrix.mul_one]
  refine ⟨fun i hi => le_antisymm (tail_le hB hY j he (SpLocal.integral hu) i hi)
    (tail_le hY hB j he' (SpLocal.integral ((C k m).inv_mem hu)) i hi),?_⟩
  intro l hl
  rw [tail_mul hB (fun r hr => tail_rows hB hY j he r hr l (hl.trans_lt hr)),
    ← mul_assoc,tm,neg_add_cancel,show t k 0 = 1 from rfl,one_mul]
  exact SpLocal.integral hu j l

variable {d : Wt m → symp k m}
lemma factor (hd : ∀ μ, A (d μ) = tor k (expand μ)) (ih : Ih d) (g : symp k m) :
    ∃ (b : Wt (2*m)) (y u : symp k m), Tri (A y) b ∧ u ∈ C k m ∧ y * u = g := by
  obtain ⟨⟨μ,w⟩,hw⟩ := ih (QuotientGroup.mk g)
  let v := (Quotient.out w).val
  let y := d μ * v
  have hv : unipotent v.val := upper_closed (Quotient.out w).property
  have hy : y⁻¹*g ∈ C k m := QuotientGroup.eq.mp hw
  refine ⟨expand μ,y,y⁻¹*g,?_,hy,mul_inv_cancel_left _ _⟩
  unfold y
  rw [SpLocal.prod,hd,tor]
  constructor
  · intro i j h
    rw [Matrix.diagonal_mul,show A v i j = 0 from hv.2 _ _ h,mul_zero]
  intro i
  rw [Matrix.diagonal_mul,show A v i i = 1 from hv.1 i,mul_one]

def feasible (g : symp k m) (a : Wt (2*m)) := ∃ l ∈ C k m, ∃ r ∈ C k m, Tri (A (l*g*r)) a

set_option maxHeartbeats 2400000 in
lemma feasible_low (g : symp k m) : ∃ D, ∀ a, feasible g a → ∀ i, D ≤ a i := by
  have hx : X k ∈ O k := tmem.mpr (by norm_num : (0 : ℤ) ≤ 1)
  obtain ⟨s,hs⟩ := clear_denominators Xne hx ps_disc (fun ij : Idx m × Idx m => A g ij.1 ij.2)
  have h (i j) : t k s * A g i j ∈ O k := by
    have H := hs (i,j)
    rw [← RatFunc.single_zpow] at H
    exact H
  refine ⟨-s,?_⟩
  rintro a ⟨l,hl,r,hr,hy⟩ i
  have h' (u v) : t k s * A (l*g) u v ∈ O k := by
    rw [SpLocal.prod,Matrix.mul_apply,Finset.mul_sum]
    apply (O k).sum_mem
    intro j _
    rw [mul_left_comm]
    exact (O k).mul_mem (SpLocal.integral hl u j) (h j v)
  have hh : t k s * A (l*g*r) i i ∈ O k := by
    rw [SpLocal.prod,Matrix.mul_apply,Finset.mul_sum]
    apply (O k).sum_mem
    intro j _
    rw [← mul_assoc]
    exact (O k).mul_mem (h' i j) (SpLocal.integral hr j i)
  rw [hy.diag,tm,tmem] at hh
  omega

end SpCartan
end

noncomputable section
namespace SpCartan
open Matrix hiding gram mul_inv_rev zpow_neg
open scoped Classical
open SpFlag
open SpLocal hiding GroupOf Mat integral inc
variable {k : Type} [Field k] {m : ℕ}
variable {d : Wt m → symp k m}

set_option maxHeartbeats 2400000 in
/-- Minimal trailing pivots force divisibility in the lower half of the
    upper triangle. The two entries tested are (j,p) and (j,j) after adding row p. -/
lemma pivots (hd : ∀ μ, A (d μ) = tor k (expand μ)) (ih : Ih d)
    (g : symp k m) :
    ∃ (a : Wt (2*m)) (l r : symp k m), l ∈ C k m ∧ r ∈ C k m ∧
      Tri (A (l*g*r)) a ∧ ∀ j p : Idx m, p < j → j.rev ≤ p →
        a j ≤ a p ∧ t k (-a j) * A (l*g*r) p j ∈ O k := by
  have hne : ∃ a, feasible g a := by
    obtain ⟨b,y,u,hy,hu,he⟩ := factor hd ih g
    refine ⟨b,1,(C k m).one_mem,u⁻¹,(C k m).inv_mem hu,?_⟩
    rw [one_mul,← he,mul_inv_cancel_right]
    exact hy
  obtain ⟨a,⟨l,hl,r,hr,ht⟩,hmin⟩ := choose_tail _ hne (feasible_low g)
  refine ⟨a,l,r,hl,hr,ht,?_⟩
  intro j p hp hj
  let Y := l*g*r
  obtain ⟨e,he,hop⟩ := root_op (k := k) j p hp hj
  obtain ⟨b,y,u,hy,hu,hey⟩ := factor hd ih (e*Y)
  have hfeas : feasible g b := by
    refine ⟨e*l,(C k m).mul_mem he hl,r*u⁻¹,(C k m).mul_mem hr ((C k m).inv_mem hu),?_⟩
    have hw : e*l*g*(r*u⁻¹) = y := by
      calc
        _ = (e*Y)*u⁻¹ := by simp only [Y,mul_assoc]
        _ = y := by rw [← hey,mul_inv_cancel_right]
    rwa [hw]
  have eq : A y * A u = A e * A Y := by rw [← SpLocal.prod,hey,SpLocal.prod]
  have heq (i) (hi : j < i) (q) : (A y * A u) i q = A Y i q := by
    rw [eq,(hop (A Y)).1 i hi]
  obtain ⟨he',hdiv⟩ := control hy ht hu j heq
  have hle := hmin b hfeas j he'
  have div (q) (hq : q ≤ j) : t k (-a j) * (A Y j q + A Y p q) ∈ O k := by
    have h := (O k).mul_mem (tmem.mpr (sub_nonneg.mpr hle)) (hdiv q hq)
    rw [← mul_assoc,tm,show b j - a j + -b j = -a j by omega,eq,(hop (A Y)).2 q] at h
    exact h
  constructor
  · have h := div p hp.le
    unfold Y at h
    rw [ht.upper hp,zero_add,ht.diag,tm,tmem] at h
    omega
  · have h := div j le_rfl
    unfold Y at h
    rw [mul_add,ht.diag,tm,neg_add_cancel] at h
    have h' := (O k).sub_mem h (tmem.mpr (le_refl 0))
    rwa [add_sub_cancel_left] at h'

lemma inv_reflect (u : symp k m) (i j : Idx m) :
    A u⁻¹ i j = sign k i.rev * (A u j.rev i.rev * sign k j.rev) := by
  have he : form k m * A u⁻¹ = (A u).transpose * form k m := by
    calc
      _ = gram (A u) * A u⁻¹ := by rw [show gram (A u) = _ from gram_symp u]
      _ = _ := by rw [gram,Matrix.mul_assoc _ (A u),← SpLocal.prod,mul_inv_cancel,
        show A (1 : symp k m) = 1 from rfl,Matrix.mul_one]
  have h : (form k m * A u⁻¹) i.rev j = ((A u).transpose * form k m) i.rev j :=
    congrArg (fun B : Sq k m => B i.rev j) he
  rw [form_mul,Fin.rev_rev,Matrix.mul_apply,Finset.sum_eq_single_of_mem j.rev (Finset.mem_univ _)] at h
  · rw [Matrix.transpose_apply,form_entry,Fin.rev_rev,ite_eq_left rfl] at h
    rw [← h,← mul_assoc,sg,one_mul]
  · intro r _ hr
    rw [form_entry,ite_eq_right (show r.rev ≠ j from fun w => hr (Fin.rev_eq_iff.mp w)),mul_zero]

lemma other_terms {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → LaurentSeries k) (l : ι)
    (h : ∑ i, f i ∈ O k) (hf : ∀ i, i ≠ l → f i ∈ O k) : f l ∈ O k := by
  have hs : ∑ i ∈ Finset.univ.erase l, f i ∈ O k :=
    (O k).sum_mem fun i hi => hf i (Finset.mem_erase.mp hi).1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l)] at h
  have hh := (O k).sub_mem h hs
  rwa [add_sub_cancel_left] at hh

set_option maxHeartbeats 2400000 in
/-- The reflected entries of a symplectic matrix give the entries of the
    inverse up to signs. Integrality of one entry in each pair thus suffices. -/
theorem upper_mem {u : symp k m} (h : unipotent u.val)
    (hc : ∀ i j : Idx m, i < j → j.rev ≤ i → A u i j ∈ O k) :
    u ∈ C k m := by
  have hv : unipotent (u⁻¹).val := upper_inv h
  have aux (n : ℕ) (i j : Idx m) (hij : j.val - i.val ≤ n) :
      A u i j ∈ O k ∧ A u⁻¹ i j ∈ O k := by
    induction n generalizing i j with
    | zero =>
      rcases lt_or_eq_of_le (show j ≤ i from Fin.le_def.mpr (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hij))) with hl|hl
      · rw [show A u i j = 0 from h.2 _ _ hl,show A u⁻¹ i j = 0 from hv.2 _ _ hl]
        simp
      subst j
      rw [show A u i i = 1 from h.1 i,show A u⁻¹ i i = 1 from hv.1 i]
      simp
    | succ n ih =>
      by_cases hi : i < j
      · let f := fun l => A u i l * A u⁻¹ l j
        have hz : ∑ l, f l ∈ O k := by
          change (A u * A u⁻¹) i j ∈ O k
          rw [← SpLocal.prod,mul_inv_cancel]
          exact SpLocal.integral (C k m).one_mem _ _
        have mid (l : Idx m) (hl : l ≠ i) (hl' : l ≠ j) : f l ∈ O k := by
          unfold f
          rcases hl.lt_or_gt with hh|hh
          · rw [show A u i l = 0 from h.2 _ _ hh,zero_mul]
            exact (O k).zero_mem
          rcases hl'.lt_or_gt with hh'|hh'
          · have hjl := Fin.lt_def.mp hh'
            have hil := Fin.lt_def.mp hh
            exact (O k).mul_mem (ih i l (by omega)).1 (ih l j (by omega)).2
          rw [show A u⁻¹ l j = 0 from hv.2 _ _ hh',mul_zero]
          exact (O k).zero_mem
        have fi : f i = A u⁻¹ i j := by unfold f;rw [show A u i i = 1 from h.1 _,one_mul]
        have fj : f j = A u i j := by unfold f;rw [show A u⁻¹ j j = 1 from hv.1 _,mul_one]
        rw [← fj,← fi]
        rcases le_total j.rev i with hle|hle
        · have hj : f j ∈ O k := by rw [fj];exact hc i j hi hle
          refine ⟨hj,other_terms f i hz ?_⟩
          intro l hl
          by_cases e : l = j
          · rwa [e]
          exact mid l hl e
        have hi' : f i ∈ O k := by
          rw [fi,inv_reflect]
          exact (O k).mul_mem (sgO _) ((O k).mul_mem
            (hc j.rev i.rev (Fin.rev_lt_rev.mpr hi) (by rwa [Fin.rev_rev])) (sgO _))
        refine ⟨other_terms f j hz ?_,hi'⟩
        intro l hl
        by_cases e : l = i
        · rwa [e]
        exact mid l e hl
      exact ih i j (by rw [Nat.sub_eq_zero_of_le (Fin.le_def.mp (le_of_not_gt hi))];exact Nat.zero_le _)
  exact integral_iff (fun i j => (aux (2*m) i j (by omega)).1)
    (fun i j => (aux (2*m) i j (by omega)).2)

set_option maxHeartbeats 2400000 in
lemma dom_tail {μ : Wt m}
    (h : ∀ j p : Idx m, p < j → j.rev ≤ p → expand μ j ≤ expand μ p) : Dom μ := by
  let f := fun i : Fin m => (⟨i.val,by omega⟩ : Idx m)
  have hh (i : Fin m) : expand μ (f i) = μ i := by simp [expand,f,i.isLt]
  have hr (i : Fin m) : expand μ (f i).rev = -μ i := by
    have he : ¬(f i).rev.val < m := by rw [Fin.val_rev];unfold f;dsimp;omega
    unfold expand
    rw [dite_eq_right he]
    congr 2
    apply Fin.ext
    simp only [f,Fin.val_rev]
    omega
  have hl (i j : Fin m) : (f i).rev.rev ≤ (f j).rev := by
    simp only [Fin.rev_rev,Fin.le_def,f,Fin.val_rev]
    omega
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with w|w
    · rw [w]
    have ht := h (f i).rev (f j).rev (Fin.rev_lt_rev.mpr w) (hl i j)
    rw [hr,hr] at ht
    omega
  intro i
  have lt : f i < (f i).rev := by
    simp only [Fin.lt_def,f,Fin.val_rev];omega
  have ht := h (f i).rev (f i) lt (by rw [Fin.rev_rev])
  rw [hr,hh] at ht
  omega

set_option maxHeartbeats 2400000 in
theorem cartan (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) : CartanExists d := by
  intro g
  obtain ⟨a,l,r,hl,hr,ht,hp⟩ := pivots hd (iwasawa hi) g
  let y := l*g*r
  have bal : ∀ i, a i + a i.rev = 0 := by
    have hb : (y.val*1).val.IsUpperTriangular := by rw [mul_one];exact ht.upper
    have he : ∀ i, (y.val*1).val i i = t k (a i) := by rw [mul_one];exact ht.diag
    exact balanced (g := y) (compact (O k) (2*m)).one_mem hb he
  obtain ⟨μ,he⟩ := exps bal
  subst a
  have hdom : Dom μ := dom_tail fun j p hl h => (hp j p hl h).1
  let u := y * (d μ)⁻¹
  have eu (i j) : A u i j = t k (-expand μ j) * A (l*g*r) i j := by
    unfold u y
    rw [SpLocal.prod,hi,tor,Matrix.mul_diagonal,Pi.neg_apply,mul_comm]
  have hu : unipotent u.val := by
    constructor
    · intro i
      change A u i i = 1
      rw [eu,ht.diag,tm,neg_add_cancel];rfl
    · intro i j hij
      change A u i j = 0
      rw [eu,ht.upper hij,mul_zero]
  have hk : u ∈ C k m := by
    apply upper_mem hu
    intro i j hi hj
    rw [eu]
    exact (hp j i hi hj).2
  refine ⟨μ,hdom,l⁻¹*u,(C k m).mul_mem ((C k m).inv_mem hl) hk,r⁻¹,(C k m).inv_mem hr,?_⟩
  unfold u y
  group
end SpCartan
end

namespace SpResults
theorem fromMacdonaldFormula :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
    (∀ μ : Fin m → ℤ, Dom μ →
      SpLocal.sph diagPow z (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) →
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by

  intro k _ _ m hm F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval hmac
  have hd : ∀ μ, SpLocal.A (d μ) = SpLocal.tor k (SpLocal.expand μ) := fun μ => rfl
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  exact SpResults.fromCartanAndFormula k m hm (SpCartan.cartan hd hi) hmac

end SpResults

/- On the dominant cone the distinct Weyl translates of a regular unramified
   character remain independent. An invariant expansion therefore only needs
   one specified extremal coefficient. -/
noncomputable section
namespace SpSpectral
open SpLocal
open scoped Classical
variable {m : ℕ}
abbrev Z (m : ℕ) := Fin m → ℂˣ
def letter (z : Z m) (p : Bool × Fin m) : ℂˣ := if p.1 then (z p.2)⁻¹ else z p.2
set_option maxHeartbeats 2400000 in
lemma letters {z : Z m} (h : goodZ z) : Function.Injective (letter z) := by
  have ne (i j) : z i ≠ (z j)⁻¹ := by
    intro e
    have hh : (z i : ℂ) * (z j : ℂ) = 1 := by rw [e];simp
    by_cases he : i = j
    · subst j
      have hf := mul_self_eq_one_iff.mp hh
      exact hf.elim (h.1 i).1 (h.1 i).2
    exact (h.2 _ _ he).2 hh
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hn
    exact (h.2 _ _ hn).1 (congrArg Units.val he)
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  cases b <;> cases c <;> simp only [letter,Bool.false_eq_true,ite_false,ite_true,inv_inj] at e
  · rw [hinj e]
  · exact False.elim (ne i j e)
  · exact False.elim (ne j i e.symm)
  · rw [hinj e]

lemma regular {z : Z m} (h : goodZ z) : Function.Injective (fun w => zact w z) := by
  intro w v e
  have hw (i : Fin m) : (w.1 i,w.2 i) = (v.1 i,v.2 i) := letters h (congrFun e i)
  exact Prod.ext (funext fun i => congrArg Prod.fst (hw i))
    (Equiv.ext fun i => congrArg Prod.snd (hw i))

set_option maxHeartbeats 2400000 in
lemma preserve {z : Z m} (h : goodZ z) (w : Weyl m) : goodZ (zact w z) := by
  have hin : Function.Injective (letter (zact w z)) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hr (b : Bool) (i) : letter (zact w z) (b,i) =
        letter z (xor b (w.1 i), w.2 i) := by
      cases b <;> cases hs : w.1 i <;> simp [letter,zact,hs]
    rw [hr,hr] at he
    have hp := letters h he
    have hij : i = j := w.2.injective (congrArg Prod.snd hp)
    subst j
    have hb : xor b (w.1 i) = xor c (w.1 i) := congrArg Prod.fst hp
    cases b <;> cases c <;> cases ht : w.1 i <;> simp_all
  let x := zact w z
  have ne (i j) : (x i : ℂ) * (x j : ℂ) ≠ 1 := by
    intro he
    have e : x i = (x j)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact Units.ext he
    have he' : (false,i) = (true,j) := hin e
    simp at he'
  constructor
  · intro i
    change (x i : ℂ) ≠ 1 ∧ (x i : ℂ) ≠ -1
    constructor <;> intro h' <;> apply ne i i <;> simp [h']
  intro i j hij
  refine ⟨?_,ne i j⟩
  intro e
  have ee : (false,i) = (false,j) := hin (show x i = x j from Units.ext e)
  exact hij (congrArg Prod.snd ee)

lemma dom_add {μ ν : Wt m} (h : Dom μ) (g : Dom ν) : Dom (μ + ν) :=
  ⟨fun i j hij => add_le_add (h.1 i j hij) (g.1 i j hij),fun i => add_nonneg (h.2 i) (g.2 i)⟩

set_option maxHeartbeats 2400000 in
lemma separates {z y : Z m} (h : z ≠ y) : ∃ μ, Dom μ ∧ mon z μ ≠ mon y μ := by
  by_contra! hn
  apply h
  funext i
  let a : Wt m := fun j => if j < i then 1 else 0
  let b : Wt m := Pi.single i 1
  have ha : Dom a := by
    constructor
    · intro r s hrs; unfold a; split_ifs <;> omega
    intro r; unfold a; split <;> omega
  have he : a+b = fun j => if j ≤ i then 1 else 0 := by
    funext j
    simp only [Pi.add_apply,a,b,Pi.single_apply]
    split_ifs <;> omega
  have hb : Dom (a+b) := by
    rw [he]
    constructor
    · intro r s hrs; dsimp only; split_ifs <;> omega
    intro r; dsimp only; split <;> omega
  have mon_b (x : Z m) : mon x b = (x i : ℂ) := by
    rw [mon,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [b]
    intro j _ hj
    simp [b,hj]
  have H := hn _ hb
  rw [mon_add,mon_add,hn _ ha,mon_b,mon_b] at H
  apply Units.ext
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr
    (fun j _ => zpow_ne_zero _ (Units.ne_zero (y j))) : mon y a ≠ 0) H

set_option maxHeartbeats 2400000 in
lemma independent {ι : Type} (z : ι → Z m) (hi : Function.Injective z)
    (S : Finset ι) (a : ι → ℂ) (h : ∀ μ, Dom μ → ∑ i ∈ S, a i * mon (z i) μ = 0) :
    ∀ i ∈ S, a i = 0 := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert b T hb ih =>
    have zeros (i) (hi' : i ∈ T) : a i = 0 := by
      have ne : i ≠ b := by rintro rfl;contradiction
      obtain ⟨ν,hν,hn⟩ := separates (hi.ne ne)
      let c (j : ι) := a j * (mon (z j) ν - mon (z b) ν)
      have H (μ) (hμ : Dom μ) : ∑ j ∈ T, c j * mon (z j) μ = 0 := by
        calc
          _ = ∑ j ∈ insert b T, c j * mon (z j) μ := by rw [Finset.sum_insert hb];simp [c]
          _ = (∑ j ∈ insert b T, a j * mon (z j) (μ+ν)) -
              (∑ j ∈ insert b T, a j * mon (z j) μ) * mon (z b) ν := by
                rw [Finset.sum_mul,← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                unfold c
                rw [mon_add]
                ring
          _ = _ := by rw [h _ (dom_add hμ hν),h μ hμ,zero_mul,sub_zero]
      exact (mul_eq_zero.mp (ih c H i hi')).resolve_right (sub_ne_zero.mpr hn)
    intro i hi'
    rcases Finset.mem_insert.mp hi' with e|he
    · subst i
      have H := h 0 ⟨fun _ _ _ => le_rfl,fun _ => le_rfl⟩
      rw [Finset.sum_insert hb,Finset.sum_eq_zero (fun j hj => by rw [zeros j hj,zero_mul]),add_zero] at H
      simpa [mon] using H
    exact zeros i he

def longest (m : ℕ) : Weyl m := (fun _ => true, 1)

lemma twice (w : Weyl m) : chain (longest m) (chain (longest m) w) = w := by
  apply Prod.ext
  · funext i
    cases he : w.1 i <;> simp [chain,longest,he]
  simp [chain,longest]

set_option maxHeartbeats 2400000 in
/-- Coefficients are recovered for all regular parameters, even if some of
    the numerators in the product defining the c-function vanish. -/
theorem recover (F : Z m → Wt m → ℂ) (c : Z m → ℂ)
    (symm : ∀ z, goodZ z → ∀ v : Weyl m, ∀ μ, Dom μ → F (zact v z) μ = F z μ)
    (top : ∀ z, goodZ z → ∃ a : Weyl m → ℂ,
      a (longest m) = c (zact (longest m) z) ∧
      ∀ μ, Dom μ → F z μ = ∑ w, a w * mon (zact w z) μ)
    (z : Z m) (hz : goodZ z) (μ : Wt m) (hμ : Dom μ) :
    F z μ = ∑ w, c (zact w z) * mon (zact w z) μ := by
  obtain ⟨a,_,ha⟩ := top z hz
  rw [ha μ hμ]
  refine Finset.sum_congr rfl fun w _ => ?_
  let v := chain (longest m) w
  obtain ⟨b,hb,hb'⟩ := top (zact v z) (preserve hz v)
  let r := fun j => b j - a (chain j v)
  have hh (ν) (hν : Dom ν) : ∑ j, r j * mon (zact j (zact v z)) ν = 0 := by
    simp only [r,sub_mul,Finset.sum_sub_distrib]
    rw [← hb' ν hν,symm z hz v ν hν,ha ν hν]
    simp only [chain_apply]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.ofBijective _ (chain_bij v))
      (fun j => a j * mon (zact j z) ν)).symm
  have h := independent _ (regular (preserve hz v)) Finset.univ r hh (longest m) (Finset.mem_univ _)
  unfold r v at h
  rw [sub_eq_zero,hb,chain_apply,twice] at h
  rw [h]

end SpSpectral
end
