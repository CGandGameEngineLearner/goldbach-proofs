import Conjectures.TriangleLogSaving.Nx06.CutTable
import Conjectures.TriangleLogSaving.Nx06.Trio

namespace XFour
open Finset
namespace PairCuts

private lemma parentSum (d : ℕ → ℝ) :
    ∑ i ∈ parents, sc d (r i) = 22 * ∑ x ∈ D, d x := by
  unfold sc
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have term (i : ℕ) : (if x ∈ r i then -d x else d x) =
      d x - 2 * (if x ∈ r i then d x else 0) := by
    split <;> ring
  simp_rw [term]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, parentDegree x hx]
  norm_num [parents]
  ring

private lemma diff (a b : ℕ → ℝ) (C : Finset ℕ) :
    sc (a-b) C = sc a C - sc b C := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

private lemma touch (m : ℕ → ℝ) (pos : ∀ x ∈ D, 0 < m x)
    {C : Finset ℕ} (cd : C ⊆ D) (small : C.card = 2)
    (half : 2 * ∑ x ∈ C, m x = ∑ x ∈ D, m x)
    {i : ℕ} (hi : i ∈ I) (mid : 2 * ∑ x ∈ r i, m x = ∑ x ∈ D, m x) :
    meets C i := by
  obtain ⟨bi,ci⟩ := rowOK i hi
  refine ⟨?_, fun sub => rigid m pos sub bi (by linarith only [half,mid])⟩
  intro dis
  have full : r i ∪ C = D := by
    apply rigid m pos (union_subset bi cd) Subset.rfl
    rw [sum_union dis]
    linarith only [half,mid]
  have c := card_union_le (r i) C
  rw [full,D,card_range] at c
  omega

private lemma vanishing (d : ℕ → ℝ) (i j : ℕ) (ij : i < j)
    (hi : i ∈ I) (hj : j ∈ I) (nz : sc d (r i) ≠ 0)
    (sub : ∀ t ∈ I, sc d (r t) ≠ 0 → t ∈ ({i,j} : Finset ℕ))
    (f : ℕ → ℤ) (zero : ∑ t ∈ I, (f t : ℝ) * sc d (r t) = 0) :
    det f i j = 0 := by
  have keep : ({i,j} : Finset ℕ) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  have two (g : ℕ → ℤ) (z : ∑ t ∈ I, (g t : ℝ) * sc d (r t) = 0) :
      (g i : ℝ) * sc d (r i) + (g j : ℝ) * sc d (r j) = 0 := by
    rw [← sum_subset keep] at z
    · rw [sum_insert (by simp [ij.ne]), sum_singleton] at z
      exact z
    · intro t ht out
      have hz : sc d (r t) = 0 := by_contra fun h => out (sub t ht h)
      rw [hz,mul_zero]
  have h := expand_sum adj ptsOK mat d 174 (by decide)
  rw [ite_eq_right (by decide : 174 ∉ D)] at h
  have a := two (adj 174) h
  have b := two f zero
  have cut : (det f i j : ℝ) * sc d (r i) = 0 := by
    simp only [det,Int.cast_sub,Int.cast_mul]
    linear_combination (f j : ℝ) * a - (adj 174 j : ℝ) * b
  exact_mod_cast (mul_eq_zero.mp cut).resolve_right nz

private lemma tailZero (d : ℕ → ℝ) : ∑ t ∈ I, (tail t : ℝ) * sc d (r t) = 0 := by
  have z (l : ℕ) (li : l ∈ I) (ld : l ∉ D) :
      ∑ t ∈ I, (adj l t : ℝ) * sc d (r t) = 0 := by
    rw [expand_sum adj ptsOK mat d l li,ite_eq_right ld]
  simp only [tail,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
    z 171 (by decide) (by decide), z 172 (by decide) (by decide),
    z 173 (by decide) (by decide),mul_zero,add_zero]

private lemma probeZero (d : ℕ → ℝ) (q : ℕ) (qd : q ∈ D) (ne : 48 ≠ q)
    (total : (∑ x ∈ D, d x) = 0) (h : sc d {48,q} = 0) :
    ∑ t ∈ I, (probe q t : ℝ) * sc d (r t) = 0 := by
  have cd : ({48,q} : Finset ℕ) ⊆ D :=
    insert_subset (by decide) (singleton_subset_iff.mpr qd)
  rw [measure d _ cd, total, sum_insert (by simp [ne]), sum_singleton] at h
  have zero : d 48 + d q = 0 := by linarith only [h]
  have qi : q ∈ I := mem_range.mpr (lt_trans (mem_range.mp qd) (by decide : 171 < 175))
  simp only [probe,Int.cast_add,add_mul,sum_add_distrib]
  rw [expand_sum adj ptsOK mat d 48 (by decide), ite_eq_left (by decide : 48 ∈ D),
    expand_sum adj ptsOK mat d q qi, ite_eq_left qd, ← mul_add, zero, mul_zero]

private lemma fail (a b : ℕ → ℝ) (d : duo a b) (size : (delta a b).card = 2)
    (q : ℕ) (hq : q = 49 ∨ q = 67)
    (h : sc a {48,q} ^ 2 = sc b {48,q} ^ 2) :
    if q = 49 then (delta a b = {38,90} ∨ delta a b = {70,150})
    else delta a b = {45,109} := by
  obtain ⟨i,j,ij,eq⟩ : ∃ i j, i < j ∧ delta a b = {i,j} := by
    obtain ⟨i,j,ne,hij⟩ := card_eq_two.mp size
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,hij⟩
    · exact ⟨j,i,gt,hij.trans (pair_comm i j)⟩
  have active (t : ℕ) : t ∈ ({i,j} : Finset ℕ) ↔ t ∈ I ∧ sc (a-b) (r t) ≠ 0 := by
    rw [← eq]
    simp only [delta, mem_filter, diff, ne_eq, sub_eq_zero]
  obtain ⟨hi,ni⟩ := (active i).mp (by simp)
  obtain ⟨hj,nj⟩ := (active j).mp (by simp)
  have sub (t : ℕ) (ht : t ∈ I) (n : sc (a-b) (r t) ≠ 0) :=
    (active t).mpr ⟨ht,n⟩
  have pos : ∀ x ∈ D, 0 < (a+b) x := fun x hx => add_pos (d.1 x hx) (d.2.1 x hx)
  have mi := middle a b hi (d.2.2.1 i hi) ni
  have mj := middle a b hj (d.2.2.1 j hj) nj
  have edge := Extension.fromRows hi hj ij (closeRows _ pos hi hj ij mi mj)
  have vanish := vanishing (a-b) i j ij hi hj ni sub
  have cert := table i hi j edge
  unfold edgeOK at cert
  obtain ⟨li,lj,p0,p1,first,second⟩ := cert.resolve_left (not_not.mpr (vanish tail (tailZero _)))
  have qd : q ∈ D := by rcases hq with rfl|rfl <;> decide
  have ne : 48 ≠ q := by rcases hq with rfl|rfl <;> decide
  have cd : ({48,q} : Finset ℕ) ⊆ D :=
    insert_subset (by decide) (singleton_subset_iff.mpr qd)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · have z : ∑ k ∈ parents, sc (a-b) (r k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have small : k < 28 := mem_range.mp hk
      have ki : k ∈ I := mem_range.mpr (lt_trans small (by decide : 28 < 175))
      by_contra nz
      have m := sub k ki nz
      simp only [mem_insert,mem_singleton] at m
      omega
    rw [parentSum] at z
    have total := (mul_eq_zero.mp z).resolve_left (by norm_num)
    have zc : sc (a-b) {48,q} = 0 := by rw [diff, he, sub_self]
    have det0 := vanish _ (probeZero _ q qd ne total zc)
    rcases hq with rfl|rfl
    · exact (p0 det0).elim
    · exact (p1 det0).elim
  · have half : 2 * ∑ x ∈ ({48,q} : Finset ℕ), (a+b) x = ∑ x ∈ D, (a+b) x := by
      simp only [measure _ _ cd, Pi.add_apply, sum_add_distrib] at he ⊢
      linarith only [he]
    have meetI := touch _ pos cd (card_pair ne) half hi mi
    have meetJ := touch _ pos cd (card_pair ne) half hj mj
    rcases hq with rfl|rfl
    · rw [ite_eq_left rfl, eq]
      rcases first meetI meetJ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [ite_eq_right (by decide : (67 : ℕ) ≠ 49), eq]
      obtain ⟨rfl,rfl⟩ := second meetI meetJ
      rfl

end PairCuts

lemma onlyFirst (a b : ℕ → ℝ) (d : duo a b) (size : (delta a b).card = 2)
    (h : sc a {48,49} ^ 2 = sc b {48,49} ^ 2) :
    delta a b = {38,90} ∨ delta a b = {70,150} :=
  PairCuts.fail a b d size 49 (Or.inl rfl) h

lemma onlySecond (a b : ℕ → ℝ) (d : duo a b) (size : (delta a b).card = 2)
    (h : sc a {48,67} ^ 2 = sc b {48,67} ^ 2) : delta a b = {45,109} :=
  PairCuts.fail a b d size 67 (Or.inr rfl) h

end XFour
