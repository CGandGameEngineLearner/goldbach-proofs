import Mathlib
import Conjectures.TriangleLogSaving.Od01.Elimination
import Conjectures.TriangleLogSaving.Od01.Space
import Conjectures.TriangleLogSaving.Od01.Tapes
import Conjectures.TriangleLogSaving.Od01.Weighted

/- ShortD -/

namespace Reed
open Finset

def signedD (b j x i : ℕ) : ℤ :=
  if (code b i).testBit x then -coefD b j i else coefD b j i

theorem signed_sumD (b : ℕ) (hb : b < 3) (j : ℕ) (hj : j < 3) (x : ℕ) (hx : x ∈ D) :
    ∑ i ∈ I, (signedD b j x i : ℝ) = 0 := by
  have ev : thinD b = true := by
    interval_cases b
    · exact thin0D
    · exact thin1D
    · exact thin2D
  have eq := List.all_eq_true.mp (List.all_eq_true.mp ev j (List.mem_range.mpr hj)) x
    (List.mem_range.mpr (mem_range.mp hx))
  have nodup : (activeD b x).Nodup := List.nodup_range.filter _
  rw [beq_iff_eq,← List.sum_toFinset _ List.nodup_range,← List.sum_toFinset _ nodup,
    activeD,List.toFinset_filter,List.toFinset_range,← sub_eq_zero,sum_filter,
    mul_sum,← sum_sub_distrib] at eq
  have hz : ∑ i ∈ I, signedD b j x i = 0 := by
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    unfold signedD
    split <;> ring
  exact_mod_cast hz

theorem relationD (b : ℕ) (hb : b < 3) (j : ℕ) (hj : j < 3) (d : ℕ → ℝ) :
    ∑ i ∈ I, (coefD b j i : ℝ) * lin (row b i) d = 0 := by
  simp_rw [lin, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  refine Eq.trans (b := ∑ i ∈ I, (signedD b j x i : ℝ) * d x) ?_ ?_
  · refine sum_congr rfl ?_
    intro i hi
    rw [actual b hb i hi]
    simp only [mem_cells,hx,true_and,signedD]
    split <;> simp
  · rw [← sum_mul,signed_sumD b hb j hj x hx,zero_mul]
end Reed

/- FullRank -/

namespace Reed
open Elim

theorem full_rank (b : ℕ) (hb : b < 3) (w : ℕ → ℝ)
    (h : ∀ i ∈ I, lin (row b i) w = 0) : eqD w 0 := by
  have h' : ∀ i ∈ I, lin (cells (code b i)) w = 0 := by
    intro i hi
    rw [← actual b hb i hi]
    exact h i hi
  interval_cases b
  · exact rank_by_plan 0 w h' plan0 checked0
  · exact rank_by_plan 1 w h' plan1 checked1
  · exact rank_by_plan 2 w h' plan2 checked2
end Reed

/- SpotD -/

namespace Reed
open Finset
namespace SpotCheck

def mask : List ℕ → ℕ
  | [] => 0
  | a::l => (2 ^ a) ||| mask l

theorem bit {i : ℕ} {l : List ℕ} : (mask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, (eq_comm : a = i ↔ i = a)]

def test (b i : ℕ) : Bool :=
  let l := spots b i
  decide l.Nodup && (mask l == code b i) && l.all (fun n => decide (n < 171)) &&
  decide (mark b i ≤ 25)

def check (b : ℕ) : Bool := (List.range 175).all fun i =>
  test b i && (List.range i).all fun j => code b j != code b i

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem check0 : check 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem check1 : check 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem check2 : check 2 = true := by decide +kernel

theorem valid {b i : ℕ} (hb : b < 3) (hi : i ∈ I) :
    test b i = true ∧ ∀ j < i, code b j ≠ code b i := by
  have h : check b = true := by
    interval_cases b
    · exact check0
    · exact check1
    · exact check2
  have e := List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi))
  simpa only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] using e

theorem value {b i : ℕ} (hb : b < 3) (hi : i ∈ I) :
    (spots b i).Nodup ∧ (spots b i).toFinset = cells (code b i) ∧ mark b i ≤ 25 := by
  have e := (valid hb hi).1
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at e
  obtain ⟨⟨⟨nd, eq⟩, small'⟩, size⟩ := e
  refine ⟨nd, ?_, size⟩
  ext x
  rw [List.mem_toFinset, mem_cells, ← eq, bit]
  exact ⟨fun hx => ⟨mem_range.mpr (small' x hx),hx⟩, And.right⟩

theorem residue {x y : ℕ} (h : cells x = cells y) : x % 2^171 = y % 2^171 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 171
  · have ht : i ∈ D := mem_range.mpr hi
    have he : i ∈ cells x ↔ i ∈ cells y := by rw [h]
    rw [mem_cells, mem_cells, and_iff_right ht, and_iff_right ht] at he
    rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Bool.eq_iff_iff]
    exact he
  simp [hi]

end SpotCheck
end Reed

namespace Reed
open Finset

theorem spot_ok (b : ℕ) (hb : b < 3) (i : ℕ) (hi : i ∈ I) :
    (spots b i).Nodup ∧ (spots b i).toFinset = row b i ∧ mark b i = (row b i).card := by
  obtain ⟨nd, eq, _⟩ := SpotCheck.value hb hi
  rw [actual b hb i hi, ← eq]
  exact ⟨nd,rfl,(List.toFinset_card_of_nodup nd).symm⟩

theorem size_ok (b : ℕ) (hb : b < 3) (i : ℕ) (hi : i ∈ I) :
    row b i ⊆ D ∧ (row b i).card ≤ 25 := by
  refine ⟨?_, ?_⟩
  · rw [actual b hb i hi]
    exact small _
  · rw [← (spot_ok b hb i hi).2.2]
    exact (SpotCheck.value hb hi).2.2

theorem data_diff (b : ℕ) (hb : b < 3) (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I)
    (d : i ≠ j) : row b i ≠ row b j := by
  intro eq
  rw [actual b hb i hi, actual b hb j hj] at eq
  have e : code b i = code b j := by
    simpa only [code,Nat.mod_mod] using SpotCheck.residue eq
  rcases lt_or_gt_of_ne d with h|h
  · exact (SpotCheck.valid hb hj).2 i h e
  · exact (SpotCheck.valid hb hi).2 j h e.symm

end Reed

/- Cluster -/

namespace Reed
open Finset
namespace ClusterD

theorem subsetCode {x y : ℕ} (h : x &&& y = x) : cells x ⊆ cells y := by
  intro i hi
  obtain ⟨hi, hx⟩ := mem_cells.mp hi
  refine mem_cells.mpr ⟨hi, ?_⟩
  have := congrArg (fun n : ℕ => n.testBit i) h
  simpa [Nat.testBit_and, hx] using this

theorem pair {b : ℕ} (hb : b < 3) {S : Finset ℕ} (sub : S ⊆ I)
    (ok : crossing (row b) S) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    pairD b i j = true := by
  have h := ok i hi j hj ne
  have r := (ok j hj i hi ne.symm).2
  rw [actual b hb i (sub hi), actual b hb j (sub hj)] at h r
  simp only [pairD, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨?_, fun e => h.2 (subsetCode e)⟩, fun e => r (subsetCode ?_)⟩
  · intro eq
    obtain ⟨x, hx⟩ := h.1
    have := congrArg (fun n : ℕ => n.testBit x) eq
    obtain ⟨u,v⟩ := mem_inter.mp hx
    simp [Nat.testBit_and, (mem_cells.mp u).2, (mem_cells.mp v).2] at this
  · rw [Nat.and_comm, e]

theorem sorted {S : Finset ℕ} (size : S.card = 3) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ S = {i,j,k} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp size
  have : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases this with h|h|h|h|h|h
  · exact ⟨x,y,z,h.1,h.2,rfl⟩
  · refine ⟨x,z,y,h.1,h.2,?_⟩
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨y,x,z,h.1,h.2,?_⟩
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨y,z,x,h.1,h.2,?_⟩
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨z,x,y,h.1,h.2,?_⟩
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨z,y,x,h.1,h.2,?_⟩
    ext t
    simp only [mem_insert, mem_singleton]
    tauto

end ClusterD

theorem narrow {b : ℕ} (hb : b < 3) {S : Finset ℕ}
    (sub : S ⊆ I) (ok : crossing (row b) S) : S.card ≤ 3 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hij,hik,hil,hjk,hjl,hkl⟩ := three_lt_card.mp h
  have c := ClusterD.color hb (sub hi)
  have d := ClusterD.color hb (sub hj)
  have e := ClusterD.color hb (sub hk)
  exact ClusterD.noClique c.1 d.1 e.1
    (c.2 j (sub hj) (ClusterD.pair hb sub ok hi hj hij))
    (c.2 k (sub hk) (ClusterD.pair hb sub ok hi hk hik))
    (c.2 l (sub hl) (ClusterD.pair hb sub ok hi hl hil))
    (d.2 k (sub hk) (ClusterD.pair hb sub ok hj hk hjk))
    (d.2 l (sub hl) (ClusterD.pair hb sub ok hj hl hjl))
    (e.2 l (sub hl) (ClusterD.pair hb sub ok hk hl hkl))

theorem all_three {b : ℕ} (hb : b < 3) {S : Finset ℕ} (sub : S ⊆ I)
    (ok : crossing (row b) S) (size : S.card = 3) :
    ∃ i j k : ℕ, (i,j,k) ∈ triples b ∧ S = {i,j,k} := by
  obtain ⟨i,j,k,hij,hjk,eq⟩ := ClusterD.sorted size
  have hi : i ∈ S := by rw [eq]; simp
  have hj : j ∈ S := by rw [eq]; simp
  have hk : k ∈ S := by rw [eq]; simp
  have ik := hij.trans hjk
  have i' : i ∈ beforeD b k :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ik, ClusterD.pair hb sub ok hi hk ik.ne⟩
  have j' : j ∈ beforeD b k :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hjk, ClusterD.pair hb sub ok hj hk hjk.ne⟩
  have kk : k < 175 := mem_range.mp (sub hk)
  refine ⟨i,j,k,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr kk,?_⟩,eq⟩
  unfold block
  refine List.mem_flatMap.mpr ⟨j,j',List.mem_filterMap.mpr ⟨i,i',?_⟩⟩
  simp [hij,ClusterD.pair hb sub ok hi hj hij.ne]

end Reed
