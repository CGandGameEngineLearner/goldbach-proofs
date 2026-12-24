import Mathlib
import Conjectures.TriangleLogSaving.Jd05

/- SPDX-License-Identifier: Apache-2.0
The singleton is implemented directly by one odd-parity mask.
We use the certified enumeration and residue criterion from Jg07 and Rg02. -/
namespace OnePoint
open Finset PhaseRows
open JRSeven (D q)
noncomputable section

def primes : List ℕ :=
  [5,7,11,41,43,47,53,67,73,79,83,89,97,101,113,137,139,149,157,173,179,
   197,211,233,239,251,257,263,277,283,313,337,367,373,379,383,409,439,449,
   461,463,467,479,499,503,509,521,541,547,569,577,593,599,607,613,617,619,
   641,653,659,661,677,709,719,739,773,787,797,821,823,829,839,853,859,
   883,887,919,941,971,983,991]

def positions (s : List ℕ) := s.toFinset.image (Nat.count Nat.Prime)
def parity (s : List ℕ) (r : ℕ) :=
  (s.map (fun p => if p^(r/2) % r = 1 then 0 else 1)).sum % 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma mask_test : ∀ x ∈ D, parity primes (q x) = 1 ↔ x = 154 := by decide +kernel

lemma correct : primes.Nodup ∧ primes.all (fun p =>
    2 ≤ p && p < 1010 && Nat.minFac p == p) = true := by decide +kernel

lemma small_prime (p) (hp : p ∈ primes) : p.Prime ∧ p < 1010 := by
  have a := List.all_eq_true.mp correct.2 p hp
  simp at a
  exact ⟨Nat.prime_def_minFac.mpr ⟨a.1.1,a.2⟩,a.1.2⟩

lemma mask_safe : positions primes ⊆ range 169 := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  have k := small_prime _ (List.mem_toFinset.mp hp)
  exact mem_range.mpr ((Nat.count_strict_mono k.1 k.2).trans_le JRSeven.indexBound)

lemma parity_ok {s : List ℕ} (hs : s.Nodup) {r : ℕ} (hr : r.Prime)
    (ok : ∀ p ∈ s, p.Prime ∧ p < r) :
    Odd (∑ j ∈ positions s, bit r j) ↔ parity s r = 1 := by
  have f (p) (hp : p ∈ s.toFinset) := ok p (List.mem_toFinset.mp hp)
  have inj : Set.InjOn (Nat.count Nat.Prime) (↑s.toFinset : Set ℕ) := by
    intro a ha b hb eq
    rw [← Nat.nth_count (f a ha).1,← Nat.nth_count (f b hb).1,eq]
  have t : (∑ p ∈ s.toFinset, bit r (Nat.count Nat.Prime p)) =
      ∑ p ∈ s.toFinset, if p^(r/2) % r = 1 then 0 else 1 := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨pp,lt⟩ := f p hp
    simp [bit,Nat.nth_count pp,power_criterion pp lt hr]
  rw [positions,sum_image inj,t,List.sum_toFinset _ hs,Nat.odd_iff]
  rfl

lemma mask_ok : Extra.cut (positions primes) = ({154} : Finset ℕ).image q := by
  have hd : 154 ∈ D := by decide
  rw [image_singleton]
  ext r
  by_cases hr : r ∈ rowset
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (JRSeven.imageQ ▸ hr : r ∈ D.image q)
    have hq := JRSeven.points x hx
    have ok (p) (hp : p ∈ primes) : p.Prime ∧ p < q x :=
      ⟨(small_prime _ hp).1,(small_prime _ hp).2.trans hq.1⟩
    rw [Extra.cut,mem_filter,and_iff_right hr,
      parity_ok correct.1 (mem_filter.mp hr).2.2.1 ok,mask_test x hx,mem_singleton]
    exact ⟨fun h => congrArg q h,JRSeven.separated x hx _ hd⟩
  rw [Extra.cut,mem_filter,mem_singleton]
  exact iff_of_false (fun t => hr t.1) (fun t => hr (t.symm ▸ (JRSeven.points _ hd).2))

variable {i j : ℕ}
def patched (i : ℕ) :=
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
  JRSeven.row i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma changed : ∀ i ∈ range 175,
    JRSeven.ok.testBit i = true ∧ patched i = JRSeven.row i ∨
      patched i = Extra.R i := by
  have h : ∀ i ∈ range 175, JRSeven.ok.testBit i = true ∨
      i ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ) := by decide +kernel
  intro i hi
  by_cases m : i ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ)
  · exact .inr ((by decide +kernel : ∀ j ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ),
        patched j = Extra.R j) i m)
  refine .inl ⟨(h i hi).resolve_right m,?_⟩
  simp only [mem_insert,mem_singleton,not_or] at m
  have lt : i < 175 := mem_range.mp hi
  unfold patched
  split_ifs <;> first | rfl | omega

lemma match_row (hi : i ∈ range 175) : patched i = Extra.R i := by
  rcases changed i hi with ⟨ho,m⟩|m
  · exact m.trans (Extra.old_eq hi ho).symm
  exact m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma row_data : ((range 175).image Extra.rb).card = (range 175).card ∧
    ∀ i ∈ range 175, Extra.rb i < 2^171 := by decide +kernel

lemma distinct (hi : i ∈ range 175) (hj : j ∈ range 175) (eq : Extra.R i = Extra.R j) :
    i = j := by
  apply injOn_of_card_image_eq row_data.1 hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases h : x ∈ JRSeven.D
  · apply Bool.eq_iff_iff.mpr
    change Extra.hit x i ↔ Extra.hit x j
    have u : x ∈ Extra.R i ↔ x ∈ Extra.R j := eq ▸ Iff.rfl
    simpa only [Extra.mem,h,true_and] using u
  · have m : 2^171 ≤ (2:ℕ)^x := Nat.pow_le_pow_right (by decide) (by
      simpa [JRSeven.D] using h)
    rw [Nat.testBit_eq_false_of_lt ((row_data.2 i hi).trans_le m),
      Nat.testBit_eq_false_of_lt ((row_data.2 j hj).trans_le m)]



end
end OnePoint
