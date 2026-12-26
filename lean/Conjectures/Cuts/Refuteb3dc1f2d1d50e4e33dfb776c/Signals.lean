import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

def osGood (w : ℕ → ℝ) : Prop :=
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (∀ x ∈ otD, 0 ≤ w x) ∧ 3 ≤ (otD.filter fun x => 0 < w x).card

def osStrong (M : Finset (Finset ℕ)) : Prop :=
  ∀ C ∈ M, ∀ w v : ℕ → ℝ, osGood w → osGood v →
    (∀ U ∈ M.erase C, (ouLin U w)^2 = (ouLin U v)^2) → ∀ x ∈ otD, w x = v x

/- Both signals charge x, y and u. A fourth summand is allowed at y itself. -/
private def osAtom (x : ℕ) (a : ℝ) (i : ℕ) : ℝ := if i = x then a else 0

private def osSig (x y p u : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  osAtom x a i + osAtom y b i + osAtom p 2 i + osAtom u 2 i

private theorem osSigGood {x y p u : ℕ} (hx : x < 171) (hy : y < 171)
    (hu : u < 171) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : osGood (osSig x y p u a b) := by
  refine ⟨?_,?_⟩
  · intro i _
    unfold osSig osAtom
    split_ifs <;> linarith
  · have hcard : ({x,y,u} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy,hxu]),
        card_insert_of_notMem (by simp [hyu]),card_singleton]
    rw [← hcard]
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨?_,?_⟩
    · simp only [mem_insert,mem_singleton] at hi
      exact mem_range.mpr (by omega)
    · simp only [mem_insert,mem_singleton] at hi
      unfold osSig osAtom
      rcases hi with rfl|rfl|rfl <;> simp only [ite_true] <;> split_ifs <;> linarith

private theorem osLinAdd (C : Finset ℕ) (w v : ℕ → ℝ) :
    ouLin C (fun x => w x + v x) = ouLin C w + ouLin C v := by
  unfold ouLin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [add_comm]

private theorem osLinAtom (C : Finset ℕ) {x : ℕ} (hx : x < 171) (a : ℝ) :
    ouLin C (osAtom x a) = (if x ∈ C then -a else a) := by
  unfold ouLin
  rw [sum_eq_single_of_mem x (mem_range.mpr hx)]
  · simp [osAtom]
  · intro y _ hy
    simp [osAtom,hy]

private theorem osLinSig (C : Finset ℕ) {x y p u : ℕ}
    (hx : x < 171) (hy : y < 171) (hp : p < 171) (hu : u < 171) (a b : ℝ) :
    ouLin C (osSig x y p u a b) =
      (if x ∈ C then -a else a) + (if y ∈ C then -b else b) +
      (if p ∈ C then -2 else 2) + (if u ∈ C then -2 else 2) := by
  unfold osSig
  rw [osLinAdd,osLinAdd,osLinAdd,osLinAtom _ hx,osLinAtom _ hy,
    osLinAtom _ hp,osLinAtom _ hu]

/- Equality on x and y cancels the difference of the two readings.
If the row separates both pairs, the sum of the readings vanishes instead. -/
private theorem osNoHit (C : Finset ℕ) {x y p u : ℕ}
    (hx : x < 171) (hy : y < 171) (hp : p < 171) (hu : u < 171)
    (h : ¬ ((x ∈ C ↔ y ∉ C) ∧ (p ∈ C ↔ u ∈ C))) :
    (ouLin C (osSig x y p u 3 1))^2 = (ouLin C (osSig x y p u 1 3))^2 := by
  rw [osLinSig C hx hy hp hu,osLinSig C hx hy hp hu]
  split_ifs <;> norm_num <;> tauto

private theorem osTwice (M : Finset (Finset ℕ)) (hn : M.Nonempty) (hs : osStrong M)
    {x y p u : ℕ} (hx : x < 171) (hy : y < 171) (hp : p < 171) (hu : u < 171)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (P : Finset ℕ → Prop) [DecidablePred P]
    (hP : ∀ C, ((x ∈ C ↔ y ∉ C) ∧ (p ∈ C ↔ u ∈ C)) → P C) :
    2 ≤ (M.filter P).card := by
  by_contra! hlow
  have only : (M.filter P).card ≤ 1 := by omega
  obtain ⟨E,hE,hnone⟩ : ∃ E ∈ M, ∀ C ∈ M.erase E, ¬ P C := by
    by_cases h : (M.filter P).Nonempty
    · obtain ⟨E,hE⟩ := h
      refine ⟨E,(mem_filter.mp hE).1,fun C hC hc => ?_⟩
      exact (mem_erase.mp hC).1 (card_le_one.mp only C
        (mem_filter.mpr ⟨(mem_erase.mp hC).2,hc⟩) E hE)
    · obtain ⟨E,hE⟩ := hn
      exact ⟨E,hE,fun C hC hc => h ⟨C,mem_filter.mpr ⟨(mem_erase.mp hC).2,hc⟩⟩⟩
  have he := hs E hE (osSig x y p u 3 1) (osSig x y p u 1 3)
    (osSigGood hx hy hu hxy hxu hyu (by norm_num) (by norm_num))
    (osSigGood hx hy hu hxy hxu hyu (by norm_num) (by norm_num))
    (fun C hC => osNoHit C hx hy hp hu (fun h => hnone C hC (hP C h)))
    x (mem_range.mpr hx)
  simp only [osSig,osAtom,hxy,ite_true,hxu,ite_false] at he
  linarith

private theorem osDistinct4 {α : Type} [DecidableEq α] {x y z u : α}
    (hc : ({x,y,z,u} : Finset α).card = 4) : x ≠ z ∧ x ≠ u ∧ y ≠ u := by
  have h1 := card_insert_le x ({y,z,u} : Finset α)
  have h2 := card_insert_le y ({z,u} : Finset α)
  have h3 := card_insert_le z ({u} : Finset α)
  have h4 := card_singleton u
  have hnx : x ∉ ({y,z,u} : Finset α) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    omega
  have hny : y ∉ ({z,u} : Finset α) := by
    intro h
    have : ({y,z,u} : Finset α).card = ({z,u} : Finset α).card := by rw [insert_eq_of_mem h]
    omega
  simp only [mem_insert,mem_singleton,not_or] at hnx hny
  exact ⟨hnx.2.1, hnx.2.2, hny.2⟩

theorem osStrong_sep (M : Finset (Finset ℕ)) (hn : M.Nonempty) (hs : osStrong M) :
    otSep M := by
  intro x y z u hx hy hz hu h
  let _dec : (p : Prop) → Decidable p := Classical.propDecidable
  rcases h with ⟨rfl,hlt,hxy,hxu⟩|⟨hxy,_,hc⟩
  · refine osTwice M hn hs hx hy hy hu hxy hxu (ne_of_lt hlt) _ ?_
    intro C hh
    rw [ite_eq_left rfl]
    tauto
  · obtain ⟨hxz,hxu,hyu⟩ := osDistinct4 hc
    refine osTwice M hn hs hx hy hz hu (ne_of_lt hxy) hxu hyu _ ?_
    intro C hh
    rw [ite_eq_right hxz]
    exact hh

/- A positive common bisector for the three rows has total mass 338.
Put mass 165 at 73, mass 4 at 163 and unit mass elsewhere. -/
private def osMass (i : ℕ) : ℤ := if i = 73 then 165 else if i = 163 then 4 else 1

private def osCenter (i : ℕ) : ℝ := (osMass i : ℝ)

private def osBalance (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => osBalance j n + if (ouRM j).testBit n then -osMass n else osMass n

private theorem osBalance_sum (j n : ℕ) :
    osBalance j n =
      ∑ i ∈ range n, if (ouRM j).testBit i then -osMass i else osMass i := by
  induction n with
  | zero => simp [osBalance]
  | succ n ih => rw [osBalance,ih,sum_range_succ]

private theorem osLinCenter (j : ℕ) (hj : osBalance j 171 = 0) :
    ouLin (ouRow j) osCenter = 0 := by
  have h : (osBalance j 171 : ℝ) = 0 := by rw [hj,Int.cast_zero]
  rw [osBalance_sum,Int.cast_sum] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun i hi => ?_
  simp only [ouRow,mem_filter,hi,true_and,osCenter]
  split <;> simp

set_option maxRecDepth 8192 in
private theorem osCenter_zero (U : Finset ℕ) (hU : U ∈ osTri) : ouLin U osCenter = 0 := by
  simp only [osTri,mem_insert,mem_singleton] at hU
  rcases hU with rfl|rfl|rfl <;> exact osLinCenter _ (by decide +kernel)

private theorem osGood_pos (w : ℕ → ℝ) (hw : ∀ i ∈ otD, 0 < w i) : osGood w := by
  refine ⟨fun i hi => (hw i hi).le,?_⟩
  rw [filter_eq_self.mpr hw,otD,card_range]
  decide

private theorem osLinPerturb (U : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) :
    ouLin U (fun i => t * osCenter i + d i) = t * ouLin U osCenter + ouLin U d ∧
    ouLin U (fun i => t * osCenter i - d i) = t * ouLin U osCenter - ouLin U d := by
  unfold ouLin
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;> split <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem osStrong_full (G : Finset (Finset ℕ)) (r : Finset ℕ)
    (h : osStrong (insert r (otB ∪ G))) : osFull ((otB \ osTri) ∪ G) := by
  intro d hd
  let t := (∑ i ∈ otD, |d i|) + 1
  have hdom (i : ℕ) (hi : i ∈ otD) : |d i| < t * osCenter i := by
    have hlt : |d i| < t := lt_of_le_of_lt
      (single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg (d j)) hi)
      (lt_add_of_pos_right _ zero_lt_one)
    have ht := (abs_nonneg (d i)).trans hlt.le
    have hu : 1 ≤ osCenter i := by
      unfold osCenter osMass
      split_ifs <;> norm_num
    exact hlt.trans_le (le_mul_of_one_le_right ht hu)
  let w := fun i => t * osCenter i + d i
  let v := fun i => t * osCenter i - d i
  have hw : osGood w := osGood_pos w fun i hi => by
    dsimp only [w]
    linarith only [(abs_lt.mp (hdom i hi)).1]
  have hv : osGood v := osGood_pos v fun i hi => by
    dsimp only [v]
    linarith only [(abs_lt.mp (hdom i hi)).2]
  have he := h r (mem_insert_self _ _) w v hw hv
  have hread (U : Finset ℕ) (hU : U ∈ (insert r (otB ∪ G)).erase r) :
      (ouLin U w)^2 = (ouLin U v)^2 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hU
    have hg := (mem_insert.mp hmem).resolve_left hne
    obtain ⟨h1,h2⟩ := osLinPerturb U d t
    dsimp only [w,v]
    rw [h1,h2]
    by_cases hu : U ∈ osTri
    · rw [osCenter_zero U hu,mul_zero,zero_add,zero_sub,neg_sq]
    · have hd' : ouLin U d = 0 := hd _ (mem_union.mpr
        ((mem_union.mp hg).imp_left fun hb => mem_sdiff.mpr ⟨hb,hu⟩))
      rw [hd',add_zero,sub_zero]
  intro i hi
  have hi' := he hread i hi
  dsimp only [w,v] at hi'
  linarith only [hi']
