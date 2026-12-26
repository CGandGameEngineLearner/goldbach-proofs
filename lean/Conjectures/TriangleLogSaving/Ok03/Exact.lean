import Mathlib
import Conjectures.TriangleLogSaving.Ok03.Base
import Conjectures.TriangleLogSaving.Ok03.Sound
import Conjectures.TriangleLogSaving.Ok03.ExactDataO
import Conjectures.TriangleLogSaving.Ok03.ExactDataA
import Conjectures.TriangleLogSaving.Ok03.ExactRankO
import Conjectures.TriangleLogSaving.Ok03.ExactRankA
import Conjectures.TriangleLogSaving.Ok03.ExactCheck1
import Conjectures.TriangleLogSaving.Ok03.ExactCheck2
import Conjectures.TriangleLogSaving.Ok03.ExactCheck3

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Exact

open Conjectures.TriangleLogSaving.Ok03.Base
open Conjectures.TriangleLogSaving.Ok03.Sound
open Conjectures.TriangleLogSaving.Ok03.ExactDataO
open Conjectures.TriangleLogSaving.Ok03.ExactDataA
open Conjectures.TriangleLogSaving.Ok03.ExactRankO
open Conjectures.TriangleLogSaving.Ok03.ExactRankA
open Conjectures.TriangleLogSaving.Ok03.ExactCheck1
open Conjectures.TriangleLogSaving.Ok03.ExactCheck2
open Conjectures.TriangleLogSaving.Ok03.ExactCheck3

-- Section 1: Problem definitions (matching Conjectures.TriangleLogSaving.Ok03 verbatim)
set_option maxHeartbeats 8000000 in
def D : Finset Nat := Finset.range 171
set_option maxHeartbeats 8000000 in
def N : Finset Nat := Finset.range 176
set_option maxHeartbeats 8000000 in
def L : Finset Nat := {30, 37, 47, 103, 121, 173}
set_option maxHeartbeats 8000000 in
def G : Finset Nat := insert 175 L

noncomputable def rFn (i : Nat) : Finset Nat :=
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  D.filter fun x => ∃ j ∈ Finset.range 6, (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = i + 1

noncomputable def linFn (U : Finset Nat) (w : Nat → ℝ) : ℝ :=
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  ∑ i ∈ D, if i ∈ U then -w i else w i

noncomputable def srcFn (i : Nat) : Finset Nat := if i = 175 then (∅ : Finset Nat) else rFn i

noncomputable def rowFn (f : Nat → Finset Nat) (i : Nat) : Finset Nat :=
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  srcFn i ∪ (if i ∈ G then f i else ∅)

set_option maxHeartbeats 8000000 in
def origFn (i : Nat) : Finset Nat :=
  if i = 30 then ({10, 78, 170} : Finset Nat) else
  if i = 37 then ({45, 61, 95} : Finset Nat) else
  if i = 47 then ({96, 112, 124} : Finset Nat) else
  if i = 103 then ({7, 9, 77} : Finset Nat) else
  if i = 121 then ({39, 51, 79} : Finset Nat) else
  if i = 173 then ({34, 44, 67} : Finset Nat) else
  if i = 175 then ({40, 105, 154} : Finset Nat) else
  ∅

set_option maxHeartbeats 8000000 in
def altFn (i : Nat) : Finset Nat :=
  origFn (if i = 103 then 121 else if i = 121 then 103 else i)

noncomputable def dropsFn (f : Nat → Finset Nat) (k : Nat) : Finset (Finset Nat) :=
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (N.powersetCard k).filter fun E => ∃ d : Nat → ℝ, (∃ x ∈ D, d x ≠ 0) ∧
    ∀ i ∈ N \ E, linFn (rowFn f i) d = 0


set_option maxHeartbeats 8000000 in
lemma mem_rowFn_union (f : Nat → Finset Nat) (i x : Nat) :
    x ∈ rowFn f i ↔ x ∈ srcFn i ∨ x ∈ (if i ∈ G then f i else ∅) := by
  unfold rowFn
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  rw [Finset.mem_union]
  by_cases hiG : i ∈ G <;> simp [hiG]

set_option maxHeartbeats 8000000 in
lemma mem_sdiff_cls (A B : Finset Nat) (x : Nat) :
    (open scoped Classical in letI _dec : (p : Prop) → Decidable p := Classical.propDecidable; x ∈ A \ B) ↔
    x ∈ A ∧ x ∉ B := by
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  exact Finset.mem_sdiff

-- Section 2: Tape decoding and column-major incidence lists
set_option maxHeartbeats 8000000 in
lemma pack48_div_mod (cs : List Nat) (hcs : ∀ c ∈ cs, c < 2 ^ 48) (x : Nat) (hx : x < cs.length) :
    (pack48 cs / 2 ^ (48 * x)) % 2 ^ 48 = cs.getD x 0 := by
  induction cs generalizing x with
  | nil => simp at hx
  | cons c cs ih =>
    have hc : c < 2 ^ 48 := hcs c List.mem_cons_self
    cases x with
    | zero =>
      simp only [pack48, mul_zero, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    | succ x =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hx
      simp only [pack48, List.getD_cons_succ]
      have hpow : 2 ^ (48 * (x + 1)) = 2 ^ 48 * 2 ^ (48 * x) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (c + 2 ^ 48 * pack48 cs) / 2 ^ 48 = pack48 cs := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
      rw [hdiv]
      exact ih (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) x hx

set_option maxHeartbeats 8000000 in
lemma tapeVal_byte (x j : Nat) (hx : x < 171) (hj : j < 6) :
    (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = ((chunkList.getD x 0) >>> (8 * j)) &&& 255 := by
  have h255 : ∀ n : Nat, n &&& 255 = n % 256 := fun n => by
    have : (255 : Nat) = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [h255, Nat.shiftRight_eq_div_pow]
  have hcs : ∀ c ∈ chunkList, c < 2 ^ 48 := fun c hc => by
    exact Nat.blt_eq.mp (List.all_eq_true.mp chunkList_lt_ok c hc)
  have hch := pack48_div_mod chunkList hcs x (by rw [chunkList_len]; exact hx)
  rw [← tapeVal_eq_pack48] at hch
  rw [← hch]
  have hpow : 2 ^ (8 * (6 * x + j)) = 2 ^ (48 * x) * 2 ^ (8 * j) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul]
  set q := tapeVal / 2 ^ (48 * x)
  have hsplit : q = q % 2 ^ 48 + 2 ^ 48 * (q / 2 ^ 48) := (Nat.mod_add_div q (2 ^ 48)).symm
  have hrem : 2 ^ 48 = 2 ^ (8 * j) * (256 * 2 ^ (40 - 8 * j)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← pow_add, ← pow_add]; congr 1; omega
  have hq : q = q % 2 ^ 48 + 2 ^ (8 * j) * (256 * (2 ^ (40 - 8 * j) * (q / 2 ^ 48))) := by
    calc q = q % 2 ^ 48 + 2 ^ 48 * (q / 2 ^ 48) := hsplit
      _ = q % 2 ^ 48 + 2 ^ (8 * j) * (256 * 2 ^ (40 - 8 * j)) * (q / 2 ^ 48) := by rw [hrem]
      _ = q % 2 ^ 48 + 2 ^ (8 * j) * (256 * (2 ^ (40 - 8 * j) * (q / 2 ^ 48))) := by ring
  conv_lhs => rw [hq]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

set_option maxHeartbeats 8000000 in
lemma addIfNew_mem (a i : Nat) (l : List Nat) :
    i ∈ addIfNew a l ↔ i = a ∨ i ∈ l := by
  unfold addIfNew
  by_cases h : l.contains a = true
  · simp only [h, ↓reduceIte]
    have ha : a ∈ l := List.contains_iff_mem.mp h
    constructor
    · intro hi; exact Or.inr hi
    · rintro (rfl | hi); exact ha; exact hi
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

set_option maxHeartbeats 8000000 in
lemma addIfNew_nodup (a : Nat) (l : List Nat) (hnd : l.Nodup) : (addIfNew a l).Nodup := by
  unfold addIfNew
  by_cases h : l.contains a = true
  · simp only [h, ↓reduceIte]; exact hnd
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
    exact ⟨fun ha => h (List.contains_iff_mem.mpr ha), hnd⟩

set_option maxHeartbeats 8000000 in
lemma foldl_addIfNew_nodup (l acc : List Nat) (hnd : acc.Nodup) :
    (l.foldl (fun a i => addIfNew i a) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hnd
  | cons x xs ih => exact ih _ (addIfNew_nodup x acc hnd)

set_option maxHeartbeats 8000000 in
lemma foldl_addIfNew_mem (l acc : List Nat) (i : Nat) :
    i ∈ l.foldl (fun a k => addIfNew k a) acc ↔ i ∈ acc ∨ i ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, addIfNew_mem, List.mem_cons]
    tauto

set_option maxHeartbeats 8000000 in
lemma chunkNegsAux_spec (ch : Nat) : ∀ (k : Nat) (acc : List Nat),
    (acc.Nodup → (chunkNegsAux ch k acc).Nodup) ∧
    (∀ i, i ∈ chunkNegsAux ch k acc ↔
      i ∈ acc ∨ ∃ j < k, let b := (ch >>> (8 * j)) &&& 255; 1 ≤ b ∧ b ≤ 175 ∧ i = b - 1) := by
  intro k
  induction k with
  | zero =>
    intro acc
    exact ⟨id, fun i => by simp [chunkNegsAux]⟩
  | succ k ih =>
    intro acc
    set b := (ch >>> (8 * k)) &&& 255
    set acc' := if Nat.ble 1 b && Nat.ble b 175 then addIfNew (b - 1) acc else acc
    have hnd' : acc.Nodup → acc'.Nodup := by
      intro hnd
      dsimp only [acc']
      split_ifs
      · exact addIfNew_nodup _ _ hnd
      · exact hnd
    have hmem' : ∀ i, i ∈ acc' ↔ i ∈ acc ∨ (1 ≤ b ∧ b ≤ 175 ∧ i = b - 1) := by
      intro i
      dsimp only [acc']
      by_cases hb : (Nat.ble 1 b && Nat.ble b 175) = true
      · simp only [hb, ↓reduceIte, addIfNew_mem]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hb
        tauto
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hnb : ¬ (1 ≤ b ∧ b ≤ 175) := by
          intro h; apply hb; simp [Bool.and_eq_true, Nat.ble_eq, h.1, h.2]
        tauto
    obtain ⟨ihnd, ihmem⟩ := ih acc'
    refine ⟨fun h => ihnd (hnd' h), fun i => ?_⟩
    rw [chunkNegsAux]
    change i ∈ chunkNegsAux ch k acc' ↔ _
    rw [ihmem i, hmem' i]
    constructor
    · rintro ((hi | hbk) | ⟨j, hj, hbj⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hbk⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hbj⟩
    · rintro (hi | ⟨j, hj, hbj⟩)
      · exact Or.inl (Or.inl hi)
      · by_cases hjk : j = k
        · subst hjk; exact Or.inl (Or.inr hbj)
        · exact Or.inr ⟨j, by omega, hbj⟩

set_option maxHeartbeats 8000000 in
lemma extraRows_eq_spec (isAlt : Bool) (x : Nat) (hx : x < 171) :
    (if isAlt then extraRowsAlt x else extraRowsOrig x) = extraRowSpec isAlt x := by
  cases isAlt
  · exact beq_iff_eq.mp (List.all_eq_true.mp extraOrig_eq_check x (List.mem_range.mpr hx))
  · exact beq_iff_eq.mp (List.all_eq_true.mp extraAlt_eq_check x (List.mem_range.mpr hx))

set_option maxHeartbeats 8000000 in
lemma extraRows_mem_iff (isAlt : Bool) (i x : Nat) (hx : x < 171) :
    i ∈ (if isAlt then extraRowsAlt x else extraRowsOrig x) ↔
    x ∈ (if i ∈ G then (if isAlt then altFn else origFn) i else ∅) := by
  rw [extraRows_eq_spec isAlt x hx]
  have hL : i ∈ extraRowSpec isAlt x ↔
      (i = (if isAlt then 121 else 103) ∧ (x = 7 ∨ x = 9 ∨ x = 77)) ∨
      (i = 30 ∧ (x = 10 ∨ x = 78 ∨ x = 170)) ∨
      (i = 173 ∧ (x = 34 ∨ x = 44 ∨ x = 67)) ∨
      (i = (if isAlt then 103 else 121) ∧ (x = 39 ∨ x = 51 ∨ x = 79)) ∨
      (i = 175 ∧ (x = 40 ∨ x = 105 ∨ x = 154)) ∨
      (i = 37 ∧ (x = 45 ∨ x = 61 ∨ x = 95)) ∨
      (i = 47 ∧ (x = 96 ∨ x = 112 ∨ x = 124)) := by
    unfold extraRowSpec
    by_cases h1 : (x == 7 || x == 9 || x == 77) = true
    · rw [if_pos h1]; simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h1]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
    by_cases h2 : (x == 10 || x == 78 || x == 170) = true
    · rw [if_pos h2]; simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h2]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2
    by_cases h3 : (x == 34 || x == 44 || x == 67) = true
    · rw [if_pos h3]; simp only [Bool.or_eq_true, beq_iff_eq] at h3
      rcases h3 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h3]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
    by_cases h4 : (x == 39 || x == 51 || x == 79) = true
    · rw [if_pos h4]; simp only [Bool.or_eq_true, beq_iff_eq] at h4
      rcases h4 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h4]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h4
    by_cases h5 : (x == 40 || x == 105 || x == 154) = true
    · rw [if_pos h5]; simp only [Bool.or_eq_true, beq_iff_eq] at h5
      rcases h5 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h5]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h5
    by_cases h6 : (x == 45 || x == 61 || x == 95) = true
    · rw [if_pos h6]; simp only [Bool.or_eq_true, beq_iff_eq] at h6
      rcases h6 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h6]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h6
    by_cases h7 : (x == 96 || x == 112 || x == 124) = true
    · rw [if_pos h7]; simp only [Bool.or_eq_true, beq_iff_eq] at h7
      rcases h7 with (rfl | rfl) | rfl <;> simp
    rw [if_neg h7]; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h7
    simp [h1.1.1, h1.1.2, h1.2, h2.1.1, h2.1.2, h2.2, h3.1.1, h3.1.2, h3.2,
          h4.1.1, h4.1.2, h4.2, h5.1.1, h5.1.2, h5.2, h6.1.1, h6.1.2, h6.2,
          h7.1.1, h7.1.2, h7.2]
  rw [hL]
  by_cases h30 : i = 30; · subst h30; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h37 : i = 37; · subst h37; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h47 : i = 47; · subst h47; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h103 : i = 103; · subst h103; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h121 : i = 121; · subst h121; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h173 : i = 173; · subst h173; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  by_cases h175 : i = 175; · subst h175; cases isAlt <;> simp [G, L, origFn, altFn, or_assoc]
  have hnot : i ∉ G := by simp [G, L, h30, h37, h47, h103, h121, h173, h175]
  cases isAlt <;> simp [hnot, h30, h37, h47, h103, h121, h173, h175]

set_option maxHeartbeats 8000000 in
lemma colNegsOf_nodup (isAlt : Bool) (x ch : Nat) : (colNegsOf isAlt x ch).Nodup := by
  unfold colNegsOf
  exact foldl_addIfNew_nodup _ _ ((chunkNegsAux_spec ch 6 []).1 List.nodup_nil)

set_option maxHeartbeats 8000000 in
lemma colNegsOf_lt (isAlt : Bool) (x ch i : Nat) (hx : x < 171) (hi : i ∈ colNegsOf isAlt x ch) : i < 176 := by
  unfold colNegsOf at hi
  rw [foldl_addIfNew_mem, (chunkNegsAux_spec ch 6 []).2] at hi
  rcases hi with (h0 | ⟨_, _, h1, h2, rfl⟩) | hext
  · cases h0
  · omega
  · have := (extraRows_mem_iff isAlt i x hx).mp hext
    by_cases hG : i ∈ G
    · simp only [G, L, Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp [hG] at this

set_option maxHeartbeats 8000000 in
lemma colNegsOf_mem_iff (isAlt : Bool) (i x : Nat) (hi : i < 176) (hx : x < 171) :
    i ∈ colNegsOf isAlt x (chunkList.getD x 0) ↔ x ∈ rowFn (if isAlt then altFn else origFn) i := by
  unfold colNegsOf
  rw [foldl_addIfNew_mem, (chunkNegsAux_spec (chunkList.getD x 0) 6 []).2]
  simp only [List.not_mem_nil, false_or]
  have hr : (∃ j < 6, let b := (chunkList.getD x 0 >>> (8 * j)) &&& 255; 1 ≤ b ∧ b ≤ 175 ∧ i = b - 1) ↔
      x ∈ srcFn i := by
    unfold srcFn rFn D
    by_cases h175 : i = 175
    · subst h175; simp; intro j _ h1 h2; omega
    · simp only [h175, ↓reduceIte, Finset.mem_filter, Finset.mem_range, hx, true_and]
      constructor
      · rintro ⟨j, hj, h1, h2, rfl⟩
        refine ⟨j, hj, ?_⟩
        rw [tapeVal_byte x j hx hj]
        omega
      · rintro ⟨j, hj, hbyte⟩
        rw [tapeVal_byte x j hx hj] at hbyte
        refine ⟨j, hj, ?_, ?_, ?_⟩ <;> omega
  have hadd := extraRows_mem_iff isAlt i x hx
  rw [mem_rowFn_union, hr, hadd]

set_option maxHeartbeats 8000000 in
def aInt (isAlt : Bool) (i x : Nat) : Int :=
  if i ∈ colNegsOf isAlt x (chunkList.getD x 0) then -1 else 1

set_option maxHeartbeats 8000000 in
def hInt (isAlt : Bool) (r c : Nat) : Int :=
  if isAlt then (haPos r c : Int) - (haNeg r c : Int)
  else (hoPos r c : Int) - (hoNeg r c : Int)

-- Section 3: Exact H * A = 0 over Z via column-sparse subtraction
set_option maxHeartbeats 8000000 in
lemma sumHAll_spec (isAlt : Bool) (r : Nat) : ∀ (n pAcc nAcc : Nat),
    ((sumHAll isAlt r n pAcc nAcc).1 : Int) - ((sumHAll isAlt r n pAcc nAcc).2 : Int) =
    (pAcc : Int) - (nAcc : Int) + ∑ i ∈ Finset.range n, hInt isAlt r i := by
  intro n
  induction n with
  | zero => intro pAcc nAcc; simp [sumHAll]
  | succ n ih =>
    intro pAcc nAcc
    rw [sumHAll, ih, Finset.sum_range_succ]
    unfold hInt
    cases isAlt <;> simp <;> ring

set_option maxHeartbeats 8000000 in
lemma subNegRows_spec (isAlt : Bool) (r : Nat) : ∀ (l : List Nat) (pAcc nAcc : Nat),
    ((subNegRows isAlt r l pAcc nAcc).1 : Int) - ((subNegRows isAlt r l pAcc nAcc).2 : Int) =
    (pAcc : Int) - (nAcc : Int) - 2 * (l.map (hInt isAlt r)).sum := by
  intro l
  induction l with
  | nil => intro pAcc nAcc; simp [subNegRows]
  | cons i rest ih =>
    intro pAcc nAcc
    rw [subNegRows, ih, List.map_cons, List.sum_cons]
    unfold hInt
    cases isAlt <;> simp <;> ring

set_option maxHeartbeats 8000000 in
lemma checkHACols_spec (isAlt : Bool) (r pTot nTot : Nat) : ∀ (k : Nat) (l : List Nat),
    checkHACols isAlt r pTot nTot k l = true →
    ∀ j < l.length,
      let res := subNegRows isAlt r (colNegsOf isAlt (k + j) (l.getD j 0)) pTot nTot
      res.1 = res.2 := by
  intro k l
  induction l generalizing k with
  | nil => intro _ j hj; simp at hj
  | cons ch rest ih =>
    intro h j hj
    rw [checkHACols] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h1 := ih (k + 1) h.2 j (by simpa using hj)
      have heq : k + 1 + j = k + (j + 1) := by omega
      simpa [heq] using h1

set_option maxHeartbeats 8000000 in
lemma list_map_sum_eq_finset_sum_range {f : Nat → Int} {l : List Nat}
    (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < 176) :
    (l.map f).sum = ∑ i ∈ Finset.range 176, if i ∈ l then f i else 0 := by
  have h1 : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    rw [← List.sum_toFinset f hnd]
  rw [h1]
  have hsub : l.toFinset ⊆ Finset.range 176 := by
    intro i hi
    rw [Finset.mem_range]
    exact hlt i (List.mem_toFinset.mp hi)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [List.mem_toFinset.mp hi]
  · intro i _ hni
    have : i ∉ l := fun hm => hni (List.mem_toFinset.mpr hm)
    simp [this]

set_option maxHeartbeats 8000000 in
lemma HA_eq_zero_int (isAlt : Bool) (r : Nat) (hr : r < 5) (x : Nat) (hx : x < 171) :
    ∑ i ∈ Finset.range 176, hInt isAlt r i * aInt isAlt i x = 0 := by
  have hok : checkHAFast isAlt = true := by cases isAlt <;> [exact haOrig_ok; exact haAlt_ok]
  have h1 := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  set tot := sumHAll isAlt r 176 0 0
  have hcol := checkHACols_spec isAlt r tot.1 tot.2 0 chunkList h1 x (by rw [chunkList_len]; exact hx)
  rw [zero_add] at hcol
  set rs := colNegsOf isAlt x (chunkList.getD x 0)
  have hdiff : ((subNegRows isAlt r rs tot.1 tot.2).1 : Int) -
      ((subNegRows isAlt r rs tot.1 tot.2).2 : Int) = 0 := by
    rw [hcol, sub_self]
  rw [subNegRows_spec, sumHAll_spec] at hdiff
  simp only [Nat.cast_zero, sub_self, zero_add] at hdiff
  rw [list_map_sum_eq_finset_sum_range (colNegsOf_nodup isAlt x _) (fun i hi => colNegsOf_lt isAlt x _ i hx hi)] at hdiff
  have hcomb : ∑ i ∈ Finset.range 176, hInt isAlt r i * aInt isAlt i x =
      (∑ i ∈ Finset.range 176, hInt isAlt r i) -
      2 * (∑ i ∈ Finset.range 176, if i ∈ rs then hInt isAlt r i else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold aInt
    change hInt isAlt r i * (if i ∈ rs then -1 else 1) = _
    split_ifs <;> ring
  rw [hcomb, hdiff]

-- Section 4: Full column rank 171 via 5-bit SIMD mod-3 left inverse
set_option maxHeartbeats 8000000 in
def lane5 (v a : Nat) : Nat := (v >>> (5 * a)) &&& 31

set_option maxHeartbeats 8000000 in
lemma lane5_eq_div_mod (v a : Nat) : lane5 v a = (v / 32 ^ a) % 32 := by
  unfold lane5
  have h31 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h32 : (32 : Nat) ^ a = 2 ^ (5 * a) := by
    rw [show (32 : Nat) = 2 ^ 5 from rfl, ← pow_mul]
  rw [h31, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, h32]

set_option maxHeartbeats 8000000 in
lemma lane5_lt (v a : Nat) : lane5 v a < 32 := by
  rw [lane5_eq_div_mod]; exact Nat.mod_lt _ (by omega)

set_option maxHeartbeats 8000000 in
lemma lane5_lt_of_okLane4 {v : Nat} (hv : okLane4 v = true) (a : Nat) : lane5 v a < 4 := by
  unfold okLane4 at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hv
  rcases hv with ⟨hlim, hand⟩
  have hlim' : v < 32 ^ 171 := by
    have : lim5 = 32 ^ 171 := by
      unfold lim5; rw [Nat.shiftLeft_eq, one_mul, show (32 : Nat) = 2 ^ 5 from rfl, ← pow_mul]
    rwa [← this]
  by_cases ha : a < 171
  · have hm := List.all_eq_true.mp mask5Hi3_bits a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true] at hm
    have htb : ∀ k, Nat.testBit mask5Hi3 k = true → Nat.testBit v k = false := fun k hk => by
      have h0 : Nat.testBit (v &&& mask5Hi3) k = false := by rw [hand]; exact Nat.zero_testBit k
      rw [Nat.testBit_and, hk, Bool.and_true] at h0; exact h0
    have hb2 := htb (5 * a + 2) hm.1.1
    have hb3 := htb (5 * a + 3) hm.1.2
    have hb4 := htb (5 * a + 4) hm.2
    have hlt32 := lane5_lt v a
    have hl2 : (lane5 v a / 4) % 2 = 0 := by
      have := Nat.testBit_and (x := v >>> (5 * a)) (y := 31) (i := 2)
      rw [Nat.testBit_shiftRight, hb2, Bool.false_and] at this
      change Nat.testBit (lane5 v a) 2 = false at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
      have h1 : (lane5 v a / 4) &&& 1 = (lane5 v a / 4) % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa [h1] using this
    have hl3 : (lane5 v a / 8) % 2 = 0 := by
      have := Nat.testBit_and (x := v >>> (5 * a)) (y := 31) (i := 3)
      rw [Nat.testBit_shiftRight, hb3, Bool.false_and] at this
      change Nat.testBit (lane5 v a) 3 = false at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
      have h1 : (lane5 v a / 8) &&& 1 = (lane5 v a / 8) % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa [h1] using this
    have hl4 : (lane5 v a / 16) % 2 = 0 := by
      have := Nat.testBit_and (x := v >>> (5 * a)) (y := 31) (i := 4)
      rw [Nat.testBit_shiftRight, hb4, Bool.false_and] at this
      change Nat.testBit (lane5 v a) 4 = false at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
      have h1 : (lane5 v a / 16) &&& 1 = (lane5 v a / 16) % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa [h1] using this
    omega
  · rw [lane5_eq_div_mod]
    have hge : 32 ^ 171 ≤ 32 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlim' hge)]
    omega

set_option maxHeartbeats 8000000 in
lemma lane5_lt_of_okLane8 {v : Nat} (hv : okLane8 v = true) (a : Nat) : lane5 v a < 8 := by
  unfold okLane8 at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hv
  rcases hv with ⟨hlim, hand⟩
  have hlim' : v < 32 ^ 171 := by
    have : lim5 = 32 ^ 171 := by
      unfold lim5; rw [Nat.shiftLeft_eq, one_mul, show (32 : Nat) = 2 ^ 5 from rfl, ← pow_mul]
    rwa [← this]
  by_cases ha : a < 171
  · have hm := List.all_eq_true.mp mask5Hi2_bits a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true] at hm
    have htb : ∀ k, Nat.testBit mask5Hi2 k = true → Nat.testBit v k = false := fun k hk => by
      have h0 : Nat.testBit (v &&& mask5Hi2) k = false := by rw [hand]; exact Nat.zero_testBit k
      rw [Nat.testBit_and, hk, Bool.and_true] at h0; exact h0
    have hb3 := htb (5 * a + 3) hm.1
    have hb4 := htb (5 * a + 4) hm.2
    have hlt32 := lane5_lt v a
    have hl3 : (lane5 v a / 8) % 2 = 0 := by
      have := Nat.testBit_and (x := v >>> (5 * a)) (y := 31) (i := 3)
      rw [Nat.testBit_shiftRight, hb3, Bool.false_and] at this
      change Nat.testBit (lane5 v a) 3 = false at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
      have h1 : (lane5 v a / 8) &&& 1 = (lane5 v a / 8) % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa [h1] using this
    have hl4 : (lane5 v a / 16) % 2 = 0 := by
      have := Nat.testBit_and (x := v >>> (5 * a)) (y := 31) (i := 4)
      rw [Nat.testBit_shiftRight, hb4, Bool.false_and] at this
      change Nat.testBit (lane5 v a) 4 = false at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
      have h1 : (lane5 v a / 16) &&& 1 = (lane5 v a / 16) % 2 := by
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa [h1] using this
    omega
  · rw [lane5_eq_div_mod]
    have hge : 32 ^ 171 ≤ 32 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlim' hge)]
    omega

set_option maxHeartbeats 8000000 in
lemma div_pow32_add (x y : Nat) : ∀ n,
    (∀ b < n, lane5 x b + lane5 y b < 32) →
    (x + y) / 32 ^ n = x / 32 ^ n + y / 32 ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hn := ih (fun b hb => h b (Nat.lt_succ_of_lt hb))
    have hlast := h n (Nat.lt_succ_self n)
    rw [lane5_eq_div_mod, lane5_eq_div_mod] at hlast
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hn]
    omega

set_option maxHeartbeats 8000000 in
lemma lane5_add {x y : Nat} (h : ∀ b, lane5 x b + lane5 y b < 32) (a : Nat) :
    lane5 (x + y) a = lane5 x a + lane5 y a := by
  rw [lane5_eq_div_mod, div_pow32_add x y a (fun b _ => h b)]
  have ha := h a
  rw [lane5_eq_div_mod, lane5_eq_div_mod] at ha ⊢
  omega

set_option maxHeartbeats 8000000 in
lemma lane5_mul3 {q : Nat} (hq : ∀ b, lane5 q b < 8) (a : Nat) :
    lane5 (3 * q) a = 3 * lane5 q a := by
  have h2 : ∀ b, lane5 (q + q) b = lane5 q b + lane5 q b := fun b =>
    lane5_add (fun c => by have := hq c; omega) b
  have h3 : 3 * q = q + (q + q) := by omega
  rw [h3, lane5_add (fun c => by rw [h2 c]; have := hq c; omega) a, h2 a]
  omega

set_option maxHeartbeats 8000000 in
lemma lane5_one_shl (x a : Nat) :
    lane5 (1 <<< (5 * x)) a = if a = x then 1 else 0 := by
  rw [lane5_eq_div_mod, Nat.shiftLeft_eq, one_mul,
      show (2 : Nat) ^ (5 * x) = 32 ^ x from by rw [show (32 : Nat) = 2 ^ 5 from rfl, ← pow_mul]]
  by_cases hax : a = x
  · subst hax
    rw [Nat.div_self (by positivity)]
    simp
  · simp only [hax, ↓reduceIte]
    by_cases hlt : a < x
    · have hpow : 32 ^ x = 32 ^ a * (32 * 32 ^ (x - a - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]
    · have hgt : 32 ^ x < 32 ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hgt]

set_option maxHeartbeats 8000000 in
lemma checkSumChunks_spec : ∀ (acc : Nat) (ms rs qs : List Nat),
    (∀ b, lane5 acc b < 4) →
    (∀ m ∈ ms, ∀ b, lane5 m b < 4) →
    ms.length = 9 * rs.length →
    checkSumChunks acc ms rs qs = true →
    rs.length > 0 →
    (∀ b, lane5 (rs.getD (rs.length - 1) 0) b < 4) ∧
    (∀ a, (lane5 (rs.getD (rs.length - 1) 0) a : ZMod 3) =
      (lane5 acc a : ZMod 3) + (ms.map (fun m => (lane5 m a : ZMod 3))).sum) := by
  intro acc ms rs
  induction rs generalizing acc ms with
  | nil => intro qs _ _ _ _ hpos; simp at hpos
  | cons r rs ih =>
    intro qs hacc hms hlen hchk _
    cases qs with
    | nil => cases ms <;> simp [checkSumChunks] at hchk
    | cons q qs =>
      rcases ms with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, ms'⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp [checkSumChunks] at hchk)
      rcases hchk with ⟨⟨⟨hr4, hq8⟩, heq⟩, hrest⟩
      have hrL := lane5_lt_of_okLane4 hr4
      have hqL := lane5_lt_of_okLane8 hq8
      have hmL : ∀ i ∈ [m0, m1, m2, m3, m4, m5, m6, m7, m8], ∀ b, lane5 i b < 4 := fun i hi =>
        hms i (by simp only [List.mem_cons] at hi ⊢; tauto)
      have hm0 := hmL m0 (by simp); have hm1 := hmL m1 (by simp); have hm2 := hmL m2 (by simp)
      have hm3 := hmL m3 (by simp); have hm4 := hmL m4 (by simp); have hm5 := hmL m5 (by simp)
      have hm6 := hmL m6 (by simp); have hm7 := hmL m7 (by simp); have hm8 := hmL m8 (by simp)
      have hstep : ∀ a, (lane5 r a : ZMod 3) = (lane5 acc a : ZMod 3) +
          ((lane5 m0 a : ZMod 3) + (lane5 m1 a : ZMod 3) + (lane5 m2 a : ZMod 3) +
           (lane5 m3 a : ZMod 3) + (lane5 m4 a : ZMod 3) + (lane5 m5 a : ZMod 3) +
           (lane5 m6 a : ZMod 3) + (lane5 m7 a : ZMod 3) + (lane5 m8 a : ZMod 3)) := by
        intro a
        have hL := congrArg (fun v => lane5 v a) heq
        have hsumL : lane5 (acc + m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8) a =
            lane5 acc a + lane5 m0 a + lane5 m1 a + lane5 m2 a + lane5 m3 a +
            lane5 m4 a + lane5 m5 a + lane5 m6 a + lane5 m7 a + lane5 m8 a := by
          have l1 : ∀ b, lane5 (acc + m0) b = lane5 acc b + lane5 m0 b := fun b =>
            lane5_add (fun c => by have := hacc c; have := hm0 c; omega) b
          have l2 : ∀ b, lane5 (acc + m0 + m1) b = lane5 acc b + lane5 m0 b + lane5 m1 b := fun b => by
            rw [lane5_add (fun c => by rw [l1 c]; have := hacc c; have := hm0 c; have := hm1 c; omega) b, l1 b]
          have l3 : ∀ b, lane5 (acc + m0 + m1 + m2) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b := fun b => by
            rw [lane5_add (fun c => by rw [l2 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; omega) b, l2 b]
          have l4 : ∀ b, lane5 (acc + m0 + m1 + m2 + m3) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b + lane5 m3 b := fun b => by
            rw [lane5_add (fun c => by rw [l3 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; omega) b, l3 b]
          have l5 : ∀ b, lane5 (acc + m0 + m1 + m2 + m3 + m4) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b + lane5 m3 b + lane5 m4 b := fun b => by
            rw [lane5_add (fun c => by rw [l4 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; have := hm4 c; omega) b, l4 b]
          have l6 : ∀ b, lane5 (acc + m0 + m1 + m2 + m3 + m4 + m5) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b + lane5 m3 b + lane5 m4 b + lane5 m5 b := fun b => by
            rw [lane5_add (fun c => by rw [l5 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; have := hm4 c; have := hm5 c; omega) b, l5 b]
          have l7 : ∀ b, lane5 (acc + m0 + m1 + m2 + m3 + m4 + m5 + m6) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b + lane5 m3 b + lane5 m4 b + lane5 m5 b + lane5 m6 b := fun b => by
            rw [lane5_add (fun c => by rw [l6 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; have := hm4 c; have := hm5 c; have := hm6 c; omega) b, l6 b]
          have l8 : ∀ b, lane5 (acc + m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7) b = lane5 acc b + lane5 m0 b + lane5 m1 b + lane5 m2 b + lane5 m3 b + lane5 m4 b + lane5 m5 b + lane5 m6 b + lane5 m7 b := fun b => by
            rw [lane5_add (fun c => by rw [l7 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; have := hm4 c; have := hm5 c; have := hm6 c; have := hm7 c; omega) b, l7 b]
          rw [lane5_add (fun c => by rw [l8 c]; have := hacc c; have := hm0 c; have := hm1 c; have := hm2 c; have := hm3 c; have := hm4 c; have := hm5 c; have := hm6 c; have := hm7 c; have := hm8 c; omega) a, l8 a]
        have hsumR : lane5 (r + 3 * q) a = lane5 r a + 3 * lane5 q a := by
          rw [lane5_add (fun c => by rw [lane5_mul3 hqL c]; have := hrL c; have := hqL c; omega) a, lane5_mul3 hqL a]
        rw [hsumL, hsumR] at hL
        have hZ : ((lane5 r a + 3 * lane5 q a : Nat) : ZMod 3) =
            ((lane5 acc a + lane5 m0 a + lane5 m1 a + lane5 m2 a + lane5 m3 a +
              lane5 m4 a + lane5 m5 a + lane5 m6 a + lane5 m7 a + lane5 m8 a : Nat) : ZMod 3) :=
          congrArg (Nat.cast : Nat → ZMod 3) hL.symm
        push_cast at hZ
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul, add_zero] at hZ
        simpa only [add_assoc] using hZ
      cases rs with
      | nil =>
        cases ms' with
        | cons _ _ => simp at hlen
        | nil =>
          refine ⟨by simpa using hrL, fun a => ?_⟩
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getD_cons_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hstep a]; ring
      | cons r' rs' =>
        have hms' : ∀ m ∈ ms', ∀ b, lane5 m b < 4 := fun m hm =>
          hms m (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))))))
        have hlen' : ms'.length = 9 * (r' :: rs').length := by simp at hlen ⊢; omega
        obtain ⟨hlast4, hlastEq⟩ := ih r ms' qs hrL hms' hlen' hrest (by simp)
        refine ⟨by simpa using hlast4, fun a => ?_⟩
        have hget : (r :: r' :: rs').getD ((r :: r' :: rs').length - 1) 0 =
            (r' :: rs').getD ((r' :: rs').length - 1) 0 := by
          simp only [List.length_cons]
          have : (rs'.length + 1 + 1) - 1 = (rs'.length + 1 - 1) + 1 := by omega
          rw [this, List.getD_cons_succ]
        rw [hget, hlastEq a, hstep a]
        simp only [List.map_cons, List.sum_cons]
        ring

set_option maxHeartbeats 8000000 in
lemma sumColPacks_lane5 (mCol : List Nat) (hm : ∀ i, ∀ b, lane5 (mCol.getD i 0) b < 4) :
    ∀ (negs : List Nat) (acc : Nat),
      (∀ b, lane5 acc b + 3 * negs.length < 32) →
      ∀ a, lane5 (sumColPacks mCol negs acc) a =
        lane5 acc a + ((negs.filter (fun i => decide (i < 171))).map (fun i => lane5 (mCol.getD i 0) a)).sum := by
  intro negs
  induction negs with
  | nil => intro acc _ a; simp [sumColPacks]
  | cons i rest ih =>
    intro acc hbd a
    rw [sumColPacks]
    by_cases hi : i < 171
    · have hblt : Nat.blt i 171 = true := Nat.blt_eq.mpr hi
      simp only [hblt, ↓reduceIte]
      have hacc' : ∀ b, lane5 (acc + mCol.getD i 0) b = lane5 acc b + lane5 (mCol.getD i 0) b := fun b =>
        lane5_add (fun c => by have h1 := hbd c; have h2 := hm i c; simp only [List.length_cons] at h1; omega) b
      have hbd' : ∀ b, lane5 (acc + mCol.getD i 0) b + 3 * rest.length < 32 := fun b => by
        rw [hacc' b]; have h1 := hbd b; have h2 := hm i b; simp only [List.length_cons] at h1; omega
      rw [ih (acc + mCol.getD i 0) hbd' a, hacc' a, List.filter_cons, if_pos (decide_eq_true hi),
          List.map_cons, List.sum_cons]
      omega
    · have hblt : Nat.blt i 171 = false := by
        cases h : Nat.blt i 171
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hi
      simp only [hblt, Bool.false_eq_true, ↓reduceIte]
      have hbd' : ∀ b, lane5 acc b + 3 * rest.length < 32 := fun b => by
        have h1 := hbd b; simp only [List.length_cons] at h1; omega
      rw [ih acc hbd' a, List.filter_cons, if_neg (by simp [hi])]

set_option maxHeartbeats 8000000 in
lemma colNegsOf_len_le7 (isAlt : Bool) (x ch : Nat) (hx : x < 171) : (colNegsOf isAlt x ch).length ≤ 7 := by
  have h1 : ∀ (l acc : List Nat), (l.foldl (fun a i => addIfNew i a) acc).length ≤ acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons z zs ih =>
      intro acc
      have ha : (addIfNew z acc).length ≤ acc.length + 1 := by
        unfold addIfNew; split_ifs <;> simp
      have hih := ih (addIfNew z acc)
      simp only [List.foldl_cons, List.length_cons]
      omega
  have h2 : ∀ (k : Nat) (acc : List Nat), (chunkNegsAux ch k acc).length ≤ acc.length + k := by
    intro k
    induction k with
    | zero => intro acc; simp [chunkNegsAux]
    | succ k ih =>
      intro acc
      rw [chunkNegsAux]
      set acc' := if Nat.ble 1 ((ch >>> (8 * k)) &&& 255) && Nat.ble ((ch >>> (8 * k)) &&& 255) 175
        then addIfNew (((ch >>> (8 * k)) &&& 255) - 1) acc else acc
      have ha : acc'.length ≤ acc.length + 1 := by
        dsimp only [acc']; split_ifs
        · unfold addIfNew; split_ifs <;> simp
        · omega
      have hih := ih acc'
      omega
  have h3 : (if isAlt then extraRowsAlt x else extraRowsOrig x).length ≤ 1 := by
    rw [extraRows_eq_spec isAlt x hx]
    unfold extraRowSpec
    by_cases h1 : (x == 7 || x == 9 || x == 77) = true; · simp [h1]
    rw [if_neg h1]
    by_cases h2 : (x == 10 || x == 78 || x == 170) = true; · simp [h2]
    rw [if_neg h2]
    by_cases h3 : (x == 34 || x == 44 || x == 67) = true; · simp [h3]
    rw [if_neg h3]
    by_cases h4 : (x == 39 || x == 51 || x == 79) = true; · simp [h4]
    rw [if_neg h4]
    by_cases h5 : (x == 40 || x == 105 || x == 154) = true; · simp [h5]
    rw [if_neg h5]
    by_cases h6 : (x == 45 || x == 61 || x == 95) = true; · simp [h6]
    rw [if_neg h6]
    by_cases h7 : (x == 96 || x == 112 || x == 124) = true; · simp [h7]
    rw [if_neg h7]; simp
  unfold colNegsOf
  have ha := h1 (if isAlt then extraRowsAlt x else extraRowsOrig x) (chunkNegsAux ch 6 [])
  have hb := h2 6 []
  simp only [List.length_nil, zero_add] at hb
  exact le_trans ha (by omega)

set_option maxHeartbeats 8000000 in
lemma checkRankCols_spec (isAlt : Bool) (rSum : Nat) (mCol : List Nat) :
    ∀ (k : Nat) (chs qs : List Nat),
      checkRankCols isAlt rSum mCol k chs qs = true →
      ∀ j < chs.length,
        okLane8 (qs.getD j 0) = true ∧
        sumColPacks mCol (colNegsOf isAlt (k + j) (chs.getD j 0)) rSum =
          (1 <<< (5 * (k + j))) + 3 * (qs.getD j 0) := by
  intro k chs
  induction chs generalizing k with
  | nil => intro qs _ j hj; simp at hj
  | cons ch chs ih =>
    intro qs hchk j hj
    cases qs with
    | nil => simp [checkRankCols] at hchk
    | cons q qs =>
      rw [checkRankCols] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      cases j with
      | zero => simpa using hchk.1
      | succ j =>
        have h1 := ih (k + 1) qs hchk.2 j (by simpa using hj)
        have heq : k + 1 + j = k + (j + 1) := by omega
        simpa [heq] using h1

set_option maxHeartbeats 8000000 in
def aMat (isAlt : Bool) : Matrix (Fin 176) (Fin 171) ℝ :=
  fun i x => (aInt isAlt i.1 x.1 : ℝ)

set_option maxHeartbeats 8000000 in
def aTopInt (isAlt : Bool) : Matrix (Fin 171) (Fin 171) Int :=
  fun i x => aInt isAlt i.1 x.1

set_option maxHeartbeats 8000000 in
def hMat (isAlt : Bool) : Matrix (Fin 5) (Fin 176) ℝ :=
  fun r i => (hInt isAlt r.1 i.1 : ℝ)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma aTop_det_ne_zero_int (isAlt : Bool) : (aTopInt isAlt).det ≠ 0 := by
  set mCol := if isAlt then mColA else mColO
  set rNext := if isAlt then rNextA else rNextO
  set qChunk := if isAlt then qChunkA else qChunkO
  set qCol := if isAlt then qColA else qColO
  have hok : checkRank5 isAlt mCol rNext qChunk qCol = true := by
    cases isAlt
    · exact rank171Orig_ok
    · exact rank171Alt_ok
  unfold checkRank5 at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hmLen, hrLen⟩, hqCLen⟩, hqLen⟩, hmAll⟩, hSumOk⟩, hColsOk⟩
  have hm4 : ∀ m ∈ mCol, ∀ b, lane5 m b < 4 := fun m hm =>
    lane5_lt_of_okLane4 (List.all_eq_true.mp hmAll m hm)
  have hmGet4 : ∀ i b, lane5 (mCol.getD i 0) b < 4 := fun i b => by
    by_cases hi : i < mCol.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hm4 _ (List.getElem_mem hi) b
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [lane5]
  have h04 : ∀ b, lane5 0 b < 4 := fun b => by simp [lane5]
  obtain ⟨hrSum4, hrSumEq⟩ := checkSumChunks_spec 0 mCol rNext qChunk h04 hm4 (by omega) hSumOk (by omega)
  have hr18 : rNext.length - 1 = 18 := by omega
  rw [hr18] at hrSum4 hrSumEq
  set rSum := rNext.getD 18 0
  let M : Matrix (Fin 171) (Fin 171) (ZMod 3) := fun a i => (lane5 (mCol.getD i.1 0) a.1 : ZMod 3)
  let A3 : Matrix (Fin 171) (Fin 171) (ZMod 3) := (aTopInt isAlt).map (Int.castRingHom (ZMod 3))
  have hMA : M * A3 = 1 := by
    ext a x
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨hq8, hcolEq⟩ := checkRankCols_spec isAlt rSum mCol 0 chunkList qCol hColsOk x (by rw [chunkList_len]; exact x.2)
    rw [zero_add] at hcolEq
    set negs := colNegsOf isAlt x.1 (chunkList.getD x.1 0)
    have hqL := lane5_lt_of_okLane8 hq8
    have hbd : ∀ b, lane5 rSum b + 3 * negs.length < 32 := fun b => by
      have ha := hrSum4 b
      have hb : negs.length ≤ 7 := colNegsOf_len_le7 isAlt x.1 (chunkList.getD x.1 0) x.2
      omega
    have hL := congrArg (fun v => lane5 v a.1) hcolEq
    rw [sumColPacks_lane5 mCol hmGet4 negs rSum hbd a.1] at hL
    have hR : lane5 ((1 <<< (5 * x.1)) + 3 * qCol.getD x.1 0) a.1 =
        (if a.1 = x.1 then 1 else 0) + 3 * lane5 (qCol.getD x.1 0) a.1 := by
      rw [lane5_add (fun c => by rw [lane5_one_shl, lane5_mul3 hqL]; have := hqL c; split_ifs <;> omega) a.1,
          lane5_one_shl, lane5_mul3 hqL]
    rw [hR] at hL
    have hZ : (lane5 rSum a.1 : ZMod 3) +
        ((negs.filter (fun i => decide (i < 171))).map (fun i => (lane5 (mCol.getD i 0) a.1 : ZMod 3))).sum =
        if a = x then 1 else 0 := by
      have hZ0 := congrArg (Nat.cast : Nat → ZMod 3) hL
      push_cast at hZ0
      have h30 : (3 : ZMod 3) = 0 := rfl
      rw [h30, zero_mul, add_zero, List.map_map] at hZ0
      have hdelta : (if a.1 = x.1 then (1 : ZMod 3) else 0) = if a = x then 1 else 0 := by
        by_cases hax : a = x
        · subst hax; simp
        · have hne : a.1 ≠ x.1 := fun h => hax (Fin.ext h)
          simp [hax, hne]
      rw [hdelta] at hZ0
      exact hZ0
    rw [← hZ]
    have hrSumZ : (lane5 rSum a.1 : ZMod 3) = ∑ i : Fin 171, (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) := by
      have h1 := hrSumEq a.1
      have h0z : (lane5 0 a.1 : ZMod 3) = 0 := by simp [lane5]
      rw [h0z, zero_add] at h1
      rw [h1, Fin.sum_univ_eq_sum_range (fun i => (lane5 (mCol.getD i 0) a.1 : ZMod 3)) 171]
      have hlenm : ∀ (l : List Nat), (l.map (fun m => (lane5 m a.1 : ZMod 3))).sum =
          ∑ i ∈ Finset.range l.length, (lane5 (l.getD i 0) a.1 : ZMod 3) := by
        intro l
        induction l with
        | nil => simp
        | cons m ms ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
          simp [add_comm]
      rw [hlenm mCol, hmLen]
    have hfiltZ : ((negs.filter (fun i => decide (i < 171))).map (fun i => (lane5 (mCol.getD i 0) a.1 : ZMod 3))).sum =
        ∑ i : Fin 171, if i.1 ∈ negs then (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) else 0 := by
      set fNegs := negs.filter (fun i => decide (i < 171))
      have hnd : fNegs.Nodup := (colNegsOf_nodup isAlt x.1 _).filter _
      rw [← List.sum_toFinset _ hnd]
      have hsub : fNegs.toFinset ⊆ Finset.range 171 := by
        intro i hi
        rw [Finset.mem_range]
        have := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        exact of_decide_eq_true this
      rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ negs then (lane5 (mCol.getD i 0) a.1 : ZMod 3) else 0) 171,
          ← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro i hi
        have := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
        simp [this]
      · intro i hi hni
        have hlt : i < 171 := Finset.mem_range.mp hi
        have hnot : i ∉ negs := by
          intro hm
          exact hni (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, decide_eq_true hlt⟩))
        simp [hnot]
    rw [hrSumZ, hfiltZ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [M, A3, Matrix.map_apply, eq_intCast, aTopInt, aInt]
    change (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) * ((if i.1 ∈ negs then (-1 : Int) else 1 : Int) : ZMod 3) = _
    split_ifs
    · have h2 : (2 : ZMod 3) = -1 := by decide
      push_cast
      calc (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) * (-1)
          = (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) * 2 := by rw [h2]
        _ = (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) + (lane5 (mCol.getD i.1 0) a.1 : ZMod 3) := by ring
    · push_cast; ring
  have hdet3 : A3.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMA
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  intro h0
  have hmap : A3.det = ((aTopInt isAlt).det : ZMod 3) := by
    change ((Int.castRingHom (ZMod 3)).mapMatrix (aTopInt isAlt)).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hmap, h0, Int.cast_zero] at hdet3
  exact hdet3 rfl

set_option maxHeartbeats 8000000 in
lemma aMat_mulVec_injective (isAlt : Bool) : Function.Injective (aMat isAlt).mulVec := by
  intro v w hvw
  have hdetR : ((aTopInt isAlt).map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix (aTopInt isAlt)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (aTop_det_ne_zero_int isAlt)
  have htop : ((aTopInt isAlt).map (Int.castRingHom ℝ)).mulVec (v - w) = 0 := by
    ext i
    have h1 := congrFun hvw ⟨i.1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, Matrix.map_apply, eq_intCast, aTopInt] at h1 ⊢
    have : ∀ j : Fin 171, (aInt isAlt i.1 j.1 : ℝ) * (v j - w j) =
        (aInt isAlt i.1 j.1 : ℝ) * v j - (aInt isAlt i.1 j.1 : ℝ) * w j := fun j => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h1
  have hzero : v - w = 0 := by
    have h1 := congrArg (((aTopInt isAlt).map (Int.castRingHom ℝ)).adjugate.mulVec) htop
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdetR
  exact sub_eq_zero.mp hzero

-- Section 5: 5x5 Laplace determinant, M61 equivalence, rank 5 of H, and Gale duality
set_option maxHeartbeats 8000000 in
def det5Mat {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) : R :=
  let p01 := M 0 0 * M 1 1 - M 0 1 * M 1 0
  let p02 := M 0 0 * M 1 2 - M 0 2 * M 1 0
  let p03 := M 0 0 * M 1 3 - M 0 3 * M 1 0
  let p04 := M 0 0 * M 1 4 - M 0 4 * M 1 0
  let p12 := M 0 1 * M 1 2 - M 0 2 * M 1 1
  let p13 := M 0 1 * M 1 3 - M 0 3 * M 1 1
  let p14 := M 0 1 * M 1 4 - M 0 4 * M 1 1
  let p23 := M 0 2 * M 1 3 - M 0 3 * M 1 2
  let p24 := M 0 2 * M 1 4 - M 0 4 * M 1 2
  let p34 := M 0 3 * M 1 4 - M 0 4 * M 1 3
  let q01 := M 3 0 * M 4 1 - M 3 1 * M 4 0
  let q02 := M 3 0 * M 4 2 - M 3 2 * M 4 0
  let q03 := M 3 0 * M 4 3 - M 3 3 * M 4 0
  let q04 := M 3 0 * M 4 4 - M 3 4 * M 4 0
  let q12 := M 3 1 * M 4 2 - M 3 2 * M 4 1
  let q13 := M 3 1 * M 4 3 - M 3 3 * M 4 1
  let q14 := M 3 1 * M 4 4 - M 3 4 * M 4 1
  let q23 := M 3 2 * M 4 3 - M 3 3 * M 4 2
  let q24 := M 3 2 * M 4 4 - M 3 4 * M 4 2
  let q34 := M 3 3 * M 4 4 - M 3 4 * M 4 3
  p01 * (M 2 2 * q34 - M 2 3 * q24 + M 2 4 * q23) -
  p02 * (M 2 1 * q34 - M 2 3 * q14 + M 2 4 * q13) +
  p03 * (M 2 1 * q24 - M 2 2 * q14 + M 2 4 * q12) -
  p04 * (M 2 1 * q23 - M 2 2 * q13 + M 2 3 * q12) +
  p12 * (M 2 0 * q34 - M 2 3 * q04 + M 2 4 * q03) -
  p13 * (M 2 0 * q24 - M 2 2 * q04 + M 2 4 * q02) +
  p14 * (M 2 0 * q23 - M 2 2 * q03 + M 2 3 * q02) +
  p23 * (M 2 0 * q14 - M 2 1 * q04 + M 2 4 * q01) -
  p24 * (M 2 0 * q13 - M 2 1 * q03 + M 2 3 * q01) +
  p34 * (M 2 0 * q12 - M 2 1 * q02 + M 2 2 * q01)

set_option maxHeartbeats 8000000 in
lemma det3_factored {R : Type*} [CommRing R] (N : Matrix (Fin 3) (Fin 3) R) :
    N.det = N 0 0 * (N 1 1 * N 2 2 - N 1 2 * N 2 1) -
            N 0 1 * (N 1 0 * N 2 2 - N 1 2 * N 2 0) +
            N 0 2 * (N 1 0 * N 2 1 - N 1 1 * N 2 0) := by
  rw [Matrix.det_fin_three]; ring

set_option maxHeartbeats 8000000 in
lemma det4_factored {R : Type*} [CommRing R] (N : Matrix (Fin 4) (Fin 4) R) :
    N.det =
      N 0 0 * (N 1 1 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) + N 1 3 * (N 2 1 * N 3 2 - N 2 2 * N 3 1)) -
      N 0 1 * (N 1 0 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) + N 1 3 * (N 2 0 * N 3 2 - N 2 2 * N 3 0)) +
      N 0 2 * (N 1 0 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) - N 1 1 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) + N 1 3 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) -
      N 0 3 * (N 1 0 * (N 2 1 * N 3 2 - N 2 2 * N 3 1) - N 1 1 * (N 2 0 * N 3 2 - N 2 2 * N 3 0) + N 1 2 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det3_factored, Matrix.submatrix_apply]
  change
    (-1 : R) ^ 0 * N 0 0 * (N 1 1 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) + N 1 3 * (N 2 1 * N 3 2 - N 2 2 * N 3 1)) +
    (-1 : R) ^ 1 * N 0 1 * (N 1 0 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) + N 1 3 * (N 2 0 * N 3 2 - N 2 2 * N 3 0)) +
    (-1 : R) ^ 2 * N 0 2 * (N 1 0 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) - N 1 1 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) + N 1 3 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) +
    (-1 : R) ^ 3 * N 0 3 * (N 1 0 * (N 2 1 * N 3 2 - N 2 2 * N 3 1) - N 1 1 * (N 2 0 * N 3 2 - N 2 2 * N 3 0) + N 1 2 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) = _
  ring

set_option maxHeartbeats 8000000 in
lemma det5Mat_eq_det {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    det5Mat M = M.det := by
  unfold det5Mat
  dsimp only
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [det4_factored, Matrix.submatrix_apply]
  change _ =
    (-1 : R) ^ 0 * M 0 0 * (
      M 1 1 * (M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) + M 2 4 * (M 3 2 * M 4 3 - M 3 3 * M 4 2)) -
      M 1 2 * (M 2 1 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 3 - M 3 3 * M 4 1)) +
      M 1 3 * (M 2 1 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
      M 1 4 * (M 2 1 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) + M 2 3 * (M 3 1 * M 4 2 - M 3 2 * M 4 1))) +
    (-1 : R) ^ 1 * M 0 1 * (
      M 1 0 * (M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) + M 2 4 * (M 3 2 * M 4 3 - M 3 3 * M 4 2)) -
      M 1 2 * (M 2 0 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 3 - M 3 3 * M 4 0)) +
      M 1 3 * (M 2 0 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) -
      M 1 4 * (M 2 0 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 2 - M 3 2 * M 4 0))) +
    (-1 : R) ^ 2 * M 0 2 * (
      M 1 0 * (M 2 1 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 3 - M 3 3 * M 4 1)) -
      M 1 1 * (M 2 0 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 3 - M 3 3 * M 4 0)) +
      M 1 3 * (M 2 0 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) - M 2 1 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
      M 1 4 * (M 2 0 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) - M 2 1 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 1 - M 3 1 * M 4 0))) +
    (-1 : R) ^ 3 * M 0 3 * (
      M 1 0 * (M 2 1 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
      M 1 1 * (M 2 0 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) +
      M 1 2 * (M 2 0 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) - M 2 1 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
      M 1 4 * (M 2 0 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) - M 2 1 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) + M 2 2 * (M 3 0 * M 4 1 - M 3 1 * M 4 0))) +
    (-1 : R) ^ 4 * M 0 4 * (
      M 1 0 * (M 2 1 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) + M 2 3 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
      M 1 1 * (M 2 0 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) +
      M 1 2 * (M 2 0 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) - M 2 1 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
      M 1 3 * (M 2 0 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) - M 2 1 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) + M 2 2 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)))
  generalize M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) + M 2 4 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) = r234
  generalize M 2 1 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) = r134
  generalize M 2 1 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) + M 2 4 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) = r124
  generalize M 2 1 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) + M 2 3 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) = r123
  generalize M 2 0 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) - M 2 3 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) = r034
  generalize M 2 0 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) - M 2 2 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) = r024
  generalize M 2 0 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) - M 2 2 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) = r023
  generalize M 2 0 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) - M 2 1 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) + M 2 4 * (M 3 0 * M 4 1 - M 3 1 * M 4 0) = r014
  generalize M 2 0 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) - M 2 1 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) + M 2 3 * (M 3 0 * M 4 1 - M 3 1 * M 4 0) = r013
  generalize M 2 0 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) - M 2 1 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) + M 2 2 * (M 3 0 * M 4 1 - M 3 1 * M 4 0) = r012
  ring

set_option maxHeartbeats 8000000 in
def det5Int (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat) : Int :=
  det5Mat (fun r k : Fin 5 => hInt isAlt r.1 ([c0, c1, c2, c3, c4].getD k.1 0))

set_option maxHeartbeats 8000000 in
def hSub5 (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat) : Matrix (Fin 5) (Fin 5) Int :=
  fun r k => hInt isAlt r.1 ([c0, c1, c2, c3, c4].getD k.1 0)

set_option maxHeartbeats 8000000 in
lemma det5Int_eq_det (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat) :
    det5Int isAlt c0 c1 c2 c3 c4 = (hSub5 isAlt c0 c1 c2 c3 c4).det :=
  det5Mat_eq_det (hSub5 isAlt c0 c1 c2 c3 c4)

-- Soundness of fast pure-Nat M61 determinant!
set_option maxHeartbeats 8000000 in
lemma add61_lt {a b : Nat} (ha : a < M61) (hb : b < M61) : add61 a b < M61 := by
  unfold add61; dsimp only; split_ifs with h <;> simp only [Nat.ble_eq] at h <;> omega

set_option maxHeartbeats 8000000 in
lemma sub61_lt {a b : Nat} (ha : a < M61) (hb : b < M61) : sub61 a b < M61 := by
  unfold sub61; split_ifs with h <;> simp only [Nat.ble_eq] at h <;> omega

set_option maxHeartbeats 8000000 in
lemma mul61_lt (a b : Nat) : mul61 a b < M61 :=
  Nat.mod_lt _ (by norm_num [M61])

set_option maxHeartbeats 8000000 in
lemma det2_61_lt (a b c d : Nat) : det2_61 a b c d < M61 :=
  sub61_lt (mul61_lt _ _) (mul61_lt _ _)

set_option maxHeartbeats 8000000 in
lemma add61_cast {a b : Nat} (ha : a < M61) (hb : b < M61) :
    (add61 a b : ZMod M61) = (a : ZMod M61) + (b : ZMod M61) := by
  unfold add61
  dsimp only
  split_ifs with h
  · rw [Nat.ble_eq] at h
    rw [Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, sub_zero]
  · rw [Nat.cast_add]

set_option maxHeartbeats 8000000 in
lemma sub61_cast {a b : Nat} (ha : a < M61) (hb : b < M61) :
    (sub61 a b : ZMod M61) = (a : ZMod M61) - (b : ZMod M61) := by
  unfold sub61
  split_ifs with h
  · rw [Nat.ble_eq] at h
    rw [Nat.cast_sub h]
  · simp only [Nat.ble_eq] at h
    have hle : b ≤ a + M61 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

set_option maxHeartbeats 8000000 in
lemma mul61_cast (a b : Nat) :
    (mul61 a b : ZMod M61) = (a : ZMod M61) * (b : ZMod M61) := by
  unfold mul61; rw [ZMod.natCast_mod, Nat.cast_mul]

set_option maxHeartbeats 8000000 in
lemma det2_61_cast (a b c d : Nat) :
    (det2_61 a b c d : ZMod M61) = (a : ZMod M61) * (d : ZMod M61) - (b : ZMod M61) * (c : ZMod M61) := by
  unfold det2_61
  rw [sub61_cast (mul61_lt _ _) (mul61_lt _ _), mul61_cast, mul61_cast]

set_option maxHeartbeats 8000000 in
lemma hMod61_cast (isAlt : Bool) (r c : Nat) (hr : r < 5) (hc : c < 176) :
    (hMod61 isAlt r c : ZMod M61) = (hInt isAlt r c : ZMod M61) := by
  cases isAlt
  · obtain ⟨hpl, hnl, hdisj⟩ := matEntries_spec false r c hr hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpl hnl hdisj
    unfold hMod61 hInt
    dsimp only
    rcases hdisj with hp0 | hn0
    · by_cases hn : hoNeg r c = 0
      · simp [hp0, hn]
      · have hlt : hoNeg r c ≤ M61 := by unfold M61; omega
        simp only [Bool.false_eq_true, ↓reduceIte]; simp only [beq_iff_eq, hn, ↓reduceIte, hp0, Nat.cast_zero, Int.cast_zero, zero_sub]
        rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    · simp [hn0]
  · obtain ⟨hpl, hnl, hdisj⟩ := matEntries_spec true r c hr hc
    simp only [↓reduceIte] at hpl hnl hdisj
    unfold hMod61 hInt
    dsimp only
    rcases hdisj with hp0 | hn0
    · by_cases hn : haNeg r c = 0
      · simp [hp0, hn]
      · have hlt : haNeg r c ≤ M61 := by unfold M61; omega
        simp only [↓reduceIte]; simp only [beq_iff_eq, hn, ↓reduceIte, hp0, Nat.cast_zero, Int.cast_zero, zero_sub]
        rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    · simp [hn0]

set_option maxHeartbeats 8000000 in
lemma det5Mod61_lt (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat) :
    det5Mod61 isAlt c0 c1 c2 c3 c4 < M61 := by
  unfold det5Mod61
  apply sub61_lt
  · repeat apply add61_lt
    all_goals exact mul61_lt _ _
  · repeat apply add61_lt
    all_goals exact mul61_lt _ _

set_option maxHeartbeats 8000000 in
lemma term61_cast (p d1 q1 d2 q2 d3 q3 : Nat) :
    (mul61 p (add61 (sub61 (mul61 d1 q1) (mul61 d2 q2)) (mul61 d3 q3)) : ZMod M61) =
    (p : ZMod M61) * ((d1 : ZMod M61) * (q1 : ZMod M61) -
      (d2 : ZMod M61) * (q2 : ZMod M61) + (d3 : ZMod M61) * (q3 : ZMod M61)) := by
  rw [mul61_cast, add61_cast (sub61_lt (mul61_lt _ _) (mul61_lt _ _)) (mul61_lt _ _),
      sub61_cast (mul61_lt _ _) (mul61_lt _ _), mul61_cast, mul61_cast, mul61_cast]

set_option maxHeartbeats 8000000 in
lemma sum6_sub4_cast (t01 t02 t03 t04 t12 t13 t14 t23 t24 t34 : Nat)
    (h01 : t01 < M61) (h02 : t02 < M61) (h03 : t03 < M61) (h04 : t04 < M61)
    (h12 : t12 < M61) (h13 : t13 < M61) (h14 : t14 < M61)
    (h23 : t23 < M61) (h24 : t24 < M61) (h34 : t34 < M61) :
    (sub61 (add61 (add61 (add61 (add61 (add61 t01 t03) t12) t14) t23) t34)
           (add61 (add61 (add61 t02 t04) t13) t24) : ZMod M61) =
    (t01 : ZMod M61) - (t02 : ZMod M61) + (t03 : ZMod M61) - (t04 : ZMod M61) +
    (t12 : ZMod M61) - (t13 : ZMod M61) + (t14 : ZMod M61) +
    (t23 : ZMod M61) - (t24 : ZMod M61) + (t34 : ZMod M61) := by
  have ha1 := add61_lt h01 h03
  have ha2 := add61_lt ha1 h12
  have ha3 := add61_lt ha2 h14
  have ha4 := add61_lt ha3 h23
  have ha5 := add61_lt ha4 h34
  have hb1 := add61_lt h02 h04
  have hb2 := add61_lt hb1 h13
  have hb3 := add61_lt hb2 h24
  rw [sub61_cast ha5 hb3, add61_cast ha4 h34, add61_cast ha3 h23, add61_cast ha2 h14,
      add61_cast ha1 h12, add61_cast h01 h03, add61_cast hb2 h24, add61_cast hb1 h13,
      add61_cast h02 h04]
  ring

set_option maxHeartbeats 8000000 in
lemma det5Mod61_cast (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 176) (h1 : c1 < 176) (h2 : c2 < 176) (h3 : c3 < 176) (h4 : c4 < 176) :
    (det5Mod61 isAlt c0 c1 c2 c3 c4 : ZMod M61) = (det5Int isAlt c0 c1 c2 c3 c4 : ZMod M61) := by
  unfold det5Mod61 det5Int det5Mat
  dsimp only
  rw [sum6_sub4_cast _ _ _ _ _ _ _ _ _ _
    (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _)
    (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _) (mul61_lt _ _)]
  simp only [term61_cast, det2_61_cast]
  have hcast : ∀ r < 5,
      (hMod61 isAlt r c0 : ZMod M61) = (hInt isAlt r c0 : ZMod M61) ∧
      (hMod61 isAlt r c1 : ZMod M61) = (hInt isAlt r c1 : ZMod M61) ∧
      (hMod61 isAlt r c2 : ZMod M61) = (hInt isAlt r c2 : ZMod M61) ∧
      (hMod61 isAlt r c3 : ZMod M61) = (hInt isAlt r c3 : ZMod M61) ∧
      (hMod61 isAlt r c4 : ZMod M61) = (hInt isAlt r c4 : ZMod M61) := fun r hr =>
    ⟨hMod61_cast isAlt r c0 hr h0, hMod61_cast isAlt r c1 hr h1, hMod61_cast isAlt r c2 hr h2,
     hMod61_cast isAlt r c3 hr h3, hMod61_cast isAlt r c4 hr h4⟩
  have hr0 := hcast 0 (by omega)
  have hr1 := hcast 1 (by omega)
  have hr2 := hcast 2 (by omega)
  have hr3 := hcast 3 (by omega)
  have hr4 := hcast 4 (by omega)
  rw [hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2.1, hr0.2.2.2.2,
      hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2.1, hr2.2.2.2.2,
      hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2,
      hr4.1, hr4.2.1, hr4.2.2.1, hr4.2.2.2.1, hr4.2.2.2.2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  rfl

set_option maxHeartbeats 8000000 in
lemma abs_hInt_le (isAlt : Bool) (r c : Nat) (hr : r < 5) (hc : c < 176) :
    |hInt isAlt r c| ≤ 201 := by
  obtain ⟨hpl, hnl, _⟩ := matEntries_spec isAlt r c hr hc
  unfold hInt
  rw [abs_le]
  cases isAlt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpl hnl ⊢ <;> constructor <;> omega

set_option maxHeartbeats 8000000 in
lemma abs_det5Int_lt_M61 (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 176) (h1 : c1 < 176) (h2 : c2 < 176) (h3 : c3 < 176) (h4 : c4 < 176) :
    |det5Int isAlt c0 c1 c2 c3 c4| < (M61 : Int) := by
  rw [det5Int_eq_det, Matrix.det_apply]
  have hcol : ∀ k : Fin 5, [c0, c1, c2, c3, c4].getD k.1 0 < 176 := by
    intro k; fin_cases k <;> simp [h0, h1, h2, h3, h4]
  calc |∑ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ • ∏ i : Fin 5, hSub5 isAlt c0 c1 c2 c3 c4 (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 5), |Equiv.Perm.sign σ • ∏ i : Fin 5, hSub5 isAlt c0 c1 c2 c3 c4 (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 5), (201 : Int) ^ 5 := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(↑(Equiv.Perm.sign σ) : Int)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
        change |(↑(Equiv.Perm.sign σ) : Int)| * |∏ i : Fin 5, hSub5 isAlt c0 c1 c2 c3 c4 (σ i) i| ≤ _
        rw [hsign, one_mul, Finset.abs_prod]
        have hle : ∀ i : Fin 5, |hSub5 isAlt c0 c1 c2 c3 c4 (σ i) i| ≤ (201 : Int) :=
          fun i => abs_hInt_le isAlt (σ i).1 _ (σ i).2 (hcol i)
        have hnn : ∀ i : Fin 5, (0 : Int) ≤ |hSub5 isAlt c0 c1 c2 c3 c4 (σ i) i| :=
          fun i => abs_nonneg _
        rw [Fin.prod_univ_five]
        have p01 := mul_le_mul (hle 0) (hle 1) (hnn 1) (by norm_num : (0 : Int) ≤ 201)
        have p23 := mul_le_mul (hle 2) (hle 3) (hnn 3) (by norm_num : (0 : Int) ≤ 201)
        have p0123 := mul_le_mul p01 p23 (mul_nonneg (hnn 2) (hnn 3)) (by norm_num : (0 : Int) ≤ 201 * 201)
        have p01234 := mul_le_mul p0123 (hle 4) (hnn 4) (by norm_num : (0 : Int) ≤ (201 * 201) * (201 * 201))
        linarith
    _ = 120 * (201 : Int) ^ 5 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        norm_num
    _ < (M61 : Int) := by norm_num [M61]

set_option maxHeartbeats 8000000 in
lemma det5Mod61_eq_zero_iff (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 176) (h1 : c1 < 176) (h2 : c2 < 176) (h3 : c3 < 176) (h4 : c4 < 176) :
    det5Mod61 isAlt c0 c1 c2 c3 c4 = 0 ↔ det5Int isAlt c0 c1 c2 c3 c4 = 0 := by
  have hc := det5Mod61_cast isAlt c0 c1 c2 c3 c4 h0 h1 h2 h3 h4
  constructor
  · intro hz
    rw [hz, Nat.cast_zero] at hc
    have hdvd : (M61 : Int) ∣ det5Int isAlt c0 c1 c2 c3 c4 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc.symm
    have hlt := abs_det5Int_lt_M61 isAlt c0 c1 c2 c3 c4 h0 h1 h2 h3 h4
    rcases hdvd with ⟨k, hk⟩
    rw [hk, abs_mul, abs_of_pos (by norm_num [M61] : (0 : Int) < (M61 : Int))] at hlt
    have hk0 : k = 0 := by
      have hkn : 0 ≤ |k| := abs_nonneg k
      have : |k| < 1 := by nlinarith
      have : |k| = 0 := by omega
      exact abs_eq_zero.mp this
    rw [hk, hk0, mul_zero]
  · intro hz
    rw [hz, Int.cast_zero] at hc
    have hdvd : M61 ∣ det5Mod61 isAlt c0 c1 c2 c3 c4 :=
      (ZMod.natCast_eq_zero_iff _ _).mp hc
    exact Nat.eq_zero_of_dvd_of_lt hdvd (det5Mod61_lt isAlt c0 c1 c2 c3 c4)

set_option maxHeartbeats 8000000 in
lemma hMat_mulVec_surjective (isAlt : Bool) : Function.Surjective (hMat isAlt).mulVec := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := (hSub5 isAlt 0 1 2 3 4).map (Int.castRingHom ℝ)
  have hdet_int : (hSub5 isAlt 0 1 2 3 4).det ≠ 0 := by
    rw [← det5Int_eq_det, ne_eq, ← det5Mod61_eq_zero_iff isAlt 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)]
    cases isAlt
    · simpa using det5_lead_orig_ne
    · simpa using det5_lead_alt_ne
  have hdetR : M.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix (hSub5 isAlt 0 1 2 3 4)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet_int
  intro z
  let u : Fin 5 → ℝ := (M.det)⁻¹ • (M.adjugate.mulVec z)
  let y : Fin 176 → ℝ := fun i => if h : i.1 < 5 then u ⟨i.1, h⟩ else 0
  refine ⟨y, ?_⟩
  ext r
  have hMy : (hMat isAlt).mulVec y r = M.mulVec u r := by
    simp only [Matrix.mulVec, dotProduct, hMat, M, Matrix.map_apply, eq_intCast, hSub5, y]
    let f5 : Fin 5 → Fin 176 := fun k => ⟨k.1, by omega⟩
    have hf5_inj : Function.Injective f5 := fun a b hab => Fin.ext (congrArg (Fin.val : Fin 176 → Nat) hab)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f5))]
    · rw [Finset.sum_image (fun a _ b _ h => hf5_inj h)]
      apply Finset.sum_congr rfl
      intro k _
      have hget : [0, 1, 2, 3, 4].getD k.1 0 = k.1 := by fin_cases k <;> rfl
      simp only [f5, hget, k.2, ↓reduceDIte, Fin.eta]
    · intro i _ hni
      have hge : ¬ (i.1 < 5) := by
        intro hlt
        exact hni (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge]
  rw [hMy]
  have hMu : M.mulVec u = z := by
    dsimp only [u]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdetR, one_smul]
  exact congrFun hMu r

-- Gale duality: range (aMat.mulVecLin) = ker (hMat.mulVecLin)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma gale_duality (isAlt : Bool) :
    LinearMap.range (aMat isAlt).mulVecLin = LinearMap.ker (hMat isAlt).mulVecLin := by
  have hle : LinearMap.range (aMat isAlt).mulVecLin ≤ LinearMap.ker (hMat isAlt).mulVecLin := by
    rintro y ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    ext r
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply]
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    have hrow : ∀ x : Fin 171, ((hMat isAlt) * (aMat isAlt)) r x = 0 := fun x => by
      simp only [Matrix.mul_apply, hMat, aMat]
      have hz := HA_eq_zero_int isAlt r.1 r.2 x.1 x.2
      have hcast : ((∑ i ∈ Finset.range 176, hInt isAlt r.1 i * aInt isAlt i x.1 : Int) : ℝ) = 0 := by
        rw [hz, Int.cast_zero]
      rw [← hcast]
      push_cast
      exact Fin.sum_univ_eq_sum_range (fun i => (hInt isAlt r.1 i : ℝ) * (aInt isAlt i x.1 : ℝ)) 176
    simp [hrow]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hinj : Function.Injective (aMat isAlt).mulVecLin := fun v w h =>
    aMat_mulVec_injective isAlt (by simpa only [Matrix.mulVecLin_apply] using h)
  have hsurj : Function.Surjective (hMat isAlt).mulVecLin := fun z => by
    obtain ⟨y, hy⟩ := hMat_mulVec_surjective isAlt z
    exact ⟨y, by simpa only [Matrix.mulVecLin_apply] using hy⟩
  have hrT : Module.finrank ℝ (LinearMap.range (aMat isAlt).mulVecLin) = 171 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hK : Module.finrank ℝ (LinearMap.range (hMat isAlt).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker (hMat isAlt).mulVecLin) = 176 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (hMat isAlt).mulVecLin
    simpa [Module.finrank_fin_fun] using h1
  have hrK : Module.finrank ℝ (LinearMap.range (hMat isAlt).mulVecLin) = 5 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  omega

-- Connect dropsFn to kernel of hMat
set_option maxHeartbeats 8000000 in
lemma linFn_eq_mulVec (isAlt : Bool) (i : Fin 176) (d : Nat → ℝ) :
    linFn (rowFn (if isAlt then altFn else origFn) i.1) d =
      (aMat isAlt).mulVec (fun x : Fin 171 => d x.1) i := by
  unfold linFn D
  simp only [Matrix.mulVec, dotProduct, aMat]
  rw [← Fin.sum_univ_eq_sum_range _ 171]
  apply Finset.sum_congr rfl
  intro x _
  have hiff := colNegsOf_mem_iff isAlt i.1 x.1 i.2 x.2
  unfold aInt
  by_cases hm : i.1 ∈ colNegsOf isAlt x.1 (chunkList.getD x.1 0)
  · have hx : x.1 ∈ rowFn (if isAlt then altFn else origFn) i.1 := hiff.mp hm
    simp only [hm, hx, ↓reduceIte, Int.cast_neg, Int.cast_one]; ring
  · have hx : x.1 ∉ rowFn (if isAlt then altFn else origFn) i.1 := fun h => hm (hiff.mpr h)
    simp only [hm, hx, ↓reduceIte, Int.cast_one]; ring

set_option maxHeartbeats 8000000 in
lemma mem_dropsFn_iff (isAlt : Bool) (k : Nat) (E : Finset Nat) :
    E ∈ dropsFn (if isAlt then altFn else origFn) k ↔
      E ∈ N.powersetCard k ∧
      ∃ y : Fin 176 → ℝ, y ≠ 0 ∧ (∀ i : Fin 176, i.1 ∉ E → y i = 0) ∧ (hMat isAlt).mulVec y = 0 := by
  unfold dropsFn
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hE, d, ⟨x0, hx0, hdx0⟩, hlin⟩
    refine ⟨hE, (aMat isAlt).mulVec (fun x : Fin 171 => d x.1), ?_, ?_, ?_⟩
    · intro h0
      have hv0 : (fun x : Fin 171 => d x.1) = 0 := by
        apply aMat_mulVec_injective isAlt
        simpa [Matrix.mulVec_zero] using h0
      have hx0_lt : x0 < 171 := Finset.mem_range.mp hx0
      exact hdx0 (congrFun hv0 ⟨x0, hx0_lt⟩)
    · intro i hi
      rw [← linFn_eq_mulVec isAlt i d]
      apply hlin i.1
      rw [mem_sdiff_cls]
      exact ⟨Finset.mem_range.mpr i.2, hi⟩
    · have hmem : (aMat isAlt).mulVec (fun x : Fin 171 => d x.1) ∈ LinearMap.ker (hMat isAlt).mulVecLin := by
        rw [← gale_duality isAlt]
        exact ⟨fun x : Fin 171 => d x.1, rfl⟩
      exact hmem
  · rintro ⟨hE, y, hy0, hsupp, hKy⟩
    have hy_rng : y ∈ LinearMap.range (aMat isAlt).mulVecLin := by
      rw [gale_duality isAlt]; exact hKy
    rcases hy_rng with ⟨v, hv⟩
    let d : Nat → ℝ := fun x => if hx : x < 171 then v ⟨x, hx⟩ else 0
    have hv_eq : (fun x : Fin 171 => d x.1) = v := by ext x; simp [d, x.2]
    refine ⟨hE, d, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      have hv0 : v = 0 := by
        ext x
        have := hall x.1 (Finset.mem_range.mpr x.2)
        simpa [d, x.2] using this
      rw [hv0, LinearMap.map_zero] at hv
      exact hy0 hv.symm
    · intro i hi
      rw [mem_sdiff_cls] at hi
      rcases hi with ⟨hiN, hiE⟩
      have hi_lt : i < 176 := Finset.mem_range.mp hiN
      have h1 := linFn_eq_mulVec isAlt ⟨i, hi_lt⟩ d
      rw [hv_eq] at h1
      rw [h1, show (aMat isAlt).mulVec v ⟨i, hi_lt⟩ = y ⟨i, hi_lt⟩ from congrFun hv ⟨i, hi_lt⟩]
      exact hsupp ⟨i, hi_lt⟩ hiE

-- 5-drop iff det5Int = 0!
set_option maxHeartbeats 8000000 in
lemma mem_dropsFn_five_iff (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat)
    (h01 : c0 < c1) (h12 : c1 < c2) (h23 : c2 < c3) (h34 : c3 < c4) (h4 : c4 < 176) :
    ({c0, c1, c2, c3, c4} : Finset Nat) ∈ dropsFn (if isAlt then altFn else origFn) 5 ↔
      det5Int isAlt c0 c1 c2 c3 c4 = 0 := by
  let E : Finset Nat := {c0, c1, c2, c3, c4}
  have hEN : E ∈ N.powersetCard 5 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [N, Finset.mem_range]
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [E]
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_singleton]
  let M : Matrix (Fin 5) (Fin 5) ℝ := (hSub5 isAlt c0 c1 c2 c3 c4).map (Int.castRingHom ℝ)
  have hMdet : M.det = (det5Int isAlt c0 c1 c2 c3 c4 : ℝ) := by
    rw [det5Int_eq_det]
    change ((Int.castRingHom ℝ).mapMatrix (hSub5 isAlt c0 c1 c2 c3 c4)).det = _
    rw [← RingHom.map_det]
    rfl
  have hE_iff := mem_dropsFn_iff isAlt 5 E
  rw [hE_iff]
  have h5_equiv : (∃ y : Fin 176 → ℝ, y ≠ 0 ∧ (∀ i : Fin 176, i.1 ∉ E → y i = 0) ∧ (hMat isAlt).mulVec y = 0) ↔
      (∃ u : Fin 5 → ℝ, u ≠ 0 ∧ M.mulVec u = 0) := by
    let idx : Fin 5 → Fin 176 := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨c0, by omega⟩
      | ⟨1, _⟩ => ⟨c1, by omega⟩
      | ⟨2, _⟩ => ⟨c2, by omega⟩
      | ⟨3, _⟩ => ⟨c3, by omega⟩
      | ⟨4, _⟩ => ⟨c4, by omega⟩
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢ <;> omega
    have hidx_val : ∀ k : Fin 5, (idx k).1 = [c0, c1, c2, c3, c4].getD k.1 0 := by
      intro k; fin_cases k <;> rfl
    have hE_eq : ∀ i : Fin 176, i.1 ∈ E ↔ ∃ k : Fin 5, idx k = i := by
      intro i
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h)
        · exact ⟨0, Fin.ext h.symm⟩
        · exact ⟨1, Fin.ext h.symm⟩
        · exact ⟨2, Fin.ext h.symm⟩
        · exact ⟨3, Fin.ext h.symm⟩
        · exact ⟨4, Fin.ext h.symm⟩
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp [idx]
    constructor
    · rintro ⟨y, hy0, hsupp, hKy⟩
      refine ⟨fun k => y (idx k), ?_, ?_⟩
      · intro hu0
        apply hy0; ext i
        by_cases hi : i.1 ∈ E
        · obtain ⟨k, rfl⟩ := (hE_eq i).mp hi
          exact congrFun hu0 k
        · exact hsupp i hi
      · ext r
        have h1 := congrFun hKy r
        rw [← h1]
        simp only [Matrix.mulVec, dotProduct, M, Matrix.map_apply, eq_intCast, hSub5, hMat]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
          apply Finset.sum_congr rfl
          intro k _
          rw [hidx_val k]
        · intro i _ hni
          have hnotE : i.1 ∉ E := by
            intro hi
            obtain ⟨k, rfl⟩ := (hE_eq i).mp hi
            exact hni (Finset.mem_image_of_mem idx (Finset.mem_univ k))
          simp [hsupp i hnotE]
    · rintro ⟨u, hu0, hMu⟩
      let y : Fin 176 → ℝ := fun i =>
        if i.1 = c0 then u 0 else if i.1 = c1 then u 1 else
        if i.1 = c2 then u 2 else if i.1 = c3 then u 3 else
        if i.1 = c4 then u 4 else 0
      have hy_idx : ∀ k : Fin 5, y (idx k) = u k := by
        have h10 : c1 ≠ c0 := by omega
        have h20 : c2 ≠ c0 := by omega
        have h21 : c2 ≠ c1 := by omega
        have h30 : c3 ≠ c0 := by omega
        have h31 : c3 ≠ c1 := by omega
        have h32 : c3 ≠ c2 := by omega
        have h40 : c4 ≠ c0 := by omega
        have h41 : c4 ≠ c1 := by omega
        have h42 : c4 ≠ c2 := by omega
        have h43 : c4 ≠ c3 := by omega
        intro k
        fin_cases k
        · dsimp only [y, idx]; simp
        · dsimp only [y, idx]; simp [h10]
        · dsimp only [y, idx]; simp [h20, h21]
        · dsimp only [y, idx]; simp [h30, h31, h32]
        · dsimp only [y, idx]; simp [h40, h41, h42, h43]
      have hy_supp : ∀ i : Fin 176, i.1 ∉ E → y i = 0 := by
        intro i hi
        simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [y, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
      refine ⟨y, ?_, hy_supp, ?_⟩
      · intro hy0
        apply hu0; ext k
        rw [← hy_idx k, hy0]; rfl
      · ext r
        have h1 := congrFun hMu r
        rw [← h1]
        simp only [Matrix.mulVec, dotProduct, M, Matrix.map_apply, eq_intCast, hSub5, hMat]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
          apply Finset.sum_congr rfl
          intro k _
          rw [hidx_val k, hy_idx k]
        · intro i _ hni
          have hnotE : i.1 ∉ E := by
            intro hi
            obtain ⟨k, rfl⟩ := (hE_eq i).mp hi
            exact hni (Finset.mem_image_of_mem idx (Finset.mem_univ k))
          simp [hy_supp i hnotE]
  rw [h5_equiv]
  simp only [hEN, true_and]
  rw [Matrix.exists_mulVec_eq_zero_iff, hMdet, Int.cast_eq_zero]

set_option maxHeartbeats 8000000 in
lemma hInt_cast_zmod (isAlt : Bool) (r c : Nat) (hr : r < 5) (hc : c < 176) :
    (hInt isAlt r c : ZMod M19) = (colVal isAlt r c : ZMod M19) := by
  obtain ⟨hpl, hnl, hdisj⟩ := matEntries_spec isAlt r c hr hc
  unfold hInt colVal
  cases isAlt
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpl hnl hdisj ⊢
    rcases hdisj with hp0 | hn0
    · by_cases hn : hoNeg r c = 0
      · simp [hp0, hn]
      · have hle : hoNeg r c ≤ M19 := by unfold M19; omega
        simp only [hp0, Nat.cast_zero, Int.cast_zero, zero_sub]; simp only [beq_iff_eq, hn, ↓reduceIte]
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    · simp [hn0]
  · simp only [↓reduceIte] at hpl hnl hdisj ⊢
    rcases hdisj with hp0 | hn0
    · by_cases hn : haNeg r c = 0
      · simp [hp0, hn]
      · have hle : haNeg r c ≤ M19 := by unfold M19; omega
        simp only [hp0, Nat.cast_zero, Int.cast_zero, zero_sub]; simp only [beq_iff_eq, hn, ↓reduceIte]
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    · simp [hn0]

set_option maxHeartbeats 8000000 in
lemma det5Int_ne_zero_of_zmod (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 176) (h1 : c1 < 176) (h2 : c2 < 176) (h3 : c3 < 176) (h4 : c4 < 176)
    (hind : ∀ ci cj ck cl cm : ZMod M19,
      (∀ r < 5,
        ci * (colVal isAlt r c0 : ZMod M19) +
        cj * (colVal isAlt r c1 : ZMod M19) +
        ck * (colVal isAlt r c2 : ZMod M19) +
        cl * (colVal isAlt r c3 : ZMod M19) +
        cm * (colVal isAlt r c4 : ZMod M19) = 0) →
      ci = 0 ∧ cj = 0 ∧ ck = 0 ∧ cl = 0 ∧ cm = 0) :
    det5Int isAlt c0 c1 c2 c3 c4 ≠ 0 := by
  have : Fact (Nat.Prime M19) := ⟨M19_prime⟩
  intro h0det
  let MZ : Matrix (Fin 5) (Fin 5) (ZMod M19) := (hSub5 isAlt c0 c1 c2 c3 c4).map (Int.castRingHom (ZMod M19))
  have hMZdet : MZ.det = 0 := by
    change ((Int.castRingHom (ZMod M19)).mapMatrix (hSub5 isAlt c0 c1 c2 c3 c4)).det = 0
    rw [← RingHom.map_det, ← det5Int_eq_det, h0det, map_zero]
  obtain ⟨u, hu0, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMZdet
  have hrel : ∀ r < 5,
      u 0 * (colVal isAlt r c0 : ZMod M19) +
      u 1 * (colVal isAlt r c1 : ZMod M19) +
      u 2 * (colVal isAlt r c2 : ZMod M19) +
      u 3 * (colVal isAlt r c3 : ZMod M19) +
      u 4 * (colVal isAlt r c4 : ZMod M19) = 0 := by
    intro r hr
    have hr1 := congrFun hMu ⟨r, hr⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, MZ, Matrix.map_apply, eq_intCast, hSub5,
      Pi.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ] at hr1
    change (hInt isAlt r c0 : ZMod M19) * u 0 + (hInt isAlt r c1 : ZMod M19) * u 1 +
      (hInt isAlt r c2 : ZMod M19) * u 2 + (hInt isAlt r c3 : ZMod M19) * u 3 +
      (hInt isAlt r c4 : ZMod M19) * u 4 = 0 at hr1
    rw [hInt_cast_zmod isAlt r c0 hr h0, hInt_cast_zmod isAlt r c1 hr h1,
        hInt_cast_zmod isAlt r c2 hr h2, hInt_cast_zmod isAlt r c3 hr h3,
        hInt_cast_zmod isAlt r c4 hr h4] at hr1
    linear_combination hr1
  obtain ⟨z0, z1, z2, z3, z4⟩ := hind (u 0) (u 1) (u 2) (u 3) (u 4) hrel
  apply hu0; ext k; fin_cases k <;> assumption

-- Section 6: Exact 5-tuple lists, sorted intersection, 4-drop/3-drop elimination, and shard cover
set_option maxHeartbeats 8000000 in
def toFinset5 (p : Nat) : Finset Nat :=
  {u0 p, u1 p, u2 p, u3 p, u4 p}

set_option maxHeartbeats 8000000 in
lemma pack5_eq_add (a b c d e : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    pack5 a b c d e = a + 256 * (b + 256 * (c + 256 * (d + 256 * e))) := by
  have hor_add : ∀ x y : Nat, x < 256 → (x ||| (y <<< 8)) = x + 256 * y := fun x y hx => by
    have hmul : y <<< 8 = 256 * y := by rw [Nat.shiftLeft_eq]; ring
    rw [hmul]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    have hsum : (x + 256 * y) = (2 ^ 8 * y + x) := by omega
    rw [hsum, Nat.testBit_two_pow_mul_add _ hx]
    by_cases hk : k < 8
    · have h2 : Nat.testBit (256 * y) k = false := by
        have : 256 * y = 2 ^ 8 * y + 0 := by omega
        rw [this, Nat.testBit_two_pow_mul_add _ (by omega), if_pos hk, Nat.zero_testBit]
      rw [if_pos hk, h2, Bool.or_false]
    · have hx8 : x < 2 ^ 8 := by omega
      have h1 : Nat.testBit x k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx8 (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ k)))
      have h2 : Nat.testBit (256 * y) k = Nat.testBit y (k - 8) := by
        have : 256 * y = 2 ^ 8 * y + 0 := by omega
        rw [this, Nat.testBit_two_pow_mul_add _ (by omega), if_neg hk]
      rw [if_neg hk, h1, h2, Bool.false_or]
  have hor_assoc : ∀ x y z : Nat, (x ||| y) ||| z = x ||| (y ||| z) := fun x y z =>
    Nat.eq_of_testBit_eq (fun k => by simp [Nat.testBit_or, Bool.or_assoc])
  have hsh : ∀ x n m : Nat, (x <<< n) <<< m = x <<< (n + m) := fun x n m => by
    simp [Nat.shiftLeft_eq, pow_add, mul_assoc]
  have hor_sh : ∀ (x y n : Nat), (x ||| y) <<< n = (x <<< n) ||| (y <<< n) := fun x y n =>
    Nat.eq_of_testBit_eq (fun k => by
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      cases decide (n ≤ k) <;> simp)
  unfold pack5
  rw [hor_assoc, hor_assoc, hor_assoc]
  have he1 : (d <<< 24) ||| (e <<< 32) = (d ||| (e <<< 8)) <<< 24 := by
    rw [← hsh e 8 24, ← hor_sh d (e <<< 8) 24]
  have hc1 : (c <<< 16) ||| ((d <<< 24) ||| (e <<< 32)) = (c ||| ((d ||| (e <<< 8)) <<< 8)) <<< 16 := by
    rw [he1, ← hsh _ 8 16, ← hor_sh c _ 16]
  have hb1 : (b <<< 8) ||| ((c <<< 16) ||| ((d <<< 24) ||| (e <<< 32))) =
      (b ||| ((c ||| ((d ||| (e <<< 8)) <<< 8)) <<< 8)) <<< 8 := by
    rw [hc1, ← hsh _ 8 8, ← hor_sh b _ 8]
  rw [hb1, hor_add a _ ha, hor_add b _ hb, hor_add c _ hc, hor_add d _ hd]

set_option maxHeartbeats 8000000 in
lemma pack5_unpack (a b c d e : Nat) (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) (hc : c < 2 ^ 8) (hd : d < 2 ^ 8) (he : e < 2 ^ 8) :
    u0 (pack5 a b c d e) = a ∧ u1 (pack5 a b c d e) = b ∧ u2 (pack5 a b c d e) = c ∧
    u3 (pack5 a b c d e) = d ∧ u4 (pack5 a b c d e) = e := by
  have hp := pack5_eq_add a b c d e ha hb hc hd
  have h255 : ∀ n : Nat, n &&& 255 = n % 256 := fun n => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hstep : ∀ x y : Nat, x < 256 → (x + 256 * y) / 256 = y ∧ (x + 256 * y) % 256 = x := fun x y hx =>
    ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add],
     by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]⟩
  have hd0 := hstep a (b + 256 * (c + 256 * (d + 256 * e))) ha
  have hd1 := hstep b (c + 256 * (d + 256 * e)) hb
  have hd2 := hstep c (d + 256 * e) hc
  have hd3 := hstep d e hd
  have hdiv8 : ∀ n : Nat, n >>> 8 = n / 256 := fun n => by rw [Nat.shiftRight_eq_div_pow]
  have hdiv16 : ∀ n : Nat, n >>> 16 = (n / 256) / 256 := fun n => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hdiv24 : ∀ n : Nat, n >>> 24 = ((n / 256) / 256) / 256 := fun n => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hdiv32 : ∀ n : Nat, n >>> 32 = (((n / 256) / 256) / 256) / 256 := fun n => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold u0 u1 u2 u3 u4
  rw [h255, h255, h255, h255, h255, hdiv8, hdiv16, hdiv24, hdiv32, hp]
  refine ⟨hd0.2, ?_, ?_, ?_, ?_⟩
  · rw [hd0.1, hd1.2]
  · rw [hd0.1, hd1.1, hd2.2]
  · rw [hd0.1, hd1.1, hd2.1, hd3.2]
  · rw [hd0.1, hd1.1, hd2.1, hd3.1, Nat.mod_eq_of_lt (by omega : e < 256)]

set_option maxHeartbeats 8000000 in
lemma lex_lt_step {B x y r s : Nat} (hr : r < B) (hs : s < B) (hxy : x ≠ y) :
    x < y ↔ x * B + r < y * B + s := by
  have hgo : ∀ a b u v : Nat, u < B → a < b → a * B + u < b * B + v := fun a b u v hu hab => by
    have h1 : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right B hab
    have h2 : a * B + u < (a + 1) * B := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hu _
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right _ _))
  constructor
  · exact hgo x y r s hr
  · intro hlt
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact h
    · exact absurd (Nat.lt_trans hlt (hgo y x s r hs h)) (Nat.lt_irrefl _)

set_option maxHeartbeats 8000000 in
lemma lex_eq_step {B x y r s : Nat} (hr : r < B) (hs : s < B) (heq : x * B + r = y * B + s) :
    x = y ∧ r = s := by
  have hxy : x = y := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Nat.ne_of_lt ((lex_lt_step hr hs hne).mp h) heq
    · exact Nat.ne_of_gt ((lex_lt_step hs hr (Ne.symm hne)).mp h) heq
  subst hxy
  exact ⟨rfl, Nat.add_left_cancel heq⟩

set_option maxHeartbeats 8000000 in
lemma base_bound {B a r : Nat} (ha : a < 256) (hr : r < B) : a * B + r < 256 * B := by
  have h1 : (a + 1) * B ≤ 256 * B := Nat.mul_le_mul_right B ha
  have h2 : a * B + r < (a + 1) * B := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
  exact Nat.lt_of_lt_of_le h2 h1

set_option maxHeartbeats 8000000 in
def k3 (p : Nat) : Nat := u3 p * 256 + u4 p
set_option maxHeartbeats 8000000 in
def k2 (p : Nat) : Nat := u2 p * (256 * 256) + k3 p
set_option maxHeartbeats 8000000 in
def k1 (p : Nat) : Nat := u1 p * (256 * (256 * 256)) + k2 p
set_option maxHeartbeats 8000000 in
def key5 (p : Nat) : Nat := u0 p * (256 * (256 * (256 * 256))) + k1 p

set_option maxHeartbeats 8000000 in
lemma u_lt_256 (p : Nat) : u0 p < 256 ∧ u1 p < 256 ∧ u2 p < 256 ∧ u3 p < 256 ∧ u4 p < 256 := by
  have h255 : ∀ n : Nat, (n &&& 255) < 256 := fun n => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  exact ⟨h255 _, h255 _, h255 _, h255 _, h255 _⟩

set_option maxHeartbeats 8000000 in
lemma k_bounds (p : Nat) :
    u4 p < 256 ∧ k3 p < 256 * 256 ∧ k2 p < 256 * (256 * 256) ∧ k1 p < 256 * (256 * (256 * 256)) := by
  obtain ⟨_, a1, a2, a3, a4⟩ := u_lt_256 p
  have h3 : k3 p < 256 * 256 := base_bound a3 a4
  have h2 : k2 p < 256 * (256 * 256) := base_bound a2 h3
  have h1 : k1 p < 256 * (256 * (256 * 256)) := base_bound a1 h2
  exact ⟨a4, h3, h2, h1⟩

set_option maxHeartbeats 8000000 in
lemma lt5_iff_key5 (p q : Nat) : lt5 p q = true ↔ key5 p < key5 q := by
  obtain ⟨p4, pk3, pk2, pk1⟩ := k_bounds p
  obtain ⟨q4, qk3, qk2, qk1⟩ := k_bounds q
  unfold lt5 key5 k1 k2 k3; dsimp only
  by_cases h0 : u0 p = u0 q
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left]
    by_cases h1 : u1 p = u1 q
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left]
      by_cases h2 : u2 p = u2 q
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left]
        by_cases h3 : u3 p = u3 q
        · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left, Nat.blt_eq]
        · simp only [bne_iff_ne, ne_eq, h3, not_false_eq_true, ↓reduceIte, Nat.blt_eq]
          exact lex_lt_step p4 q4 h3
      · simp only [bne_iff_ne, ne_eq, h2, not_false_eq_true, ↓reduceIte, Nat.blt_eq]
        exact lex_lt_step pk3 qk3 h2
    · simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, ↓reduceIte, Nat.blt_eq]
      exact lex_lt_step pk2 qk2 h1
  · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, Nat.blt_eq]
    exact lex_lt_step pk1 qk1 h0

set_option maxHeartbeats 8000000 in
lemma lt5_irrefl (p : Nat) : lt5 p p = false := by
  rw [Bool.eq_false_iff, ne_eq, lt5_iff_key5]; exact Nat.lt_irrefl _

set_option maxHeartbeats 8000000 in
lemma lt5_trans {p q r : Nat} (h1 : lt5 p q = true) (h2 : lt5 q r = true) : lt5 p r = true := by
  rw [lt5_iff_key5] at h1 h2 ⊢; exact Nat.lt_trans h1 h2

set_option maxHeartbeats 8000000 in
lemma lt5_trich {p q : Nat} (hp : valid5 p = true) (hq : valid5 q = true) :
    lt5 p q = true ∨ p = q ∨ lt5 q p = true := by
  rw [lt5_iff_key5, lt5_iff_key5]
  rcases lt_trichotomy (key5 p) (key5 q) with h | h | h
  · exact Or.inl h
  · right; left
    obtain ⟨p4, pk3, pk2, pk1⟩ := k_bounds p
    obtain ⟨q4, qk3, qk2, qk1⟩ := k_bounds q
    obtain ⟨e0, hk1⟩ := lex_eq_step pk1 qk1 h
    obtain ⟨e1, hk2⟩ := lex_eq_step pk2 qk2 hk1
    obtain ⟨e2, hk3⟩ := lex_eq_step pk3 qk3 hk2
    obtain ⟨e3, e4⟩ := lex_eq_step p4 q4 hk3
    unfold valid5 at hp hq
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hp hq
    rw [hp.2, hq.2, e0, e1, e2, e3, e4]
  · exact Or.inr (Or.inr h)

set_option maxHeartbeats 8000000 in
lemma sorted5_pairwise (l : List Nat) (h : sorted5 l = true) :
    l.Pairwise (fun x y => lt5 x y = true) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y tl =>
      rw [sorted5] at h
      simp only [Bool.and_eq_true] at h
      have hpw := ih h.2
      refine List.Pairwise.cons ?_ hpw
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact h.1
      · exact lt5_trans h.1 ((List.pairwise_cons.mp hpw).1 z htl)

set_option maxHeartbeats 8000000 in
lemma sorted5_nodup (l : List Nat) (h : sorted5 l = true) : l.Nodup := by
  have hpw := sorted5_pairwise l h
  exact hpw.imp (fun hlt heq => by subst heq; rw [lt5_irrefl] at hlt; cases hlt)

set_option maxHeartbeats 8000000 in
lemma toFinset5_inj {p q : Nat} (hp : valid5 p = true) (hq : valid5 q = true)
    (heq : toFinset5 p = toFinset5 q) : p = q := by
  unfold valid5 at hp hq
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hp hq
  have hmem : ∀ z, z ∈ ({u0 p, u1 p, u2 p, u3 p, u4 p} : Finset Nat) ↔
      z ∈ ({u0 q, u1 q, u2 q, u3 q, u4 q} : Finset Nat) := fun z => by
    change z ∈ toFinset5 p ↔ z ∈ toFinset5 q; rw [heq]
  have hmin : ∀ a b c d e a' b' c' d' e' : Nat,
      a < b → b < c → c < d → d < e →
      a' < b' → b' < c' → c' < d' → d' < e' →
      (∀ z, (z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) ↔ (z = a' ∨ z = b' ∨ z = c' ∨ z = d' ∨ z = e')) →
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
    intro a b c d e a' b' c' d' e' h1 h2 h3 h4 h1' h2' h3' h4' hiff
    have ha : a = a' := by
      have hL : a' ≤ a := by rcases (hiff a).mp (Or.inl rfl) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hR : a ≤ a' := by rcases (hiff a').mpr (Or.inl rfl) with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    subst ha
    have hb : b = b' := by
      have hL : b' ≤ b := by rcases (hiff b).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hR : b ≤ b' := by rcases (hiff b').mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    subst hb
    have hc : c = c' := by
      have hL : c' ≤ c := by rcases (hiff c).mp (Or.inr (Or.inr (Or.inl rfl))) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hR : c ≤ c' := by rcases (hiff c').mpr (Or.inr (Or.inr (Or.inl rfl))) with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    subst hc
    have hd : d = d' := by
      have hL : d' ≤ d := by rcases (hiff d).mp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hR : d ≤ d' := by rcases (hiff d').mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    subst hd
    have he : e = e' := by
      have hL : e' ≤ e := by rcases (hiff e).mp (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with rfl | rfl | rfl | rfl | rfl <;> omega
      have hR : e ≤ e' := by rcases (hiff e').mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    exact ⟨rfl, rfl, rfl, rfl, he⟩
  have hiff : ∀ z, (z = u0 p ∨ z = u1 p ∨ z = u2 p ∨ z = u3 p ∨ z = u4 p) ↔
      (z = u0 q ∨ z = u1 q ∨ z = u2 q ∨ z = u3 q ∨ z = u4 q) := fun z => by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem z
  obtain ⟨e0, e1, e2, e3, e4⟩ := hmin _ _ _ _ _ _ _ _ _ _
    hp.1.1.1.1.1 hp.1.1.1.1.2 hp.1.1.1.2 hp.1.1.2
    hq.1.1.1.1.1 hq.1.1.1.1.2 hq.1.1.1.2 hq.1.1.2 hiff
  rw [hp.2, hq.2, e0, e1, e2, e3, e4]

set_option maxHeartbeats 8000000 in
lemma interCount5Go_spec : ∀ (fuel : Nat) (l1 l2 : List Nat),
    l1.length + l2.length ≤ fuel →
    sorted5 l1 = true → sorted5 l2 = true →
    (∀ x ∈ l1, valid5 x = true) → (∀ y ∈ l2, valid5 y = true) →
    interCount5Go fuel l1 l2 = (l1.filter (fun x => decide (x ∈ l2))).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l1 l2 hle _ _ _ _
    cases l1 with
    | nil => simp [interCount5Go]
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro l1 l2 hle hs1 hs2 hv1 hv2
    cases l1 with
    | nil => simp [interCount5Go]
    | cons x xs =>
      cases l2 with
      | nil => simp [interCount5Go]
      | cons y ys =>
        have hpw1 := sorted5_pairwise (x :: xs) hs1
        have hpw2 := sorted5_pairwise (y :: ys) hs2
        have hs1' : sorted5 xs = true := by
          cases xs with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hs1).2
        have hs2' : sorted5 ys = true := by
          cases ys with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hs2).2
        have hv1' : ∀ z ∈ xs, valid5 z = true := fun z hz => hv1 z (List.mem_cons_of_mem _ hz)
        have hv2' : ∀ z ∈ ys, valid5 z = true := fun z hz => hv2 z (List.mem_cons_of_mem _ hz)
        rw [interCount5Go]
        by_cases hxy : x = y
        · subst hxy
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih xs ys (by simp at hle; omega) hs1' hs2' hv1' hv2']
          have hnot1 : x ∉ xs := (List.nodup_cons.mp (sorted5_nodup _ hs1)).1
          have hfil : xs.filter (fun z => decide (z ∈ x :: ys)) = xs.filter (fun z => decide (z ∈ ys)) := by
            apply List.filter_congr
            intro z hz
            have hne : z ≠ x := fun heq => hnot1 (heq ▸ hz)
            simp [hne]
          rw [List.filter_cons, if_pos (decide_eq_true List.mem_cons_self), List.length_cons, hfil]
          omega
        · have hbeq : (x == y) = false := beq_false_of_ne hxy
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : lt5 x y = true
          · simp only [hlt, ↓reduceIte]
            rw [ih xs (y :: ys) (by simp only [List.length_cons] at hle ⊢; omega) hs1' hs2 hv1' hv2]
            have hnot2 : x ∉ y :: ys := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | hys
              · exact hxy rfl
              · have h2 := (List.pairwise_cons.mp hpw2).1 x hys
                have h3 := lt5_trans hlt h2
                rw [lt5_irrefl] at h3; cases h3
            rw [List.filter_cons, if_neg (by simp [hnot2])]
          · have hltf : lt5 x y = false := Bool.eq_false_iff.mpr hlt
            rw [hltf]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih (x :: xs) ys (by simp only [List.length_cons] at hle ⊢; omega) hs1 hs2' hv1 hv2']
            have hyx : lt5 y x = true := by
              rcases lt5_trich (hv1 x List.mem_cons_self) (hv2 y List.mem_cons_self) with h | h | h
              · exact absurd h hlt
              · exact absurd h hxy
              · exact h
            have hnot1 : y ∉ x :: xs := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | hxs
              · exact hxy rfl
              · have h2 := (List.pairwise_cons.mp hpw1).1 y hxs
                have h3 := lt5_trans hyx h2
                rw [lt5_irrefl] at h3; cases h3
            have hfil : (x :: xs).filter (fun z => decide (z ∈ y :: ys)) =
                (x :: xs).filter (fun z => decide (z ∈ ys)) := by
              apply List.filter_congr
              intro z hz
              have hne : z ≠ y := fun heq => hnot1 (heq ▸ hz)
              simp [hne]
            rw [hfil]

set_option maxHeartbeats 8000000 in
lemma drops5_eq_of_shards (isAlt : Bool)
    (pairs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (exactList fpList : List Nat)
    (hExAll : exactList.all (checkDetZero isAlt) = true)
    (hFpAll : fpList.all (checkDetNZ isAlt) = true)
    (hPairsOk : checkPairList isAlt pairs = true)
    (hCovOk : ∀ a b, a < b → b < 176 →
      ∃ exc, (a, b, exc) ∈ pairs ∧ (∀ t ∈ exc, b < t.1) ∧
        (∀ k l m, (k, l, m) ∈ exc → pack5 a b k l m ∈ exactList ∨ pack5 a b k l m ∈ fpList)) :
    dropsFn (if isAlt then altFn else origFn) 5 = (exactList.map toFinset5).toFinset := by
  ext E
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro hE
    have hE5 : E ∈ N.powersetCard 5 := (mem_dropsFn_iff isAlt 5 E).mp hE |>.1
    rcases Finset.mem_powersetCard.mp hE5 with ⟨hsub, hcard⟩
    have hlen : (E.sort (· ≤ ·)).length = 5 := by rw [Finset.length_sort, hcard]
    have hpw_le : (E.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort E (· ≤ ·)
    have hpw_ne : (E.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup E (· ≤ ·)
    have hpw : (E.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hpw_le.and hpw_ne).imp (fun h => lt_of_le_of_ne h.1 h.2)
    cases hs : E.sort (· ≤ ·) with
    | nil => rw [hs] at hlen; cases hlen
    | cons a l1 =>
      cases l1 with
      | nil => rw [hs] at hlen; cases hlen
      | cons b l2 =>
        cases l2 with
        | nil => rw [hs] at hlen; cases hlen
        | cons c l3 =>
          cases l3 with
          | nil => rw [hs] at hlen; cases hlen
          | cons d l4 =>
            cases l4 with
            | nil => rw [hs] at hlen; cases hlen
            | cons e l5 =>
              cases l5 with
              | cons _ _ => rw [hs] at hlen; cases hlen
              | nil =>
                rw [hs] at hpw
                simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
                  forall_eq_or_imp, forall_eq, and_true] at hpw
                have hab : a < b := hpw.1.1
                have hbc : b < c := hpw.2.1.1
                have hcd : c < d := hpw.2.2.1.1
                have hde : d < e := hpw.2.2.2.1
                have hEeq : E = {a, b, c, d, e} := by
                  ext z
                  have := Finset.mem_sort (r := (· ≤ ·)) (s := E) (a := z)
                  rw [hs] at this
                  simp [← this]
                have he_lt : e < 176 := Finset.mem_range.mp (hsub (by rw [hEeq]; simp))
                have hdet0 : det5Int isAlt a b c d e = 0 :=
                  (mem_dropsFn_five_iff isAlt a b c d e hab hbc hcd hde he_lt).mp (hEeq ▸ hE)
                obtain ⟨exc, hmem_ab, hgt_exc, hsub_exc⟩ := hCovOk a b hab (by omega)
                have hce_mem : (c, d, e) ∈ exc := by
                  by_contra hnot
                  have hind := checkPairList_sound isAlt pairs hPairsOk hmem_ab (by omega) (by omega)
                    hgt_exc c d e hbc hcd hde he_lt hnot
                  exact det5Int_ne_zero_of_zmod isAlt a b c d e (by omega) (by omega) (by omega) (by omega) he_lt hind hdet0
                have hunp := pack5_unpack a b c d e (by omega) (by omega) (by omega) (by omega) (by omega)
                rcases hsub_exc c d e hce_mem with hInEx | hInFp
                · refine ⟨pack5 a b c d e, hInEx, ?_⟩
                  unfold toFinset5
                  rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2, hEeq]
                · exfalso
                  have hfp := List.all_eq_true.mp hFpAll _ hInFp
                  unfold checkDetNZ at hfp
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfp
                  rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2] at hfp
                  have h61 := (det5Mod61_eq_zero_iff isAlt a b c d e (by omega) (by omega) (by omega) (by omega) he_lt).mpr hdet0
                  exact hfp.2 h61
  · rintro ⟨p, hp, rfl⟩
    have h1 := List.all_eq_true.mp hExAll p hp
    unfold checkDetZero at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hv := h1.1
    unfold valid5 at hv
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hv
    have hdet0 := (det5Mod61_eq_zero_iff isAlt _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hv.1.2).mp h1.2
    exact (mem_dropsFn_five_iff isAlt _ _ _ _ _ hv.1.1.1.1.1 hv.1.1.1.1.2 hv.1.1.1.2 hv.1.1.2 hv.1.2).mpr hdet0

-- Section 7: 4-drops and 3-drops from 5-drops!
set_option maxHeartbeats 8000000 in
lemma dropsFn_mono {f : Nat → Finset Nat} {k : Nat} {E : Finset Nat} {x : Nat}
    (hE : E ∈ dropsFn f k) (hxN : x ∈ N) (hxE : x ∉ E) :
    insert x E ∈ dropsFn f (k + 1) := by
  unfold dropsFn at hE ⊢
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE ⊢
  rcases hE with ⟨⟨hsub, hcard⟩, d, hd0, hlin⟩
  refine ⟨⟨Finset.insert_subset hxN hsub, by rw [Finset.card_insert_of_notMem hxE, hcard]⟩, d, hd0, ?_⟩
  intro i hi
  apply hlin i
  rw [mem_sdiff_cls] at hi ⊢
  exact ⟨hi.1, fun hm => hi.2 (Finset.mem_insert_of_mem hm)⟩

set_option maxHeartbeats 8000000 in
private lemma alt4_wit1_ok :
    (List.range 5).all (fun r =>
      hInt true r 43 + hInt true r 56 + hInt true r 89 + hInt true r 132 == 0) = true := by decide

set_option maxHeartbeats 8000000 in
private lemma alt4_wit2_ok :
    (List.range 5).all (fun r =>
      (-5) * hInt true r 74 + 4 * hInt true r 114 + 6 * hInt true r 149 + 7 * hInt true r 159 == 0) = true := by decide

set_option maxHeartbeats 8000000 in
lemma alt4_wits_mem :
    ({43, 56, 89, 132} : Finset Nat) ∈ dropsFn altFn 4 ∧
    ({74, 114, 149, 159} : Finset Nat) ∈ dropsFn altFn 4 := by
  constructor
  · rw [show altFn = (if true then altFn else origFn) from rfl, mem_dropsFn_iff true 4]
    refine ⟨Finset.mem_powersetCard.mpr ⟨by decide, by decide⟩,
      fun i => if i.1 ∈ ({43, 56, 89, 132} : Finset Nat) then 1 else 0, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨43, by omega⟩
      simp at this
    · intro i hi; simp [hi]
    · ext r
      have hr := List.all_eq_true.mp alt4_wit1_ok r.1 (List.mem_range.mpr r.2)
      simp only [beq_iff_eq] at hr
      simp only [Matrix.mulVec, dotProduct, hMat, Pi.zero_apply]
      let S : Finset (Fin 176) := {⟨43, by omega⟩, ⟨56, by omega⟩, ⟨89, by omega⟩, ⟨132, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · dsimp only [S]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte, mul_one]
        have hcast : ((hInt true r.1 43 + hInt true r.1 56 + hInt true r.1 89 + hInt true r.1 132 : Int) : ℝ) = 0 := by
          rw [hr, Int.cast_zero]
        push_cast at hcast
        linarith
      · intro i _ hiS
        have hnot : i.1 ∉ ({43, 56, 89, 132} : Finset Nat) := by
          intro hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          apply hiS
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          exact hm
        simp [hnot]
  · rw [show altFn = (if true then altFn else origFn) from rfl, mem_dropsFn_iff true 4]
    let y : Fin 176 → ℝ := fun i =>
      if i.1 = 74 then -5 else if i.1 = 114 then 4 else if i.1 = 149 then 6 else if i.1 = 159 then 7 else 0
    refine ⟨Finset.mem_powersetCard.mpr ⟨by decide, by decide⟩, y, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨74, by omega⟩
      simp [y] at this
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [y, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    · ext r
      have hr := List.all_eq_true.mp alt4_wit2_ok r.1 (List.mem_range.mpr r.2)
      simp only [beq_iff_eq] at hr
      simp only [Matrix.mulVec, dotProduct, hMat, Pi.zero_apply]
      let S : Finset (Fin 176) := {⟨74, by omega⟩, ⟨114, by omega⟩, ⟨149, by omega⟩, ⟨159, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · dsimp only [S]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [y]
        norm_num
        have hcast : (((-5) * hInt true r.1 74 + 4 * hInt true r.1 114 + 6 * hInt true r.1 149 + 7 * hInt true r.1 159 : Int) : ℝ) = 0 := by
          rw [hr, Int.cast_zero]
        push_cast at hcast
        linarith
      · intro i _ hiS
        have hnot : i.1 ≠ 74 ∧ i.1 ≠ 114 ∧ i.1 ≠ 149 ∧ i.1 ≠ 159 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hiS
          exact hiS
        simp [y, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

set_option maxHeartbeats 8000000 in
lemma drops4_subset_allowed (isAlt : Bool) (exactList : List Nat) (allowed : List (Nat × Nat × Nat × Nat))
    (hExAll : exactList.all (checkDetZero isAlt) = true)
    (hDrops5 : dropsFn (if isAlt then altFn else origFn) 5 = (exactList.map toFinset5).toFinset)
    (hNoOther : checkNoOther4Drops61 isAlt exactList allowed = true)
    (E : Finset Nat) (hE : E ∈ dropsFn (if isAlt then altFn else origFn) 4) :
    ∃ t ∈ allowed, E = {t.1, t.2.1, t.2.2.1, t.2.2.2} := by
  have hE4 : E ∈ N.powersetCard 4 := (mem_dropsFn_iff isAlt 4 E).mp hE |>.1
  rcases Finset.mem_powersetCard.mp hE4 with ⟨hsub, hcard⟩
  have hne : (Finset.range 5 \ E).Nonempty := by
    apply Finset.card_pos.mp
    have hle : (Finset.range 5 ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    have hadd := Finset.card_sdiff_add_card_inter (Finset.range 5) E
    rw [Finset.card_range] at hadd
    omega
  obtain ⟨x, hx⟩ := hne
  rcases Finset.mem_sdiff.mp hx with ⟨hx5, hxE⟩
  have hx5' : x < 5 := Finset.mem_range.mp hx5
  have hIns : insert x E ∈ dropsFn (if isAlt then altFn else origFn) 5 :=
    dropsFn_mono hE (Finset.mem_range.mpr (by omega)) hxE
  rw [hDrops5, List.mem_toFinset, List.mem_map] at hIns
  obtain ⟨p, hp, hpEq⟩ := hIns
  have hpVal : valid5 p = true := by
    have h1 := List.all_eq_true.mp hExAll p hp
    unfold checkDetZero at h1
    exact (Bool.and_eq_true _ _ |>.mp h1).1
  unfold valid5 at hpVal
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hpVal
  set a := u0 p; set b := u1 p; set c := u2 p; set d := u3 p; set e := u4 p
  have hab : a < b := hpVal.1.1.1.1.1
  have hbc : b < c := hpVal.1.1.1.1.2
  have hcd : c < d := hpVal.1.1.1.2
  have hde : d < e := hpVal.1.1.2
  have he176 : e < 176 := hpVal.1.2
  have hx_in : x ∈ ({a, b, c, d, e} : Finset Nat) := by
    rw [show ({a, b, c, d, e} : Finset Nat) = toFinset5 p from rfl, hpEq]
    exact Finset.mem_insert_self x E
  have ha5 : a < 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl | rfl | rfl | rfl <;> omega
  have hchkP := List.all_eq_true.mp hNoOther p hp
  change (if Nat.blt a 5 then
    check4Cand61 isAlt allowed b c d e &&
    check4Cand61 isAlt allowed a c d e &&
    check4Cand61 isAlt allowed a b d e &&
    check4Cand61 isAlt allowed a b c e &&
    check4Cand61 isAlt allowed a b c d else true) = true at hchkP
  simp only [Nat.blt_eq.mpr ha5, ↓reduceIte, Bool.and_eq_true] at hchkP
  have hElim : ∀ q0 q1 q2 q3 : Nat, q0 < q1 → q1 < q2 → q2 < q3 → q3 < 176 →
      E = {q0, q1, q2, q3} → check4Cand61 isAlt allowed q0 q1 q2 q3 = true →
      ∃ t ∈ allowed, E = {t.1, t.2.1, t.2.2.1, t.2.2.2} := by
    intro q0 q1 q2 q3 h01 h12 h23 h3 hEq hc4
    unfold check4Cand61 at hc4
    rw [Bool.or_eq_true] at hc4
    rcases hc4 with hAll | hAny
    · obtain ⟨t, ht, hteq⟩ := List.any_eq_true.mp hAll
      simp only [beq_iff_eq] at hteq
      rcases t with ⟨t0, t1, t2, t3⟩
      injection hteq with e0 e123; injection e123 with e1 e23; injection e23 with e2 e3
      subst e0; subst e1; subst e2; subst e3
      exact ⟨(t0, t1, t2, t3), ht, hEq⟩
    · exfalso
      obtain ⟨y, hy, hyok⟩ := List.any_eq_true.mp hAny
      have hy5 : y < 5 := List.mem_range.mp hy
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hyok
      have hyE : y ∉ E := by
        rw [hEq]; simp [hyok.1.1.1.1, hyok.1.1.1.2, hyok.1.1.2, hyok.1.2]
      have hInsY : insert y E ∈ dropsFn (if isAlt then altFn else origFn) 5 :=
        dropsFn_mono hE (Finset.mem_range.mpr (by omega)) hyE
      set t := insertSorted4 y q0 q1 q2 q3
      have ht_ord : t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 ∧
          t.2.2.2.2 < 176 ∧ ({t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2} : Finset Nat) = insert y E := by
        unfold t insertSorted4
        rw [hEq]
        by_cases h1 : y < q0
        · simp only [Nat.blt_eq.mpr h1, ↓reduceIte]
          exact ⟨h1, h01, h12, h23, h3, trivial⟩
        rw [if_neg (by rw [Nat.blt_eq]; exact h1)]
        by_cases h2 : y < q1
        · simp only [Nat.blt_eq.mpr h2, ↓reduceIte]
          exact ⟨by omega, h2, h12, h23, h3, by rw [Finset.insert_comm q0 y]⟩
        rw [if_neg (by rw [Nat.blt_eq]; exact h2)]
        by_cases h3' : y < q2
        · simp only [Nat.blt_eq.mpr h3', ↓reduceIte]
          exact ⟨h01, by omega, h3', h23, h3, by rw [Finset.insert_comm q1 y, Finset.insert_comm q0 y]⟩
        rw [if_neg (by rw [Nat.blt_eq]; exact h3')]
        by_cases h4 : y < q3
        · simp only [Nat.blt_eq.mpr h4, ↓reduceIte]
          exact ⟨h01, h12, by omega, h4, h3, by rw [Finset.insert_comm q2 y, Finset.insert_comm q1 y, Finset.insert_comm q0 y]⟩
        rw [if_neg (by rw [Nat.blt_eq]; exact h4)]
        dsimp only
        exact ⟨h01, h12, h23, by omega, by omega,
          by rw [Finset.pair_comm q3 y, Finset.insert_comm q2 y, Finset.insert_comm q1 y, Finset.insert_comm q0 y]⟩
      have hdet0 := (mem_dropsFn_five_iff isAlt t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
        ht_ord.1 ht_ord.2.1 ht_ord.2.2.1 ht_ord.2.2.2.1 ht_ord.2.2.2.2.1).mp (ht_ord.2.2.2.2.2 ▸ hInsY)
      have h61 := (det5Mod61_eq_zero_iff isAlt t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (by omega) (by omega) (by omega) (by omega) ht_ord.2.2.2.2.1).mpr hdet0
      exact hyok.2 h61
  have hEerase : E = ({a, b, c, d, e} : Finset Nat).erase x := by
    rw [show ({a, b, c, d, e} : Finset Nat) = toFinset5 p from rfl, hpEq, Finset.erase_insert hxE]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
  have hEr : ∀ u v0 v1 v2 v3 : Nat, u ≠ v0 → u ≠ v1 → u ≠ v2 → u ≠ v3 →
      ({u, v0, v1, v2, v3} : Finset Nat).erase u = {v0, v1, v2, v3} := fun u v0 v1 v2 v3 h0 h1 h2 h3 =>
    Finset.erase_insert (by simp [h0, h1, h2, h3])
  rcases hx_in with rfl | rfl | rfl | rfl | rfl
  · apply hElim b c d e hbc hcd hde he176 _ hchkP.1.1.1.1
    rw [hEerase, hEr a b c d e (by omega) (by omega) (by omega) (by omega)]
  · apply hElim a c d e (by omega) hcd hde he176 _ hchkP.1.1.1.2
    rw [hEerase, Finset.insert_comm a b, hEr b a c d e (by omega) (by omega) (by omega) (by omega)]
  · apply hElim a b d e hab (by omega) hde he176 _ hchkP.1.1.2
    rw [hEerase, Finset.insert_comm b c, Finset.insert_comm a c, hEr c a b d e (by omega) (by omega) (by omega) (by omega)]
  · apply hElim a b c e hab hbc (by omega) he176 _ hchkP.1.2
    rw [hEerase, Finset.insert_comm c d, Finset.insert_comm b d, Finset.insert_comm a d, hEr d a b c e (by omega) (by omega) (by omega) (by omega)]
  · apply hElim a b c d hab hbc hcd (by omega) _ hchkP.2
    rw [hEerase, Finset.pair_comm d e, Finset.insert_comm c e, Finset.insert_comm b e, Finset.insert_comm a e, hEr e a b c d (by omega) (by omega) (by omega) (by omega)]

-- Main theorem connecting all pieces!
set_option maxHeartbeats 8000000 in
theorem main_ok03
    (origPairs altPairs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hOrigOk : checkPairList false origPairs = true)
    (hAltOk : checkPairList true altPairs = true)
    (hOrigCov : ∀ a b, a < b → b < 176 →
      ∃ exc, (a, b, exc) ∈ origPairs ∧ (∀ t ∈ exc, b < t.1) ∧
        (∀ k l m, (k, l, m) ∈ exc → pack5 a b k l m ∈ o5List ∨ pack5 a b k l m ∈ fpOList))
    (hAltCov : ∀ a b, a < b → b < 176 →
      ∃ exc, (a, b, exc) ∈ altPairs ∧ (∀ t ∈ exc, b < t.1) ∧
        (∀ k l m, (k, l, m) ∈ exc → pack5 a b k l m ∈ a5List ∨ pack5 a b k l m ∈ fpAList)) :
    dropsFn origFn 4 = ∅ ∧ dropsFn altFn 3 = ∅ ∧
      dropsFn altFn 4 = {{43, 56, 89, 132}, {74, 114, 149, 159}} ∧
      (dropsFn origFn 5).card = 2888 ∧ (dropsFn altFn 5).card = 3818 ∧
      (dropsFn origFn 5 ∩ dropsFn altFn 5).card = 63 := by
  have hO5 : dropsFn origFn 5 = (o5List.map toFinset5).toFinset :=
    drops5_eq_of_shards false origPairs o5List fpOList o5List_all_ok fpOList_all_ok hOrigOk hOrigCov
  have hA5 : dropsFn altFn 5 = (a5List.map toFinset5).toFinset :=
    drops5_eq_of_shards true altPairs a5List fpAList a5List_all_ok fpAList_all_ok hAltOk hAltCov
  have hO_s : sorted5 o5List = true := o5List_sorted
  have hA_s : sorted5 a5List = true := a5List_sorted
  have hO_v : ∀ p ∈ o5List, valid5 p = true := fun p hp =>
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp o5List_all_ok p hp)).1
  have hA_v : ∀ p ∈ a5List, valid5 p = true := fun p hp =>
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp a5List_all_ok p hp)).1
  have hO_nd : (o5List.map toFinset5).Nodup :=
    (sorted5_nodup o5List hO_s).map_on (fun p hp q hq h => toFinset5_inj (hO_v p hp) (hO_v q hq) h)
  have hA_nd : (a5List.map toFinset5).Nodup :=
    (sorted5_nodup a5List hA_s).map_on (fun p hp q hq h => toFinset5_inj (hA_v p hp) (hA_v q hq) h)
  have hO5_card : (dropsFn origFn 5).card = 2888 := by
    rw [hO5, List.toFinset_card_of_nodup hO_nd, List.length_map, o5List_len]
  have hA5_card : (dropsFn altFn 5).card = 3818 := by
    rw [hA5, List.toFinset_card_of_nodup hA_nd, List.length_map, a5List_len]
  have hInter_card : (dropsFn origFn 5 ∩ dropsFn altFn 5).card = 63 := by
    rw [hO5, hA5]
    have hEq : (o5List.map toFinset5).toFinset ∩ (a5List.map toFinset5).toFinset =
        ((o5List.filter (fun p => decide (p ∈ a5List))).map toFinset5).toFinset := by
      ext S
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hEq⟩⟩
        have hpq : p = q := toFinset5_inj (hO_v p hp) (hA_v q hq) hEq.symm
        exact ⟨p, ⟨hp, hpq ▸ hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, ⟨p, hq, rfl⟩⟩
    rw [hEq]
    have hF_nd : ((o5List.filter (fun p => decide (p ∈ a5List))).map toFinset5).Nodup :=
      ((sorted5_nodup o5List hO_s).filter _).map_on (fun p hp q hq h =>
        toFinset5_inj (hO_v p (List.mem_of_mem_filter hp)) (hO_v q (List.mem_of_mem_filter hq)) h)
    rw [List.toFinset_card_of_nodup hF_nd, List.length_map,
        ← interCount5Go_spec 7000 o5List a5List (by rw [o5List_len, a5List_len]; omega) hO_s hA_s hO_v hA_v,
        interCount5_ok]
  have hO4 : dropsFn origFn 4 = ∅ := by
    ext E
    simp only [Finset.notMem_empty, iff_false]
    intro hE
    obtain ⟨t, ht, _⟩ := drops4_subset_allowed false o5List [] o5List_all_ok hO5 noOther4Orig_ok E hE
    cases ht
  have hA4 : dropsFn altFn 4 = {{43, 56, 89, 132}, {74, 114, 149, 159}} := by
    ext E
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hE
      obtain ⟨t, ht, hEq⟩ := drops4_subset_allowed true a5List
        [(43, 56, 89, 132), (74, 114, 149, 159)] a5List_all_ok hA5 noOther4Alt_ok E hE
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> [left; right] <;> exact hEq
    · rintro (rfl | rfl)
      · exact alt4_wits_mem.1
      · exact alt4_wits_mem.2
  have hA3 : dropsFn altFn 3 = ∅ := by
    ext E
    simp only [Finset.notMem_empty, iff_false]
    intro hE
    have hE3 : E ∈ N.powersetCard 3 := (mem_dropsFn_iff true 3 E).mp hE |>.1
    rcases Finset.mem_powersetCard.mp hE3 with ⟨hsub, hcard⟩
    have hcard_sdiff : (N \ E).card = 173 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have hN : N.card = 176 := Finset.card_range 176
      omega
    have himg : ((N \ E).image (fun x => insert x E)) ⊆ dropsFn altFn 4 := by
      intro S hS
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxE⟩
      exact dropsFn_mono hE hxN hxE
    have hinj : Set.InjOn (fun x => insert x E) (↑(N \ E) : Set Nat) := by
      intro x hx y hy hxy
      have hxE : x ∉ E := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
      have hyE : y ∉ E := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2
      dsimp only at hxy
      have hxIn : x ∈ insert y E := hxy ▸ Finset.mem_insert_self x E
      rcases Finset.mem_insert.mp hxIn with rfl | hm
      · rfl
      · exact absurd hm hxE
    have hle : 173 ≤ (dropsFn altFn 4).card := by
      rw [← hcard_sdiff, ← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    rw [hA4] at hle
    have h2 : ({{43, 56, 89, 132}, {74, 114, 149, 159}} : Finset (Finset Nat)).card ≤ 2 :=
      Finset.card_le_two
    omega
  exact ⟨hO4, hA3, hA4, hO5_card, hA5_card, hInter_card⟩

end Conjectures.TriangleLogSaving.Ok03.Exact
