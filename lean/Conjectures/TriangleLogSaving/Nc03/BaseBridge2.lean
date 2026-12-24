import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.BaseBridge
import Conjectures.TriangleLogSaving.Nc03.AdjAll

namespace NC03Bridge
open Finset BigOperators NC03Core

lemma strictAsc_pairwise : ∀ l : List Nat, strictAsc l = true -> l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => intro _; simp
    | cons b u =>
      intro h
      simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨?_, List.pairwise_cons.mpr hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxu
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hxu)

lemma strictAsc_nodup (l : List Nat) (h : strictAsc l = true) : l.Nodup :=
  (strictAsc_pairwise l h).imp ne_of_lt

lemma listMask_testBit : ∀ (l : List Nat) (acc x : Nat),
    (listMask l acc).testBit x = (acc.testBit x || l.contains x) := by
  intro l
  induction l with
  | nil => intro acc x; simp [listMask]
  | cons a t ih =>
    intro acc x
    simp only [listMask, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      List.contains_cons, Bool.or_assoc]
    by_cases e : x = a
    · subst e; simp
    · have h2 : (x == a) = false := by simp [e]
      have hne : (decide (a = x)) = false := by simp [Ne.symm e]
      simp [h2, hne]

lemma listMask_zero_testBit (l : List Nat) (x : Nat) :
    (listMask l 0).testBit x = l.contains x := by
  rw [listMask_testBit]; simp

lemma b0_mem_iff_rowMask (i x : Nat) (hi : i < 175) (hx : x < 171) :
    x ∈ b0 i ↔ (rowMask i).testBit x = true := by
  have hrm : checkRowMask i = true := by
    by_cases h0 : i < 60
    · exact (rangeSliceAll_eq_true_iff 0 60 checkRowMask).mp h_rowMasks0 i (by omega) (by omega)
    · by_cases h1 : i < 120
      · exact (rangeSliceAll_eq_true_iff 60 60 checkRowMask).mp h_rowMasks1 i (by omega) (by omega)
      · exact (rangeSliceAll_eq_true_iff 120 55 checkRowMask).mp h_rowMasks2 i (by omega) (by omega)
  unfold checkRowMask at hrm
  have hloop : ∀ n, checkRowMask.loop i (rowMask i) n = true -> ∀ k, k < n ->
      (rowMask i).testBit k =
        (if i == 28 then k == 42 || k == 60 || k == 81
         else if i == 29 then k == 2 || k == 25 || k == 63
         else if i == 30 then k == 3 || k == 28 || k == 64
         else if i == 31 then k == 7 || k == 30 || k == 69
         else if i == 33 then k == 9 || k == 32 || k == 73
         else if i == 35 then k == 8 || k == 51 || k == 77
         else if i == 52 then k == 40 || k == 49 || k == 108
         else if i == 75 then k == 31 || k == 48 || k == 140
         else if i == 78 then k == 0 || k == 23 || k == 150
         else
          ((tapeVal >>> (8 * (6 * k))) &&& 255 == i + 1) ||
          ((tapeVal >>> (8 * (6 * k + 1))) &&& 255 == i + 1) ||
          ((tapeVal >>> (8 * (6 * k + 2))) &&& 255 == i + 1) ||
          ((tapeVal >>> (8 * (6 * k + 3))) &&& 255 == i + 1) ||
          ((tapeVal >>> (8 * (6 * k + 4))) &&& 255 == i + 1) ||
          ((tapeVal >>> (8 * (6 * k + 5))) &&& 255 == i + 1)) := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      unfold checkRowMask.loop at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      by_cases e : k = m
      · subst e; simpa using hm.1
      · exact ih hm.2 k (by omega)
  have hbit := hloop 171 hrm x hx
  rw [hbit]
  have hshr : ∀ m : Nat, (tapeVal >>> m) &&& 255 = (tapeVal / 2 ^ m) % 256 := by
    intro m
    rw [Nat.shiftRight_eq_div_pow]
    change (tapeVal / 2 ^ m) &&& (2 ^ 8 - 1) = (tapeVal / 2 ^ m) % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod (tapeVal / 2 ^ m) 8
  have hrow : x ∈ row0 i ↔
      (((tapeVal >>> (8 * (6 * x))) &&& 255 == i + 1) ||
       ((tapeVal >>> (8 * (6 * x + 1))) &&& 255 == i + 1) ||
       ((tapeVal >>> (8 * (6 * x + 2))) &&& 255 == i + 1) ||
       ((tapeVal >>> (8 * (6 * x + 3))) &&& 255 == i + 1) ||
       ((tapeVal >>> (8 * (6 * x + 4))) &&& 255 == i + 1) ||
       ((tapeVal >>> (8 * (6 * x + 5))) &&& 255 == i + 1)) = true := by
    unfold row0 D0
    simp only [mem_filter, mem_range, hx, true_and, Bool.or_eq_true, beq_iff_eq, hshr]
    constructor
    · rintro ⟨j, hj, he⟩
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr he)))
      · exact Or.inl (Or.inl (Or.inr he))
      · exact Or.inl (Or.inr he)
      · exact Or.inr he
    · intro h
      rcases h with (((((h0 | h1) | h2) | h3) | h4) | h5)
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, h3⟩
      · exact ⟨4, by decide, h4⟩
      · exact ⟨5, by decide, h5⟩
  have hrepl3 : ∀ (a b c : Nat),
      (x ∈ ({a, b, c} : Finset Nat)) ↔ (((x == a) || (x == b) || (x == c)) = true) := by
    intro a b c; simp [mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq, or_assoc]
  unfold b0
  by_cases h28 : i = 28
  · subst h28; simp only [ite_true, beq_self_eq_true]; exact hrepl3 42 60 81
  by_cases h29 : i = 29
  · subst h29; simp only [h28, ite_false, ite_true, beq_iff_eq]; exact hrepl3 2 25 63
  by_cases h30 : i = 30
  · subst h30; simp only [h28, h29, ite_false, ite_true, beq_iff_eq]; exact hrepl3 3 28 64
  by_cases h31 : i = 31
  · subst h31; simp only [h28, h29, h30, ite_false, ite_true, beq_iff_eq]; exact hrepl3 7 30 69
  by_cases h33 : i = 33
  · subst h33; simp only [h28, h29, h30, h31, ite_false, ite_true, beq_iff_eq]; exact hrepl3 9 32 73
  by_cases h35 : i = 35
  · subst h35; simp only [h28, h29, h30, h31, h33, ite_false, ite_true, beq_iff_eq]; exact hrepl3 8 51 77
  by_cases h52 : i = 52
  · subst h52; simp only [h28, h29, h30, h31, h33, h35, ite_false, ite_true, beq_iff_eq]; exact hrepl3 40 49 108
  by_cases h75 : i = 75
  · subst h75; simp only [h28, h29, h30, h31, h33, h35, h52, ite_false, ite_true, beq_iff_eq]; exact hrepl3 31 48 140
  by_cases h78 : i = 78
  · subst h78; simp only [h28, h29, h30, h31, h33, h35, h52, h75, ite_false, ite_true, beq_iff_eq]; exact hrepl3 0 23 150
  · simp only [h28, h29, h30, h31, h33, h35, h52, h75, h78, ite_false, beq_iff_eq]; exact hrow

lemma b0_subset_D0 (i : Nat) : b0 i ⊆ D0 := by
  unfold b0
  split_ifs <;> first | exact filter_subset _ _ | decide

lemma rowList_toFinset_eq_b0 (i : Nat) (hi : i < 175) : (rowList i).toFinset = b0 i := by
  have hc := (rangeAll_eq_true_iff 175 checkRowList).mp h_rowLists i hi
  unfold checkRowList at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  ext x
  rw [List.mem_toFinset]
  by_cases hx : x < 171
  · rw [b0_mem_iff_rowMask i x hi hx, ← hc.2, listMask_zero_testBit, List.contains_iff_mem]
  · constructor
    · intro hm
      have := List.all_eq_true.mp hc.1.2 x hm
      simp only [decide_eq_true_eq] at this
      omega
    · intro hm
      exact absurd (mem_range.mp (b0_subset_D0 i hm)) hx

lemma rowList_nodup (i : Nat) (hi : i < 175) : (rowList i).Nodup := by
  have hc := (rangeAll_eq_true_iff 175 checkRowList).mp h_rowLists i hi
  unfold checkRowList at hc
  simp only [Bool.and_eq_true] at hc
  exact strictAsc_nodup _ hc.1.1

lemma pts_toFinset_eq (n : Nat) (f : Nat -> List Nat) (hcheck : rangeAll 171 (checkPts n f) = true)
    (hn : n ≤ 175) (x : Nat) (hx : x < 171) :
    (f x).toFinset = (Finset.range n).filter (fun i => x ∈ b0 i) := by
  have hc := (rangeAll_eq_true_iff 171 (checkPts n f)).mp hcheck x hx
  unfold checkPts at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hbuild : ∀ m acc k, (checkPts.build x m acc).testBit k =
      (acc.testBit k || (decide (k < m) && (rowMask k).testBit x)) := by
    intro m
    induction m with
    | zero => intro acc k; simp [checkPts.build]
    | succ d ih =>
      intro acc k
      simp only [checkPts.build, ih]
      by_cases hb : (rowMask d).testBit x = true
      · simp only [hb, ite_true, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases e : k = d
        · subst e; simp [hb]
        · have h1 : decide (d = k) = false := by simp [Ne.symm e]
          simp only [h1, Bool.or_false]
          have : (k < d + 1) ↔ (k < d) := by omega
          simp [this]
      · have hbf : (rowMask d).testBit x = false := by cases h : (rowMask d).testBit x <;> simp_all
        simp only [hbf, Bool.false_eq_true, ite_false]
        by_cases e : k = d
        · subst e; simp [hbf]
        · have : (k < d + 1) ↔ (k < d) := by omega
          simp [this]
  ext k
  rw [List.mem_toFinset, mem_filter, mem_range]
  by_cases hk : k < n
  · rw [b0_mem_iff_rowMask k x (by omega) hx]
    have := congrArg (fun m => m.testBit k) hc.2
    rw [listMask_zero_testBit, hbuild n 0 k] at this
    rw [← List.contains_iff_mem, this]
    simp [hk]
  · constructor
    · intro hm
      have := List.all_eq_true.mp hc.1.2 k hm
      simp only [decide_eq_true_eq] at this
      omega
    · rintro ⟨hlt, _⟩; exact absurd hlt hk

lemma pts175_toFinset_eq (x : Nat) (hx : x < 171) :
    (pts175 x).toFinset = I0.filter (fun i => x ∈ b0 i) :=
  pts_toFinset_eq 175 pts175 h_pts175 (le_refl _) x hx

lemma pts171_toFinset_eq (x : Nat) (hx : x < 171) :
    (pts171 x).toFinset = D0.filter (fun i => x ∈ b0 i) :=
  pts_toFinset_eq 171 pts171 h_pts171 (by decide) x hx

lemma pts175_nodup (x : Nat) (hx : x < 171) : (pts175 x).Nodup := by
  have hc := (rangeAll_eq_true_iff 171 (checkPts 175 pts175)).mp h_pts175 x hx
  unfold checkPts at hc; simp only [Bool.and_eq_true] at hc
  exact strictAsc_nodup _ hc.1.1

lemma pts171_nodup (x : Nat) (hx : x < 171) : (pts171 x).Nodup := by
  have hc := (rangeAll_eq_true_iff 171 (checkPts 171 pts171)).mp h_pts171 x hx
  unfold checkPts at hc; simp only [Bool.and_eq_true] at hc
  exact strictAsc_nodup _ hc.1.1

lemma fVal_mem_Q0 (x : Nat) (hx : x < 171) : fVal x ∈ Q0 := by
  have hc := (rangeAll_eq_true_iff 171 checkQPt).mp h_qPts x hx
  unfold checkQPt at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  unfold Q0 rowsQ
  rw [mem_filter, mem_range]
  refine ⟨h2, h1, ?_, ?_, ?_, ?_⟩
  · exact (isPrimeTrial_iff _ (by omega)).mp h4
  · exact Nat.odd_iff.mpr h3
  · exact (isPrimeTrial_iff _ (by omega)).mp h5
  · exact Nat.odd_iff.mpr (by omega)

lemma primeAt_eq_nth (j : Nat) (hj : j < 169) : primeAt j = Nat.nth Nat.Prime j := by
  have hlen : primes169.length = 169 := eq_of_beq h_primes_len
  have hpw : primes169.Pairwise (· < ·) := strictAsc_pairwise _ h_primes_asc
  have hallLt : ∀ x ∈ primes169, x < 1010 := by
    have : primes169.all (fun x => x < 1010) = true := by decide +kernel
    intro x hx; simpa using List.all_eq_true.mp this x hx
  have hallP : ∀ p ∈ primes169, Nat.Prime p := by
    intro p hp
    have := List.all_eq_true.mp h_primes_all p hp
    have hlt : p < 19600 := by have := hallLt p hp; omega
    exact (isPrimeTrial_iff p hlt).mp this
  have hcomp : ∀ n < 1009, Nat.Prime n -> n ∈ primes169 := by
    intro n hn hp
    by_cases h998 : n < 998
    · have hc := (rangeAll_eq_true_iff 998 _).mp h_primes_complete n h998
      have ht : isPrimeTrial n = true := (isPrimeTrial_iff n (by omega)).mpr hp
      simp [ht] at hc
      exact hc
    · exfalso
      have hcases : n = 998 ∨ n = 999 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003 ∨
                    n = 1004 ∨ n = 1005 ∨ n = 1006 ∨ n = 1007 ∨ n = 1008 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 3 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 7 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 17 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 3 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 19 (by decide)) (by decide)
      · exact absurd (hp.eq_one_or_self_of_dvd 2 (by decide)) (by decide)
  have hget : primeAt j = primes169[j]'(by omega) := by
    have h1 := (rangeAll_eq_true_iff 169 (fun k => primeAt k == primes169.getD k 0)).mp (by decide +kernel) j hj
    have := eq_of_beq h1
    simpa [List.getD_eq_getElem?_getD, hlen, hj] using this
  rw [hget]
  have hlt1009 : primes169[j]'(by omega) ≤ 1009 := by
    have := hallLt (primes169[j]'(by omega)) (List.getElem_mem (l := primes169) (n := j) (by omega)); omega
  have hcnt : Nat.count Nat.Prime (primes169[j]'(by omega)) = j := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.range (primes169[j]'(by omega))).filter Nat.Prime =
        ((primes169.take j).toFinset) := by
      ext n
      rw [mem_filter, mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hnl, hnp⟩
        have hm := hcomp n (by omega) hnp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
        have hkj : k < j := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · omega
          · have := (List.pairwise_iff_getElem.mp hpw) j k (by omega) hk hgt
            omega
        rw [List.mem_iff_getElem]
        exact ⟨k, by rw [List.length_take]; omega, by simp⟩
      · intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
        have hkj : k < j := by rw [List.length_take] at hk; omega
        have hklt : k < primes169.length := by omega
        have he : (primes169.take j)[k]'hk = primes169[k]'hklt := by simp
        rw [he]
        exact ⟨(List.pairwise_iff_getElem.mp hpw) k j hklt (by omega) hkj, hallP (primes169[k]'hklt) (List.getElem_mem (l := primes169) (n := k) hklt)⟩
    rw [heq, List.toFinset_card_of_nodup (hpw.take.imp ne_of_lt), List.length_take]
    omega
  have hnth := (Nat.nth_count (hallP (primes169[j]'(by omega)) (List.getElem_mem (l := primes169) (n := j) (by omega)))).symm
  rwa [hcnt] at hnth

lemma colMask_testBit_iff (j x : Nat) (hj : j < 169) (hx : x < 171) :
    (colMask j).testBit x = true ↔ bit0 (fVal x) j = 1 := by
  have hc : checkColMask j = true := by
    by_cases h0 : j < 42
    · exact (rangeSliceAll_eq_true_iff 0 42 checkColMask).mp h_colMask0 j (by omega) (by omega)
    · by_cases h1 : j < 84
      · exact (rangeSliceAll_eq_true_iff 42 42 checkColMask).mp h_colMask1 j (by omega) (by omega)
      · by_cases h2 : j < 126
        · exact (rangeSliceAll_eq_true_iff 84 42 checkColMask).mp h_colMask2 j (by omega) (by omega)
        · exact (rangeSliceAll_eq_true_iff 126 43 checkColMask).mp h_colMask3 j (by omega) (by omega)
  unfold checkColMask at hc
  have hloop : ∀ n, checkColMask.loop (primeAt j) (colMask j) n = true -> ∀ k, k < n ->
      (colMask j).testBit k = (powModFast (primeAt j) ((fVal k - 1) >>> 1) (fVal k) == fVal k - 1) := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkColMask.loop, Bool.and_eq_true, beq_iff_eq] at hm
      by_cases e : k = m
      · subst e; simpa using hm.1
      · exact ih hm.2 k (by omega)
  have htb := hloop 171 hc x hx
  rw [htb, beq_iff_eq]
  have hqmem := fVal_mem_Q0 x hx
  unfold Q0 rowsQ at hqmem
  simp only [mem_filter, mem_range] at hqmem
  obtain ⟨hqlt, hqgt, hqP, hqOdd, _, _⟩ := hqmem
  have hp_bnds : 0 < primeAt j ∧ primeAt j < 1010 := by
    have h1 := (rangeAll_eq_true_iff 169 (fun k => (0 < primeAt k) && (primeAt k < 1010))).mp (by decide +kernel) j hj
    simpa [Bool.and_eq_true] using h1
  have hp0 : 0 < primeAt j := hp_bnds.1
  have hpq : primeAt j < fVal x := by
    have := hp_bnds.2; omega
  rw [← nonres0_iff_powMod (fVal x) (primeAt j) hqP hqOdd hqlt hp0 hpq, primeAt_eq_nth j hj]
  unfold bit0
  by_cases hnr : nonres0 (fVal x) (Nat.nth Nat.Prime j) <;> simp [hnr]

lemma cut0_mask_pair (j1 j2 x : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (hx : x < 171) :
    fVal x ∈ cut0 ({j1, j2} : Finset Nat) ↔
      ((if j1 = j2 then colMask j1 else colMask j1 ^^^ colMask j2).testBit x = true) := by
  have hq := fVal_mem_Q0 x hx
  unfold cut0
  rw [mem_filter]
  simp only [hq, true_and]
  have hb1 := colMask_testBit_iff j1 x h1 hx
  have hb2 := colMask_testBit_iff j2 x h2 hx
  by_cases e : j1 = j2
  · subst e
    simp only [pair_eq_singleton, sum_singleton, ite_true]
    rw [hb1]
    constructor
    · intro ho
      by_cases h : bit0 (fVal x) j1 = 1
      · exact h
      · have h0 : bit0 (fVal x) j1 = 0 := by unfold bit0 at h ⊢; split_ifs at h ⊢ <;> omega
        rw [h0] at ho; exact absurd ho (by decide)
    · intro h; rw [h]; decide
  · simp only [sum_pair e, e, ite_false, Nat.testBit_xor]
    have h01 : ∀ j, bit0 (fVal x) j = 0 ∨ bit0 (fVal x) j = 1 := fun j => by
      unfold bit0; split_ifs <;> simp
    rcases h01 j1 with v1 | v1 <;> rcases h01 j2 with v2 | v2
    · have f1 : (colMask j1).testBit x = false := by
        cases h : (colMask j1).testBit x
        · rfl
        · have := hb1.mp h; omega
      have f2 : (colMask j2).testBit x = false := by
        cases h : (colMask j2).testBit x
        · rfl
        · have := hb2.mp h; omega
      simp [v1, v2, f1, f2]
    · have f1 : (colMask j1).testBit x = false := by
        cases h : (colMask j1).testBit x
        · rfl
        · have := hb1.mp h; omega
      have t2 : (colMask j2).testBit x = true := hb2.mpr v2
      simp [v1, v2, f1, t2]
    · have t1 : (colMask j1).testBit x = true := hb1.mpr v1
      have f2 : (colMask j2).testBit x = false := by
        cases h : (colMask j2).testBit x
        · rfl
        · have := hb2.mp h; omega
      simp [v1, v2, t1, f2]
    · have t1 : (colMask j1).testBit x = true := hb1.mpr v1
      have t2 : (colMask j2).testBit x = true := hb2.mpr v2
      simp [v1, v2, t1, t2]

end NC03Bridge
