import Conjectures.TriangleLogSaving.Nc03.LowerFast0
import Conjectures.TriangleLogSaving.Nc03.LowerFast1
import Conjectures.TriangleLogSaving.Nc03.LowerFast2
import Conjectures.TriangleLogSaving.Nc03.LowerFast3

namespace NC03Core

theorem checkJ3List_get (j1 j2 u2 : Nat) : ∀ (lo : Nat) (l : List Nat) (k : Nat) (hk : k < l.length),
    checkJ3List j1 j2 u2 lo l = true ->
    (if (j1 == 17 && j2 == 43 && (lo + k) == 148) || (j1 == 76 && j2 == 120 && (lo + k) == 121) then true
     else anyKillsFast (u2 ^^^ l[k]'hk)) = true := by
  intro lo l
  induction l generalizing lo with
  | nil => intro k hk _; simp at hk
  | cons m rest ih =>
    intro k hk h
    unfold checkJ3List at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k1 =>
      have hk1 : k1 < rest.length := by simpa using hk
      have := ih (lo + 1) k1 hk1 h.2
      rw [show lo + 1 + k1 = lo + (k1 + 1) by omega] at this
      simpa using this

theorem checkJ1Range_sound (j1 j2lo j2hi : Nat) (h : checkJ1Range j1 j2lo j2hi = true)
    (hj1 : j1 < 169) (hlo : j1 + 1 ≤ j2lo) :
    anyKillsFast (colMask j1) = true ∧
    ∀ j2, j2lo ≤ j2 -> j2 < j2hi -> j2 < 169 ->
      anyKillsFast (colMask j1 ^^^ colMask j2) = true ∧
      ∀ j3, j2 + 1 ≤ j3 -> j3 < 169 ->
        ¬ (j1 = 17 ∧ j2 = 43 ∧ j3 = 148) -> ¬ (j1 = 76 ∧ j2 = 120 ∧ j3 = 121) ->
        anyKillsFast (colMask j1 ^^^ colMask j2 ^^^ colMask j3) = true := by
  have hdrop : allCols.drop j1 = colMask j1 :: (allCols.drop (j1 + 1)) := by
    rw [h_allCols_eq, List.drop_eq_getElem_cons (by simp; omega)]
    simp
  unfold checkJ1Range at h
  rw [hdrop] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hgo : ∀ (cur : Nat) (rs : List Nat),
      checkJ1Range.go j1 j2hi (colMask j1) cur rs = true ->
      rs = allCols.drop cur ->
      ∀ j2, cur ≤ j2 -> j2 < j2hi -> j2 < 169 ->
        anyKillsFast (colMask j1 ^^^ colMask j2) = true ∧
        ∀ j3, j2 + 1 ≤ j3 -> j3 < 169 ->
          ¬ (j1 = 17 ∧ j2 = 43 ∧ j3 = 148) -> ¬ (j1 = 76 ∧ j2 = 120 ∧ j3 = 121) ->
          anyKillsFast (colMask j1 ^^^ colMask j2 ^^^ colMask j3) = true := by
    intro cur rs
    induction rs generalizing cur with
    | nil =>
      intro _ hrs j2 hge _ hlt
      have : cur < allCols.length := by rw [h_allCols_len]; omega
      have := congrArg List.length hrs; simp at this; omega
    | cons m2 tl ih =>
      intro hg hrs j2 hge hhi hlt
      unfold checkJ1Range.go at hg
      have hcurlt : cur < 169 := by
        have := congrArg List.length hrs; simp [h_allCols_len] at this; omega
      have hge_false : (cur >= j2hi) = false := by simp; omega
      simp only [hge_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hg
      have hcons : m2 = colMask cur ∧ tl = allCols.drop (cur + 1) := by
        have hd := List.drop_eq_getElem_cons (l := allCols) (i := cur) (by rw [h_allCols_len]; exact hcurlt)
        rw [← hrs] at hd; injection hd with h1 h2
        refine ⟨?_, h2⟩
        rw [h1]; simp [h_allCols_eq]
      by_cases e : j2 = cur
      · subst e; rw [hcons.1] at hg; refine ⟨hg.1.1, ?_⟩
        intro j3 hj3lo hj3hi hne1 hne2
        have hlen : j3 - (j2 + 1) < tl.length := by rw [hcons.2, List.length_drop, h_allCols_len]; omega
        have hk := checkJ3List_get j1 j2 (colMask j1 ^^^ colMask j2) (j2 + 1) tl (j3 - (j2 + 1)) hlen hg.1.2
        have heq_j3 : j2 + 1 + (j3 - (j2 + 1)) = j3 := by omega
        rw [heq_j3] at hk
        have hf1 : (j1 == 17 && j2 == 43 && j3 == 148) = false := by
          cases hb : (j1 == 17 && j2 == 43 && j3 == 148) <;> simp_all
        have hf2 : (j1 == 76 && j2 == 120 && j3 == 121) = false := by
          cases hb : (j1 == 76 && j2 == 120 && j3 == 121) <;> simp_all
        rw [hf1, hf2] at hk; simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hk
        have htk : tl[j3 - (j2 + 1)]'hlen = colMask j3 := by
          simp only [hcons.2, List.getElem_drop, heq_j3, h_allCols_eq, List.getElem_map, List.getElem_range]
        rwa [htk] at hk
      · exact ih (cur + 1) hg.2 hcons.2 j2 (by omega) hhi hlt
  refine hgo j2lo ((allCols.drop (j1 + 1)).drop (j2lo - (j1 + 1))) h.2 ?_
  rw [List.drop_drop, show j1 + 1 + (j2lo - (j1 + 1)) = j2lo by omega]

theorem h_all_j1_fast : ∀ j1 < 169,
    anyKillsFast (colMask j1) = true ∧
    ∀ j2, j1 < j2 -> j2 < 169 ->
      anyKillsFast (colMask j1 ^^^ colMask j2) = true ∧
      ∀ j3, j2 < j3 -> j3 < 169 ->
        ¬ (j1 = 17 ∧ j2 = 43 ∧ j3 = 148) -> ¬ (j1 = 76 ∧ j2 = 120 ∧ j3 = 121) ->
        anyKillsFast (colMask j1 ^^^ colMask j2 ^^^ colMask j3) = true := by
  intro j1 hj1
  by_cases hj_0 : j1 = 0
  · subst hj_0
    have hr0 := checkJ1Range_sound 0 1 35 h_lf_0_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 0 35 75 h_lf_0_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 0 75 169 h_lf_0_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 35
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 75
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_1 : j1 = 1
  · subst hj_1
    have hr0 := checkJ1Range_sound 1 2 36 h_lf_1_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 1 36 76 h_lf_1_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 1 76 169 h_lf_1_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 36
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 76
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_2 : j1 = 2
  · subst hj_2
    have hr0 := checkJ1Range_sound 2 3 37 h_lf_2_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 2 37 77 h_lf_2_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 2 77 169 h_lf_2_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 37
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 77
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_3 : j1 = 3
  · subst hj_3
    have hr0 := checkJ1Range_sound 3 4 38 h_lf_3_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 3 38 78 h_lf_3_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 3 78 169 h_lf_3_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 38
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 78
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_4 : j1 = 4
  · subst hj_4
    have hr0 := checkJ1Range_sound 4 5 39 h_lf_4_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 4 39 79 h_lf_4_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 4 79 169 h_lf_4_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 39
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 79
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_5 : j1 = 5
  · subst hj_5
    have hr0 := checkJ1Range_sound 5 6 40 h_lf_5_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 5 40 80 h_lf_5_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 5 80 169 h_lf_5_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 40
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 80
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_6 : j1 = 6
  · subst hj_6
    have hr0 := checkJ1Range_sound 6 7 41 h_lf_6_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 6 41 81 h_lf_6_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 6 81 169 h_lf_6_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 41
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 81
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_7 : j1 = 7
  · subst hj_7
    have hr0 := checkJ1Range_sound 7 8 42 h_lf_7_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 7 42 82 h_lf_7_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 7 82 169 h_lf_7_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 42
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 82
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_8 : j1 = 8
  · subst hj_8
    have hr0 := checkJ1Range_sound 8 9 43 h_lf_8_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 8 43 83 h_lf_8_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 8 83 169 h_lf_8_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 43
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 83
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_9 : j1 = 9
  · subst hj_9
    have hr0 := checkJ1Range_sound 9 10 44 h_lf_9_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 9 44 84 h_lf_9_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 9 84 169 h_lf_9_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 44
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 84
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_10 : j1 = 10
  · subst hj_10
    have hr0 := checkJ1Range_sound 10 11 45 h_lf_10_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 10 45 85 h_lf_10_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 10 85 169 h_lf_10_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 45
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 85
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_11 : j1 = 11
  · subst hj_11
    have hr0 := checkJ1Range_sound 11 12 46 h_lf_11_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 11 46 86 h_lf_11_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 11 86 169 h_lf_11_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 46
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 86
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_12 : j1 = 12
  · subst hj_12
    have hr0 := checkJ1Range_sound 12 13 47 h_lf_12_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 12 47 87 h_lf_12_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 12 87 169 h_lf_12_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 47
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 87
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_13 : j1 = 13
  · subst hj_13
    have hr0 := checkJ1Range_sound 13 14 48 h_lf_13_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 13 48 88 h_lf_13_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 13 88 169 h_lf_13_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 48
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 88
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_14 : j1 = 14
  · subst hj_14
    have hr0 := checkJ1Range_sound 14 15 49 h_lf_14_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 14 49 89 h_lf_14_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 14 89 169 h_lf_14_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 49
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 89
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_15 : j1 = 15
  · subst hj_15
    have hr0 := checkJ1Range_sound 15 16 50 h_lf_15_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 15 50 90 h_lf_15_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 15 90 169 h_lf_15_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 50
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 90
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_16 : j1 = 16
  · subst hj_16
    have hr0 := checkJ1Range_sound 16 17 51 h_lf_16_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 16 51 91 h_lf_16_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 16 91 169 h_lf_16_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 51
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 91
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_17 : j1 = 17
  · subst hj_17
    have hr0 := checkJ1Range_sound 17 18 52 h_lf_17_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 17 52 92 h_lf_17_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 17 92 169 h_lf_17_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 52
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 92
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_18 : j1 = 18
  · subst hj_18
    have hr0 := checkJ1Range_sound 18 19 53 h_lf_18_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 18 53 93 h_lf_18_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 18 93 169 h_lf_18_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 53
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 93
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_19 : j1 = 19
  · subst hj_19
    have hr0 := checkJ1Range_sound 19 20 54 h_lf_19_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 19 54 94 h_lf_19_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 19 94 169 h_lf_19_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 54
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 94
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_20 : j1 = 20
  · subst hj_20
    have hr0 := checkJ1Range_sound 20 21 55 h_lf_20_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 20 55 95 h_lf_20_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 20 95 169 h_lf_20_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 55
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 95
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_21 : j1 = 21
  · subst hj_21
    have hr0 := checkJ1Range_sound 21 22 56 h_lf_21_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 21 56 96 h_lf_21_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 21 96 169 h_lf_21_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 56
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 96
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_22 : j1 = 22
  · subst hj_22
    have hr0 := checkJ1Range_sound 22 23 57 h_lf_22_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 22 57 97 h_lf_22_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 22 97 169 h_lf_22_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 57
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 97
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_23 : j1 = 23
  · subst hj_23
    have hr0 := checkJ1Range_sound 23 24 58 h_lf_23_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 23 58 98 h_lf_23_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 23 98 169 h_lf_23_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 58
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 98
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_24 : j1 = 24
  · subst hj_24
    have hr0 := checkJ1Range_sound 24 25 59 h_lf_24_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 24 59 99 h_lf_24_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 24 99 169 h_lf_24_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 59
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 99
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_25 : j1 = 25
  · subst hj_25
    have hr0 := checkJ1Range_sound 25 26 60 h_lf_25_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 25 60 100 h_lf_25_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 25 100 169 h_lf_25_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 60
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 100
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_26 : j1 = 26
  · subst hj_26
    have hr0 := checkJ1Range_sound 26 27 61 h_lf_26_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 26 61 101 h_lf_26_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 26 101 169 h_lf_26_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 61
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 101
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_27 : j1 = 27
  · subst hj_27
    have hr0 := checkJ1Range_sound 27 28 62 h_lf_27_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 27 62 102 h_lf_27_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 27 102 169 h_lf_27_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 62
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 102
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_28 : j1 = 28
  · subst hj_28
    have hr0 := checkJ1Range_sound 28 29 63 h_lf_28_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 28 63 103 h_lf_28_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 28 103 169 h_lf_28_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 63
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 103
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_29 : j1 = 29
  · subst hj_29
    have hr0 := checkJ1Range_sound 29 30 64 h_lf_29_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 29 64 104 h_lf_29_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 29 104 169 h_lf_29_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 64
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 104
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_30 : j1 = 30
  · subst hj_30
    have hr0 := checkJ1Range_sound 30 31 65 h_lf_30_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 30 65 105 h_lf_30_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 30 105 169 h_lf_30_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 65
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 105
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_31 : j1 = 31
  · subst hj_31
    have hr0 := checkJ1Range_sound 31 32 66 h_lf_31_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 31 66 106 h_lf_31_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 31 106 169 h_lf_31_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 66
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 106
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_32 : j1 = 32
  · subst hj_32
    have hr0 := checkJ1Range_sound 32 33 67 h_lf_32_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 32 67 107 h_lf_32_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 32 107 169 h_lf_32_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 67
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 107
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_33 : j1 = 33
  · subst hj_33
    have hr0 := checkJ1Range_sound 33 34 68 h_lf_33_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 33 68 108 h_lf_33_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 33 108 169 h_lf_33_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 68
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 108
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_34 : j1 = 34
  · subst hj_34
    have hr0 := checkJ1Range_sound 34 35 69 h_lf_34_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 34 69 109 h_lf_34_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 34 109 169 h_lf_34_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 69
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 109
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_35 : j1 = 35
  · subst hj_35
    have hr0 := checkJ1Range_sound 35 36 70 h_lf_35_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 35 70 110 h_lf_35_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 35 110 169 h_lf_35_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 70
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 110
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_36 : j1 = 36
  · subst hj_36
    have hr0 := checkJ1Range_sound 36 37 71 h_lf_36_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 36 71 111 h_lf_36_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 36 111 169 h_lf_36_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 71
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 111
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_37 : j1 = 37
  · subst hj_37
    have hr0 := checkJ1Range_sound 37 38 72 h_lf_37_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 37 72 112 h_lf_37_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 37 112 169 h_lf_37_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 72
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 112
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_38 : j1 = 38
  · subst hj_38
    have hr0 := checkJ1Range_sound 38 39 73 h_lf_38_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 38 73 113 h_lf_38_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 38 113 169 h_lf_38_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 73
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 113
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_39 : j1 = 39
  · subst hj_39
    have hr0 := checkJ1Range_sound 39 40 74 h_lf_39_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 39 74 114 h_lf_39_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 39 114 169 h_lf_39_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 74
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 114
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_40 : j1 = 40
  · subst hj_40
    have hr0 := checkJ1Range_sound 40 41 75 h_lf_40_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 40 75 115 h_lf_40_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 40 115 169 h_lf_40_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 75
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 115
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_41 : j1 = 41
  · subst hj_41
    have hr0 := checkJ1Range_sound 41 42 76 h_lf_41_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 41 76 116 h_lf_41_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 41 116 169 h_lf_41_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 76
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 116
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_42 : j1 = 42
  · subst hj_42
    have hr0 := checkJ1Range_sound 42 43 77 h_lf_42_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 42 77 117 h_lf_42_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 42 117 169 h_lf_42_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 77
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 117
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_43 : j1 = 43
  · subst hj_43
    have hr0 := checkJ1Range_sound 43 44 78 h_lf_43_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 43 78 118 h_lf_43_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 43 118 169 h_lf_43_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 78
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 118
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_44 : j1 = 44
  · subst hj_44
    have hr0 := checkJ1Range_sound 44 45 79 h_lf_44_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 44 79 119 h_lf_44_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 44 119 169 h_lf_44_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 79
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 119
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_45 : j1 = 45
  · subst hj_45
    have hr0 := checkJ1Range_sound 45 46 80 h_lf_45_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 45 80 120 h_lf_45_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 45 120 169 h_lf_45_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 80
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 120
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_46 : j1 = 46
  · subst hj_46
    have hr0 := checkJ1Range_sound 46 47 81 h_lf_46_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 46 81 121 h_lf_46_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 46 121 169 h_lf_46_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 81
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 121
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_47 : j1 = 47
  · subst hj_47
    have hr0 := checkJ1Range_sound 47 48 82 h_lf_47_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 47 82 122 h_lf_47_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 47 122 169 h_lf_47_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 82
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 122
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_48 : j1 = 48
  · subst hj_48
    have hr0 := checkJ1Range_sound 48 49 83 h_lf_48_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 48 83 123 h_lf_48_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 48 123 169 h_lf_48_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 83
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 123
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_49 : j1 = 49
  · subst hj_49
    have hr0 := checkJ1Range_sound 49 50 84 h_lf_49_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 49 84 124 h_lf_49_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 49 124 169 h_lf_49_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 84
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 124
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_50 : j1 = 50
  · subst hj_50
    have hr0 := checkJ1Range_sound 50 51 85 h_lf_50_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 50 85 125 h_lf_50_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 50 125 169 h_lf_50_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 85
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 125
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_51 : j1 = 51
  · subst hj_51
    have hr0 := checkJ1Range_sound 51 52 86 h_lf_51_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 51 86 126 h_lf_51_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 51 126 169 h_lf_51_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 86
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 126
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_52 : j1 = 52
  · subst hj_52
    have hr0 := checkJ1Range_sound 52 53 87 h_lf_52_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 52 87 127 h_lf_52_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 52 127 169 h_lf_52_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 87
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 127
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_53 : j1 = 53
  · subst hj_53
    have hr0 := checkJ1Range_sound 53 54 88 h_lf_53_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 53 88 128 h_lf_53_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 53 128 169 h_lf_53_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 88
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 128
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_54 : j1 = 54
  · subst hj_54
    have hr0 := checkJ1Range_sound 54 55 89 h_lf_54_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 54 89 129 h_lf_54_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 54 129 169 h_lf_54_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 89
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 129
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_55 : j1 = 55
  · subst hj_55
    have hr0 := checkJ1Range_sound 55 56 90 h_lf_55_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 55 90 130 h_lf_55_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 55 130 169 h_lf_55_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 90
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 130
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_56 : j1 = 56
  · subst hj_56
    have hr0 := checkJ1Range_sound 56 57 91 h_lf_56_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 56 91 131 h_lf_56_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 56 131 169 h_lf_56_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 91
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 131
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_57 : j1 = 57
  · subst hj_57
    have hr0 := checkJ1Range_sound 57 58 92 h_lf_57_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 57 92 132 h_lf_57_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 57 132 169 h_lf_57_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 92
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 132
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_58 : j1 = 58
  · subst hj_58
    have hr0 := checkJ1Range_sound 58 59 93 h_lf_58_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 58 93 133 h_lf_58_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 58 133 169 h_lf_58_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 93
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 133
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_59 : j1 = 59
  · subst hj_59
    have hr0 := checkJ1Range_sound 59 60 94 h_lf_59_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 59 94 134 h_lf_59_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 59 134 169 h_lf_59_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 94
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 134
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_60 : j1 = 60
  · subst hj_60
    have hr0 := checkJ1Range_sound 60 61 95 h_lf_60_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 60 95 135 h_lf_60_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 60 135 169 h_lf_60_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 95
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 135
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_61 : j1 = 61
  · subst hj_61
    have hr0 := checkJ1Range_sound 61 62 96 h_lf_61_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 61 96 136 h_lf_61_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 61 136 169 h_lf_61_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 96
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 136
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_62 : j1 = 62
  · subst hj_62
    have hr0 := checkJ1Range_sound 62 63 97 h_lf_62_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 62 97 137 h_lf_62_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 62 137 169 h_lf_62_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 97
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 137
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_63 : j1 = 63
  · subst hj_63
    have hr0 := checkJ1Range_sound 63 64 98 h_lf_63_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 63 98 138 h_lf_63_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 63 138 169 h_lf_63_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 98
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 138
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_64 : j1 = 64
  · subst hj_64
    have hr0 := checkJ1Range_sound 64 65 99 h_lf_64_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 64 99 139 h_lf_64_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 64 139 169 h_lf_64_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 99
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 139
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_65 : j1 = 65
  · subst hj_65
    have hr0 := checkJ1Range_sound 65 66 100 h_lf_65_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 65 100 140 h_lf_65_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 65 140 169 h_lf_65_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 100
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 140
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_66 : j1 = 66
  · subst hj_66
    have hr0 := checkJ1Range_sound 66 67 101 h_lf_66_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 66 101 141 h_lf_66_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 66 141 169 h_lf_66_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 101
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 141
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_67 : j1 = 67
  · subst hj_67
    have hr0 := checkJ1Range_sound 67 68 102 h_lf_67_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 67 102 142 h_lf_67_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 67 142 169 h_lf_67_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 102
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 142
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_68 : j1 = 68
  · subst hj_68
    have hr0 := checkJ1Range_sound 68 69 103 h_lf_68_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 68 103 143 h_lf_68_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 68 143 169 h_lf_68_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 103
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 143
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_69 : j1 = 69
  · subst hj_69
    have hr0 := checkJ1Range_sound 69 70 104 h_lf_69_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 69 104 144 h_lf_69_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 69 144 169 h_lf_69_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 104
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 144
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_70 : j1 = 70
  · subst hj_70
    have hr0 := checkJ1Range_sound 70 71 105 h_lf_70_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 70 105 145 h_lf_70_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 70 145 169 h_lf_70_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 105
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 145
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_71 : j1 = 71
  · subst hj_71
    have hr0 := checkJ1Range_sound 71 72 106 h_lf_71_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 71 106 146 h_lf_71_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 71 146 169 h_lf_71_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 106
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 146
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_72 : j1 = 72
  · subst hj_72
    have hr0 := checkJ1Range_sound 72 73 107 h_lf_72_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 72 107 147 h_lf_72_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 72 147 169 h_lf_72_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 107
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 147
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_73 : j1 = 73
  · subst hj_73
    have hr0 := checkJ1Range_sound 73 74 108 h_lf_73_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 73 108 148 h_lf_73_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 73 148 169 h_lf_73_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 108
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 148
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_74 : j1 = 74
  · subst hj_74
    have hr0 := checkJ1Range_sound 74 75 109 h_lf_74_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 74 109 149 h_lf_74_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 74 149 169 h_lf_74_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 109
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 149
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_75 : j1 = 75
  · subst hj_75
    have hr0 := checkJ1Range_sound 75 76 110 h_lf_75_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 75 110 150 h_lf_75_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 75 150 169 h_lf_75_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 110
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 150
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_76 : j1 = 76
  · subst hj_76
    have hr0 := checkJ1Range_sound 76 77 111 h_lf_76_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 76 111 151 h_lf_76_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 76 151 169 h_lf_76_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 111
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 151
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_77 : j1 = 77
  · subst hj_77
    have hr0 := checkJ1Range_sound 77 78 112 h_lf_77_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 77 112 152 h_lf_77_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 77 152 169 h_lf_77_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 112
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 152
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_78 : j1 = 78
  · subst hj_78
    have hr0 := checkJ1Range_sound 78 79 113 h_lf_78_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 78 113 153 h_lf_78_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 78 153 169 h_lf_78_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 113
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 153
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_79 : j1 = 79
  · subst hj_79
    have hr0 := checkJ1Range_sound 79 80 114 h_lf_79_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 79 114 154 h_lf_79_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 79 154 169 h_lf_79_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 114
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 154
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_80 : j1 = 80
  · subst hj_80
    have hr0 := checkJ1Range_sound 80 81 115 h_lf_80_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 80 115 155 h_lf_80_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 80 155 169 h_lf_80_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 115
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 155
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_81 : j1 = 81
  · subst hj_81
    have hr0 := checkJ1Range_sound 81 82 116 h_lf_81_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 81 116 156 h_lf_81_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 81 156 169 h_lf_81_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 116
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 156
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_82 : j1 = 82
  · subst hj_82
    have hr0 := checkJ1Range_sound 82 83 117 h_lf_82_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 82 117 157 h_lf_82_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 82 157 169 h_lf_82_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 117
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 157
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_83 : j1 = 83
  · subst hj_83
    have hr0 := checkJ1Range_sound 83 84 118 h_lf_83_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 83 118 158 h_lf_83_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 83 158 169 h_lf_83_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 118
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 158
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_84 : j1 = 84
  · subst hj_84
    have hr0 := checkJ1Range_sound 84 85 119 h_lf_84_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 84 119 159 h_lf_84_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 84 159 169 h_lf_84_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 119
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 159
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_85 : j1 = 85
  · subst hj_85
    have hr0 := checkJ1Range_sound 85 86 120 h_lf_85_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 85 120 160 h_lf_85_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 85 160 169 h_lf_85_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 120
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 160
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_86 : j1 = 86
  · subst hj_86
    have hr0 := checkJ1Range_sound 86 87 121 h_lf_86_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 86 121 161 h_lf_86_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 86 161 169 h_lf_86_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 121
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 161
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_87 : j1 = 87
  · subst hj_87
    have hr0 := checkJ1Range_sound 87 88 122 h_lf_87_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 87 122 162 h_lf_87_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 87 162 169 h_lf_87_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 122
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 162
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_88 : j1 = 88
  · subst hj_88
    have hr0 := checkJ1Range_sound 88 89 123 h_lf_88_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 88 123 163 h_lf_88_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 88 163 169 h_lf_88_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 123
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 163
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_89 : j1 = 89
  · subst hj_89
    have hr0 := checkJ1Range_sound 89 90 124 h_lf_89_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 89 124 164 h_lf_89_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 89 164 169 h_lf_89_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 124
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 164
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_90 : j1 = 90
  · subst hj_90
    have hr0 := checkJ1Range_sound 90 91 125 h_lf_90_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 90 125 165 h_lf_90_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 90 165 169 h_lf_90_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 125
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 165
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_91 : j1 = 91
  · subst hj_91
    have hr0 := checkJ1Range_sound 91 92 126 h_lf_91_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 91 126 166 h_lf_91_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 91 166 169 h_lf_91_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 126
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 166
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_92 : j1 = 92
  · subst hj_92
    have hr0 := checkJ1Range_sound 92 93 127 h_lf_92_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 92 127 167 h_lf_92_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 92 167 169 h_lf_92_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 127
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 167
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_93 : j1 = 93
  · subst hj_93
    have hr0 := checkJ1Range_sound 93 94 128 h_lf_93_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 93 128 168 h_lf_93_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 93 168 169 h_lf_93_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 128
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 168
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_94 : j1 = 94
  · subst hj_94
    have hr0 := checkJ1Range_sound 94 95 129 h_lf_94_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 94 129 169 h_lf_94_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 94 169 169 h_lf_94_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 129
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 169
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_95 : j1 = 95
  · subst hj_95
    have hr0 := checkJ1Range_sound 95 96 130 h_lf_95_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 95 130 170 h_lf_95_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 95 170 169 h_lf_95_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 130
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 170
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_96 : j1 = 96
  · subst hj_96
    have hr0 := checkJ1Range_sound 96 97 131 h_lf_96_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 96 131 171 h_lf_96_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 96 171 169 h_lf_96_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 131
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 171
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_97 : j1 = 97
  · subst hj_97
    have hr0 := checkJ1Range_sound 97 98 132 h_lf_97_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 97 132 172 h_lf_97_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 97 172 169 h_lf_97_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 132
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 172
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_98 : j1 = 98
  · subst hj_98
    have hr0 := checkJ1Range_sound 98 99 133 h_lf_98_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 98 133 173 h_lf_98_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 98 173 169 h_lf_98_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 133
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 173
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_99 : j1 = 99
  · subst hj_99
    have hr0 := checkJ1Range_sound 99 100 134 h_lf_99_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 99 134 174 h_lf_99_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 99 174 169 h_lf_99_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 134
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 174
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_100 : j1 = 100
  · subst hj_100
    have hr0 := checkJ1Range_sound 100 101 135 h_lf_100_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 100 135 175 h_lf_100_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 100 175 169 h_lf_100_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 135
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 175
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_101 : j1 = 101
  · subst hj_101
    have hr0 := checkJ1Range_sound 101 102 136 h_lf_101_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 101 136 176 h_lf_101_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 101 176 169 h_lf_101_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 136
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 176
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_102 : j1 = 102
  · subst hj_102
    have hr0 := checkJ1Range_sound 102 103 137 h_lf_102_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 102 137 177 h_lf_102_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 102 177 169 h_lf_102_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 137
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 177
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_103 : j1 = 103
  · subst hj_103
    have hr0 := checkJ1Range_sound 103 104 138 h_lf_103_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 103 138 178 h_lf_103_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 103 178 169 h_lf_103_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 138
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 178
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_104 : j1 = 104
  · subst hj_104
    have hr0 := checkJ1Range_sound 104 105 139 h_lf_104_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 104 139 179 h_lf_104_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 104 179 169 h_lf_104_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 139
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 179
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_105 : j1 = 105
  · subst hj_105
    have hr0 := checkJ1Range_sound 105 106 140 h_lf_105_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 105 140 180 h_lf_105_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 105 180 169 h_lf_105_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 140
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 180
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_106 : j1 = 106
  · subst hj_106
    have hr0 := checkJ1Range_sound 106 107 141 h_lf_106_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 106 141 181 h_lf_106_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 106 181 169 h_lf_106_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 141
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 181
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_107 : j1 = 107
  · subst hj_107
    have hr0 := checkJ1Range_sound 107 108 142 h_lf_107_a (by omega) (by omega)
    have hr1 := checkJ1Range_sound 107 142 182 h_lf_107_b (by omega) (by omega)
    have hr2 := checkJ1Range_sound 107 182 169 h_lf_107_c (by omega) (by omega)
    refine ⟨hr0.1, fun j2 h2a h2b => ?_⟩
    by_cases hc0 : j2 < 142
    · exact hr0.2 j2 (by omega) hc0 h2b
    by_cases hc1 : j2 < 182
    · exact hr1.2 j2 (by omega) hc1 h2b
    exact hr2.2 j2 (by omega) (by omega) h2b
  by_cases hj_108 : j1 = 108
  · subst hj_108
    have hr := checkJ1Range_sound 108 109 169 h_lf_108 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_109 : j1 = 109
  · subst hj_109
    have hr := checkJ1Range_sound 109 110 169 h_lf_109 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_110 : j1 = 110
  · subst hj_110
    have hr := checkJ1Range_sound 110 111 169 h_lf_110 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_111 : j1 = 111
  · subst hj_111
    have hr := checkJ1Range_sound 111 112 169 h_lf_111 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_112 : j1 = 112
  · subst hj_112
    have hr := checkJ1Range_sound 112 113 169 h_lf_112 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_113 : j1 = 113
  · subst hj_113
    have hr := checkJ1Range_sound 113 114 169 h_lf_113 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_114 : j1 = 114
  · subst hj_114
    have hr := checkJ1Range_sound 114 115 169 h_lf_114 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_115 : j1 = 115
  · subst hj_115
    have hr := checkJ1Range_sound 115 116 169 h_lf_115 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_116 : j1 = 116
  · subst hj_116
    have hr := checkJ1Range_sound 116 117 169 h_lf_116 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_117 : j1 = 117
  · subst hj_117
    have hr := checkJ1Range_sound 117 118 169 h_lf_117 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_118 : j1 = 118
  · subst hj_118
    have hr := checkJ1Range_sound 118 119 169 h_lf_118 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_119 : j1 = 119
  · subst hj_119
    have hr := checkJ1Range_sound 119 120 169 h_lf_119 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_120 : j1 = 120
  · subst hj_120
    have hr := checkJ1Range_sound 120 121 169 h_lf_120 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_121 : j1 = 121
  · subst hj_121
    have hr := checkJ1Range_sound 121 122 169 h_lf_121 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_122 : j1 = 122
  · subst hj_122
    have hr := checkJ1Range_sound 122 123 169 h_lf_122 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_123 : j1 = 123
  · subst hj_123
    have hr := checkJ1Range_sound 123 124 169 h_lf_123 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_124 : j1 = 124
  · subst hj_124
    have hr := checkJ1Range_sound 124 125 169 h_lf_124 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_125 : j1 = 125
  · subst hj_125
    have hr := checkJ1Range_sound 125 126 169 h_lf_125 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_126 : j1 = 126
  · subst hj_126
    have hr := checkJ1Range_sound 126 127 169 h_lf_126 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_127 : j1 = 127
  · subst hj_127
    have hr := checkJ1Range_sound 127 128 169 h_lf_127 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_128 : j1 = 128
  · subst hj_128
    have hr := checkJ1Range_sound 128 129 169 h_lf_128 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_129 : j1 = 129
  · subst hj_129
    have hr := checkJ1Range_sound 129 130 169 h_lf_129 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_130 : j1 = 130
  · subst hj_130
    have hr := checkJ1Range_sound 130 131 169 h_lf_130 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_131 : j1 = 131
  · subst hj_131
    have hr := checkJ1Range_sound 131 132 169 h_lf_131 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_132 : j1 = 132
  · subst hj_132
    have hr := checkJ1Range_sound 132 133 169 h_lf_132 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_133 : j1 = 133
  · subst hj_133
    have hr := checkJ1Range_sound 133 134 169 h_lf_133 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_134 : j1 = 134
  · subst hj_134
    have hr := checkJ1Range_sound 134 135 169 h_lf_134 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_135 : j1 = 135
  · subst hj_135
    have hr := checkJ1Range_sound 135 136 169 h_lf_135 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_136 : j1 = 136
  · subst hj_136
    have hr := checkJ1Range_sound 136 137 169 h_lf_136 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_137 : j1 = 137
  · subst hj_137
    have hr := checkJ1Range_sound 137 138 169 h_lf_137 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_138 : j1 = 138
  · subst hj_138
    have hr := checkJ1Range_sound 138 139 169 h_lf_138 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_139 : j1 = 139
  · subst hj_139
    have hr := checkJ1Range_sound 139 140 169 h_lf_139 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_140 : j1 = 140
  · subst hj_140
    have hr := checkJ1Range_sound 140 141 169 h_lf_140 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_141 : j1 = 141
  · subst hj_141
    have hr := checkJ1Range_sound 141 142 169 h_lf_141 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_142 : j1 = 142
  · subst hj_142
    have hr := checkJ1Range_sound 142 143 169 h_lf_142 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_143 : j1 = 143
  · subst hj_143
    have hr := checkJ1Range_sound 143 144 169 h_lf_143 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_144 : j1 = 144
  · subst hj_144
    have hr := checkJ1Range_sound 144 145 169 h_lf_144 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_145 : j1 = 145
  · subst hj_145
    have hr := checkJ1Range_sound 145 146 169 h_lf_145 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_146 : j1 = 146
  · subst hj_146
    have hr := checkJ1Range_sound 146 147 169 h_lf_146 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_147 : j1 = 147
  · subst hj_147
    have hr := checkJ1Range_sound 147 148 169 h_lf_147 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_148 : j1 = 148
  · subst hj_148
    have hr := checkJ1Range_sound 148 149 169 h_lf_148 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_149 : j1 = 149
  · subst hj_149
    have hr := checkJ1Range_sound 149 150 169 h_lf_149 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_150 : j1 = 150
  · subst hj_150
    have hr := checkJ1Range_sound 150 151 169 h_lf_150 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_151 : j1 = 151
  · subst hj_151
    have hr := checkJ1Range_sound 151 152 169 h_lf_151 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_152 : j1 = 152
  · subst hj_152
    have hr := checkJ1Range_sound 152 153 169 h_lf_152 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_153 : j1 = 153
  · subst hj_153
    have hr := checkJ1Range_sound 153 154 169 h_lf_153 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_154 : j1 = 154
  · subst hj_154
    have hr := checkJ1Range_sound 154 155 169 h_lf_154 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_155 : j1 = 155
  · subst hj_155
    have hr := checkJ1Range_sound 155 156 169 h_lf_155 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_156 : j1 = 156
  · subst hj_156
    have hr := checkJ1Range_sound 156 157 169 h_lf_156 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_157 : j1 = 157
  · subst hj_157
    have hr := checkJ1Range_sound 157 158 169 h_lf_157 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_158 : j1 = 158
  · subst hj_158
    have hr := checkJ1Range_sound 158 159 169 h_lf_158 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_159 : j1 = 159
  · subst hj_159
    have hr := checkJ1Range_sound 159 160 169 h_lf_159 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_160 : j1 = 160
  · subst hj_160
    have hr := checkJ1Range_sound 160 161 169 h_lf_160 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_161 : j1 = 161
  · subst hj_161
    have hr := checkJ1Range_sound 161 162 169 h_lf_161 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_162 : j1 = 162
  · subst hj_162
    have hr := checkJ1Range_sound 162 163 169 h_lf_162 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_163 : j1 = 163
  · subst hj_163
    have hr := checkJ1Range_sound 163 164 169 h_lf_163 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_164 : j1 = 164
  · subst hj_164
    have hr := checkJ1Range_sound 164 165 169 h_lf_164 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_165 : j1 = 165
  · subst hj_165
    have hr := checkJ1Range_sound 165 166 169 h_lf_165 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_166 : j1 = 166
  · subst hj_166
    have hr := checkJ1Range_sound 166 167 169 h_lf_166 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_167 : j1 = 167
  · subst hj_167
    have hr := checkJ1Range_sound 167 168 169 h_lf_167 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  by_cases hj_168 : j1 = 168
  · subst hj_168
    have hr := checkJ1Range_sound 168 169 169 h_lf_168 (by omega) (by omega)
    exact ⟨hr.1, fun j2 h2a h2b => hr.2 j2 (by omega) (by omega) h2b⟩
  omega

end NC03Core
