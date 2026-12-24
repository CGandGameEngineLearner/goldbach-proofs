import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.Nc03Star

namespace NC03Bridge
open Finset BigOperators NC03Core

private lemma add_eq_or_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 -> a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · simp [ha]
    have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
    have hb0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
      have := congrArg (fun n => n.testBit 0) h
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      rintro ⟨ha1, hb1⟩
      simp only [Nat.testBit_zero, ha1, hb1] at this
      simp at this
    have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have := congrArg (fun n => n.testBit (k + 1)) h
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at this
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact this
    have hih := ih (a / 2) hlt (b / 2) hdiv_and
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all [Nat.add_mod]
    | succ k =>
      have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by
        have h1 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have h2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      rw [Nat.testBit_succ, hdiv_add, hih, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_succ, Nat.testBit_succ]

lemma finset_sum_pow2_testBit (S : Finset Nat) (k : Nat) :
    (S.sum (fun a => 2 ^ a)).testBit k = decide (k ∈ S) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    have hd : (2 ^ a) &&& (S.sum (fun b => 2 ^ b)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih t, Nat.zero_testBit]
      by_cases e : t = a
      · subst e; simp [ha]
      · simp [Ne.symm e]
    rw [add_eq_or_of_and_eq_zero _ _ hd, Nat.testBit_or, Nat.testBit_two_pow, ih k]
    by_cases e : k = a
    · subst e; simp
    · simp [e, Ne.symm e]

private lemma full171_testBit (x : Nat) : full171S.testBit x = decide (x < 171) := by
  unfold full171S
  rw [show (1 <<< 171) - 1 = 2 ^ 171 - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]

private lemma mask_and_compl_ne_zero_iff (m U : Nat) (hm : m < 2 ^ 171) :
    (m &&& (full171S ^^^ U) != 0) = (m &&& U != m) := by
  have heq : (m &&& (full171S ^^^ U) = 0) ↔ (m &&& U = m) := by
    constructor
    · intro h; apply Nat.eq_of_testBit_eq; intro x
      have hx := congrArg (fun n => n.testBit x) h
      rw [Nat.testBit_and, Nat.testBit_xor, full171_testBit, Nat.zero_testBit] at hx
      rw [Nat.testBit_and]
      by_cases hlt : x < 171
      · simp only [hlt, decide_true, Bool.true_xor] at hx
        cases hmx : m.testBit x <;> cases hUx : U.testBit x <;> simp_all
      · have h0 : m.testBit x = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
        simp [h0]
    · intro h; apply Nat.eq_of_testBit_eq; intro x
      have hx := congrArg (fun n => n.testBit x) h
      rw [Nat.testBit_and] at hx
      rw [Nat.testBit_and, Nat.testBit_xor, full171_testBit, Nat.zero_testBit]
      by_cases hlt : x < 171
      · simp only [hlt, decide_true, Bool.true_xor]
        cases hmx : m.testBit x <;> cases hUx : U.testBit x <;> simp_all
      · have h0 : m.testBit x = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
        simp [h0]
  cases h1 : (m &&& (full171S ^^^ U) != 0) <;> cases h2 : (m &&& U != m) <;> simp_all [bne_iff_ne, ne_eq]

private lemma mask_and_double_compl (m U : Nat) (hm : m < 2 ^ 171) :
    m &&& (full171S ^^^ (full171S ^^^ U)) = m &&& U := by
  apply Nat.eq_of_testBit_eq; intro x
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, full171_testBit, Nat.testBit_and]
  by_cases hlt : x < 171
  · simp [hlt]
  · have h0 : m.testBit x = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
    simp [h0]

lemma starOkFast_eq_orig (U p nu p0 p1 p2 : Nat) (pos : Bool)
    (hnu : nu = full171S ^^^ starUnion p) (hp0 : starPriv0 p = p0)
    (hp1 : starPriv1 p = p1) (hp2 : starPriv2 p = p2)
    (hnu_lt : nu < 2 ^ 171) (hp0_lt : p0 < 2 ^ 171) (hp1_lt : p1 < 2 ^ 171) (hp2_lt : p2 < 2 ^ 171) :
    let Up := if pos then U else full171S ^^^ U
    let cUp := full171S ^^^ Up
    starOkFast U nu p0 p1 p2 pos =
      ((Up &&& (full171S ^^^ starUnion p) != 0) &&
       (starPriv0 p &&& cUp != 0) &&
       (starPriv1 p &&& cUp != 0) &&
       (starPriv2 p &&& cUp != 0)) := by
  dsimp only [starOkFast]
  rw [← hnu, hp0, hp1, hp2]
  cases pos
  · simp only [Bool.false_eq_true, ite_false]
    rw [Nat.and_comm (full171S ^^^ U) nu, mask_and_compl_ne_zero_iff nu U hnu_lt,
        mask_and_double_compl p0 U hp0_lt,
        mask_and_double_compl p1 U hp1_lt,
        mask_and_double_compl p2 U hp2_lt]
  · simp only [ite_true]
    rw [Nat.and_comm U nu,
        mask_and_compl_ne_zero_iff p0 U hp0_lt,
        mask_and_compl_ne_zero_iff p1 U hp1_lt,
        mask_and_compl_ne_zero_iff p2 U hp2_lt]

private lemma kfRepl_eq_kills (U r a b c : Nat)
    (nua p0a p1a p2a nub p0b p1b p2b nuc p0c p1c p2c : Nat)
    (hpts : replPts r = (a, b, c))
    (ha : (nua = full171S ^^^ starUnion a) ∧ starPriv0 a = p0a ∧ starPriv1 a = p1a ∧ starPriv2 a = p2a ∧
          nua < 2 ^ 171 ∧ p0a < 2 ^ 171 ∧ p1a < 2 ^ 171 ∧ p2a < 2 ^ 171)
    (hb : (nub = full171S ^^^ starUnion b) ∧ starPriv0 b = p0b ∧ starPriv1 b = p1b ∧ starPriv2 b = p2b ∧
          nub < 2 ^ 171 ∧ p0b < 2 ^ 171 ∧ p1b < 2 ^ 171 ∧ p2b < 2 ^ 171)
    (hc : (nuc = full171S ^^^ starUnion c) ∧ starPriv0 c = p0c ∧ starPriv1 c = p1c ∧ starPriv2 c = p2c ∧
          nuc < 2 ^ 171 ∧ p0c < 2 ^ 171 ∧ p1c < 2 ^ 171 ∧ p2c < 2 ^ 171) :
    kfRepl a b c (nua, p0a, p1a, p2a) (nub, p0b, p1b, p2b) (nuc, p0c, p1c, p2c) U =
      kills174Repl U r := by
  unfold kfRepl kills174Repl
  rw [hpts]
  dsimp only
  by_cases hm : (U.testBit a == U.testBit b && U.testBit b == U.testBit c) = true
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ite_false]
    by_cases h1 : (U.testBit a != U.testBit b && U.testBit a != U.testBit c) = true
    · simp only [h1, ite_true]
      exact starOkFast_eq_orig U a nua p0a p1a p2a (U.testBit a) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : (U.testBit b != U.testBit a && U.testBit b != U.testBit c) = true
      · simp only [h2, ite_true]
        exact starOkFast_eq_orig U b nub p0b p1b p2b (U.testBit b) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2
      · simp only [h2, Bool.false_eq_true, ite_false]
        exact starOkFast_eq_orig U c nuc p0c p1c p2c (U.testBit c) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2

private lemma unpack_ft (p nu p0 p1 p2 un : Nat)
    (h : ((starUnion p == un) && (nu == (full171S ^^^ starUnion p)) && (starPriv0 p == p0) &&
          (starPriv1 p == p1) && (starPriv2 p == p2) && (nu < 2^171) &&
          (p0 < 2^171) && (p1 < 2^171) && (p2 < 2^171)) = true) :
    (nu = full171S ^^^ starUnion p) ∧ starPriv0 p = p0 ∧ starPriv1 p = p1 ∧ starPriv2 p = p2 ∧
    nu < 2 ^ 171 ∧ p0 < 2 ^ 171 ∧ p1 < 2 ^ 171 ∧ p2 < 2 ^ 171 := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma anyKillsFast_eq_orig (U : Nat) : anyKillsFast U = anyKills174 U := by
  unfold anyKillsFast anyKills174 kf28 kf29 kf30 kf31 kf33 kf35 kf52 kf75 kf78
  have hrp := h_replPts_match
  simp only [Bool.and_eq_true, beq_iff_eq] at hrp
  rcases hrp with ⟨⟨⟨⟨⟨⟨⟨⟨h28, h29⟩, h30⟩, h31⟩, h33⟩, h35⟩, h52⟩, h75⟩, h78⟩
  rw [kfRepl_eq_kills U 28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h28 (unpack_ft _ _ _ _ _ _ h_ft_42) (unpack_ft _ _ _ _ _ _ h_ft_60) (unpack_ft _ _ _ _ _ _ h_ft_81),
      kfRepl_eq_kills U 29 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h29 (unpack_ft _ _ _ _ _ _ h_ft_2) (unpack_ft _ _ _ _ _ _ h_ft_25) (unpack_ft _ _ _ _ _ _ h_ft_63),
      kfRepl_eq_kills U 30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h30 (unpack_ft _ _ _ _ _ _ h_ft_3) (unpack_ft _ _ _ _ _ _ h_ft_28) (unpack_ft _ _ _ _ _ _ h_ft_64),
      kfRepl_eq_kills U 31 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h31 (unpack_ft _ _ _ _ _ _ h_ft_7) (unpack_ft _ _ _ _ _ _ h_ft_30) (unpack_ft _ _ _ _ _ _ h_ft_69),
      kfRepl_eq_kills U 33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h33 (unpack_ft _ _ _ _ _ _ h_ft_9) (unpack_ft _ _ _ _ _ _ h_ft_32) (unpack_ft _ _ _ _ _ _ h_ft_73),
      kfRepl_eq_kills U 35 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h35 (unpack_ft _ _ _ _ _ _ h_ft_8) (unpack_ft _ _ _ _ _ _ h_ft_51) (unpack_ft _ _ _ _ _ _ h_ft_77),
      kfRepl_eq_kills U 52 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h52 (unpack_ft _ _ _ _ _ _ h_ft_40) (unpack_ft _ _ _ _ _ _ h_ft_49) (unpack_ft _ _ _ _ _ _ h_ft_108),
      kfRepl_eq_kills U 75 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h75 (unpack_ft _ _ _ _ _ _ h_ft_31) (unpack_ft _ _ _ _ _ _ h_ft_48) (unpack_ft _ _ _ _ _ _ h_ft_140),
      kfRepl_eq_kills U 78 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h78 (unpack_ft _ _ _ _ _ _ h_ft_0) (unpack_ft _ _ _ _ _ _ h_ft_23) (unpack_ft _ _ _ _ _ _ h_ft_150)]

lemma cut0_mask_single (j1 x : Nat) (h1 : j1 < 169) (hx : x < 171) :
    fVal x ∈ cut0 ({j1} : Finset Nat) ↔ (colMask j1).testBit x = true := by
  have hbit : bit0 (fVal x) j1 = if (colMask j1).testBit x then 1 else 0 := by
    have hj' := colMask_testBit_iff j1 x h1 hx
    unfold bit0 at hj' ⊢; cases hb : (colMask j1).testBit x <;> simp_all
  simp only [cut0, mem_filter, fVal_mem_Q0 x hx, true_and, sum_singleton, hbit]
  cases (colMask j1).testBit x <;> decide

lemma cut0_mask_pair_03 (j1 j2 x : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h12 : j1 ≠ j2) (hx : x < 171) :
    fVal x ∈ cut0 ({j1, j2} : Finset Nat) ↔ (colMask j1 ^^^ colMask j2).testBit x = true := by
  have hbit : ∀ j < 169, bit0 (fVal x) j = if (colMask j).testBit x then 1 else 0 := fun j hj => by
    have hj' := colMask_testBit_iff j x hj hx
    unfold bit0 at hj' ⊢; cases hb : (colMask j).testBit x <;> simp_all
  simp only [cut0, mem_filter, fVal_mem_Q0 x hx, true_and, sum_pair h12, hbit j1 h1, hbit j2 h2, Nat.testBit_xor]
  cases (colMask j1).testBit x <;> cases (colMask j2).testBit x <;> decide

lemma cut0_mask_triple (j1 j2 j3 x : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h3 : j3 < 169)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) (hx : x < 171) :
    fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat) ↔
      (colMask j1 ^^^ colMask j2 ^^^ colMask j3).testBit x = true := by
  have hbit : ∀ j < 169, bit0 (fVal x) j = if (colMask j).testBit x then 1 else 0 := fun j hj => by
    have hj' := colMask_testBit_iff j x hj hx
    unfold bit0 at hj' ⊢; cases hb : (colMask j).testBit x <;> simp_all
  simp only [cut0, mem_filter, fVal_mem_Q0 x hx, true_and,
    sum_insert (show j1 ∉ ({j2, j3} : Finset Nat) by simp [h12, h13]),
    sum_pair h23, hbit j1 h1, hbit j2 h2, hbit j3 h3, Nat.testBit_xor]
  cases (colMask j1).testBit x <;> cases (colMask j2).testBit x <;> cases (colMask j3).testBit x <;> decide

private lemma kills174_to_bigStar (e : Nat) (heI : e ∈ I0) (U : Finset Nat) (hU : U ⊆ D0)
    (Um : Nat) (hUm_eq : U.sum (fun k => 2 ^ k) = Um)
    (hkill : anyKills174 Um = true) (h174 : e = 174) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w U ^ 2 = sc0 v U ^ 2 -> ∀ i ∈ D0, w i = v i) := by
  have hk_bit : ∀ r ∈ replList, kills174Repl Um r = true -> (killedByRepl Um r).testBit 174 = true := by
    intro r hr hkr
    unfold kills174Repl at hkr
    unfold killedByRepl
    by_cases hm : (Um.testBit (replPts r).1 == Um.testBit (replPts r).2.1 &&
                   Um.testBit (replPts r).2.1 == Um.testBit (replPts r).2.2) = true
    · simp [hm] at hkr
    · simp only [hm, Bool.false_eq_true, ite_false] at hkr ⊢
      have hcond_eq : ∀ (p : Nat), p ∈ ({(replPts r).1, (replPts r).2.1, (replPts r).2.2} : Finset Nat) ->
          (starKillMask p).testBit 174 = true := by
        intro p hp
        have hsd : ∀ q, q ∈ ({(replPts r).1, (replPts r).2.1, (replPts r).2.2} : Finset Nat) ->
            (starKillMask q).testBit 174 = true := by
          simp only [replList, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · intro q hq; simp only [replPts, mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl | rfl <;> decide +kernel
        exact hsd p hp
      set a := (replPts r).1; set b := (replPts r).2.1; set c := (replPts r).2.2
      by_cases h1 : (Um.testBit a != Um.testBit b && Um.testBit a != Um.testBit c) = true
      · simp only [h1, ite_true] at hkr ⊢; rw [hkr]; simp [hcond_eq a (by simp [a])]
      · simp only [h1, Bool.false_eq_true, ite_false] at hkr ⊢
        by_cases h2 : (Um.testBit b != Um.testBit a && Um.testBit b != Um.testBit c) = true
        · simp only [h2, ite_true] at hkr ⊢; rw [hkr]; simp [hcond_eq b (by simp [b])]
        · simp only [h2, Bool.false_eq_true, ite_false] at hkr ⊢; rw [hkr]; simp [hcond_eq c (by simp [c])]
  unfold anyKills174 at hkill
  simp only [Bool.or_eq_true] at hkill
  have hUbit : ∀ x < 171, (U.sum (fun k => 2 ^ k)).testBit x = decide (x ∈ U) :=
    fun x _ => finset_sum_pow2_testBit U x
  subst h174
  have hex : ∃ r ∈ replList, (killedByRepl Um r).testBit 174 = true := by
    rcases hkill with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨28, by decide, hk_bit 28 (by decide) h⟩
    · exact ⟨29, by decide, hk_bit 29 (by decide) h⟩
    · exact ⟨30, by decide, hk_bit 30 (by decide) h⟩
    · exact ⟨31, by decide, hk_bit 31 (by decide) h⟩
    · exact ⟨33, by decide, hk_bit 33 (by decide) h⟩
    · exact ⟨35, by decide, hk_bit 35 (by decide) h⟩
    · exact ⟨52, by decide, hk_bit 52 (by decide) h⟩
    · exact ⟨75, by decide, hk_bit 75 (by decide) h⟩
    · exact ⟨78, by decide, hk_bit 78 (by decide) h⟩
  obtain ⟨r, hr, hkr⟩ := hex
  rw [← hUm_eq] at hkr
  exact bigStar_not_works 174 heI U hU r hr hkr hUbit

private lemma hcol_lt_171 (j : Nat) (hj : j < 169) : colMask j < 2 ^ 171 :=
  of_decide_eq_true ((List.all_eq_true.mp h_cols_lt) (colMask j) (by
    rw [h_allCols_eq]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

lemma nc03_lower_not_works_single (j1 : Nat) (h1 : j1 < 169) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase 174, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w (D0.filter fun x => fVal x ∈ cut0 ({j1} : Finset Nat)) ^ 2 =
          sc0 v (D0.filter fun x => fVal x ∈ cut0 ({j1} : Finset Nat)) ^ 2 ->
        ∀ i ∈ D0, w i = v i) := by
  let U := D0.filter fun x => fVal x ∈ cut0 ({j1} : Finset Nat)
  have hUm_eq : U.sum (fun k => 2 ^ k) = colMask j1 := by
    apply Nat.eq_of_testBit_eq; intro x
    rw [finset_sum_pow2_testBit]
    by_cases hx : x < 171
    · have hc := cut0_mask_single j1 x h1 hx
      simp only [U, mem_filter, D0, mem_range, hx, true_and]
      cases hb : (colMask j1).testBit x <;> simp_all
    · have hxn : x ∉ U := fun h => hx (mem_range.mp (mem_filter.mp h).1)
      simp [hxn, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hcol_lt_171 j1 h1) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hx)))]
  have hkf : anyKillsFast (colMask j1) = true := (h_all_j1_fast j1 h1).1
  rw [anyKillsFast_eq_orig] at hkf
  exact kills174_to_bigStar 174 (mem_range.mpr (by norm_num)) U (filter_subset _ _) (colMask j1) hUm_eq hkf rfl

lemma nc03_lower_not_works_pair (j1 j2 : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h12 : j1 < j2) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase 174, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w (D0.filter fun x => fVal x ∈ cut0 ({j1, j2} : Finset Nat)) ^ 2 =
          sc0 v (D0.filter fun x => fVal x ∈ cut0 ({j1, j2} : Finset Nat)) ^ 2 ->
        ∀ i ∈ D0, w i = v i) := by
  let U := D0.filter fun x => fVal x ∈ cut0 ({j1, j2} : Finset Nat)
  let Um := colMask j1 ^^^ colMask j2
  have hUm_eq : U.sum (fun k => 2 ^ k) = Um := by
    apply Nat.eq_of_testBit_eq; intro x
    rw [finset_sum_pow2_testBit]
    by_cases hx : x < 171
    · have hc := cut0_mask_pair_03 j1 j2 x h1 h2 (ne_of_lt h12) hx
      simp only [U, mem_filter, D0, mem_range, hx, true_and]
      dsimp only [Um]
      cases hb : (colMask j1 ^^^ colMask j2).testBit x <;> simp_all
    · have hxn : x ∉ U := fun h => hx (mem_range.mp (mem_filter.mp h).1)
      have hlt : Um < 2 ^ 171 := Nat.xor_lt_two_pow (hcol_lt_171 j1 h1) (hcol_lt_171 j2 h2)
      simp [hxn, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hx)))]
  have hkf : anyKillsFast Um = true := ((h_all_j1_fast j1 h1).2 j2 h12 h2).1
  rw [anyKillsFast_eq_orig] at hkf
  exact kills174_to_bigStar 174 (mem_range.mpr (by norm_num)) U (filter_subset _ _) Um hUm_eq hkf rfl

lemma nc03_lower_not_works_triple (j1 j2 j3 : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h3 : j3 < 169)
    (h12 : j1 < j2) (h23 : j2 < j3)
    (hneA : ¬ (j1 = 17 ∧ j2 = 43 ∧ j3 = 148))
    (hneB : ¬ (j1 = 76 ∧ j2 = 120 ∧ j3 = 121)) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase 174, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w (D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) ^ 2 =
          sc0 v (D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) ^ 2 ->
        ∀ i ∈ D0, w i = v i) := by
  let U := D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)
  let Um := colMask j1 ^^^ colMask j2 ^^^ colMask j3
  have hUm_eq : U.sum (fun k => 2 ^ k) = Um := by
    apply Nat.eq_of_testBit_eq; intro x
    rw [finset_sum_pow2_testBit]
    by_cases hx : x < 171
    · have hc := cut0_mask_triple j1 j2 j3 x h1 h2 h3 (ne_of_lt h12) (by omega) (ne_of_lt h23) hx
      simp only [U, mem_filter, D0, mem_range, hx, true_and]
      dsimp only [Um]
      cases hb : (colMask j1 ^^^ colMask j2 ^^^ colMask j3).testBit x <;> simp_all
    · have hxn : x ∉ U := fun h => hx (mem_range.mp (mem_filter.mp h).1)
      have hlt : Um < 2 ^ 171 := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hcol_lt_171 j1 h1) (hcol_lt_171 j2 h2)) (hcol_lt_171 j3 h3)
      simp [hxn, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hx)))]
  have hkf : anyKillsFast Um = true := ((h_all_j1_fast j1 h1).2 j2 h12 h2).2 j3 h23 h3 hneA hneB
  rw [anyKillsFast_eq_orig] at hkf
  exact kills174_to_bigStar 174 (mem_range.mpr (by norm_num)) U (filter_subset _ _) Um hUm_eq hkf rfl

end NC03Bridge
