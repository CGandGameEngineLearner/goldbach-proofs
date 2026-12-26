import Mathlib
import Conjectures.TriangleLogSaving.Of02.Clique

namespace OF02Frame
open Finset OA07Frame

def ASet : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
def BSet : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}

def maskA : ℕ := 0x7fb7ffbeefdf7fffff4f7abb0000000000000000000
def maskB : ℕ := 0x2f7fbff7dfb78aff79fffff7c000000000000000000

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma maskA_bit : ∀ x : Fin 171, maskA.testBit x.val = decide (x.val ∈ ASet) := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma maskB_bit : ∀ x : Fin 171, maskB.testBit x.val = decide (x.val ∈ BSet) := by decide +kernel

lemma enc_pair_iff {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    (Even (({a, b} : Finset ℕ) ∩ ASet).card ∧ Even (({a, b} : Finset ℕ) ∩ BSet).card) ↔
    (maskA.testBit a = maskA.testBit b ∧ maskB.testBit a = maskB.testBit b) := by
  have helper : ∀ (S : Finset ℕ), Even (({a, b} : Finset ℕ) ∩ S).card ↔ (a ∈ S ↔ b ∈ S) := by
    intro S
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · have : ({a, b} : Finset ℕ) ∩ S = {a, b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, haS⟩
          · exact ⟨Or.inr rfl, hbS⟩
      rw [this, card_pair hab]; simp [haS, hbS]
    · have : ({a, b} : Finset ℕ) ∩ S = {a} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩; rfl; exact (hbS h).elim
        · rintro rfl; exact ⟨Or.inl rfl, haS⟩
      rw [this, card_singleton]; simp [haS, hbS]
    · have : ({a, b} : Finset ℕ) ∩ S = {b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩; exact (haS h).elim; rfl
        · rintro rfl; exact ⟨Or.inr rfl, hbS⟩
      rw [this, card_singleton]; simp [haS, hbS]
    · have : ({a, b} : Finset ℕ) ∩ S = ∅ := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, h⟩; exact haS h; exact hbS h
      rw [this, card_empty]; simp [haS, hbS]
  rw [helper ASet, helper BSet, maskA_bit ⟨a, mem_range.mp ha⟩, maskA_bit ⟨b, mem_range.mp hb⟩,
    maskB_bit ⟨a, mem_range.mp ha⟩, maskB_bit ⟨b, mem_range.mp hb⟩]
  simp [decide_eq_decide]

def oldPair (a b : ℕ) : Bool :=
  (cols a).any fun i => rb i == (2 ^ a ||| 2 ^ b)

lemma oldPair_iff {a b : ℕ} (ha : a ∈ D) :
    oldPair a b = true ↔ ({a, b} : Finset ℕ) ∈ I.image R := by
  unfold oldPair
  rw [List.any_eq_true, mem_image]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hiI : i ∈ I := by
      have h1 : i ∈ traceCol a := by rw [point_eq ha]; exact List.mem_toFinset.mpr hi
      exact (mem_filter.mp h1).1
    refine ⟨i, hiI, ?_⟩
    ext x
    rw [← bit hiI, beq_iff_eq.mp heq, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp [eq_comm]
  · rintro ⟨i, hiI, hRi⟩
    have haR : a ∈ R i := by rw [hRi]; simp
    have hiCol : i ∈ cols a := by
      have h1 : i ∈ traceCol a := mem_filter.mpr ⟨hiI, (mem.mp haR).2⟩
      rw [point_eq ha] at h1
      exact List.mem_toFinset.mp h1
    refine ⟨i, hiCol, beq_iff_eq.mpr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [bit hiI, hRi, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp [eq_comm]

def okPos (C : Finset ℕ) : Prop :=
  (∑ x ∈ C, d0 x) ≠ 0 ∧ (Disjoint C (R 86) ∨ Disjoint C (R 177) ∨ C = {88, 92} ∨ C = {92, 111})

def okPosPair (a b : ℕ) : Bool :=
  (d0 a + d0 b != 0) &&
  ((((2 ^ a ||| 2 ^ b) &&& rb 86) == 0) ||
   (((2 ^ a ||| 2 ^ b) &&& rb 177) == 0) ||
   (a == 88 && b == 92) || (a == 92 && b == 88) ||
   (a == 92 && b == 111) || (a == 111 && b == 92))

lemma pair_disj_row_iff {a b i : ℕ} (hi : i ∈ I) :
    (((2 ^ a ||| 2 ^ b) &&& rb i) == 0) = true ↔ Disjoint ({a, b} : Finset ℕ) (R i) := by
  rw [beq_iff_eq, disjoint_left]
  constructor
  · intro h0 x hx hxi
    have htb : ((2 ^ a ||| 2 ^ b) &&& rb i).testBit x = true := by
      rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
        Nat.testBit_two_pow, Nat.testBit_two_pow, bit hi]
      simp only [decide_eq_true_eq]
      rcases mem_insert.mp hx with rfl | hx'
      · exact ⟨Or.inl rfl, hxi⟩
      · have hx'' := mem_singleton.mp hx'; subst hx''; exact ⟨Or.inr rfl, hxi⟩
    rw [h0] at htb; simp at htb
  · intro hd
    apply Nat.eq_of_testBit_eq
    intro x
    simp only [Nat.zero_testBit, Bool.eq_false_iff]
    intro htb
    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
      Nat.testBit_two_pow, Nat.testBit_two_pow, bit hi] at htb
    simp only [decide_eq_true_eq] at htb
    rcases htb.1 with rfl | rfl
    · exact hd (by simp) htb.2
    · exact hd (by simp) htb.2

lemma pair_eq_iff {a b u v : ℕ} (hab : a ≠ b) (huv : u ≠ v) :
    ((a == u && b == v) || (a == v && b == u)) = true ↔ ({a, b} : Finset ℕ) = {u, v} := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm a b
  · intro h
    have h1 : a ∈ ({u, v} : Finset ℕ) := by rw [← h]; simp
    have h2 : b ∈ ({u, v} : Finset ℕ) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim

lemma okPosPair_iff {a b : ℕ} (hab : a ≠ b) :
    okPosPair a b = true ↔ okPos {a, b} := by
  unfold okPosPair okPos
  rw [sum_pair hab]
  have h86 := pair_disj_row_iff (a := a) (b := b) (mem_range.mpr (by omega : 86 < 179))
  have h177 := pair_disj_row_iff (a := a) (b := b) (mem_range.mpr (by omega : 177 < 179))
  have h88 := pair_eq_iff hab (by omega : (88 : ℕ) ≠ 92)
  have h92 := pair_eq_iff hab (by omega : (92 : ℕ) ≠ 111)
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  rw [beq_iff_eq] at h86 h177
  rw [h86, h177]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h88 h92
  constructor
  · rintro ⟨hsum, hrest⟩
    refine ⟨hsum, ?_⟩
    rcases hrest with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (h88.mp (Or.inl h3))))
    · exact Or.inr (Or.inr (Or.inl (h88.mp (Or.inr h4))))
    · exact Or.inr (Or.inr (Or.inr (h92.mp (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (h92.mp (Or.inr h6))))
  · rintro ⟨hsum, hrest⟩
    refine ⟨hsum, ?_⟩
    rcases hrest with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · rcases h88.mpr h3 with h3a | h3b
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3a)))
      · exact Or.inl (Or.inl (Or.inr h3b))
    · rcases h92.mpr h4 with h4a | h4b
      · exact Or.inl (Or.inr h4a)
      · exact Or.inr h4b

def cutOKPair (a b : ℕ) : Bool :=
  (maskA.testBit a == maskA.testBit b) &&
  (maskB.testBit a == maskB.testBit b) &&
  !oldPair a b &&
  okPosPair a b

def countRow (a : ℕ) : ℕ :=
  ((List.range 171).filter fun b => decide (a < b) && cutOKPair a b).length

def countTotal : ℕ :=
  (List.range 171).foldl (fun acc a => acc + countRow a) 0

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma countTotal_eq : countTotal = 1982 := by decide +kernel

lemma foldl_add_list (L : List ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    L.foldl (fun s x => s + f x) acc = acc + (L.map f).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

def pairsOK : Finset (ℕ × ℕ) :=
  (D ×ˢ D).filter fun p => p.1 < p.2 ∧ cutOKPair p.1 p.2 = true

set_option maxRecDepth 8192 in
lemma pairs_card_eq : pairsOK.card = 1982 := by
  let S := pairsOK
  have hS : S = D.biUnion fun a =>
      (D.filter fun b => a < b ∧ cutOKPair a b = true).image (fun b => (a, b)) := by
    ext ⟨a, b⟩
    simp only [S, pairsOK, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hok⟩
      exact ⟨a, ha, b, ⟨hb, hlt, hok⟩, rfl, rfl⟩
    · rintro ⟨a', ha', b', ⟨hb', hlt, hok⟩, rfl, rfl⟩
      exact ⟨⟨ha', hb'⟩, hlt, hok⟩
  have hdisj : (D : Set ℕ).PairwiseDisjoint (fun a =>
      (D.filter fun b => a < b ∧ cutOKPair a b = true).image (fun b => (a, b))) := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun p hpa hpb => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp hpa
    obtain ⟨y, _, heq⟩ := mem_image.mp hpb
    exact hab (congrArg Prod.fst heq).symm
  have hcard : S.card = ∑ a ∈ D, countRow a := by
    rw [hS, card_biUnion hdisj]
    refine sum_congr rfl fun a _ => ?_
    rw [card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
    unfold countRow
    have hnd : ((List.range 171).filter fun b => decide (a < b) && cutOKPair a b).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext b
    simp [D]
  have hsum : (∑ a ∈ D, countRow a) = countTotal := by
    unfold countTotal
    rw [foldl_add_list, zero_add, ← List.sum_toFinset _ List.nodup_range]
    exact sum_congr (by ext a; simp [D]) fun _ _ => rfl
  rw [hcard, hsum, countTotal_eq]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma bad_92_enc : ∀ b ∈ ({49, 74, 129, 143, 163} : Finset ℕ),
    ¬ (maskA.testBit 92 = maskA.testBit b ∧ maskB.testBit 92 = maskB.testBit b) := by
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma bad_cross_enc : ∀ a ∈ ({49, 88} : Finset ℕ), ∀ b ∈ ({74, 111, 129, 143, 163} : Finset ℕ),
    (maskA.testBit a = maskA.testBit b ∧ maskB.testBit a = maskB.testBit b) →
    a = 88 ∧ b = 111 := by
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma d0_0 : d0 0 = 0 := by decide
lemma d0_1 : d0 1 = 0 := by decide
lemma d0_2 : d0 2 = 0 := by decide

lemma sum_const_D (k : ℝ) : (∑ _x ∈ D, k) = 171 * k := by
  rw [sum_const, D, card_range]; norm_num

lemma sum_ite_update (S : Finset ℕ) (f : ℕ → ℝ) (a : ℕ) (v : ℝ) (ha : a ∈ S) :
    (∑ x ∈ S, if x = a then v else f x) = (∑ x ∈ S, f x) + (v - f a) := by
  rw [← add_sum_erase _ _ ha, ← add_sum_erase _ f ha]
  have hrest : (∑ x ∈ S.erase a, if x = a then v else f x) = ∑ x ∈ S.erase a, f x :=
    sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => ((mem_erase.mp hx).1 h).elim
  rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), hrest]; ring

lemma lin_eq_score_gen (U : Finset ℕ) (hU : U ⊆ D) (u : ℕ → ℝ) :
    (∑ x ∈ D, if x ∈ U then -u x else u x) = (∑ x ∈ D, u x) - 2 * (∑ x ∈ U, u x) := by
  have he (x : ℕ) : (if x ∈ U then -u x else u x) = u x - 2 * (if x ∈ U then u x else 0) := by
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hU]

lemma wit_old_sq {m : ℕ → ℝ}
    (hm86 : 2 * (∑ x ∈ R 86, m x) = ∑ x ∈ D, m x)
    (hm177 : 2 * (∑ x ∈ R 177, m x) = ∑ x ∈ D, m x) :
    let w : ℕ → ℝ := fun x => m x + (d0 x : ℝ)
    let v : ℕ → ℝ := fun x => m x - (d0 x : ℝ)
    ∀ i ∈ I, (∑ x ∈ D, if x ∈ R i then -w x else w x) ^ 2 =
             (∑ x ∈ D, if x ∈ R i then -v x else v x) ^ 2 := by
  intro w v i hi
  rw [readout w i, readout v i]
  have hadd : score w i + score v i = 2 * score m i := by
    simp only [score, w, v, sum_add_distrib, sum_sub_distrib]; ring
  have hsub : score w i - score v i = 2 * score (fun x => (d0 x : ℝ)) i := by
    simp only [score, w, v, sum_add_distrib, sum_sub_distrib]; ring
  have hprod : score w i ^ 2 - score v i ^ 2 =
      (score w i + score v i) * (score w i - score v i) := by ring
  apply sub_eq_zero.mp
  rw [hprod, hadd, hsub, d0_score i hi]
  by_cases h86 : i = 86
  · subst h86
    have : score m 86 = 0 := by unfold score; linarith
    rw [this]; ring
  · by_cases h177 : i = 177
    · subst h177
      have : score m 177 = 0 := by unfold score; linarith
      rw [this]; ring
    · simp [h86, h177]

-- Witness 1: m0
def m0 (x : ℕ) : ℝ :=
  if x = 49 then 25 else if x = 88 then 25 else if x = 92 then 1630 else 10

lemma m0_ge10 (x : ℕ) : 10 ≤ m0 x := by
  unfold m0; split <;> [norm_num; split <;> [norm_num; split <;> norm_num]]

lemma m0_sum : (∑ x ∈ D, m0 x) = 3360 := by
  have h : m0 = fun x => if x = 49 then (25 : ℝ) else
      if x = 88 then 25 else if x = 92 then 1630 else 10 := rfl
  rw [h, sum_ite_update D _ 49 25 (by decide),
      sum_ite_update D _ 88 25 (by decide),
      sum_ite_update D _ 92 1630 (by decide),
      sum_const_D 10]
  norm_num

lemma m0_86 : 2 * (∑ x ∈ R 86, m0 x) = ∑ x ∈ D, m0 x := by
  rw [R86_eq, m0_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [m0]

lemma m0_177 : 2 * (∑ x ∈ R 177, m0 x) = ∑ x ∈ D, m0 x := by
  rw [R177_eq, m0_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [m0]

-- Witness 2: mExc
def mExc (x : ℕ) : ℝ :=
  if x = 49 then 0 else if x = 88 then 50 else if x = 92 then 1630 else 10

lemma mExc_sum : (∑ x ∈ D, mExc x) = 3360 := by
  have h : mExc = fun x => if x = 49 then (0 : ℝ) else
      if x = 88 then 50 else if x = 92 then 1630 else 10 := rfl
  rw [h, sum_ite_update D _ 49 0 (by decide),
      sum_ite_update D _ 88 50 (by decide),
      sum_ite_update D _ 92 1630 (by decide),
      sum_const_D 10]
  norm_num

lemma mExc_86 : 2 * (∑ x ∈ R 86, mExc x) = ∑ x ∈ D, mExc x := by
  rw [R86_eq, mExc_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [mExc]

lemma mExc_177 : 2 * (∑ x ∈ R 177, mExc x) = ∑ x ∈ D, mExc x := by
  rw [R177_eq, mExc_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [mExc]

lemma mExc_88_92 : 2 * (∑ x ∈ ({88, 92} : Finset ℕ), mExc x) = ∑ x ∈ D, mExc x := by
  rw [mExc_sum, sum_pair (by decide)]
  norm_num [mExc]

-- Witness 3: m88111
def m88111 (x : ℕ) : ℝ :=
  if x = 92 then 1630 else if x = 88 then 1670 else if x = 111 then 1640 else 10

lemma m88111_ge10 (x : ℕ) : 10 ≤ m88111 x := by
  unfold m88111; split <;> [norm_num; split <;> [norm_num; split <;> norm_num]]

lemma m88111_sum : (∑ x ∈ D, m88111 x) = 6620 := by
  have h : m88111 = fun x => if x = 92 then (1630 : ℝ) else
      if x = 88 then 1670 else if x = 111 then 1640 else 10 := rfl
  rw [h, sum_ite_update D _ 92 1630 (by decide),
      sum_ite_update D _ 88 1670 (by decide),
      sum_ite_update D _ 111 1640 (by decide),
      sum_const_D 10]
  norm_num

lemma m88111_86 : 2 * (∑ x ∈ R 86, m88111 x) = ∑ x ∈ D, m88111 x := by
  rw [R86_eq, m88111_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [m88111]

lemma m88111_177 : 2 * (∑ x ∈ R 177, m88111 x) = ∑ x ∈ D, m88111 x := by
  rw [R177_eq, m88111_sum]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [m88111]

lemma m88111_cut : 2 * (∑ x ∈ ({88, 111} : Finset ℕ), m88111 x) = ∑ x ∈ D, m88111 x := by
  rw [m88111_sum, sum_pair (by decide)]
  norm_num [m88111]

-- Witness 4: mb b
def mb (b x : ℕ) : ℝ :=
  if x = 49 then 25 else if x = 88 then 25 else if x = 92 then 1670 else if x = b then 50 else 10

lemma mb_ge10 (b x : ℕ) : 10 ≤ mb b x := by
  unfold mb
  split <;> [norm_num; split <;> [norm_num; split <;> [norm_num; split <;> norm_num]]]

lemma mb_sum {b : ℕ} (hb : b ∈ D) (hb49 : b ≠ 49) (hb88 : b ≠ 88) (hb92 : b ≠ 92) :
    (∑ x ∈ D, mb b x) = 3440 := by
  have h : mb b = fun x => if x = 49 then (25 : ℝ) else
      if x = 88 then 25 else if x = 92 then 1670 else if x = b then 50 else 10 := rfl
  rw [h, sum_ite_update D _ 49 25 (by decide),
      sum_ite_update D _ 88 25 (by decide),
      sum_ite_update D _ 92 1670 (by decide),
      sum_ite_update D _ b 50 hb,
      sum_const_D 10]
  simp only [hb49.symm, hb88.symm, hb92.symm, ↓reduceIte]
  norm_num

lemma mb_86 {b : ℕ} (hb : b ∈ D) (hb49 : b ≠ 49) (hb88 : b ≠ 88) (hb92 : b ≠ 92) :
    2 * (∑ x ∈ R 86, mb b x) = ∑ x ∈ D, mb b x := by
  rw [R86_eq, mb_sum hb hb49 hb88 hb92]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [mb]
  norm_num

lemma mb_177 {b : ℕ} (hb : b ∈ D) (hb49 : b ≠ 49) (hb88 : b ≠ 88) (hb92 : b ≠ 92)
    (hb74 : b ≠ 74) (hb111 : b ≠ 111) (hb129 : b ≠ 129) (hb143 : b ≠ 143) (hb163 : b ≠ 163) :
    2 * (∑ x ∈ R 177, mb b x) = ∑ x ∈ D, mb b x := by
  rw [R177_eq, mb_sum hb hb49 hb88 hb92]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [mb, hb74.symm, hb111.symm, hb129.symm, hb143.symm, hb163.symm]
  norm_num

lemma mb_cut {b : ℕ} (hb : b ∈ D) (hb49 : b ≠ 49) (hb88 : b ≠ 88) (hb92 : b ≠ 92) :
    2 * (∑ x ∈ ({92, b} : Finset ℕ), mb b x) = ∑ x ∈ D, mb b x := by
  rw [mb_sum hb hb49 hb88 hb92, sum_pair hb92.symm]
  simp [mb, hb49, hb88, hb92]
  norm_num

-- Clean noncomputable main theorems in standard DecidableEq setting
noncomputable section
open scoped Classical

def linS (U : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ D, if x ∈ U then -w x else w x
def posS (w : ℕ → ℝ) : Prop := ∀ x ∈ D, 0 < w x
def goodS (w : ℕ → ℝ) : Prop := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (live w).card
def eqDS (w v : ℕ → ℝ) : Prop := ∀ x ∈ D, w x = v x
def encS (U : Finset ℕ) : Prop := Even (U ∩ ASet).card ∧ Even (U ∩ BSet).card
def oldS : Finset (Finset ℕ) := I.image R
def cutsS : Finset (Finset ℕ) := (D.powersetCard 2).filter fun C => encS C ∧ C ∉ oldS
def injS (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) : Prop :=
  ∀ w v, p w → p v → (∀ C ∈ H, (linS C w) ^ 2 = (linS C v) ^ 2) → eqDS w v
def extraS (p : (ℕ → ℝ) → Prop) : Finset (Finset ℕ) :=
  cutsS.filter fun C => injS p (insert C oldS)

lemma goodS_of_posS {w : ℕ → ℝ} (hw : posS w) : goodS w := by
  refine ⟨fun x hx => le_of_lt (hw x hx), ?_⟩
  have hfilt : live w = D := by
    ext x; simp only [live, mem_filter]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hw x hx⟩⟩
  rw [hfilt, D, card_range]; omega

lemma sq_oldS_iff {w v : ℕ → ℝ} :
    (∀ U ∈ oldS, (linS U w) ^ 2 = (linS U v) ^ 2) ↔
    (∀ i ∈ I, score w i ^ 2 = score v i ^ 2) := by
  constructor
  · intro h i hi
    rw [← readout, ← readout]
    exact h (R i) (mem_image_of_mem _ hi)
  · intro h U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    rw [linS, linS, readout, readout]
    exact h i hi

lemma ok_core {C : Finset ℕ} (hCD : C ⊆ D) (hCcard : C.card = 2) (hok : okPos C)
    {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hne : ¬ eqDS w v)
    (hsq : ∀ U ∈ insert C oldS, (linS U w) ^ 2 = (linS U v) ^ 2) :
    C = {88, 92} ∧ w 49 = 0 ∧ v 49 = 0 := by
  have hsqO : ∀ i ∈ I, score w i ^ 2 = score v i ^ 2 :=
    sq_oldS_iff.mp fun U hU => hsq U (mem_insert_of_mem hU)
  obtain ⟨hHalf86, hHalf177, c, hc_ne, hdiff⟩ :=
    classify_collision hw.1 hv.1 hw.2 hne hsqO
  have hsc : Scene (w + v) (w - v) := make_scene hw.1 hv.1 hw.2 hsqO
  have hsqC : (linS C w) ^ 2 = (linS C v) ^ 2 := hsq C (mem_insert_self C oldS)
  have hlinC_sub : linS C w - linS C v = -2 * c * (∑ x ∈ C, (d0 x : ℝ)) := by
    rw [linS, linS, lin_eq_score_gen C hCD, lin_eq_score_gen C hCD]
    have h1 : (∑ x ∈ D, w x) - (∑ x ∈ D, v x) = 0 := by
      rw [← sum_sub_distrib]
      calc ∑ x ∈ D, (w x - v x)
          = ∑ x ∈ D, c * (d0 x : ℝ) := sum_congr rfl fun x hx => hdiff x hx
        _ = c * ∑ x ∈ D, (d0 x : ℝ) := by rw [← mul_sum]
        _ = 0 := by
          have : (∑ x ∈ D, (d0 x : ℝ)) = 0 := by rw [← Int.cast_sum]; exact_mod_cast d0_sum
          rw [this, mul_zero]
    have h2 : (∑ x ∈ C, w x) - (∑ x ∈ C, v x) = c * ∑ x ∈ C, (d0 x : ℝ) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun x hx => hdiff x (hCD hx)
    linarith
  have hlinC_nz : linS C w - linS C v ≠ 0 := by
    rw [hlinC_sub]
    have hd0nz : (∑ x ∈ C, (d0 x : ℝ)) ≠ 0 := by rw [← Int.cast_sum]; exact_mod_cast hok.1
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) hd0nz
  have hHalfC : Half (w + v) C := by
    have hsum0 : linS C w + linS C v = 0 := by
      have h0 : (linS C w + linS C v) * (linS C w - linS C v) = 0 := by linear_combination hsqC
      exact (mul_eq_zero.mp h0).resolve_right hlinC_nz
    rw [linS, linS, lin_eq_score_gen C hCD, lin_eq_score_gen C hCD] at hsum0
    unfold Half
    simp only [Pi.add_apply, sum_add_distrib]
    linarith
  rcases hok.2 with hdisj86 | hdisj177 | rfl | rfl
  · exfalso
    have hsub := full hsc hCD (inside 86) hHalfC hHalf86 hdisj86
    have h3notC : ∃ x ∈ ({44, 45, 46} : Finset ℕ), x ∉ C := by
      by_contra hall
      push Not at hall
      have hle := card_le_card hall
      rw [hCcard] at hle
      have : ({44, 45, 46} : Finset ℕ).card = 3 := by decide
      omega
    obtain ⟨x, hx3, hxC⟩ := h3notC
    have hxD : x ∈ D := by
      simp only [mem_insert, mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
    have hx86 : x ∉ R 86 := by
      rw [R86_eq]
      simp only [mem_insert, mem_singleton] at hx3 ⊢
      rcases hx3 with rfl | rfl | rfl <;> omega
    have hxd0 : (d0 x : ℝ) ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl
      · rw [d0_44]; norm_num
      · rw [d0_45]; norm_num
      · rw [d0_46]; norm_num
    have hx_diff : x ∈ diff (w - v) := by
      refine mem_filter.mpr ⟨hxD, ?_⟩
      change w x - v x ≠ 0
      rw [hdiff x hxD]
      exact mul_ne_zero hc_ne hxd0
    rcases mem_union.mp (hsub (hsc.incl hx_diff)) with h1 | h2
    · exact hxC h1
    · exact hx86 h2
  · exfalso
    have hsub := full hsc hCD (inside 177) hHalfC hHalf177 hdisj177
    have h3notC : ∃ x ∈ ({44, 45, 46} : Finset ℕ), x ∉ C := by
      by_contra hall
      push Not at hall
      have hle := card_le_card hall
      rw [hCcard] at hle
      have : ({44, 45, 46} : Finset ℕ).card = 3 := by decide
      omega
    obtain ⟨x, hx3, hxC⟩ := h3notC
    have hxD : x ∈ D := by
      simp only [mem_insert, mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
    have hx177 : x ∉ R 177 := by
      rw [R177_eq]
      simp only [mem_insert, mem_singleton] at hx3 ⊢
      rcases hx3 with rfl | rfl | rfl <;> omega
    have hxd0 : (d0 x : ℝ) ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl
      · rw [d0_44]; norm_num
      · rw [d0_45]; norm_num
      · rw [d0_46]; norm_num
    have hx_diff : x ∈ diff (w - v) := by
      refine mem_filter.mpr ⟨hxD, ?_⟩
      change w x - v x ≠ 0
      rw [hdiff x hxD]
      exact mul_ne_zero hc_ne hxd0
    rcases mem_union.mp (hsub (hsc.incl hx_diff)) with h1 | h2
    · exact hxC h1
    · exact hx177 h2
  · refine ⟨rfl, ?_⟩
    have h49_eq : R 86 = insert 49 {88, 92} := R86_eq
    have h49_not : (49 : ℕ) ∉ ({88, 92} : Finset ℕ) := by decide
    have hsum49 : w 49 + v 49 = 0 := by
      unfold Half at hHalfC hHalf86
      rw [h49_eq, sum_insert h49_not] at hHalf86
      simp only [Pi.add_apply] at hHalfC hHalf86
      linarith
    have hw49 : 0 ≤ w 49 := hw.1 49 (mem_range.mpr (by omega))
    have hv49 : 0 ≤ v 49 := hv.1 49 (mem_range.mpr (by omega))
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have hsub : ({92, 111} : Finset ℕ) ⊆ R 177 := by rw [R177_eq]; decide
    have h143_diff : (143 : ℕ) ∈ diff (w - v) := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      change w 143 - v 143 ≠ 0
      rw [hdiff 143 (mem_range.mpr (by omega)), d0_143]
      push_cast
      exact fun h => hc_ne (by linarith)
    have hfit := (bind hsc hCD (inside 177) hHalfC hHalf177 (hsc.incl h143_diff)).2 hsub
    rcases hfit with hnot | hin
    · exact hnot (by rw [R177_eq]; decide)
    · exact (by decide : (143 : ℕ) ∉ ({92, 111} : Finset ℕ)) hin

lemma pos_wit {m : ℕ → ℝ} (hm10 : ∀ x, 10 ≤ m x)
    (hm86 : 2 * (∑ x ∈ R 86, m x) = ∑ x ∈ D, m x)
    (hm177 : 2 * (∑ x ∈ R 177, m x) = ∑ x ∈ D, m x)
    {C : Finset ℕ} (hCD : C ⊆ D)
    (hCkill : (∑ x ∈ C, d0 x) = 0 ∨ 2 * (∑ x ∈ C, m x) = ∑ x ∈ D, m x) :
    ¬ injS posS (insert C oldS) := by
  intro hinj
  let w : ℕ → ℝ := fun x => m x + (d0 x : ℝ)
  let v : ℕ → ℝ := fun x => m x - (d0 x : ℝ)
  have hwp : posS w := by
    intro x hx
    have hab : |d0 x| ≤ 9 := d0_abs ⟨x, mem_range.mp hx⟩
    have habr : |(d0 x : ℝ)| ≤ 9 := by exact_mod_cast hab
    have hlo := (abs_le.mp habr).1
    have := hm10 x
    dsimp only [w]; linarith
  have hvp : posS v := by
    intro x hx
    have hab : |d0 x| ≤ 9 := d0_abs ⟨x, mem_range.mp hx⟩
    have habr : |(d0 x : ℝ)| ≤ 9 := by exact_mod_cast hab
    have hhi := (abs_le.mp habr).2
    have := hm10 x
    dsimp only [v]; linarith
  have hsq_all : ∀ U ∈ insert C oldS, (linS U w) ^ 2 = (linS U v) ^ 2 := by
    intro U hU
    rcases mem_insert.mp hU with rfl | hUO
    · rw [linS, linS, lin_eq_score_gen U hCD, lin_eq_score_gen U hCD]
      have hadd : ((∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x)) +
          ((∑ x ∈ D, v x) - 2 * (∑ x ∈ U, v x)) =
          2 * ((∑ x ∈ D, m x) - 2 * (∑ x ∈ U, m x)) := by
        simp only [w, v, sum_add_distrib, sum_sub_distrib]; ring
      have hsub : ((∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x)) -
          ((∑ x ∈ D, v x) - 2 * (∑ x ∈ U, v x)) =
          2 * ((∑ x ∈ D, (d0 x : ℝ)) - 2 * (∑ x ∈ U, (d0 x : ℝ))) := by
        simp only [w, v, sum_add_distrib, sum_sub_distrib]; ring
      apply sub_eq_zero.mp
      have hprod : ((∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x)) ^ 2 -
          ((∑ x ∈ D, v x) - 2 * (∑ x ∈ U, v x)) ^ 2 =
          (((∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x)) +
           ((∑ x ∈ D, v x) - 2 * (∑ x ∈ U, v x))) *
          (((∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x)) -
           ((∑ x ∈ D, v x) - 2 * (∑ x ∈ U, v x))) := by ring
      rw [hprod, hadd, hsub]
      rcases hCkill with hd0C | hmC
      · have h1 : (∑ x ∈ D, (d0 x : ℝ)) = 0 := by rw [← Int.cast_sum]; exact_mod_cast d0_sum
        have h2 : (∑ x ∈ U, (d0 x : ℝ)) = 0 := by rw [← Int.cast_sum]; exact_mod_cast hd0C
        rw [h1, h2]; ring
      · rw [← hmC]; ring
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hUO
      exact wit_old_sq hm86 hm177 i hi
  have heq88 := hinj w v hwp hvp hsq_all 88 (mem_range.mpr (by omega))
  dsimp only [w, v] at heq88
  rw [d0_88] at heq88
  norm_num at heq88

lemma posS_iff {C : Finset ℕ} (hC : C ∈ cutsS) :
    injS posS (insert C oldS) ↔ okPos C := by
  obtain ⟨hCpow, hCenc, _⟩ := mem_filter.mp hC
  obtain ⟨hCD, hCcard⟩ := mem_powersetCard.mp hCpow
  constructor
  · intro hinj
    by_contra hnok
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hCcard
    have haD : a ∈ D := hCD (by simp)
    have hbD : b ∈ D := hCD (by simp)
    have hAB := (enc_pair_iff haD hbD hab).mp hCenc
    by_cases hsum0 : (∑ x ∈ ({a, b} : Finset ℕ), d0 x) = 0
    · exact pos_wit m0_ge10 m0_86 m0_177 hCD (Or.inl hsum0) hinj
    · have hnotDisj86 : ¬ Disjoint ({a, b} : Finset ℕ) (R 86) :=
        fun hd => hnok ⟨hsum0, Or.inl hd⟩
      have hnotDisj177 : ¬ Disjoint ({a, b} : Finset ℕ) (R 177) :=
        fun hd => hnok ⟨hsum0, Or.inr (Or.inl hd)⟩
      have hne8892 : ({a, b} : Finset ℕ) ≠ {88, 92} :=
        fun he => hnok ⟨hsum0, Or.inr (Or.inr (Or.inl he))⟩
      have hne92111 : ({a, b} : Finset ℕ) ≠ {92, 111} :=
        fun he => hnok ⟨hsum0, Or.inr (Or.inr (Or.inr he))⟩
      by_cases h92 : (92 : ℕ) ∈ ({a, b} : Finset ℕ)
      · have hpair92 : ∃ y ∈ D, y ≠ 92 ∧ ({a, b} : Finset ℕ) = {92, y} ∧
            (maskA.testBit 92 = maskA.testBit y ∧ maskB.testBit 92 = maskB.testBit y) := by
          rcases mem_insert.mp h92 with ha92 | hb92
          · subst ha92; exact ⟨b, hbD, hab.symm, rfl, hAB⟩
          · have hb92' : 92 = b := mem_singleton.mp hb92
            subst hb92'
            exact ⟨a, haD, hab, pair_comm a 92, ⟨hAB.1.symm, hAB.2.symm⟩⟩
        obtain ⟨y, hyD, hy92, hEq92, hyAB⟩ := hpair92
        have hy88 : y ≠ 88 := fun h => hne8892 (by rw [hEq92, h, pair_comm])
        have hy111 : y ≠ 111 := fun h => hne92111 (by rw [hEq92, h])
        have hy_not5 : y ∉ ({49, 74, 129, 143, 163} : Finset ℕ) :=
          fun h5 => bad_92_enc y h5 hyAB
        have hy49 : y ≠ 49 := fun h => hy_not5 (by simp [h])
        have hy74 : y ≠ 74 := fun h => hy_not5 (by simp [h])
        have hy129 : y ≠ 129 := fun h => hy_not5 (by simp [h])
        have hy143 : y ≠ 143 := fun h => hy_not5 (by simp [h])
        have hy163 : y ≠ 163 := fun h => hy_not5 (by simp [h])
        rw [hEq92] at hinj hCD
        exact pos_wit (mb_ge10 y)
          (mb_86 hyD hy49 hy88 hy92)
          (mb_177 hyD hy49 hy88 hy92 hy74 hy111 hy129 hy143 hy163)
          hCD (Or.inr (mb_cut hyD hy49 hy88 hy92)) hinj
      · obtain ⟨u, huC, hu86⟩ := not_disjoint_iff.mp hnotDisj86
        obtain ⟨v, hvC, hv177⟩ := not_disjoint_iff.mp hnotDisj177
        have hu49_88 : u ∈ ({49, 88} : Finset ℕ) := by
          rw [R86_eq] at hu86
          simp only [mem_insert, mem_singleton] at hu86 ⊢
          rcases hu86 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h92 huC).elim
        have hv5 : v ∈ ({74, 111, 129, 143, 163} : Finset ℕ) := by
          rw [R177_eq] at hv177
          simp only [mem_insert, mem_singleton] at hv177 ⊢
          rcases hv177 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h92 hvC).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        have huv_ne : u ≠ v := by
          intro heq; subst heq
          simp only [mem_insert, mem_singleton] at hu49_88 hv5
          rcases hu49_88 with rfl | rfl <;> rcases hv5 with h | h | h | h | h <;> omega
        have hC_uv : ({a, b} : Finset ℕ) = {u, v} := by
          symm
          apply eq_of_subset_of_card_le
          · simp [insert_subset_iff, huC, hvC]
          · rw [card_pair hab, card_pair huv_ne]
        have huvAB : maskA.testBit u = maskA.testBit v ∧ maskB.testBit u = maskB.testBit v := by
          have h1 : a = u ∧ b = v ∨ a = v ∧ b = u := by
            have hu1 := huC; have hv1 := hvC
            simp only [mem_insert, mem_singleton] at hu1 hv1
            rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
            · exact (huv_ne rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (huv_ne rfl).elim
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hAB
          · exact ⟨hAB.1.symm, hAB.2.symm⟩
        obtain ⟨rfl, rfl⟩ := bad_cross_enc u hu49_88 v hv5 huvAB
        rw [hC_uv] at hinj hCD
        exact pos_wit m88111_ge10 m88111_86 m88111_177 hCD (Or.inr m88111_cut) hinj
  · intro hok w v hw hv hsq
    by_contra hne
    obtain ⟨_, hw49, _⟩ := ok_core hCD hCcard hok (goodS_of_posS hw) (goodS_of_posS hv) hne hsq
    have : 0 < w 49 := hw 49 (mem_range.mpr (by omega))
    linarith

lemma exc_not_goodS : ¬ injS goodS (insert ({88, 92} : Finset ℕ) oldS) := by
  intro hinj
  let w : ℕ → ℝ := fun x => mExc x + (d0 x : ℝ)
  let v : ℕ → ℝ := fun x => mExc x - (d0 x : ℝ)
  have hwg : goodS w := by
    refine ⟨fun x hx => ?_, ?_⟩
    · by_cases h49 : x = 49
      · subst h49; dsimp only [w, mExc]; rw [d0_49]; norm_num
      · have hab : |d0 x| ≤ 9 := d0_abs ⟨x, mem_range.mp hx⟩
        have habr : |(d0 x : ℝ)| ≤ 9 := by exact_mod_cast hab
        have hlo := (abs_le.mp habr).1
        have hm : 10 ≤ mExc x := by
          unfold mExc
          rw [ite_eq_right_iff.mpr (fun h => (h49 h).elim)]
          split <;> [norm_num; split <;> norm_num]
        dsimp only [w]; linarith
    · have h3sub : ({0, 1, 2} : Finset ℕ) ⊆ live w := by
        intro x hx
        simp only [live, mem_filter]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [w, mExc]; rw [d0_0]; norm_num
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [w, mExc]; rw [d0_1]; norm_num
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [w, mExc]; rw [d0_2]; norm_num
      exact (by decide : 3 ≤ ({0, 1, 2} : Finset ℕ).card).trans (card_le_card h3sub)
  have hvg : goodS v := by
    refine ⟨fun x hx => ?_, ?_⟩
    · by_cases h49 : x = 49
      · subst h49; dsimp only [v, mExc]; rw [d0_49]; norm_num
      · have hab : |d0 x| ≤ 9 := d0_abs ⟨x, mem_range.mp hx⟩
        have habr : |(d0 x : ℝ)| ≤ 9 := by exact_mod_cast hab
        have hhi := (abs_le.mp habr).2
        have hm : 10 ≤ mExc x := by
          unfold mExc
          rw [ite_eq_right_iff.mpr (fun h => (h49 h).elim)]
          split <;> [norm_num; split <;> norm_num]
        dsimp only [v]; linarith
    · have h3sub : ({0, 1, 2} : Finset ℕ) ⊆ live v := by
        intro x hx
        simp only [live, mem_filter]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [v, mExc]; rw [d0_0]; norm_num
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [v, mExc]; rw [d0_1]; norm_num
        · refine ⟨mem_range.mpr (by omega), ?_⟩; dsimp only [v, mExc]; rw [d0_2]; norm_num
      exact (by decide : 3 ≤ ({0, 1, 2} : Finset ℕ).card).trans (card_le_card h3sub)
  have hsq_all : ∀ U ∈ insert ({88, 92} : Finset ℕ) oldS, (linS U w) ^ 2 = (linS U v) ^ 2 := by
    intro U hU
    rcases mem_insert.mp hU with rfl | hUO
    · have hCsub : ({88, 92} : Finset ℕ) ⊆ D := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
      rw [linS, linS, lin_eq_score_gen _ hCsub, lin_eq_score_gen _ hCsub]
      have hadd : ((∑ x ∈ D, w x) - 2 * (∑ x ∈ ({88, 92} : Finset ℕ), w x)) +
          ((∑ x ∈ D, v x) - 2 * (∑ x ∈ ({88, 92} : Finset ℕ), v x)) = 0 := by
        have hm := mExc_88_92
        simp only [w, v, sum_add_distrib, sum_sub_distrib]
        linarith
      have hneg : ((∑ x ∈ D, w x) - 2 * (∑ x ∈ ({88, 92} : Finset ℕ), w x)) =
          -((∑ x ∈ D, v x) - 2 * (∑ x ∈ ({88, 92} : Finset ℕ), v x)) := by linarith
      rw [hneg]; ring
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hUO
      exact wit_old_sq mExc_86 mExc_177 i hi
  have heq88 := hinj w v hwg hvg hsq_all 88 (mem_range.mpr (by omega))
  dsimp only [w, v] at heq88
  rw [d0_88] at heq88
  norm_num at heq88

lemma goodS_iff {C : Finset ℕ} (hC : C ∈ cutsS) :
    injS goodS (insert C oldS) ↔ okPos C ∧ C ≠ {88, 92} := by
  obtain ⟨hCD, hCcard⟩ := mem_powersetCard.mp (mem_filter.mp hC).1
  constructor
  · intro hinj
    have hpos : injS posS (insert C oldS) :=
      fun w v hw hv hsq => hinj w v (goodS_of_posS hw) (goodS_of_posS hv) hsq
    refine ⟨(posS_iff hC).mp hpos, fun heq => by rw [heq] at hinj; exact exc_not_goodS hinj⟩
  · rintro ⟨hok, hne8892⟩ w v hw hv hsq
    by_contra hne
    exact hne8892 (ok_core hCD hCcard hok hw hv hne hsq).1

lemma exc_okPos : okPos {88, 92} := by
  refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
  rw [sum_pair (by omega : (88 : ℕ) ≠ 92), d0_88, d0_92]
  decide

set_option maxRecDepth 8192 in
lemma exc_mem_cutsS : ({88, 92} : Finset ℕ) ∈ cutsS := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair (by omega)⟩, ?_, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
  · exact (enc_pair_iff (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)).mpr (by decide +kernel)
  · intro hmem
    have h1 : oldPair 88 92 = true := (oldPair_iff (mem_range.mpr (by omega))).mpr hmem
    have h2 : oldPair 88 92 = false := by decide +kernel
    rw [h2] at h1; exact Bool.false_ne_true h1

set_option maxRecDepth 8192 in
lemma extraS_pos_card : (extraS posS).card = 1982 := by
  have himg : pairsOK.image (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ)) = extraS posS := by
    ext C
    simp only [mem_image, extraS, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      rw [pairsOK, mem_filter, mem_product] at hp
      obtain ⟨⟨haD, hbD⟩, hlt, hokC⟩ := hp
      have hab : a ≠ b := ne_of_lt hlt
      unfold cutOKPair at hokC
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hokC
      obtain ⟨⟨⟨hAeq, hBeq⟩, hnotOld⟩, hokP⟩ := hokC
      have hCcut : ({a, b} : Finset ℕ) ∈ cutsS := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hab⟩,
          (enc_pair_iff haD hbD hab).mpr ⟨hAeq, hBeq⟩, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro hmem
          have h1 := (oldPair_iff haD).mpr hmem
          rw [hnotOld] at h1; exact Bool.false_ne_true h1
      exact ⟨hCcut, (posS_iff hCcut).mpr ((okPosPair_iff hab).mp hokP)⟩
    · rintro ⟨hCcut, hinj⟩
      have hok := (posS_iff hCcut).mp hinj
      obtain ⟨hCpow, hCenc, hCnotOld⟩ := mem_filter.mp hCcut
      obtain ⟨hCD, hCcard⟩ := mem_powersetCard.mp hCpow
      obtain ⟨a0, b0, hab0, rfl⟩ := card_eq_two.mp hCcard
      let a := min a0 b0
      let b := max a0 b0
      have hlt : a < b := by
        dsimp only [a, b]
        rcases lt_or_gt_of_ne hab0 with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hpair_eq : ({a, b} : Finset ℕ) = {a0, b0} := by
        dsimp only [a, b]
        rcases le_total a0 b0 with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, pair_comm]
      have haD : a ∈ D := hCD (by rw [← hpair_eq]; simp)
      have hbD : b ∈ D := hCD (by rw [← hpair_eq]; simp)
      have hab : a ≠ b := ne_of_lt hlt
      rw [← hpair_eq] at hok hCenc hCnotOld
      have hAB := (enc_pair_iff haD hbD hab).mp hCenc
      have hnotOld : oldPair a b = false := by
        cases h : oldPair a b
        · rfl
        · exact (hCnotOld ((oldPair_iff haD).mp h)).elim
      have hokP : okPosPair a b = true := (okPosPair_iff hab).mpr hok
      refine ⟨(a, b), ?_, hpair_eq⟩
      rw [pairsOK, mem_filter, mem_product]
      refine ⟨⟨haD, hbD⟩, hlt, ?_⟩
      unfold cutOKPair
      simp [hAB.1, hAB.2, hnotOld, hokP]
  have hinjOn : Set.InjOn (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ)) (pairsOK : Set (ℕ × ℕ)) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rw [mem_coe, pairsOK, mem_filter] at h1 h2
    have hlt1 : a1 < b1 := h1.2.1
    have hlt2 : a2 < b2 := h2.2.1
    dsimp only at heq
    have ha1 : a1 ∈ ({a2, b2} : Finset ℕ) := by rw [← heq]; simp
    have hb1 : b1 ∈ ({a2, b2} : Finset ℕ) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> (try omega)
    rfl
  rw [← himg, card_image_of_injOn hinjOn]
  exact pairs_card_eq

lemma extraS_good_eq : extraS goodS = (extraS posS).erase {88, 92} := by
  ext C
  simp only [extraS, mem_erase, mem_filter]
  constructor
  · rintro ⟨hC, hg⟩
    obtain ⟨hok, hne⟩ := (goodS_iff hC).mp hg
    exact ⟨hne, hC, (posS_iff hC).mpr hok⟩
  · rintro ⟨hne, hC, hp⟩
    exact ⟨hC, (goodS_iff hC).mpr ⟨(posS_iff hC).mp hp, hne⟩⟩

lemma exc_mem_extraS_pos : ({88, 92} : Finset ℕ) ∈ extraS posS :=
  mem_filter.mpr ⟨exc_mem_cutsS, (posS_iff exc_mem_cutsS).mpr exc_okPos⟩

lemma exc_vanish_49 {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hne : ¬ eqDS w v)
    (hsq : ∀ C ∈ insert ({88, 92} : Finset ℕ) oldS, (linS C w) ^ 2 = (linS C v) ^ 2) :
    w 49 = 0 ∧ v 49 = 0 := by
  have hsub : ({88, 92} : Finset ℕ) ⊆ D := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
  exact (ok_core hsub (card_pair (by omega)) exc_okPos hw hv hne hsq).2

end

end OF02Frame

theorem Conjectures.TriangleLogSaving.Of02 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let extra := fun p => cuts.filter fun C => inj p (insert C old)
(extra pos).card = 1982 ∧ extra good = (extra pos).erase {88,92} ∧ {88,92} ∈ extra pos ∧
  ∀ w v, good w → good v → ¬ eqD w v →
    (∀ C ∈ insert ({88,92} : Finset ℕ) old, (lin C w)^2 = (lin C v)^2) →
      w 49 = 0 ∧ v 49 = 0) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' extra'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hpair8892 :
      (@insert ℕ (Finset ℕ) (@Finset.instInsert ℕ fun a b => Classical.propDecidable (a = b)) 88 {92}) =
      ({88, 92} : Finset ℕ) := by
    ext x
    rw [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_insert]
  have hins_eq : ∀ C,
      (@insert (Finset ℕ) (Finset (Finset ℕ))
        (@Finset.instInsert (Finset ℕ) fun a b => Classical.propDecidable (a = b)) C old') =
      insert C OF02Frame.oldS := by
    intro C
    ext U
    rw [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_insert, hold]
  have hinj_pos : ∀ C, inj' pos'
      (@insert (Finset ℕ) (Finset (Finset ℕ))
        (@Finset.instInsert (Finset ℕ) fun a b => Classical.propDecidable (a = b)) C old') ↔
      OF02Frame.injS OF02Frame.posS (insert C OF02Frame.oldS) := by
    intro C
    dsimp only [inj', OF02Frame.injS]
    rw [hins_eq C]
    constructor
    · intro h w v hw hv hsq
      exact h w v hw hv fun U hU => by rw [hlin, hlin]; exact hsq U hU
    · intro h w v hw hv hsq
      exact h w v hw hv fun U hU => by rw [← hlin, ← hlin]; exact hsq U hU
  have hinj_good : ∀ C, inj' good'
      (@insert (Finset ℕ) (Finset (Finset ℕ))
        (@Finset.instInsert (Finset ℕ) fun a b => Classical.propDecidable (a = b)) C old') ↔
      OF02Frame.injS OF02Frame.goodS (insert C OF02Frame.oldS) := by
    intro C
    dsimp only [inj', OF02Frame.injS]
    rw [hins_eq C]
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hgood_eq w).mpr hw) ((hgood_eq v).mpr hv) fun U hU => by
        rw [hlin, hlin]; exact hsq U hU
    · intro h w v hw hv hsq
      exact h w v ((hgood_eq w).mp hw) ((hgood_eq v).mp hv) fun U hU => by
        rw [← hlin, ← hlin]; exact hsq U hU
  have hmem_flt : ∀ (s : Finset (Finset ℕ)) (p : Finset ℕ → Prop) (d : DecidablePred p) (C : Finset ℕ),
      C ∈ @Finset.filter (Finset ℕ) p d s ↔ C ∈ s ∧ p C := fun s p d C => @Finset.mem_filter _ p d s C
  have hextra_pos : extra' pos' = OF02Frame.extraS OF02Frame.posS := by
    ext C
    dsimp only [extra', OF02Frame.extraS]
    rw [hmem_flt cuts', hmem_flt OF02Frame.cutsS, hcuts]
    exact and_congr Iff.rfl (hinj_pos C)
  have hextra_good : extra' good' = OF02Frame.extraS OF02Frame.goodS := by
    ext C
    dsimp only [extra', OF02Frame.extraS]
    rw [hmem_flt cuts', hmem_flt OF02Frame.cutsS, hcuts]
    exact and_congr Iff.rfl (hinj_good C)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hextra_pos]; exact OF02Frame.extraS_pos_card
  · rw [hextra_good, hextra_pos, hpair8892]
    ext C
    rw [@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)), ← Finset.mem_erase,
      OF02Frame.extraS_good_eq]
  · rw [hextra_pos, hpair8892]
    exact OF02Frame.exc_mem_extraS_pos
  · intro w v hw hv hne hsq
    rw [hpair8892, hins_eq] at hsq
    exact OF02Frame.exc_vanish_49 ((hgood_eq w).mp hw) ((hgood_eq v).mp hv) hne
      fun U hU => by rw [← hlin, ← hlin]; exact hsq U hU
