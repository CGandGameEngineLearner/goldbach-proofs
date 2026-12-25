import Mathlib
import Conjectures.TriangleLogSaving.Oc04.Base
import Conjectures.TriangleLogSaving.Oc04.Inverse
import Conjectures.TriangleLogSaving.Oc04.Coflip

namespace Oc04Proof
open Finset

lemma mkTriple_inj {a b : ℕ × ℕ × ℕ} (ha : a.1 < a.2.1 ∧ a.2.1 < a.2.2)
    (hb : b.1 < b.2.1 ∧ b.2.1 < b.2.2) (heq : mkTriple a = mkTriple b) : a = b := by
  have ha1 : a.1 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have ha2 : a.2.1 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have ha3 : a.2.2 ∈ mkTriple b := by rw [← heq]; simp [mkTriple]
  have hb1 : b.1 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  have hb2 : b.2.1 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  have hb3 : b.2.2 ∈ mkTriple a := by rw [heq]; simp [mkTriple]
  simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 ha3 hb1 hb2 hb3
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  dsimp only at ha hb ha1 ha2 ha3 hb1 hb2 hb3
  have e1 : a1 = b1 := by omega
  have e3 : a3 = b3 := by omega
  have e2 : a2 = b2 := by omega
  simp [e1, e2, e3]

lemma depTriples_ord : depTriples.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 175)) = true := by
  decide +kernel

-- Integer kernel direction dWit (x) = (L_{x,i} yi + L_{x,j} yj + L_{x,k} yk) * (12 / scaleL x)
def dWit (wit : DepWit) (x : ℕ) : ℤ :=
  (adjL x wit.i * wit.yi + adjL x wit.j * wit.yj + adjL x wit.k * wit.yk) * (12 / scaleL x)

lemma scaleL_mul_div12 {x : ℕ} (hx : x < 171) : scaleL x * (12 / scaleL x) = 12 := by
  have hdvd : scaleL x ∣ 12 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp scalesL_dvd12 x (List.mem_range.mpr hx))
  exact Int.mul_ediv_cancel' hdvd

lemma d_eq_smul_dWit {w v : ℕ → ℝ} (_hw : ∀ x ∈ D, 0 < w x) (_hv : ∀ x ∈ D, 0 < v x)
    (_hagree : ∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2)
    {wit : DepWit} (hwit : wit ∈ depWits)
    (hflip : (I.filter fun i => lin (row i) w ≠ lin (row i) v) = mkTriple (wit.i, wit.j, wit.k)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x < 171, 12 * (w x - v x) = c * (dWit wit x : ℝ) := by
  have hchk := List.all_eq_true.mp depWits_ok wit hwit
  unfold checkDepWit at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hij, hjk, hk⟩, haij⟩, haik⟩, hajk⟩, hyi⟩, hyj⟩, hyk⟩, hker⟩
  have hi : wit.i < 175 := by omega
  have hj : wit.j < 175 := by omega
  let d : ℕ → ℝ := fun x => w x - v x
  let y : ℕ → ℝ := fun t => lin (row t) d
  have hy_out : ∀ t ∈ I, t ≠ wit.i → t ≠ wit.j → t ≠ wit.k → y t = 0 := by
    intro t ht hti htj htk
    have hnot : t ∉ I.filter (fun r => lin (row r) w ≠ lin (row r) v) := by
      rw [hflip]; simp [mkTriple, hti, htj, htk]
    have heq : lin (row t) w = lin (row t) v := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
    change lin (row t) (fun x => w x - v x) = 0; rw [lin_sub, heq, sub_self]
  have hyi_ne : y wit.i ≠ 0 := by
    have hm : wit.i ∈ I.filter (fun r => lin (row r) w ≠ lin (row r) v) := by
      rw [hflip]; simp [mkTriple]
    intro h0; apply (Finset.mem_filter.mp hm).2
    change lin (row wit.i) (fun x => w x - v x) = 0 at h0; rw [lin_sub] at h0; linarith
  have hsum3 : ∀ r < 4, (Kval r wit.i : ℝ) * y wit.i + (Kval r wit.j : ℝ) * y wit.j +
      (Kval r wit.k : ℝ) * y wit.k = 0 := by
    intro r hr
    have hall := K_annihilate d hr
    let S : Finset ℕ := {wit.i, wit.j, wit.k}
    have hSsub : S ⊆ I := by
      intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsub : ∑ t ∈ S, (Kval r t : ℝ) * y t = ∑ t ∈ I, (Kval r t : ℝ) * y t := by
      refine Finset.sum_subset hSsub fun t htI htS => ?_
      have hti : t ≠ wit.i := fun h => htS (by simp [S, h])
      have htj : t ≠ wit.j := fun h => htS (by simp [S, h])
      have htk : t ≠ wit.k := fun h => htS (by simp [S, h])
      rw [hy_out t htI hti htj htk, mul_zero]
    rw [hall] at hsub
    have h12 : wit.i ≠ wit.j := by omega
    have h13 : wit.i ≠ wit.k := by omega
    have h23 : wit.j ≠ wit.k := by omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
      or_self, not_false_eq_true, Finset.sum_singleton] at hsub
    linarith
  have hyiR : (wit.yi : ℝ) ≠ 0 := by exact_mod_cast hyi
  let c : ℝ := y wit.i / (wit.yi : ℝ)
  have hc_ne : c ≠ 0 := div_ne_zero hyi_ne hyiR
  have hc_i : y wit.i = c * (wit.yi : ℝ) := by dsimp only [c]; field_simp
  obtain ⟨r0, r1, hr0, hr1, hdet⟩ := clique_indep2 hj hk hjk hajk
  have hz_eq : ∀ r < 4, (Kval r wit.j : ℝ) * (y wit.j - c * (wit.yj : ℝ)) +
      (Kval r wit.k : ℝ) * (y wit.k - c * (wit.yk : ℝ)) = 0 := by
    intro r hr
    have hk0 := hsum3 r hr
    have hkz : (Kval r wit.i : ℝ) * (wit.yi : ℝ) + (Kval r wit.j : ℝ) * (wit.yj : ℝ) +
        (Kval r wit.k : ℝ) * (wit.yk : ℝ) = 0 := by exact_mod_cast hker r hr
    rw [hc_i] at hk0
    linear_combination hk0 - c * hkz
  obtain ⟨hzj, hzk⟩ := lin_indep2 hdet (hz_eq r0 hr0) (hz_eq r1 hr1)
  have hc_j : y wit.j = c * (wit.yj : ℝ) := by linarith
  have hc_k : y wit.k = c * (wit.yk : ℝ) := by linarith
  refine ⟨c, hc_ne, fun x hx => ?_⟩
  have hLx := L_apply d hx
  let S : Finset ℕ := {wit.i, wit.j, wit.k}
  have hSsub : S ⊆ I := by
    intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsub : ∑ t ∈ S, (adjL x t : ℝ) * y t = ∑ t ∈ I, (adjL x t : ℝ) * y t := by
    refine Finset.sum_subset hSsub fun t htI htS => ?_
    have hti : t ≠ wit.i := fun h => htS (by simp [S, h])
    have htj : t ≠ wit.j := fun h => htS (by simp [S, h])
    have htk : t ≠ wit.k := fun h => htS (by simp [S, h])
    rw [hy_out t htI hti htj htk, mul_zero]
  rw [hLx] at hsub
  have h12 : wit.i ≠ wit.j := by omega
  have h13 : wit.i ≠ wit.k := by omega
  have h23 : wit.j ≠ wit.k := by omega
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
    or_self, not_false_eq_true, Finset.sum_singleton] at hsub
  rw [hc_i, hc_j, hc_k] at hsub
  have hmul12 : (scaleL x : ℝ) * ((12 / scaleL x : ℤ) : ℝ) = 12 := by
    exact_mod_cast scaleL_mul_div12 hx
  unfold dWit
  push_cast
  have hmul := congrArg (fun z : ℝ => z * ((12 / scaleL x : ℤ) : ℝ)) hsub.symm
  dsimp only [d] at hmul
  linear_combination hmul - (w x - v x) * hmul12

-- Conjunct 1: hidden.card = 4
def isHiddenB (w : DepWit) : Bool :=
  (List.range 48).all fun x => dWit w x == 0

set_option maxHeartbeats 120000000 in
lemma hiddenWits_len : (depWits.filter isHiddenB).length = 4 := by decide +kernel

def hiddenSet : Finset (Finset ℕ) :=
  ((depWits.filter isHiddenB).map fun w => mkTriple (w.i, w.j, w.k)).toFinset

lemma hiddenSet_card : hiddenSet.card = 4 := by
  unfold hiddenSet
  have hmap : ((depWits.filter isHiddenB).map fun w => mkTriple (w.i, w.j, w.k)) =
      ((depWits.filter isHiddenB).map fun w => (w.i, w.j, w.k)).map mkTriple := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hsub : List.Sublist ((depWits.filter isHiddenB).map fun w => (w.i, w.j, w.k)) depTriples :=
    (List.filter_sublist).map _
  have hnd_sub : ((depWits.filter isHiddenB).map fun w => (w.i, w.j, w.k)).Nodup :=
    depTriples_nodup.sublist hsub
  have hnd : (((depWits.filter isHiddenB).map fun w => (w.i, w.j, w.k)).map mkTriple).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_sub]
    intro a ha b hb heq
    have hoa := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord a (hsub.subset ha))
    have hob := decide_eq_true_eq.mp (List.all_eq_true.mp depTriples_ord b (hsub.subset hb))
    exact mkTriple_inj ⟨hoa.1, hoa.2.1⟩ ⟨hob.1, hob.2.1⟩ heq
  rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, hiddenWits_len]

lemma mem_hidden_iff (G : Finset ℕ) :
    (∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2) ∧ (¬ ∀ x ∈ D, w x = v x) ∧
      (I.filter fun i => lin (row i) w ≠ lin (row i) v) = G ∧
      (∀ x ∈ Finset.range 48, w x = v x)) ↔ G ∈ hiddenSet := by
  constructor
  · rintro ⟨w, v, hw, hv, hagree, hne, rfl, h48⟩
    have hmemF := mem_F_of_pair hw hv hagree hne
    obtain ⟨t, ht, hteq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemF)
    obtain ⟨wit, hwit, hwt⟩ := List.mem_map.mp ht
    rw [← hwt] at hteq
    obtain ⟨c, hc, hd⟩ := d_eq_smul_dWit hw hv hagree hwit hteq.symm
    have hhid : isHiddenB wit = true := by
      unfold isHiddenB
      rw [List.all_eq_true]
      intro x hx
      have hx48 : x < 48 := List.mem_range.mp hx
      have hwx := h48 x (Finset.mem_range.mpr hx48)
      have hdx := hd x (by omega)
      rw [hwx, sub_self, mul_zero] at hdx
      have hd0 : (dWit wit x : ℝ) = 0 := (mul_eq_zero.mp hdx.symm).resolve_left hc
      exact beq_iff_eq.mpr (by exact_mod_cast hd0)
    rw [← hteq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨wit, List.mem_filter.mpr ⟨hwit, hhid⟩, rfl⟩)
  · intro hG
    obtain ⟨wit, hwitf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
    obtain ⟨hwit, hhid⟩ := List.mem_filter.mp hwitf
    have hmemF : mkTriple (wit.i, wit.j, wit.k) ∈ F_set :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(wit.i, wit.j, wit.k),
        List.mem_map.mpr ⟨wit, hwit, rfl⟩, rfl⟩)
    obtain ⟨w, v, hw, hv, hagree, hne, hfl⟩ := pair_of_mem_F hmemF
    obtain ⟨c, _, hd⟩ := d_eq_smul_dWit hw hv hagree hwit hfl
    refine ⟨w, v, hw, hv, hagree, hne, hfl, fun x hx => ?_⟩
    have hx48 : x < 48 := Finset.mem_range.mp hx
    have hd0 : dWit wit x = 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp hhid x (List.mem_range.mpr hx48))
    have hdx := hd x (by omega)
    rw [hd0, Int.cast_zero, mul_zero] at hdx
    linarith

-- Conjunct 2: Even 2-point cuts characterizing works C
def Aset : Finset ℕ := {48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170}
def Bset : Finset ℕ := {91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170}

def regOf (x : ℕ) : ℕ :=
  if x < 48 then 0 else if x < 91 then 1 else if x < 134 then 2 else 3

lemma mem_Aset_ok : (List.range 171).all (fun x =>
    decide (x ∈ Aset ↔ regOf x = 1 ∨ regOf x = 3)) = true := by decide +kernel

lemma mem_Bset_ok : (List.range 171).all (fun x =>
    decide (x ∈ Bset ↔ regOf x = 2 ∨ regOf x = 3)) = true := by decide +kernel

lemma even_pair_inter_iff {a b : ℕ} (hab : a ≠ b) (S : Finset ℕ) :
    Even (({a, b} : Finset ℕ) ∩ S).card ↔ (a ∈ S ↔ b ∈ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have h : ({a, b} : Finset ℕ) ∩ S = {a, b} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [h, Finset.card_pair hab]; simp [ha, hb]
  · have h : ({a, b} : Finset ℕ) ∩ S = {a} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxS⟩ => by rcases hx with rfl | rfl; rfl; exact absurd hxS hb,
        fun hx => ⟨Or.inl hx, hx ▸ ha⟩⟩
    rw [h, Finset.card_singleton]; simp [ha, hb]
  · have h : ({a, b} : Finset ℕ) ∩ S = {b} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxS⟩ => by rcases hx with rfl | rfl; exact absurd hxS ha; rfl,
        fun hx => ⟨Or.inr hx, hx ▸ hb⟩⟩
    rw [h, Finset.card_singleton]; simp [ha, hb]
  · have h : ({a, b} : Finset ℕ) ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [h, Finset.card_empty]; simp [ha, hb]

lemma enc_pair_iff {a b : ℕ} (ha : a < 171) (hb : b < 171) (hab : a < b) :
    (Even (({a, b} : Finset ℕ) ∩ Aset).card ∧ Even (({a, b} : Finset ℕ) ∩ Bset).card) ↔
      regOf a = regOf b := by
  rw [even_pair_inter_iff (by omega), even_pair_inter_iff (by omega)]
  have haA := decide_eq_true_eq.mp (List.all_eq_true.mp mem_Aset_ok a (List.mem_range.mpr ha))
  have hbA := decide_eq_true_eq.mp (List.all_eq_true.mp mem_Aset_ok b (List.mem_range.mpr hb))
  have haB := decide_eq_true_eq.mp (List.all_eq_true.mp mem_Bset_ok a (List.mem_range.mpr ha))
  have hbB := decide_eq_true_eq.mp (List.all_eq_true.mp mem_Bset_ok b (List.mem_range.mpr hb))
  rw [haA, hbA, haB, hbB]
  have hra : regOf a < 4 := by unfold regOf; split_ifs <;> omega
  have hrb : regOf b < 4 := by unfold regOf; split_ifs <;> omega
  generalize regOf a = ra at *
  generalize regOf b = rb at *
  interval_cases ra <;> interval_cases rb <;> simp

-- Lockstep zero-getD evaluation of all 3600 even pairs x 79 triples
def dWitRow (x p : ℕ) (sc : ℤ) (w : DepWit) : ℤ :=
  let f := if x < 48 then unpack4 p else unpack8 p
  (f w.i * w.yi + f w.j * w.yj + f w.k * w.yk) * (12 / sc)

def buildPointCols : ℕ → List ℕ → List ℤ → List (ℕ × List ℤ)
  | x, p :: ps, sc :: scs => (x, depWits.map (dWitRow x p sc)) :: buildPointCols (x + 1) ps scs
  | _, _, _ => []

def pointCols : List (ℕ × List ℤ) := buildPointCols 0 packedL scalesL

def addLists : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a + b) :: addLists as bs
  | _, _ => []

def sumPointCols : List (ℕ × List ℤ) → List ℤ
  | [] => depWits.map fun _ => 0
  | (_, ds) :: rest => addLists ds (sumPointCols rest)

def dSums : List ℤ := sumPointCols pointCols
def witMasks : List (ℕ × ℕ × ℕ) := depWits.map fun w => (rmask w.i, rmask w.j, rmask w.k)
def tripleInfo : List (ℤ × ℕ × ℕ × ℕ) := dSums.zip witMasks

def checkTriplesLockstep (um : ℕ) : List (ℤ × ℕ × ℕ × ℕ) → List ℤ → List ℤ → Bool
  | (s, m1, m2, m3) :: ts, xa :: xas, xb :: xbs =>
    (s - 2 * (xa + xb) != 0) &&
    (um != m1 && um != m2 && um != m3) &&
    !(adjMask um m1 && adjMask um m2 && adjMask um m3) &&
    checkTriplesLockstep um ts xas xbs
  | _, _, _ => true

def countGoodAux (ts : List (ℤ × ℕ × ℕ × ℕ)) : List (ℕ × List ℤ) → ℕ
  | [] => 0
  | (a, da) :: rest =>
    let ra := regOf a
    let c := rest.foldl (fun acc (b, db) =>
      if regOf b == ra then
        if checkTriplesLockstep ((2 ^ a) ||| (2 ^ b)) ts da db then acc + 1 else acc
      else acc) 0
    c + countGoodAux ts rest

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma countGood_eq : countGoodAux tripleInfo pointCols = 446 := by decide +kernel

-- Connect lockstep computation to exact mathematical predicate goodForWit
def dWitSum (w : DepWit) : ℤ := ((List.range 171).map (dWit w)).sum

def goodForWit (a b : ℕ) (w : DepWit) : Bool :=
  let um := (2 ^ a) ||| (2 ^ b)
  let mi := rmask w.i; let mj := rmask w.j; let mk := rmask w.k
  (dWitSum w - 2 * (dWit w a + dWit w b) != 0) &&
  (um != mi && um != mj && um != mk) &&
  !(adjMask um mi && adjMask um mj && adjMask um mk)

lemma dWitRow_eq {x : ℕ} : dWitRow x (packedL.getD x 0) (scalesL.getD x 0) = fun w => dWit w x := by
  funext w
  unfold dWitRow dWit adjL scaleL
  rw [unpack_fn_eq]

lemma buildPointCols_eq : ∀ (base : ℕ) (ps : List ℕ) (scs : List ℤ),
    ps.length = scs.length →
    buildPointCols base ps scs = (List.range ps.length).map fun idx =>
      (base + idx, depWits.map (dWitRow (base + idx) (ps.getD idx 0) (scs.getD idx 0)))
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | base, p :: ps, sc :: scs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [buildPointCols, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.getD_cons_zero, Nat.add_zero]
    rw [buildPointCols_eq (base + 1) ps scs h]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    simp only [Function.comp, List.getD_cons_succ]
    have hadd : base + 1 + idx = base + (idx + 1) := by omega
    rw [hadd]

lemma pointCols_eq : pointCols = (List.range 171).map fun x => (x, depWits.map fun w => dWit w x) := by
  unfold pointCols
  rw [buildPointCols_eq 0 packedL scalesL (by rw [packedL_len, scalesL_len]), packedL_len]
  refine List.map_congr_left fun x _ => ?_
  simp only [Nat.zero_add, dWitRow_eq]

lemma addLists_map {α : Type*} (l : List α) (f g : α → ℤ) :
    addLists (l.map f) (l.map g) = l.map fun a => f a + g a := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, addLists, ih]

lemma sumPointCols_map (xs : List ℕ) :
    sumPointCols (xs.map fun x => (x, depWits.map fun w => dWit w x)) =
      depWits.map fun w => (xs.map fun x => dWit w x).sum := by
  induction xs with
  | nil => simp [sumPointCols]
  | cons x xs ih =>
    simp only [List.map_cons, sumPointCols, ih, addLists_map, List.sum_cons]

lemma dSums_eq : dSums = depWits.map dWitSum := by
  unfold dSums dWitSum
  rw [pointCols_eq, sumPointCols_map]

lemma checkTriplesLockstep_eq (a b : ℕ) :
    ∀ (ws : List DepWit),
      checkTriplesLockstep ((2 ^ a) ||| (2 ^ b))
        ((ws.map dWitSum).zip (ws.map fun w => (rmask w.i, rmask w.j, rmask w.k)))
        (ws.map fun w => dWit w a) (ws.map fun w => dWit w b) =
      ws.all (goodForWit a b)
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, List.zip_cons_cons, checkTriplesLockstep, List.all_cons, goodForWit]
    rw [checkTriplesLockstep_eq a b ws]

lemma foldl_count_eq {α : Type*} (p : α → Bool) : ∀ (l : List α) (acc : ℕ),
    l.foldl (fun n x => if p x then n + 1 else n) acc = acc + (l.filter p).length
  | [], acc => by simp
  | x :: l, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact foldl_count_eq p l acc
    · simp only [↓reduceIte, List.length_cons]
      rw [foldl_count_eq p l (acc + 1)]; omega

def pairsCount (p : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (rest.filter fun b => p a b).length + pairsCount p rest

lemma countGoodAux_eq : ∀ (xs : List ℕ),
    countGoodAux tripleInfo (xs.map fun x => (x, depWits.map fun w => dWit w x)) =
      pairsCount (fun a b => (regOf b == regOf a) && depWits.all (goodForWit a b)) xs
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, countGoodAux, pairsCount]
    rw [countGoodAux_eq xs]
    congr 1
    have hfold : ∀ (ys : List ℕ) (acc : ℕ),
        (ys.map fun x => (x, depWits.map fun w => dWit w x)).foldl
          (fun acc p => if regOf p.1 == regOf a then
            if checkTriplesLockstep ((2 ^ a) ||| (2 ^ p.1)) tripleInfo
              (depWits.map fun w => dWit w a) p.2 then acc + 1 else acc else acc) acc =
        acc + (ys.filter fun b => (regOf b == regOf a) && depWits.all (goodForWit a b)).length := by
      intro ys
      induction ys with
      | nil => intro acc; simp
      | cons b ys ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.filter_cons]
        have hchk : checkTriplesLockstep ((2 ^ a) ||| (2 ^ b)) tripleInfo
            (depWits.map fun w => dWit w a) (depWits.map fun w => dWit w b) =
            depWits.all (goodForWit a b) := by
          unfold tripleInfo witMasks; rw [dSums_eq]; exact checkTriplesLockstep_eq a b depWits
        rw [hchk]
        cases hr : (regOf b == regOf a) <;> cases hg : depWits.all (goodForWit a b) <;>
          simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        · exact ih acc
        · exact ih acc
        · exact ih acc
        · rw [ih (acc + 1)]; omega
    simpa using hfold xs 0

open scoped Classical in
lemma pairsCount_eq_card_finset (p : ℕ → ℕ → Bool) :
    ∀ (l : List ℕ), l.Pairwise (· < ·) →
      pairsCount p l = ((l.toFinset.powersetCard 2).filter fun C =>
        ∃ a b, a < b ∧ C = {a, b} ∧ p a b = true).card
  | [], _ => by
    simp only [pairsCount, List.toFinset_nil]
    symm; rw [Finset.card_eq_zero]; ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
    rintro ⟨⟨rfl, h2⟩, _⟩; simp at h2
  | a :: rest, hlt => by
    have hlt_a : ∀ b ∈ rest, a < b := (List.pairwise_cons.mp hlt).1
    have hlt_r : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hlt).2
    have hnodup_r : rest.Nodup := hlt_r.imp fun h => ne_of_lt h
    have ha_not : a ∉ rest.toFinset := by
      intro hm; exact Nat.lt_irrefl a (hlt_a a (List.mem_toFinset.mp hm))
    simp only [pairsCount, List.toFinset_cons]
    rw [pairsCount_eq_card_finset p rest hlt_r]
    let S1 : Finset (Finset ℕ) :=
      ((rest.filter (p a)).map fun b => ({a, b} : Finset ℕ)).toFinset
    let S2 : Finset (Finset ℕ) :=
      (rest.toFinset.powersetCard 2).filter fun C => ∃ x y, x < y ∧ C = {x, y} ∧ p x y = true
    have hS1_card : S1.card = (rest.filter (p a)).length := by
      unfold S1
      have hnd : ((rest.filter (p a)).map fun b => ({a, b} : Finset ℕ)).Nodup := by
        rw [List.nodup_map_iff_inj_on (hnodup_r.filter _)]
        intro x hx y hy heq
        have hax : a < x := hlt_a x (List.mem_filter.mp hx).1
        have hay : a < y := hlt_a y (List.mem_filter.mp hy).1
        have hxm : x ∈ ({a, y} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
        rcases hxm with rfl | rfl
        · omega
        · rfl
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC1)
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC2).1).1
      exact ha_not (hsub (by simp))
    have hunion : ((insert a rest.toFinset).powersetCard 2).filter
        (fun C => ∃ x y, x < y ∧ C = {x, y} ∧ p x y = true) = S1 ∪ S2 := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, S1, S2,
        List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨⟨hCsub, hCcard⟩, x, y, hxy, rfl, hpxy⟩
        have hx_in : x ∈ insert a rest.toFinset := hCsub (by simp)
        have hy_in : y ∈ insert a rest.toFinset := hCsub (by simp)
        simp only [Finset.mem_insert, List.mem_toFinset] at hx_in hy_in
        rcases hx_in with rfl | hxr
        · left
          rcases hy_in with rfl | hyr
          · omega
          · exact ⟨y, ⟨hyr, hpxy⟩, rfl⟩
        · right
          rcases hy_in with rfl | hyr
          · exfalso; have := hlt_a x hxr; omega
          · refine ⟨⟨?_, hCcard⟩, x, y, hxy, rfl, hpxy⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
      · rintro (⟨b, ⟨hbr, hpab⟩, rfl⟩ | ⟨⟨hCsub, hCcard⟩, x, y, hxy, rfl, hpxy⟩)
        · have hab : a < b := hlt_a b hbr
          refine ⟨⟨?_, Finset.card_pair (by omega)⟩, a, b, hab, rfl, hpab⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hbr)
        · refine ⟨⟨hCsub.trans (Finset.subset_insert _ _), hCcard⟩, x, y, hxy, rfl, hpxy⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1_card]

-- Flip-adjacency between a 2-point cut {a,b} and a row t
lemma flip_adj_cut {w v : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    {a b t : ℕ} (ha : a < 171) (hb : b < 171) (hab : a < b) (ht : t < 175)
    (hne_mask : ((2 ^ a) ||| (2 ^ b)) ≠ rmask t)
    (hfU : lin ({a, b} : Finset ℕ) w = -lin ({a, b} : Finset ℕ) v)
    (hft : lin (row t) w = -lin (row t) v) :
    adjMask ((2 ^ a) ||| (2 ^ b)) (rmask t) = true := by
  let u : ℕ → ℝ := fun x => w x + v x
  let U : Finset ℕ := {a, b}
  let um : ℕ := (2 ^ a) ||| (2 ^ b)
  have hu : ∀ x ∈ D, 0 < u x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hUsub : U ⊆ D := by
    intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have huU : lin U u = 0 := by rw [lin_add]; linarith
  have hut : lin (row t) u = 0 := by rw [lin_add]; linarith
  have hsU : 2 * ∑ x ∈ U, u x = ∑ x ∈ D, u x := by have := lin_eq_sub hUsub u; linarith
  have hst : 2 * ∑ x ∈ row t, u x = ∑ x ∈ D, u x := by have := lin_eq_sub (row_subset_D t) u; linarith
  have ht_um : ∀ x, um.testBit x = true ↔ x ∈ U := fun x => by
    simp only [um, U, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hU_ne : U ≠ row t := by
    intro heq; apply hne_mask
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 171
    · apply Bool.eq_iff_iff.mpr; rw [ht_um, testBit_rmask ht hx, heq]
    · have h1 : um.testBit x = false := Bool.eq_false_iff.mpr fun h => by
        have := (ht_um x).mp h; simp only [U, Finset.mem_insert, Finset.mem_singleton] at this; omega
      rw [h1, rmask_testBit_ge ht (by omega)]
  have hex_out : ∃ z ∈ D, z ∉ U ∧ z ∉ row t := by
    have hcard : (U ∪ row t).card < D.card := by
      have h1 : (U ∪ row t).card ≤ U.card + (row t).card := Finset.card_union_le _ _
      have h2 : U.card = 2 := Finset.card_pair (by omega)
      have h3 : (row t).card < 168 := row_card_lt_168 ht
      have h4 : D.card = 171 := Finset.card_range 171
      omega
    have hss : U ∪ row t ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset hUsub (row_subset_D t), fun he => by rw [he] at hcard; omega⟩
    obtain ⟨z, hzD, hznot⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_union, not_or] at hznot
    exact ⟨z, hzD, hznot.1, hznot.2⟩
  have hnot_disj : (um &&& rmask t) ≠ 0 := by
    intro h0
    have hdisj : Disjoint U (row t) := by
      rw [Finset.disjoint_left]; intro x hxU hxt
      have hx : x < 171 := Finset.mem_range.mp (hUsub hxU)
      have hb : (um &&& rmask t).testBit x = true := by
        rw [Nat.testBit_and, (ht_um x).mpr hxU, (testBit_rmask ht hx).mpr hxt]; rfl
      rw [h0] at hb; simp at hb
    obtain ⟨z, hzD, hzU, hzt⟩ := hex_out
    have hsub : insert z (U ∪ row t) ⊆ D := Finset.insert_subset_iff.mpr ⟨hzD, Finset.union_subset hUsub (row_subset_D t)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => le_of_lt (hu x hx)
    rw [Finset.sum_insert (by simp [hzU, hzt]), Finset.sum_union hdisj] at hle
    linarith [hu z hzD]
  have hnot_sub1 : (um &&& rmask t) ≠ um := by
    intro hsub_bit
    have hsub : U ⊆ row t := by
      intro x hxU
      have hx : x < 171 := Finset.mem_range.mp (hUsub hxU)
      have hb : (um &&& rmask t).testBit x = true := by rw [hsub_bit]; exact (ht_um x).mpr hxU
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (testBit_rmask ht hx).mp hb.2
    obtain ⟨z, hzt, hzU⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hU_ne⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzt, hsub⟩)
      fun x hx _ => le_of_lt (hu x (row_subset_D t hx))
    rw [Finset.sum_insert hzU] at hle; linarith [hu z (row_subset_D t hzt)]
  have hnot_sub2 : (um &&& rmask t) ≠ rmask t := by
    intro hsub_bit
    have hsub : row t ⊆ U := by
      intro x hxt
      have hx : x < 171 := Finset.mem_range.mp (row_subset_D t hxt)
      have hb : (um &&& rmask t).testBit x = true := by rw [hsub_bit]; exact (testBit_rmask ht hx).mpr hxt
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (ht_um x).mp hb.1
    obtain ⟨z, hzU, hzt⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hU_ne.symm⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzU, hsub⟩)
      fun x hx _ => le_of_lt (hu x (hUsub hx))
    rw [Finset.sum_insert hzt] at hle; linarith [hu z (hUsub hzU)]
  unfold adjMask; simp [um, hnot_disj, hnot_sub1, hnot_sub2]

lemma int_list_sum_cast (n : ℕ) (f : ℕ → ℤ) :
    (((List.range n).map f).sum : ℝ) = ∑ x ∈ Finset.range n, (f x : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Int.cast_add, ih, Finset.sum_range_succ]

lemma works_pair_iff {a b : ℕ} (ha : a < 171) (hb : b < 171) (hab : a < b) :
    (∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
      (∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2) → (¬ ∀ x ∈ D, w x = v x) →
      (lin ({a, b} : Finset ℕ) w) ^ 2 ≠ (lin ({a, b} : Finset ℕ) v) ^ 2) ↔
    depWits.all (goodForWit a b) = true := by
  have hUsub : ({a, b} : Finset ℕ) ⊆ D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  constructor
  · intro hworks
    rw [List.all_eq_true]
    intro wit hwit
    by_contra hbad
    have hchk := List.all_eq_true.mp depWits_ok wit hwit
    unfold checkDepWit at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hij, hjk, hk⟩, haij⟩, haik⟩, hajk⟩, hyi⟩, hyj⟩, hyk⟩, hker⟩
    have hi : wit.i < 175 := by omega
    have hj : wit.j < 175 := by omega
    by_cases hd0 : dWitSum wit - 2 * (dWit wit a + dWit wit b) = 0
    · have hmemF : mkTriple (wit.i, wit.j, wit.k) ∈ F_set :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(wit.i, wit.j, wit.k),
          List.mem_map.mpr ⟨wit, hwit, rfl⟩, rfl⟩)
      obtain ⟨w, v, hw, hv, hagree, hne, hfl⟩ := pair_of_mem_F hmemF
      obtain ⟨c, _, hdw⟩ := d_eq_smul_dWit hw hv hagree hwit hfl
      apply hworks w v hw hv hagree hne
      have hlin_diff : 12 * (lin ({a, b} : Finset ℕ) w - lin ({a, b} : Finset ℕ) v) = 0 := by
        rw [← lin_sub, lin_eq_sub hUsub, Finset.sum_pair (by omega : a ≠ b)]
        have hsum12 : 12 * ∑ x ∈ D, (w x - v x) = c * (dWitSum wit : ℝ) := by
          rw [Finset.mul_sum]
          have hcon : ∑ x ∈ D, 12 * (w x - v x) = ∑ x ∈ D, c * (dWit wit x : ℝ) :=
            Finset.sum_congr rfl fun x hx => hdw x (Finset.mem_range.mp hx)
          rw [hcon, ← Finset.mul_sum]
          refine congrArg (c * ·) ?_
          exact (int_list_sum_cast 171 (dWit wit)).symm
        have hda := hdw a ha
        have hdb := hdw b hb
        have hd0R : (dWitSum wit : ℝ) - 2 * ((dWit wit a : ℝ) + (dWit wit b : ℝ)) = 0 := by
          exact_mod_cast hd0
        linear_combination hsum12 - 2 * hda - 2 * hdb + c * hd0R
      have heq : lin ({a, b} : Finset ℕ) w = lin ({a, b} : Finset ℕ) v := by linarith
      rw [heq]
    · by_cases hm : ((2 ^ a) ||| (2 ^ b)) = rmask wit.i ∨ ((2 ^ a) ||| (2 ^ b)) = rmask wit.j ∨
          ((2 ^ a) ||| (2 ^ b)) = rmask wit.k
      · have hmemF : mkTriple (wit.i, wit.j, wit.k) ∈ F_set :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(wit.i, wit.j, wit.k),
            List.mem_map.mpr ⟨wit, hwit, rfl⟩, rfl⟩)
        obtain ⟨w, v, hw, hv, hagree, hne, _⟩ := pair_of_mem_F hmemF
        have hrow_eq : ∀ t < 175, ((2 ^ a) ||| (2 ^ b)) = rmask t → ({a, b} : Finset ℕ) = row t := by
          intro t ht hmeq
          ext x
          by_cases hx : x < 171
          · rw [← testBit_rmask ht hx, ← hmeq, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
            simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
          · have h1 : x ∉ ({a, b} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            have h2 : x ∉ row t := fun h => hx (Finset.mem_range.mp (row_subset_D t h))
            simp [h1, h2]
        apply hworks w v hw hv hagree hne
        rcases hm with hmi | hmj | hmk
        · rw [hrow_eq wit.i hi hmi]; exact hagree wit.i (Finset.mem_range.mpr hi)
        · rw [hrow_eq wit.j hj hmj]; exact hagree wit.j (Finset.mem_range.mpr hj)
        · rw [hrow_eq wit.k hk hmk]; exact hagree wit.k (Finset.mem_range.mpr hk)
      · push Not at hm
        have hadj3 : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.i) = true ∧
            adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.j) = true ∧
            adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.k) = true := by
          unfold goodForWit at hbad
          have h1 : (dWitSum wit - 2 * (dWit wit a + dWit wit b) != 0) = true := bne_iff_ne.mpr hd0
          have h2 : (((2 ^ a) ||| (2 ^ b)) != rmask wit.i) = true := bne_iff_ne.mpr hm.1
          have h3 : (((2 ^ a) ||| (2 ^ b)) != rmask wit.j) = true := bne_iff_ne.mpr hm.2.1
          have h4 : (((2 ^ a) ||| (2 ^ b)) != rmask wit.k) = true := bne_iff_ne.mpr hm.2.2
          simp only [h1, h2, h3, h4, Bool.true_and, Bool.and_true] at hbad
          cases hi' : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.i) <;>
            cases hj' : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.j) <;>
            cases hk' : adjMask ((2 ^ a) ||| (2 ^ b)) (rmask wit.k) <;> simp_all
        obtain ⟨u, hu_pos, huU, hui, huj, huk⟩ :=
          exists_pos_u_coflip ha hb hab hi hj hk hij hjk haij haik hajk hadj3.1 hadj3.2.1 hadj3.2.2
        let y : Fin 175 → ℝ := fun r =>
          if r.val = wit.i then (wit.yi : ℝ)
          else if r.val = wit.j then (wit.yj : ℝ)
          else if r.val = wit.k then (wit.yk : ℝ) else 0
        have hy_ker : ∀ r < 4, ∑ m : Fin 175, (Kval r m.val : ℝ) * y m = 0 := by
          intro r hr
          let S : Finset (Fin 175) := {⟨wit.i, hi⟩, ⟨wit.j, hj⟩, ⟨wit.k, hk⟩}
          have hsub : ∑ m : Fin 175, (Kval r m.val : ℝ) * y m = ∑ m ∈ S, (Kval r m.val : ℝ) * y m := by
            symm; refine Finset.sum_subset (Finset.subset_univ S) fun m _ hmS => ?_
            have hmi : m.val ≠ wit.i := fun h => hmS (by simp [S, Fin.ext_iff, h])
            have hmj : m.val ≠ wit.j := fun h => hmS (by simp [S, Fin.ext_iff, h])
            have hmk : m.val ≠ wit.k := fun h => hmS (by simp [S, Fin.ext_iff, h])
            simp [y, hmi, hmj, hmk]
          rw [hsub]
          have hij_ne : (⟨wit.i, hi⟩ : Fin 175) ≠ ⟨wit.j, hj⟩ := by simp [Fin.ext_iff]; omega
          have hik_ne : (⟨wit.i, hi⟩ : Fin 175) ≠ ⟨wit.k, hk⟩ := by simp [Fin.ext_iff]; omega
          have hjk_ne : (⟨wit.j, hj⟩ : Fin 175) ≠ ⟨wit.k, hk⟩ := by simp [Fin.ext_iff]; omega
          have hji_ne : wit.j ≠ wit.i := by omega
          have hki_ne : wit.k ≠ wit.i := by omega
          have hkj_ne : wit.k ≠ wit.j := by omega
          simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hij_ne, hik_ne,
            hjk_ne, or_self, not_false_eq_true, Finset.sum_singleton, y, ↓reduceIte, hji_ne, hki_ne, hkj_ne]
          have hkr : (Kval r wit.i : ℝ) * (wit.yi : ℝ) + (Kval r wit.j : ℝ) * (wit.yj : ℝ) +
              (Kval r wit.k : ℝ) * (wit.yk : ℝ) = 0 := by exact_mod_cast hker r hr
          linarith
        obtain ⟨d, hd⟩ := exists_d_of_kerK y hy_ker
        have hDne : D.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨xmin, hxminD, hxmin_le⟩ := Finset.exists_min_image D u hDne
        have humin : 0 < u xmin := hu_pos xmin hxminD
        obtain ⟨M_d, hMd_eq⟩ : ∃ M_d : ℝ, M_d = 1 + ∑ x ∈ D, |d x| := ⟨_, rfl⟩
        have hnn : 0 ≤ ∑ x ∈ D, |d x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hMd_pos : 0 < M_d := by linarith
        obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = u xmin / (2 * M_d) := ⟨_, rfl⟩
        have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos humin (by linarith)
        let w : ℕ → ℝ := fun x => u x + c * d x
        let v : ℕ → ℝ := fun x => u x - c * d x
        have hcd_lt : ∀ x ∈ D, |c * d x| < u x := by
          intro x hx
          have hdx_le : |d x| ≤ ∑ z ∈ D, |d z| := Finset.single_le_sum (fun z _ => abs_nonneg (d z)) hx
          have hdx_lt : |d x| < M_d := by linarith
          rw [abs_mul, abs_of_pos hc_pos]
          have h1 : c * |d x| < c * M_d := mul_lt_mul_of_pos_left hdx_lt hc_pos
          have h2 : c * M_d = u xmin / 2 := by
            rw [hc_eq]; have hMd_ne : M_d ≠ 0 := hMd_pos.ne'; field_simp [hMd_ne]
          have h3 : u xmin ≤ u x := hxmin_le x hx
          linarith
        have hw_pos : ∀ x ∈ D, 0 < w x := fun x hx => by
          have := (abs_lt.mp (hcd_lt x hx)).1; dsimp only [w]; linarith
        have hv_pos : ∀ x ∈ D, 0 < v x := fun x hx => by
          have := (abs_lt.mp (hcd_lt x hx)).2; dsimp only [v]; linarith
        have hagree : ∀ r ∈ I, (lin (row r) w) ^ 2 = (lin (row r) v) ^ 2 := by
          intro r hr
          have hr' : r < 175 := Finset.mem_range.mp hr
          dsimp only [w, v]; rw [lin_add, lin_sub, lin_smul, hd ⟨r, hr'⟩]
          dsimp only [y]
          by_cases h1 : r = wit.i
          · subst h1; simp only [↓reduceIte, hui]; ring
          · by_cases h2 : r = wit.j
            · subst h2; simp only [h1, ↓reduceIte, huj]; ring
            · by_cases h3 : r = wit.k
              · subst h3; simp only [h1, h2, ↓reduceIte, huk]; ring
              · simp only [h1, h2, h3, ↓reduceIte]; ring
        have hne_wv : ¬ ∀ x ∈ D, w x = v x := by
          intro heq
          have hli : lin (row wit.i) w = lin (row wit.i) v := by
            unfold lin; refine Finset.sum_congr rfl fun x hx => ?_; rw [heq x hx]
          dsimp only [w, v] at hli; rw [lin_add, lin_sub, lin_smul, hd ⟨wit.i, hi⟩] at hli
          simp only [y, ↓reduceIte, hui] at hli
          have hyiR : (wit.yi : ℝ) ≠ 0 := by exact_mod_cast hyi
          have hprod : c * (wit.yi : ℝ) ≠ 0 := mul_ne_zero hc_pos.ne' hyiR
          apply hprod; linarith
        apply hworks w v hw_pos hv_pos hagree hne_wv
        dsimp only [w, v]; rw [lin_add, lin_sub, lin_smul, huU]; ring
  · intro hall w v hw hv hagree hne hsq
    have hmemF := mem_F_of_pair hw hv hagree hne
    obtain ⟨t, ht, hteq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmemF)
    obtain ⟨wit, hwit, hwt⟩ := List.mem_map.mp ht
    rw [← hwt] at hteq
    have hgood := List.all_eq_true.mp hall wit hwit
    unfold goodForWit at hgood
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hgood
    rcases hgood with ⟨⟨hd_ne, ⟨⟨hmi, hmj⟩, hmk⟩⟩, hnot_adj⟩
    have hchk := List.all_eq_true.mp depWits_ok wit hwit
    unfold checkDepWit at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hi : wit.i < 175 := by omega
    have hj : wit.j < 175 := by omega
    have hk : wit.k < 175 := by omega
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hdiff | hflipU
    · obtain ⟨c, hc, hdw⟩ := d_eq_smul_dWit hw hv hagree hwit hteq.symm
      have hlin0 : 12 * (lin ({a, b} : Finset ℕ) w - lin ({a, b} : Finset ℕ) v) = 0 := by rw [hdiff]; ring
      rw [← lin_sub, lin_eq_sub hUsub, Finset.sum_pair (by omega : a ≠ b)] at hlin0
      have hsum12 : 12 * ∑ x ∈ D, (w x - v x) = c * (dWitSum wit : ℝ) := by
        rw [Finset.mul_sum]
        have hcon : ∑ x ∈ D, 12 * (w x - v x) = ∑ x ∈ D, c * (dWit wit x : ℝ) :=
          Finset.sum_congr rfl fun x hx => hdw x (Finset.mem_range.mp hx)
        rw [hcon, ← Finset.mul_sum]
        refine congrArg (c * ·) ?_
        exact (int_list_sum_cast 171 (dWit wit)).symm
      have hda := hdw a ha
      have hdb := hdw b hb
      have hprod : c * ((dWitSum wit : ℝ) - 2 * ((dWit wit a : ℝ) + (dWit wit b : ℝ))) = 0 := by
        linear_combination hlin0 - hsum12 + 2 * hda + 2 * hdb
      have h0 := (mul_eq_zero.mp hprod).resolve_left hc
      exact hd_ne (by exact_mod_cast h0)
    · have hfl_row : ∀ r ∈ mkTriple (wit.i, wit.j, wit.k), lin (row r) w = -lin (row r) v := by
        intro r hr
        have hmem : r ∈ I.filter (fun s => lin (row s) w ≠ lin (row s) v) := by rw [← hteq]; exact hr
        have hm := Finset.mem_filter.mp hmem
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hagree r hm.1) with heq | hneg
        · exact absurd heq hm.2
        · exact hneg
      have hai := flip_adj_cut hw hv ha hb hab hi hmi hflipU (hfl_row wit.i (by simp [mkTriple]))
      have haj := flip_adj_cut hw hv ha hb hab hj hmj hflipU (hfl_row wit.j (by simp [mkTriple]))
      have hak := flip_adj_cut hw hv ha hb hab hk hmk hflipU (hfl_row wit.k (by simp [mkTriple]))
      rw [hai, haj, hak] at hnot_adj
      simp at hnot_adj

open scoped Classical in
lemma conjunct2_card :
    ((D.powersetCard 2).filter fun C =>
      (Even (C ∩ Aset).card ∧ Even (C ∩ Bset).card) ∧
      (∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
        (∀ i ∈ I, (lin (row i) w) ^ 2 = (lin (row i) v) ^ 2) → (¬ ∀ x ∈ D, w x = v x) →
        (lin C w) ^ 2 ≠ (lin C v) ^ 2)).card = 446 := by
  let p : ℕ → ℕ → Bool := fun a b => (regOf b == regOf a) && depWits.all (goodForWit a b)
  have hcnt : pairsCount p (List.range 171) = 446 := by
    rw [← countGoodAux_eq, ← pointCols_eq, countGood_eq]
  have hrng_lt : (List.range 171).Pairwise (· < ·) := List.pairwise_lt_range
  have hrng_toFinset : (List.range 171).toFinset = D := by
    ext x; simp [D]
  rw [pairsCount_eq_card_finset p (List.range 171) hrng_lt, hrng_toFinset] at hcnt
  rw [← hcnt]
  refine congrArg Finset.card ?_
  ext C
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hCsub, hCcard⟩, henc, hworks⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hCcard
    have ha : a < 171 := Finset.mem_range.mp (hCsub (by simp))
    have hb : b < 171 := Finset.mem_range.mp (hCsub (by simp))
    refine ⟨⟨hCsub, hCcard⟩, ?_⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b, hlt, rfl, ?_⟩
      simp only [p, Bool.and_eq_true, beq_iff_eq]
      exact ⟨((enc_pair_iff ha hb hlt).mp henc).symm, (works_pair_iff ha hb hlt).mp hworks⟩
    · refine ⟨b, a, hgt, Finset.pair_comm a b, ?_⟩
      simp only [p, Bool.and_eq_true, beq_iff_eq]
      rw [Finset.pair_comm a b] at henc hworks
      exact ⟨((enc_pair_iff hb ha hgt).mp henc).symm, (works_pair_iff hb ha hgt).mp hworks⟩
  · rintro ⟨⟨hCsub, hCcard⟩, a, b, hlt, rfl, hp⟩
    have ha : a < 171 := Finset.mem_range.mp (hCsub (by simp))
    have hb : b < 171 := Finset.mem_range.mp (hCsub (by simp))
    simp only [p, Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨⟨hCsub, hCcard⟩, (enc_pair_iff ha hb hlt).mpr hp.1.symm, (works_pair_iff ha hb hlt).mpr hp.2⟩

lemma filter_card_eq_of_iff {α : Type*} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  refine congrArg Finset.card ?_
  ext x
  rw [@Finset.mem_filter α p dp s x, @Finset.mem_filter α q dq s x]
  exact ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).mp hp⟩, fun ⟨hx, hq⟩ => ⟨hx, (h x hx).mpr hq⟩⟩

lemma inter_card_eq {α : Type*} (d1 d2 : DecidableEq α) {s t1 t2 : Finset α} (h : t1 = t2) :
    (letI := d1; (s ∩ t1).card) = (letI := d2; (s ∩ t2).card) := by
  subst h
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_inter]

end Oc04Proof

theorem Conjectures.TriangleLogSaving.Oc04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 45959180122458850824264489642639112495715737178210841147084406045072186493789106686546492742633422984881043557048435199002130415590474513310817495718879228397179341638765565844842007521320988819034294274157274548125756202080943301157050122987050221063712221033842417996115456241362747141886783119991195445041236496491502294114003272072590257859703287965751943041055267777788594452711193534156636598899060331327174785777703616733142435624525322175525396462909545804293087869970245163714067802642415812460836710638467373455121978209163703050724838465964452258063032091005582442640692992739220050546915615887364825373011460717026901312078947911378449313023559840919551361153783153449737348165361751195365295305091843037193853639440420650145612656033768832596903615853328811878309781447637184187575446453403661695032526039738660662136023908763178521578868437825809662457144429530762603162346669240312360570613936652433238831803124563764671547882369918228349704153269466204622897102080247503902713815346729379523137400088801844827080636468153120859224679409711405488078487108213313107908861627332689872256542693232297176077911412070803489482528644514349315558670461681309441587268687159543377689334810682765862028394944452992181608902368175445026121549243190327654979877064609583053456491599295954815265419786427431474547926297624149052111236012578421472004490174467927783831068326499371712329332440965821627618017553173211991174176633058800493918323846523209435014809214273424901167695021473222550230877500285508563079140347285517750612756042547315271851443473586851860568155738399850239927241044534200025987825809623719166395703252221526639326814858337943440105899497653327312982005581682198356729417510411422766757505282114997604737949635970991030872934718081600577184069352153246889925202166994691160693194007869219980809546776618736046515821624703791065385912768212140869582529946343430965372913911771223189275744788422504348145432660419505936315571557467818258406205935519430986653080387933343819942141963889629329017302861243203922877155976877435000168047097269952039260248064573198370329591607547695509319004507759348287562174164353400851232406519185281468305621477064378342334360093527299624053180579734164868480093842383455684347506907700409831259414413119705002162950203650111899151449884088735797350338619629328011153086101448948202243411278281934321442814419701145087828709623079917639259842177764122430798109703527067314635131915300198831073575834290467735605000
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let agree := fun w v : ℕ → ℝ => ∀ i ∈ I, (lin (row i) w)^2 = (lin (row i) v)^2
let pair := fun w v => pos w ∧ pos v ∧ agree w v ∧ ¬ eqD w v
let flip := fun w v : ℕ → ℝ => I.filter fun i => lin (row i) w ≠ lin (row i) v
let A : Finset ℕ := {48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let works := fun C : Finset ℕ => ∀ w v, pair w v → (lin C w)^2 ≠ (lin C v)^2
let hidden := I.powerset.filter fun G => ∃ w v, pair w v ∧ flip w v = G ∧
  (∀ x ∈ Finset.range 48, w x = v x)
hidden.card = 4 ∧ ((D.powersetCard 2).filter fun C => enc C ∧ works C).card = 446)  := by
  extract_lets D I tape row lin eqD pos agree pair flip A B enc works hidden
  have htape : tape = Oc04Proof.tape := rfl
  have hrow : ∀ i, row i = Oc04Proof.row i := fun i => by
    ext x; simp [row, Oc04Proof.row, D, Oc04Proof.D, htape]
  have hlin : ∀ (U : Finset ℕ) (w : ℕ → ℝ), lin U w = Oc04Proof.lin U w := fun U w => by
    unfold lin Oc04Proof.lin D Oc04Proof.D
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  have hAeq : A = Oc04Proof.Aset := by
    ext x; dsimp only [A, Oc04Proof.Aset]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hBeq : B = Oc04Proof.Bset := by
    ext x; dsimp only [B, Oc04Proof.Bset]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · have hhid_eq : hidden = Oc04Proof.hiddenSet := by
      ext G
      simp only [hidden, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨_, w, v, ⟨hw, hv, hagree, hne⟩, rfl, h48⟩
        have hagree' : ∀ i ∈ Oc04Proof.I, (Oc04Proof.lin (Oc04Proof.row i) w) ^ 2 =
            (Oc04Proof.lin (Oc04Proof.row i) v) ^ 2 := fun i hi => by
          have h := hagree i hi; rwa [hlin, hlin, hrow] at h
        have hfl : flip w v = Oc04Proof.I.filter fun i =>
            Oc04Proof.lin (Oc04Proof.row i) w ≠ Oc04Proof.lin (Oc04Proof.row i) v := by
          ext i; simp only [flip, Finset.mem_filter, I, Oc04Proof.I, hlin, hrow]
        rw [hfl]
        exact (Oc04Proof.mem_hidden_iff _).mp ⟨w, v, hw, hv, hagree', hne, rfl, h48⟩
      · intro hG
        obtain ⟨w, v, hw, hv, hagree, hne, hfl, h48⟩ := (Oc04Proof.mem_hidden_iff G).mpr hG
        refine ⟨?_, w, v, ⟨hw, hv, fun i hi => ?_, hne⟩, ?_, h48⟩
        · rw [← hfl]; exact Finset.filter_subset _ _
        · rw [hlin, hlin, hrow]; exact hagree i hi
        · rw [← hfl]; ext i; simp only [flip, Finset.mem_filter, I, Oc04Proof.I, hlin, hrow]
    rw [hhid_eq]; exact Oc04Proof.hiddenSet_card
  · refine Eq.trans (Oc04Proof.filter_card_eq_of_iff (D.powersetCard 2) fun C _ => ?_) Oc04Proof.conjunct2_card
    dsimp only [enc, works, pair, pos, agree, eqD]
    have hDeq : D = Oc04Proof.D := rfl
    have hIeq : I = Oc04Proof.I := rfl
    rw [Oc04Proof.inter_card_eq _ instDecidableEqNat hAeq,
        Oc04Proof.inter_card_eq _ instDecidableEqNat hBeq]
    simp only [hDeq, hIeq, hlin, hrow]
    exact ⟨fun ⟨henc, hwk⟩ => ⟨henc, fun w v hw hv hag hne => hwk w v ⟨hw, hv, hag, hne⟩⟩,
      fun ⟨henc, hwk⟩ => ⟨henc, fun w v ⟨hw, hv, hag, hne⟩ => hwk w v hw hv hag hne⟩⟩
