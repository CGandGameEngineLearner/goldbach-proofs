import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
open scoped Classical

def bmFlip (a : ℕ) (b : Bool) : ℕ :=
  if b then a ^^^ (2 ^ 171 - 1) else a

def bmCell (a b c d : ℕ) (s t u v : Bool) : Bool :=
  ((2 ^ 171 - 1) &&& bmFlip a (!s) &&& bmFlip b (!t) &&&
    bmFlip c (!u) &&& bmFlip d (!v)) != 0

def bmCheck (a b c d : ℕ) : Bool :=
  bmCell a b c d true false false false &&
  bmCell a b c d false true false false &&
  bmCell a b c d false false true false &&
  bmCell a b c d false false false true &&
  bmCell a b c d true true true true

def chBal (a b c d t : ℕ) : Bool :=
  bmCheck (bmFlip a (t.testBit 0)) (bmFlip b (t.testBit 1))
    (bmFlip c (t.testBit 2)) (bmFlip d (t.testBit 3))

noncomputable def bmSign (a i : ℕ) : ℝ := if a.testBit i then -1 else 1

theorem bmBit {i a : ℕ} (hi : i < 171) (s : Bool)
    (h : (bmFlip a (!s)).testBit i = true) :
    bmSign a i = if s then -1 else 1 := by
  cases s
  · change (a ^^^ (2 ^ 171 - 1)).testBit i = true at h
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.xor_true] at h
    simp at h
    simp [bmSign, h]
  · change a.testBit i = true at h
    simp [bmSign, h]

theorem bmWitness {a b c d : ℕ} {s t u v : Bool}
    (h : bmCell a b c d s t u v = true) :
    ∃ i ∈ D, bmSign a i = (if s then -1 else 1) ∧
      bmSign b i = (if t then -1 else 1) ∧ bmSign c i = (if u then -1 else 1) ∧
      bmSign d i = (if v then -1 else 1) := by
  unfold bmCell at h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp h)
  simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨hi, ha⟩, hb⟩, hc⟩, hd⟩ := hi
  exact ⟨i, mem_range.mpr hi, bmBit hi s ha, bmBit hi t hb, bmBit hi u hc, bmBit hi v hd⟩

theorem bmLin {U : Finset ℕ} {i : ℕ} {s : Bool} {m : ℕ → ℝ}
    (e : ∀ x ∈ D, x ∈ U ↔ i.testBit x = true)
    (h : ∑ x ∈ D, bmSign (bmFlip i s) x * m x = 0) : lin U m = 0 := by
  cases s
  · unfold lin
    rw [← h]
    refine sum_congr rfl fun x hx => ?_
    simp [e x hx, bmSign, bmFlip, ite_mul]
  · have hh : lin U m = -(∑ x ∈ D, bmSign (bmFlip i true) x * m x) := by
      unfold lin
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x < 171 := mem_range.mp hx
      have ht : (bmFlip i true).testBit x = !(i.testBit x) := by
        change (i ^^^ (2 ^ 171 - 1)).testBit x = _
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hx', Bool.xor_true]
      cases hb : i.testBit x <;> simp [e x hx, hb, bmSign, ht]
    rw [hh, h, neg_zero]

noncomputable def bmWeight (i j k l n : ℕ) (u a b c d : ℝ) (x : ℕ) : ℝ :=
  2 + (if x = i then u + a else 0) + (if x = j then u + b else 0) +
    (if x = k then u + c else 0) + (if x = l then u + d else 0) +
    (if x = n then 2*u + a + b + c + d else 0)

theorem bmSum {i j k l n : ℕ} (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D)
    (hl : l ∈ D) (hn : n ∈ D) (u a b c d : ℝ) (f : ℕ → ℝ) :
    ∑ x ∈ D, f x * bmWeight i j k l n u a b c d x =
      (∑ x ∈ D, f x) * 2 + f i * (u + a) + f j * (u + b) + f k * (u + c) +
        f l * (u + d) + f n * (2*u + a + b + c + d) := by
  simp only [bmWeight, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    ite_eq_left hi, ite_eq_left hj, ite_eq_left hk, ite_eq_left hl, ite_eq_left hn, sum_mul]

theorem bmPos (i j k l n : ℕ) (a b c d : ℝ) (x : ℕ) :
    0 < bmWeight i j k l n (1 + |a| + |b| + |c| + |d|) a b c d x := by
  let u := 1 + |a| + |b| + |c| + |d|
  have ha := neg_le_abs a
  have hb := neg_le_abs b
  have hc := neg_le_abs c
  have hd := neg_le_abs d
  have ha' := abs_nonneg a
  have hb' := abs_nonneg b
  have hc' := abs_nonneg c
  have hd' := abs_nonneg d
  have h₁ : 0 ≤ u + a := by dsimp [u]; linarith
  have h₂ : 0 ≤ u + b := by dsimp [u]; linarith
  have h₃ : 0 ≤ u + c := by dsimp [u]; linarith
  have h₄ : 0 ≤ u + d := by dsimp [u]; linarith
  have h₅ : 0 ≤ 2*u + a + b + c + d := by dsimp [u]; linarith
  have nn {p : Prop} [Decidable p] {t : ℝ} (h : 0 ≤ t) : 0 ≤ if p then t else 0 := by
    split
    · exact h
    · exact le_rfl
  unfold bmWeight
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by norm_num) (nn h₁))
      (nn h₂)) (nn h₃))
    (nn h₄)) (nn h₅)

set_option maxHeartbeats 1600000 in
theorem bmBalanced {a b c d : ℕ} (h : bmCheck a b c d = true) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      (∑ x ∈ D, bmSign a x * m x) = 0 ∧ (∑ x ∈ D, bmSign b x * m x) = 0 ∧
      (∑ x ∈ D, bmSign c x * m x) = 0 ∧ (∑ x ∈ D, bmSign d x * m x) = 0 := by
  simp only [bmCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨i, hi, ai, bi, ci, di⟩ := bmWitness h₁
  obtain ⟨j, hj, aj, bj, cj, dj⟩ := bmWitness h₂
  obtain ⟨k, hk, ak, bk, ck, dk⟩ := bmWitness h₃
  obtain ⟨l, hl, al, bl, cl, dl⟩ := bmWitness h₄
  obtain ⟨n, hn, an, bn, cn, dn⟩ := bmWitness h₅
  let A := ∑ x ∈ D, bmSign a x
  let B := ∑ x ∈ D, bmSign b x
  let C := ∑ x ∈ D, bmSign c x
  let F := ∑ x ∈ D, bmSign d x
  let u := 1 + |A| + |B| + |C| + |F|
  refine ⟨bmWeight i j k l n u A B C F, fun x _ => bmPos i j k l n A B C F x,
    ?_, ?_, ?_, ?_⟩
  · rw [bmSum hi hj hk hl hn, ai, aj, ak, al, an]
    simp only [ite_true, ite_false, Bool.false_eq_true, A]
    ring
  · rw [bmSum hi hj hk hl hn, bi, bj, bk, bl, bn]
    simp only [ite_true, ite_false, Bool.false_eq_true, B]
    ring
  · rw [bmSum hi hj hk hl hn, ci, cj, ck, cl, cn]
    simp only [ite_true, ite_false, Bool.false_eq_true, C]
    ring
  · rw [bmSum hi hj hk hl hn, di, dj, dk, dl, dn]
    simp only [ite_true, ite_false, Bool.false_eq_true, F]
    ring

def chA (p : ℕ) := p / 16 / 65536
def chB (p : ℕ) := (p / 16 / 256) % 256
def chC (p : ℕ) := (p / 16) % 256
def chPatch (i x y z : ℕ) : ℕ :=
  (if i = 175 then 0 else code0 i) ||| 2^x ||| 2^y ||| 2^z

def chForm (a b c : ℕ) : Bool :=
  decide (a < b ∧ b < c ∧ c < 176 ∧ a ∉ G ∧ b ∉ G ∧ c ∉ G)

def chItem (d p : ℕ) : Bool :=
  chForm (chA p) (chB p) (chC p) &&
  chBal (code0 (chA p)) (code0 (chB p)) (code0 (chC p)) d p

def chRun (d : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, p :: l => decide (k ≤ p / 16) && chItem d p && chRun d (p / 16 + 1) l

def chargeOK (i x y z : ℕ) (l : List ℕ) : Bool :=
  chRun (chPatch i x y z) 0 l

def chQ (i p : ℕ) : Finset ℕ := {i, chA p, chB p, chC p}

theorem chFixed {f : ℕ → Finset ℕ} {a : ℕ} (ha : a ∉ G) :
    ∀ n ∈ D, n ∈ row f a ↔ (code0 a).testBit n = true := by
  intro n hn
  have hne : a ≠ 175 := by
    intro he
    exact ha (by simp [he, G])
  simp [row, src, ha, hne, r, hn]

theorem chPatched {f : ℕ → Finset ℕ} {i x y z : ℕ} (hi : i ∈ G)
    (hf : f i = {x,y,z}) :
    ∀ n ∈ D, n ∈ row f i ↔ (chPatch i x y z).testBit n = true := by
  intro n hn
  simp only [row, ite_eq_left hi, hf, mem_union, mem_insert, mem_singleton,
    chPatch, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  by_cases e : i = 175
  · simp [src, e, or_assoc] <;> grind
  · simp [src, r, hn, e, or_assoc] <;> grind

theorem chMember {f : ℕ → Finset ℕ} {i x y z p : ℕ} (hi : i ∈ G)
    (hf : f i = {x,y,z}) (h : chItem (chPatch i x y z) p = true) :
    chQ i p ∈ (quads (row f)).filter fun q => q ∩ G = {i} := by
  simp only [chItem, chForm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hab, hbc, hc, haG, hbG, hcG⟩, h⟩ := h
  have ha : i ≠ chA p := fun e => haG (e ▸ hi)
  have hb : i ≠ chB p := fun e => hbG (e ▸ hi)
  have hci : i ≠ chC p := fun e => hcG (e ▸ hi)
  have hac := lt_trans hab hbc
  have hiN : i < 176 := by
    have hGN : G ⊆ N := by decide +kernel
    exact mem_range.mp (hGN hi)
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    simp only [chQ, mem_insert, mem_singleton] at hj
    change j ∈ range 176
    rw [mem_range]
    omega
  · simp [chQ, ha, hb, hci, hab.ne, hbc.ne, hac.ne]
  · unfold chBal at h
    obtain ⟨m, hm, eu, ev, ew, ei⟩ := bmBalanced h
    refine ⟨m, hm, fun j hj => ?_⟩
    simp only [chQ, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact bmLin (chPatched hi hf) ei
    · exact bmLin (chFixed haG) eu
    · exact bmLin (chFixed hbG) ev
    · exact bmLin (chFixed hcG) ew
  · ext j
    simp only [chQ, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, hj⟩
      rcases h with he | rfl | rfl | rfl
      · exact he
      · exact (haG hj).elim
      · exact (hbG hj).elim
      · exact (hcG hj).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩

theorem chTriples {i a b c u v w : ℕ}
    (hab : a < b) (hbc : b < c) (huv : u < v) (hvw : v < w)
    (hia : i ≠ a) (hiu : i ≠ u) (hib : i ≠ b) (hiv : i ≠ v) (hic : i ≠ c)
    (h : ({i,a,b,c} : Finset ℕ) = {i,u,v,w}) :
    a = u ∧ b = v ∧ c = w := by
  have ha : a ∈ ({i,u,v,w} : Finset ℕ) := h ▸ (by simp : a ∈ ({i,a,b,c} : Finset ℕ))
  have hu : u ∈ ({i,a,b,c} : Finset ℕ) := h.symm ▸ (by simp : u ∈ ({i,u,v,w} : Finset ℕ))
  simp only [mem_insert, mem_singleton] at ha hu
  have e₁ : a = u := by omega
  have hb : b ∈ ({i,u,v,w} : Finset ℕ) := h ▸ (by simp : b ∈ ({i,a,b,c} : Finset ℕ))
  have hv : v ∈ ({i,a,b,c} : Finset ℕ) := h.symm ▸ (by simp : v ∈ ({i,u,v,w} : Finset ℕ))
  simp only [mem_insert, mem_singleton] at hb hv
  have e₂ : b = v := by omega
  have hc : c ∈ ({i,u,v,w} : Finset ℕ) := h ▸ (by simp : c ∈ ({i,a,b,c} : Finset ℕ))
  simp only [mem_insert, mem_singleton] at hc
  exact ⟨e₁,e₂, by omega⟩

theorem chKey {i d p q : ℕ} (hi : i ∈ G) (hp : chItem d p = true)
    (hq : chItem d q = true) (h : chQ i p = chQ i q) : p / 16 = q / 16 := by
  simp only [chItem, chForm, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨hab,hbc,_,ha,hb,hc⟩,_⟩ := hp
  obtain ⟨⟨huv,hvw,_,hu,hv,_⟩,_⟩ := hq
  have ne {x : ℕ} (hx : x ∉ G) : i ≠ x := fun e => hx (e ▸ hi)
  obtain ⟨h₁,h₂,h₃⟩ := chTriples hab hbc huv hvw (ne ha) (ne hu) (ne hb) (ne hv) (ne hc) h
  unfold chA at h₁
  unfold chB at h₂
  unfold chC at h₃
  omega

theorem chRun_ok {i d k : ℕ} {l : List ℕ} (hi : i ∈ G) (h : chRun d k l = true) :
    (l.map (chQ i)).Nodup ∧ ∀ p ∈ l, k ≤ p / 16 ∧ chItem d p = true := by
  induction l generalizing k with
  | nil => simp
  | cons p l ih =>
    simp only [chRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk,hp⟩,hr⟩ := h
    obtain ⟨hnd, hl⟩ := ih hr
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hx
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hx
      obtain ⟨hkq,hq'⟩ := hl q hq
      have heq := chKey hi hq' hp he
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hk,hp⟩
      · obtain ⟨hkq,hq'⟩ := hl q hq
        exact ⟨by omega,hq'⟩

theorem charge {f : ℕ → Finset ℕ} {i x y z : ℕ} {l : List ℕ}
    (hi : i ∈ G) (hf : f i = {x,y,z}) (h : chargeOK i x y z l = true) :
    l.length ≤ ((quads (row f)).filter fun q => q ∩ G = {i}).card := by
  unfold chargeOK at h
  obtain ⟨hnd,hl⟩ := chRun_ok hi h
  have hs : (l.map (chQ i)).toFinset ⊆ (quads (row f)).filter fun q => q ∩ G = {i} := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact chMember hi hf (hl p hp).2
  have hh := card_le_card hs
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hh
  exact hh

end J
