import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Relation
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space

/- Weave -/

namespace Reed
open Finset
namespace Weave

def ks := (List.range 175).filter (fun i => decide (28 ≤ i))
def ps := List.range 28
def gap (p : ℕ) := row 2 p \ ((K.filter fun i => own i = p).biUnion (row 2))

def remList (p : ℕ) : List ℕ :=
  let kids := ks.filter (fun i => own i == p)
  (spots 2 p).filter fun x => kids.all fun i => !(code 2 i).testBit x

def wid (p : ℕ) := ([[110,113],[107,121],[4],[45],[72,78],[13],[69,75],[34],[20],[8],[116,118],[145,149],[19],[36],[0],[38],[26],[30],[49,52],[134,136],[63,66],[41],[16],[98,101],[3],[23],[10],[57,60]] : List (List ℕ)).getD p []

def above (p : ℕ) : Bool :=
  decide (11 ≤ mark 2 p ∧ 1 ≤ (wid p).length ∧ (wid p).length ≤ 2) &&
  (remList p == wid p) &&
  (ps.all fun q => p == q ||
    (((spots 2 p).any fun x => !(code 2 q).testBit x) &&
      (wid p).all fun x => !((wid q).contains x)))

def below (i : ℕ) : Bool :=
  decide (own i < 28 ∧ 2 ≤ mark 2 i ∧ mark 2 i ≤ 7) &&
  (code 2 i &&& code 2 (own i) == code 2 i) &&
  (ks.all fun j => i == j || own i != own j || (code 2 i &&& code 2 j == 0)) &&
  ((mark 2 i == 2) || (ps.all fun p => (wid p).all fun x => !(code 2 i).testBit x))

def aTest (x : ℕ) : Bool := decide ((48 ≤ x ∧ x < 91) ∨ (134 ≤ x ∧ x < 171))
def bTest (x : ℕ) : Bool := decide (91 ≤ x ∧ x < 171)
def parity (i : ℕ) : Bool :=
  (spots 2 i).countP aTest % 2 == 0 && (spots 2 i).countP bTest % 2 == 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem parents : ps.all above = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem children : ks.all below = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem positions : (List.range 171).all (fun x =>
    ps.countP (fun p => (code 2 p).testBit x) == 3) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem evenRows : (List.range 175).all parity = true := by decide +kernel

theorem doubles : ps.countP (fun p => (wid p).length == 2) = 11 := by decide +kernel

end Weave
end Reed

/- Loom -/

namespace Reed
open Finset
namespace Weave

theorem inPs {p : ℕ} : p ∈ ps ↔ p ∈ P := by simp [ps, P]
theorem inKs {i : ℕ} : i ∈ ks ↔ i ∈ K := by simp [ks, K, and_comm]
theorem par {p : ℕ} (hp : p ∈ P) : p ∈ I :=
  mem_range.mpr (lt_trans (mem_range.mp hp) (show 28 < 175 by decide))
theorem kid {i : ℕ} (hi : i ∈ K) : i ∈ I := mem_range.mpr (mem_Ico.mp hi).2

theorem rowBit {x i : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    x ∈ row 2 i ↔ (code 2 i).testBit x = true := by
  rw [actual 2 (by decide) i hi, mem_cells, and_iff_right hx]

theorem spot {x i : ℕ} (hi : i ∈ I) : x ∈ spots 2 i ↔ x ∈ row 2 i := by
  rw [← List.mem_toFinset, (spot_ok 2 (by decide) i hi).2.1]

theorem count {l : List ℕ} (nd : l.Nodup) {s : Finset ℕ} (e : l.toFinset = s)
    (q : ℕ → Prop) [DecidablePred q] (f : ℕ → Bool)
    (hf : ∀ x ∈ s, q x ↔ f x = true) : (s.filter q).card = l.countP f := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter f)]
  congr 1
  ext x
  rw [mem_filter, List.mem_toFinset, List.mem_filter, ← List.mem_toFinset, e]
  exact and_congr_right (hf x)

theorem cover (x : ℕ) (hx : x ∈ D) : (P.filter fun p => x ∈ row 2 p).card = 3 := by
  have e : ps.toFinset = P := List.toFinset_range 28
  rw [count List.nodup_range e _ (fun p => (code 2 p).testBit x)
    (fun p hp => rowBit (par hp) hx)]
  exact beq_iff_eq.mp (List.all_eq_true.mp positions x (List.mem_range.mpr (mem_range.mp hx)))

theorem codeGap {p : ℕ} (hp : p ∈ P) : gap p = (remList p).toFinset := by
  ext x
  simp only [gap, mem_sdiff, mem_biUnion, mem_filter, List.mem_toFinset, remList,
    List.mem_filter, List.all_eq_true, inKs, beq_iff_eq, spot (par hp)]
  refine and_congr_right ?_
  intro hm
  have hx := (size_ok 2 (by decide) p (par hp)).1 hm
  constructor
  · intro h i k
    cases ht : (code 2 i).testBit x with
    | false => rfl
    | true => exact False.elim (h ⟨i,k,(rowBit (kid k.1) hx).mpr ht⟩)
  · rintro h ⟨i,k,r⟩
    have n := h i k
    simp [(rowBit (kid k.1) hx).mp r] at n

theorem large {p : ℕ} (hp : p ∈ P) :
    ((11 ≤ mark 2 p ∧ 1 ≤ (wid p).length ∧ (wid p).length ≤ 2) ∧
      remList p = wid p) ∧
    ∀ q ∈ P, p = q ∨ ((∃ x ∈ spots 2 p, (!(code 2 q).testBit x) = true) ∧
      ∀ x ∈ wid p, (!((wid q).contains x)) = true) := by
  have h := List.all_eq_true.mp parents p (inPs.mpr hp)
  simpa only [above, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, inPs] using h

theorem gapFacts {p : ℕ} (hp : p ∈ P) :
    gap p = (wid p).toFinset ∧ (gap p).card = (wid p).length := by
  have h := (large hp).1.2
  have nd : (remList p).Nodup := (spot_ok 2 (by decide) p (par hp)).1.filter _
  rw [codeGap hp, ← h]
  exact ⟨rfl,List.toFinset_card_of_nodup nd⟩

theorem noFour (W : Finset ℕ) (hw : W ∈ P.powersetCard 4) :
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (row 2 i) (row 2 j) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hw
  by_contra! h
  have cr : crossing (row 2) W := by
    intro i hi j hj ne
    refine ⟨not_disjoint_iff_nonempty_inter.mp (h i hi j hj ne), ?_⟩
    obtain ⟨x,hx,ht⟩ := (((large (hs hi)).2 j (hs hj)).resolve_left ne).1
    intro sub
    have r := sub ((spot (par (hs hi))).mp hx)
    have hxD := (size_ok 2 (by decide) j (par (hs hj))).1 r
    simp [(rowBit (par (hs hj)) hxD).mp r] at ht
  have le := narrow (by decide : 2 < 3) (fun _ h' => par (hs h')) cr
  omega

theorem gapsDisjoint (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (ne : p ≠ q) :
    Disjoint (gap p) (gap q) := by
  rw [(gapFacts hp).1, (gapFacts hq).1, disjoint_left]
  intro x hx hy
  have h := (((large hp).2 q hq).resolve_left ne).2 x (List.mem_toFinset.mp hx)
  simp [List.mem_toFinset.mp hy] at h

theorem gapCount : (P.filter fun p => (gap p).card = 2).card = 11 := by
  have e : ps.toFinset = P := List.toFinset_range 28
  rw [count List.nodup_range e _ (fun p => (wid p).length == 2)
    (fun p hp => by rw [(gapFacts hp).2, beq_iff_eq])]
  exact doubles

end Weave
end Reed

namespace Reed
open Finset
namespace Weave

theorem upperSizes (p : ℕ) (hp : p ∈ P) :
    11 ≤ (row 2 p).card ∧ (row 2 p).card ≤ 26 ∧
      1 ≤ (gap p).card ∧ (gap p).card ≤ 2 := by
  have h := (large hp).1.1
  have le := (size_ok 2 (by decide) p (par hp)).2
  rw [(spot_ok 2 (by decide) p (par hp)).2.2] at h
  rw [(gapFacts hp).2]
  exact ⟨h.1,le.trans (by decide),h.2⟩

theorem lower {i : ℕ} (hi : i ∈ K) :
    (((own i < 28 ∧ 2 ≤ mark 2 i ∧ mark 2 i ≤ 7) ∧
      code 2 i &&& code 2 (own i) = code 2 i) ∧
      ∀ j ∈ K, (i = j ∨ own i ≠ own j) ∨ code 2 i &&& code 2 j = 0) ∧
    (mark 2 i = 2 ∨ ∀ p ∈ P, ∀ x ∈ wid p, (!(code 2 i).testBit x) = true) := by
  have h := List.all_eq_true.mp children i (inKs.mpr hi)
  simpa only [below, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, Bool.or_eq_true, inPs, inKs] using h

theorem lowerSizes (i : ℕ) (hi : i ∈ K) :
    own i ∈ P ∧ row 2 i ⊆ row 2 (own i) ∧ 2 ≤ (row 2 i).card ∧ (row 2 i).card ≤ 7 := by
  obtain ⟨⟨lim,m⟩,e⟩ := (lower hi).1.1
  have hp : own i ∈ P := mem_range.mpr lim
  rw [(spot_ok 2 (by decide) i (kid hi)).2.2] at m
  refine ⟨hp,?_,m⟩
  rw [actual 2 (by decide) i (kid hi), actual 2 (by decide) (own i) (par hp)]
  exact ClusterD.subsetCode e

theorem siblings (i : ℕ) (hi : i ∈ K) (j : ℕ) (hj : j ∈ K)
    (ne : i ≠ j) (same : own i = own j) : Disjoint (row 2 i) (row 2 j) := by
  have eq := ((lower hi).1.2 j hj).resolve_left (not_or.mpr ⟨ne,not_not.mpr same⟩)
  rw [disjoint_left]
  intro x hi' hj'
  have hx := (size_ok 2 (by decide) i (kid hi)).1 hi'
  have h := congrArg (fun n : ℕ => n.testBit x) eq
  simp [Nat.testBit_and, (rowBit (kid hi) hx).mp hi', (rowBit (kid hj) hx).mp hj'] at h

theorem touches (i : ℕ) (hi : i ∈ K) (hit : ¬ Disjoint (row 2 i) (P.biUnion gap)) :
    (row 2 i).card = 2 := by
  rw [← (spot_ok 2 (by decide) i (kid hi)).2.2]
  refine (lower hi).2.resolve_right ?_
  intro h
  apply hit
  rw [disjoint_left]
  intro x hx hy
  rw [mem_biUnion] at hy
  obtain ⟨p,hp,hx'⟩ := hy
  rw [(gapFacts hp).1,List.mem_toFinset] at hx'
  have ht := h p hp x hx'
  have hxD := (size_ok 2 (by decide) i (kid hi)).1 hx
  simp [(rowBit (kid hi) hxD).mp hx] at ht

theorem valid (i : ℕ) (hi : i ∈ I) : enc (row 2 i) := by
  have h := List.all_eq_true.mp evenRows i (List.mem_range.mpr (mem_range.mp hi))
  simp only [parity, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨nd,eq,_⟩ := spot_ok 2 (by decide) i hi
  have a := count nd eq (fun x => x ∈ A) aTest
    (fun x _ => by simp only [aTest, A, mem_union, mem_Ico, decide_eq_true_eq])
  have b := count nd eq (fun x => x ∈ B) bTest
    (fun x _ => by simp only [bTest, B, mem_Ico, decide_eq_true_eq])
  rw [filter_mem_eq_inter] at a b
  rw [enc, Nat.even_iff, Nat.even_iff, a, b]
  exact h

theorem distinct : (I.image (row 2)).card = 175 := by
  have inj : Set.InjOn (row 2) I := by
    intro i hi j hj h
    by_contra ne
    exact data_diff 2 (by decide) i hi j hj ne h
  rw [card_image_of_injOn inj, I, card_range]

end Weave

theorem fixed_design : design (row 2) own := by
  exact ⟨fun i hi => (size_ok 2 (by decide) i hi).1, Weave.distinct, Weave.cover,
    Weave.noFour, Weave.upperSizes, Weave.gapCount, Weave.lowerSizes,
    Weave.siblings, Weave.touches, Weave.valid, Weave.gapsDisjoint⟩

end Reed
