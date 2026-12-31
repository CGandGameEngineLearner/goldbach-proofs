import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Geometry

namespace GW5
open Finset

def Pairs (W : Finset ℕ) :=
  ∀ x ∈ X, ∀ w ∈ W, ∃ y ∈ X, ∃ v ∈ W, w+v = x+y+c

def Ls (h : ℕ) : List ℕ :=
  (xs.map (fun x => x-8000049)).filter (fun i => decide (i ≤ h))

def Rs (h : ℕ) : List ℕ :=
  (xs.map (fun x => 10722819-x)).filter (fun i => decide (i ≤ h))

def pile : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, A => (A <<< d) ||| pile ds A

def fall : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, A => (A >>> d) ||| fall ds A

def peel (h : ℕ) (src dst : List ℕ) (A B : ℕ) : ℕ :=
  let mask : ℕ := (1 <<< (h+1))-1
  let miss := mask ^^^ (mask &&& (pile dst B))
  A ^^^ (A &&& (fall src miss))

def step (h A B : ℕ) : ℕ × ℕ :=
  let C := peel h (Rs h) (Ls h) A B
  (C, peel h (Ls h) (Rs h) B C)

def Covers (W : Finset ℕ) (lo hi h A B : ℕ) : Prop :=
  (∀ w ∈ W, w-lo ≤ h → A.testBit (w-lo) = true) ∧
  (∀ w ∈ W, hi-w ≤ h → B.testBit (hi-w) = true)

private theorem pile_bit {ds : List ℕ} {d A i : ℕ} (hd : d ∈ ds)
    (ha : A.testBit i = true) : (pile ds A).testBit (i+d) = true := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    rw [pile, Nat.testBit_or]
    rcases List.mem_cons.mp hd with he | he
    · subst e
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, ha,
        decide_eq_true (show i + d ≥ d by omega)] <;> rfl
    · simp [ih he]

private theorem fall_off {ds : List ℕ} {A i : ℕ}
    (ha : ∀ d ∈ ds, A.testBit (i+d) = false) :
    (fall ds A).testBit i = false := by
  induction ds with
  | nil => exact Nat.zero_testBit i
  | cons d ds ih =>
    rw [fall, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm d i,
      ha d List.mem_cons_self, ih (fun e he => ha e (List.mem_cons_of_mem d he))] <;> rfl

private theorem peel_keeps {h A B i : ℕ} {src dst : List ℕ}
    (ha : A.testBit i = true)
    (hw : ∀ d ∈ src, i+d ≤ h → ∃ e ∈ dst, ∃ j, i+d = j+e ∧ B.testBit j = true) :
    (peel h src dst A B).testBit i = true := by
  let mask : ℕ := (1 <<< (h+1))-1
  have hf : (fall src (mask ^^^ (mask &&& pile dst B))).testBit i = false := by
    apply fall_off
    intro d hd
    rw [Nat.testBit_xor, Nat.testBit_and]
    by_cases hs : i+d ≤ h
    · obtain ⟨e, he, j, hj, hb⟩ := hw d hd hs
      rw [hj, pile_bit he hb]
      cases mask.testBit (j+e) <;> rfl
    · have hm : mask.testBit (i+d) = false := by
        unfold mask
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false (by omega)
      rw [hm] <;> rfl
  change (A ^^^ (A &&& fall src (mask ^^^ (mask &&& pile dst B)))).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_and, ha, hf] <;> rfl

private lemma in_Ls {d h : ℕ} :
    d ∈ Ls h ↔ (∃ x ∈ X, x - 8000049 = d) ∧ d ≤ h := by
  simp only [Ls, X, List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq]

private lemma in_Rs {d h : ℕ} :
    d ∈ Rs h ↔ (∃ x ∈ X, 10722819 - x = d) ∧ d ≤ h := by
  simp only [Rs, X, List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq]

theorem step_covers {W : Finset ℕ} {lo hi h A B : ℕ} (hp : Pairs W)
    (hs : lo + hi = 23999068) (hb : W ⊆ Finset.Icc lo hi)
    (hc : Covers W lo hi h A B) :
    Covers W lo hi h (step h A B).1 (step h A B).2 := by
  have hleft : ∀ w ∈ W, w-lo ≤ h →
      (peel h (Rs h) (Ls h) A B).testBit (w-lo) = true := by
    intro w hw ht
    apply peel_keeps (hc.1 w hw ht)
    intro d hd hsum
    obtain ⟨⟨x, hx, he⟩, _⟩ := in_Rs.mp hd
    obtain ⟨y, hy, v, hv, hpair⟩ := hp x hx w hw
    have hw' := mem_Icc.mp (hb hw)
    have hv' := mem_Icc.mp (hb hv)
    have hx' := mem_Icc.mp (Xbounds hx)
    have hy' := mem_Icc.mp (Xbounds hy)
    unfold c at hpair
    have heq : w-lo+d = hi-v+(y-8000049) := by omega
    exact ⟨y-8000049, in_Ls.mpr ⟨⟨y, hy, rfl⟩, by omega⟩,
      hi-v, heq, hc.2 v hv (by omega)⟩
  refine ⟨hleft, ?_⟩
  intro w hw ht
  change (peel h (Ls h) (Rs h) B (peel h (Rs h) (Ls h) A B)).testBit (hi-w) = true
  apply peel_keeps (hc.2 w hw ht)
  intro d hd hsum
  obtain ⟨⟨x, hx, he⟩, _⟩ := in_Ls.mp hd
  obtain ⟨y, hy, v, hv, hpair⟩ := hp x hx w hw
  have hw' := mem_Icc.mp (hb hw)
  have hv' := mem_Icc.mp (hb hv)
  have hx' := mem_Icc.mp (Xbounds hx)
  have hy' := mem_Icc.mp (Xbounds hy)
  unfold c at hpair
  have heq : hi-w+d = v-lo+(10722819-y) := by omega
  exact ⟨10722819-y, in_Rs.mpr ⟨⟨y, hy, rfl⟩, by omega⟩,
    v-lo, heq, hleft v hv (by omega)⟩

end GW5
