import Conjectures.CenterManuscripts.GoelRationalQuotients.G32Periodic

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
abbrev Terms := List (ℚ × ℚ)
abbrev Input := Terms × Terms × List ℕ
def seq (l : Terms) (n : ℕ) := (l.map (fun p ↦ p.1 * p.2 ^ n)).sum
def valid (l : Terms) := ∀ p ∈ l, p.2 ≠ 0

def weight (p : ℚ × ℚ) := p.1.num.natAbs + p.1.den + p.2.num.natAbs + p.2.den
def mass (l : Terms) := l.length + (l.map weight).sum
def budget (x : Input) := mass x.1 + mass x.2.1 + x.2.2.sum
def splitCost (B : ℕ) := B + 3^(B+B)

variable {l g : Terms} {s : List ℕ} {B n r : ℕ}

theorem term_box (h : mass l ≤ B) {p : ℚ × ℚ} (hp : p ∈ l) :
    Box B p.1 ∧ Box B p.2 := by
  have e : weight p ≤ (l.map weight).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hp)
  have e' := e.trans ((Nat.le_add_left ..).trans h)
  unfold weight at e'
  unfold Box
  omega

theorem seq_as_sum (l : Terms) (n : ℕ) :
    seq l n = ∑ i : Fin l.length, (l.get i).1 * (l.get i).2 ^ n := by
  rw [seq,← List.sum_ofFn]
  conv => lhs; rw [← List.ofFn_get l]
  simp only [List.map_ofFn,Function.comp_def]

theorem parity (h : mass l ≤ B) (hl : valid l) (hr : r < 2) :
    Series (splitCost B) (fun m ↦ seq l (2*m+r)) := by
  let u (i : Fin l.length) := (l.get i).1
  let v (i : Fin l.length) := (l.get i).2
  have bx (i) : Box B (u i) ∧ Box B (v i) := term_box h (List.get_mem l i)
  refine ⟨Fin l.length,inferInstance,fun i ↦ u i * v i^r,fun i ↦ v i ^ 2,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_fin]
    exact (Nat.le_add_right ..).trans (h.trans (Nat.le_add_right ..))
  · intro i
    have bv : Box B (v i ^ r) := by
      interval_cases r
      · rw [pow_zero]; exact box_one (bx i).2.pos
      · rw [pow_one]; exact (bx i).2
    exact ((bx i).1.mul bv).mono (Nat.le_add_left ..)
  · intro i
    change Box _ (v i^2)
    rw [sq]
    exact ((bx i).2.mul (bx i).2).mono (Nat.le_add_left ..)
  · exact fun i ↦ sq_pos_of_ne_zero (hl _ (List.get_mem l i))
  · intro m
    refine (seq_as_sum l _).trans (sum_congr rfl (fun i _ ↦ ?_))
    simp only [u,v,pow_add,pow_mul]
    ring

def event (x : Input) (m : ℕ) := hit x.2.2 (seq x.1) (seq x.2.1) m
def cap (x : Input) := splitCost (budget x)
def horizon (x : Input) := 2 * cutoff (cap x)
def stride (x : Input) := 2 * period (cap x)

theorem stride_pos (x : Input) : 0 < stride x :=
  Nat.mul_pos (by decide) (Nat.factorial_pos _)

theorem event_step (hl : valid l) (hg : valid g)
    (hn : horizon (l,g,s) ≤ n) :
    event (l,g,s) n ↔ event (l,g,s) (n + stride (l,g,s)) := by
  let x : Input := (l,g,s)
  have h1 : mass l ≤ budget x := by simp [budget,x]; omega
  have h2 : mass g ≤ budget x := by simp [budget,x]; omega
  have h3 (p) (hp : p ∈ s) : p ≤ cap x := by
    have le := List.single_le_sum (fun i _ ↦ Nat.zero_le i) p hp
    exact le.trans ((Nat.le_add_left s.sum (mass l + mass g)).trans (Nat.le_add_right ..))
  have h4 : cutoff (cap x) ≤ n/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by rw [mul_comm]; exact hn)
  have hr := Nat.mod_lt n (by decide : 0 < 2)
  have he := quotient_step (parity h1 hl hr) (parity h2 hg hr) h3 h4
  have e : 2 * (n/2) + n % 2 = n := by omega
  have e' : 2 * (n/2 + period (cap x)) + n % 2 = n + stride x := by
    unfold stride; omega
  unfold hit at he
  change (seq g (2*(n/2)+n % 2) ≠ 0 ∧ GoodDen s (seq l (2*(n/2)+n % 2) / seq g (2*(n/2)+n % 2))) ↔
    (seq g (2*(n/2+period (cap x))+n % 2) ≠ 0 ∧ GoodDen s
      (seq l (2*(n/2+period (cap x))+n % 2) / seq g (2*(n/2+period (cap x))+n % 2))) at he
  rw [e,e'] at he
  exact he
end SparseRat
