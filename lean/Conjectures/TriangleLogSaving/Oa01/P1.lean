import Mathlib
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base
import Conjectures.TriangleLogSaving.Oa01.Data

open Finset

namespace WOa01


def D : Finset ℕ := range 171
def I : Finset ℕ := range 179
def modRowsL : List ℕ := [94, 95, 138, 140, 175, 176]
def modRows : Finset ℕ := {94, 95, 138, 140, 175, 176}
def Ifix : Finset ℕ := I \ modRows


def A : Finset ℕ := AL.toFinset
def B : Finset ℕ := BL.toFinset


def row0 (i : ℕ) : List ℕ := KAO.rowList i
def r0 (i : ℕ) : Finset ℕ := KAO.r i
def col0 (x : ℕ) : List ℕ := ((byteCols.getD x []).filter (· ≠ 0)).map (· - 1)
def colFix (x : ℕ) : List ℕ := (col0 x).filter (fun i => !modRowsL.contains i)

def H1 : Finset ℕ := H1L.toFinset
def H2 : Finset ℕ := H2L.toFinset
def H3 : Finset ℕ := H3L.toFinset

def sepL (U : List ℕ) (x y : ℕ) : Bool := U.contains x != U.contains y
def tri1B (U : List ℕ) : Bool := sepL U 19 103 && sepL U 21 106 && sepL U 22 110 && sepL U 46 112
def tri2B (U : List ℕ) : Bool := sepL U 24 150 && sepL U 52 134 && sepL U 93 111
def tri3B (U : List ℕ) : Bool := sepL U 7 89 && sepL U 7 108 && sepL U 34 128 && sepL U 42 169
def quad1B (U : List ℕ) : Bool := sepL U 19 46 && sepL U 21 22 && sepL U 106 110
def quad3B (U : List ℕ) : Bool := sepL U 141 169

def S1TriL : List (List ℕ) := S1L.filter tri1B
def S2TriL : List (List ℕ) := S2L.filter tri2B
def S3TriL : List (List ℕ) := S3L.filter tri3B
def S1QuadL : List (List ℕ) := S1L.filter quad1B
def S3QuadL : List (List ℕ) := S3L.filter quad3B
def S1TQL : List (List ℕ) := S1L.filter (fun U => tri1B U && quad1B U)
def S2TQL : List (List ℕ) := S2TriL
def S3TQL : List (List ℕ) := S3L.filter (fun U => tri3B U && quad3B U)

def toFinsetSet (L : List (List ℕ)) : Finset (Finset ℕ) := (L.map List.toFinset).toFinset
def S1F : Finset (Finset ℕ) := toFinsetSet S1L
def S2F : Finset (Finset ℕ) := toFinsetSet S2L
def S3F : Finset (Finset ℕ) := toFinsetSet S3L
def S1TriF : Finset (Finset ℕ) := toFinsetSet S1TriL
def S2TriF : Finset (Finset ℕ) := toFinsetSet S2TriL
def S3TriF : Finset (Finset ℕ) := toFinsetSet S3TriL
def S1QuadF : Finset (Finset ℕ) := toFinsetSet S1QuadL
def S3QuadF : Finset (Finset ℕ) := toFinsetSet S3QuadL
def S1TQF : Finset (Finset ℕ) := toFinsetSet S1TQL
def S2TQF : Finset (Finset ℕ) := toFinsetSet S2TQL
def S3TQF : Finset (Finset ℕ) := toFinsetSet S3TQL

/-! ### Part 1: Fast decoding of tape into r0 -/

def ofBytes : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * ofBytes bs

def ofChunks : List (List ℕ) → ℕ
  | [] => 0
  | c :: cs => ofBytes c + 2 ^ 48 * ofChunks cs

lemma ofBytes_lt (c : List ℕ) (hc : ∀ b ∈ c, b < 256) :
    ofBytes c < 2 ^ (8 * c.length) := by
  induction c with
  | nil => simp [ofBytes]
  | cons b bs ih =>
    have hb : b < 256 := hc b List.mem_cons_self
    have hbs : ofBytes bs < 2 ^ (8 * bs.length) :=
      ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    simp only [ofBytes, List.length_cons]
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    omega

lemma byte_ofBytes (c : List ℕ) (hc : ∀ b ∈ c, b < 256) (j : ℕ) :
    (ofBytes c / 2 ^ (8 * j)) % 256 = c.getD j 0 := by
  induction j generalizing c with
  | zero =>
    cases c with
    | nil => simp [ofBytes]
    | cons b bs =>
      have hb : b < 256 := hc b List.mem_cons_self
      simp [ofBytes]; omega
  | succ j ih =>
    cases c with
    | nil => simp [ofBytes]
    | cons b bs =>
      have hb : b < 256 := hc b List.mem_cons_self
      have hpow : 2 ^ (8 * (j + 1)) = 256 * 2 ^ (8 * j) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [ofBytes, hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (b + 256 * ofBytes bs) / 256 = ofBytes bs := by omega
      rw [hdiv, List.getD_cons_succ]
      exact ih bs (fun y hy => hc y (List.mem_cons_of_mem _ hy))

lemma chunk_ofChunks (cs : List (List ℕ))
    (hcs : ∀ c ∈ cs, c.length = 6 ∧ ∀ b ∈ c, b < 256) (x : ℕ) :
    (ofChunks cs / 2 ^ (48 * x)) % 2 ^ 48 = ofBytes (cs.getD x []) := by
  induction x generalizing cs with
  | zero =>
    cases cs with
    | nil => simp [ofChunks, ofBytes]
    | cons c rest =>
      have ⟨hlen, hb⟩ := hcs c List.mem_cons_self
      have hlt : ofBytes c < 2 ^ 48 := by have := ofBytes_lt c hb; rw [hlen] at this; exact this
      simp [ofChunks]; omega
  | succ x ih =>
    cases cs with
    | nil => simp [ofChunks, ofBytes]
    | cons c rest =>
      have ⟨hlen, hb⟩ := hcs c List.mem_cons_self
      have hlt : ofBytes c < 2 ^ 48 := by have := ofBytes_lt c hb; rw [hlen] at this; exact this
      have hpow : 2 ^ (48 * (x + 1)) = 2 ^ 48 * 2 ^ (48 * x) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [ofChunks, hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (ofBytes c + 2 ^ 48 * ofChunks rest) / 2 ^ 48 = ofChunks rest := by omega
      rw [hdiv, List.getD_cons_succ]
      exact ih rest (fun y hy => hcs y (List.mem_cons_of_mem _ hy))

lemma byte_of_chunk (n x j : ℕ) (hj : j < 6) :
    (n / 2 ^ (8 * (6 * x + j))) % 256 =
      ((n / 2 ^ (48 * x)) % 2 ^ 48 / 2 ^ (8 * j)) % 256 := by
  have h1 : 8 * (6 * x + j) = 48 * x + 8 * j := by omega
  rw [h1, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  set m := n / 2 ^ (48 * x)
  have h48 : 2 ^ 48 = 2 ^ (8 * j) * (256 * 2 ^ (40 - 8 * j)) := by
    have h48e : 48 = 8 * j + (8 + (40 - 8 * j)) := by omega
    conv_lhs => rw [h48e]
    rw [Nat.pow_add, Nat.pow_add]
  have hdecomp : m = m % 2 ^ 48 + 2 ^ (8 * j) * (256 * (2 ^ (40 - 8 * j) * (m / 2 ^ 48))) := by
    calc m = m % 2 ^ 48 + 2 ^ 48 * (m / 2 ^ 48) := (Nat.mod_add_div m (2 ^ 48)).symm
      _ = m % 2 ^ 48 + 2 ^ (8 * j) * (256 * (2 ^ (40 - 8 * j) * (m / 2 ^ 48))) := by
        rw [h48]; ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity)), Nat.add_mul_mod_self_left]

set_option maxHeartbeats 80000000 in
lemma tape_eq : tapeVal = ofChunks byteCols := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma byteCols_ok : byteCols.all (fun c => (c.length == 6) && c.all (· < 256)) = true := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma byteCols_len : ∀ x ∈ D, (byteCols.getD x []).length = 6 := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma row0_sub : ∀ i ∈ I, r0 i ⊆ D := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma index0_ok : ∀ x ∈ D, I.filter (fun i => x ∈ r0 i) = (col0 x).toFinset := by decide +kernel

lemma byteCols_spec : ∀ c ∈ byteCols, c.length = 6 ∧ ∀ b ∈ c, b < 256 := by
  intro c hc
  have h := List.all_eq_true.mp byteCols_ok c hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h

lemma tape_byte (x j : ℕ) (hj : j < 6) :
    (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = (byteCols.getD x []).getD j 0 := by
  rw [byte_of_chunk tapeVal x j hj, tape_eq, chunk_ofChunks byteCols byteCols_spec x]
  have hc : ∀ b ∈ byteCols.getD x [], b < 256 := by
    intro b hb
    by_cases hlt : x < byteCols.length
    · rw [List.getD_eq_getElem _ _ hlt] at hb
      exact (byteCols_spec _ (List.getElem_mem hlt)).2 b hb
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hb; cases hb
  exact byte_ofBytes _ hc j

lemma old_eq_r0 (i : ℕ) (hi : i ∈ I) :
    D.filter (fun x => ∃ j ∈ range 6, (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = i + 1) = r0 i := by
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨hx, j, hj, heq⟩
    have hj6 : j < 6 := mem_range.mp hj
    rw [tape_byte x j hj6] at heq
    have hmem : i + 1 ∈ byteCols.getD x [] := by
      have hlen : j < (byteCols.getD x []).length := by rw [byteCols_len x hx]; exact hj6
      rw [List.getD_eq_getElem _ _ hlen] at heq
      rw [← heq]; exact List.getElem_mem hlen
    have hcol : i ∈ col0 x := by
      unfold col0; rw [List.mem_map]
      exact ⟨i + 1, List.mem_filter.mpr ⟨hmem, by simp⟩, by omega⟩
    have hidx : i ∈ I.filter (fun k => x ∈ r0 k) := by
      rw [index0_ok x hx, List.mem_toFinset]; exact hcol
    exact (mem_filter.mp hidx).2
  · intro hxr
    have hx : x ∈ D := row0_sub i hi hxr
    refine ⟨hx, ?_⟩
    have hcol : i ∈ col0 x := by
      have hidx : i ∈ I.filter (fun k => x ∈ r0 k) := mem_filter.mpr ⟨hi, hxr⟩
      rw [index0_ok x hx, List.mem_toFinset] at hidx; exact hidx
    unfold col0 at hcol; rw [List.mem_map] at hcol
    obtain ⟨b, hb, hbi⟩ := hcol
    rw [List.mem_filter, decide_eq_true_eq] at hb
    have hb_eq : b = i + 1 := by omega
    rw [hb_eq] at hb
    obtain ⟨j, hjlen, hget⟩ := List.getElem_of_mem hb.1
    have hj6 : j < 6 := by rw [← byteCols_len x hx]; exact hjlen
    refine ⟨j, mem_range.mpr hj6, ?_⟩
    rw [tape_byte x j hj6, List.getD_eq_getElem _ _ hjlen, hget]

/-! ### Part 2: Split sets and cardinality via computable List.sublists -/

end WOa01
