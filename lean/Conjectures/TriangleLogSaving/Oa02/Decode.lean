import Conjectures.TriangleLogSaving.Oa02.Data

open Finset
namespace WOa02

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
def toFinsetSet (L : List (List ℕ)) : Finset (Finset ℕ) := (L.map List.toFinset).toFinset
def S1F : Finset (Finset ℕ) := toFinsetSet S1L
def S2F : Finset (Finset ℕ) := toFinsetSet S2L
def S3F : Finset (Finset ℕ) := toFinsetSet S3L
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

def tab (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i = 94 then z.1 else if i = 95 then H1 \ z.1 else
  if i = 138 then z.2.1 else if i = 140 then H2 \ z.2.1 else
  if i = 175 then z.2.2 else if i = 176 then H3 \ z.2.2 else r0 i

lemma tab_fix (z : Finset ℕ × Finset ℕ × Finset ℕ) {i : ℕ} (hi : i ∈ Ifix) :
    tab z i = r0 i := by
  have hm : i ∉ modRows := (mem_sdiff.mp hi).2
  simp only [modRows, mem_insert, mem_singleton, not_or] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
  simp [tab, h1, h2, h3, h4, h5, h6]
def lin (U : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ D, if x ∈ U then -w x else w x
def atU (U : Finset ℕ) (x : ℕ) : ℤ := if x ∈ U then -1 else 1
lemma lin_eval (U : Finset ℕ) (w : ℕ → ℝ) :
    lin U w = ∑ x ∈ D, (atU U x : ℝ) * w x := by
  apply sum_congr rfl; intro x _; by_cases hx : x ∈ U <;> simp [atU, hx]

lemma lin_pair_inv (H U1 V1 U2 V2 : Finset ℕ)
    (h1 : U1 ∪ V1 = H) (hd1 : Disjoint U1 V1)
    (h2 : U2 ∪ V2 = H) (hd2 : Disjoint U2 V2) (w : ℕ → ℝ) :
    lin U1 w + lin V1 w = lin U2 w + lin V2 w := by
  simp only [lin, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have half (U V : Finset ℕ) (hu : U ∪ V = H) (hd : Disjoint U V) :
      (if x ∈ U then -w x else w x) + (if x ∈ V then -w x else w x) =
        if x ∈ H then 0 else w x + w x := by
    by_cases hxH : x ∈ H
    · rw [if_pos hxH]
      have hor : x ∈ U ∨ x ∈ V := mem_union.mp (hu.symm ▸ hxH)
      by_cases hxU : x ∈ U
      · have hxV : x ∉ V := Finset.disjoint_left.mp hd hxU; simp [hxU, hxV]
      · have hxV : x ∈ V := hor.resolve_left hxU; simp [hxU, hxV]
    · rw [if_neg hxH]
      have hxU : x ∉ U := fun h => hxH (hu ▸ mem_union_left V h)
      have hxV : x ∉ V := fun h => hxH (hu ▸ mem_union_right U h)
      simp [hxU, hxV]
  rw [half U1 V1 h1 hd1, half U2 V2 h2 hd2]


end WOa02
