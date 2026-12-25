import Mathlib
/- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/353848 by Qwert-ly, Apache-2.0. Changed imports and names for version 4.36.0. -/
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/



/-!
# The Curling Number Conjecture

*Reference:* [arxiv/0912.2382](https://arxiv.org/abs/0912.2382)
**The Curling Number Conjecture**
by *Benjamin Chaffin and N. J. A. Sloane*
-/



namespace Arxiv.Curling0912

/--
The curling number

Let $S$ be a finite nonempty sequence of integers. By grouping adjacent terms, it is always possible
to write it as $S = X Y Y . . . Y = X Y^k$, where $X$ and $Y$ are sequences of integers and $Y$ is nonempty
($X$ is allowed to be the empty sequence $∅$). There may be several ways to do this: choose the one
that maximizes the value of $k$: this $k$ is the curling number of $S$, denoted by $k S$.
-/
noncomputable def k (S : List ℤ) : ℕ :=
  sSup {k : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧ S = X ++ (List.replicate k Y).flatten}


/-- A nonempty suffix repeated $r$ times uses at least $r$ entries. -/
theorem exponent_le_length {L X Y : List ℤ} {r : ℕ} (hY : Y ≠ [])
    (hL : L = X ++ (List.replicate r Y).flatten) : r ≤ L.length := by
  have hlen := congrArg List.length hL
  simp at hlen
  have hpos : 1 ≤ Y.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hY)
  have hmul := Nat.mul_le_mul_left r hpos
  simp only [Nat.mul_one] at hmul
  omega

/-- The admissible repetition counts in the definition of $k(L)$ are bounded. -/
theorem bddAbove_exponents (L : List ℤ) :
    BddAbove {r : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten} := by
  refine ⟨L.length, ?_⟩
  rintro r ⟨X, Y, hY, hL⟩
  exact exponent_le_length hY hL

/-- The curling number cannot exceed the length of the sequence, including the empty case. -/
theorem k_le_length (L : List ℤ) : k L ≤ L.length := by
  unfold k
  refine csSup_le ?_ ?_
  · exact ⟨0, L, [0], by simp, by simp⟩
  rintro r ⟨X, Y, hY, hL⟩
  exact exponent_le_length hY hL

/-- Every nonempty sequence has curling number at least $1$. -/
theorem one_le_k {L : List ℤ} (hL : L ≠ []) : 1 ≤ k L := by
  exact le_csSup (bddAbove_exponents L) ⟨[], L, hL, by simp⟩

/-- A nonempty sequence has a suffix repeated exactly its curling number of times. -/
theorem k_attained {L : List ℤ} (hL : L ≠ []) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ L = X ++ (List.replicate (k L) Y).flatten := by
  have hne : ({r : ℕ | ∃ X Y : List ℤ,
      Y ≠ [] ∧ L = X ++ (List.replicate r Y).flatten}).Nonempty :=
    ⟨1, [], L, hL, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_exponents L)


/--
One starts with any initial
sequence of integers $S₀$, and extends it by repeatedly appending the curling number of the current
sequence.
-/
noncomputable def S (S₀ : List ℤ) (n : ℕ) : List ℤ :=
  match n with
  | 0 => S₀
  | n + 1 => (S S₀ n) ++ [Int.ofNat (k (S S₀ n))]

/-- Each extension step appends exactly one integer. -/
theorem S_length (L : List ℤ) (n : ℕ) : (S L n).length = L.length + n := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp [S, ih, Nat.add_assoc]

/-- Extending a nonempty initial sequence preserves nonemptiness. -/
theorem S_ne_nil {L : List ℤ} (hL : L ≠ []) (n : ℕ) : S L n ≠ [] := by
  have hpos := List.length_pos_iff.mpr hL
  have hlen := S_length L n
  intro h
  simp only [h, List.length_nil] at hlen
  omega

/-- A one-term sequence has curling number $1$, regardless of the integer in it. -/
theorem k_singleton (a : ℤ) : k [a] = 1 := by
  have hle := k_le_length [a]
  have hge := one_le_k (by simp : [a] ≠ [])
  simp only [List.length_singleton] at hle
  omega

/-- The conjecture holds immediately for every one-term starting sequence. -/
theorem curling_number_conjecture_singleton (a : ℤ) : ∃ m, k (S [a] m) = 1 := by
  exact ⟨0, k_singleton a⟩


end Arxiv.Curling0912
-- Credit: @Qwert-ly

/-
The curling number conjecture via two recurrent markers

Assume that all outputs avoid one. A restart on a suffix gives either
a binary orbit or a cropped orbit with a recurrent maximum above three.
In either case the recurrent tail has two disjoint hard markers ending
in two. Here hard means that every square at a marker endpoint has
period at least the marker length. Maximize their combined length, then
take the longest recurrent rows between them in the two directions.

H1 treats an isolated marker. H2 treats repetition in both rows.
The coordinate descriptions at the end specify exactly which integer
sequences and endpoints the two questions concern.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3

namespace Restart
open Arxiv.Curling0912

-- Source: @para1lel, PR #222059, committed proof
-- proofs/Arxiv.0912.2382.curling_number_conjecture.R1.H2.R2.H1.lean
theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T := by
  set L := P ++ [c] ++ T with hL
  have hT : T ≠ [] := by
    intro h
    simp [h] at hlen
  have htail : T <:+ L := List.suffix_append _ _
  apply le_antisymm
  · by_cases htwo : 2 ≤ k L
    · obtain ⟨X, Y, hY, hrep⟩ := k_attained (htail.ne_nil hT)
      let R := (List.replicate (k L) Y).flatten
      have hR : R <:+ L := ⟨X, hrep.symm⟩
      have htotal : L.length = P.length + 1 + T.length := by
        rw [hL, List.length_append, List.length_append, List.length_singleton]
      have hlength := congrArg List.length hrep
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate_nat] at hlength
      have hsize : Y.length ≤ T.length := by
        have hcopies := Nat.mul_le_mul_right Y.length htwo
        omega
      have hlast : Y <:+ R := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k L ≠ 0 by omega)
        dsimp [R]
        rw [hr, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact List.suffix_append _ _
      have hyT : Y <:+ T := List.suffix_of_suffix_length_le (hlast.trans hR) htail hsize
      have hRc : c ∉ R := by
        intro h
        obtain ⟨Z, hZ, hcZ⟩ := List.mem_flatten.mp h
        have hZY := (List.mem_replicate.mp hZ).2
        exact hc (hyT.subset (hZY ▸ hcZ))
      have hRT : R <:+ T := by
        apply List.suffix_of_suffix_length_le hR htail
        by_contra! hlarge
        have hcut : c :: T <:+ L := by
          rw [hL, List.append_assoc]
          exact List.suffix_append P (c :: T)
        have hcutR : c :: T <:+ R :=
          List.suffix_of_suffix_length_le hcut hR (by simpa using hlarge)
        exact hRc (hcutR.subset (by simp))
      obtain ⟨W, hW⟩ := hRT
      exact le_csSup (bddAbove_exponents T) ⟨W, Y, hY, hW.symm⟩
    · have hone := one_le_k hT
      omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hT
    have hrepT : (List.replicate (k T) Y).flatten <:+ T := ⟨X, hrep.symm⟩
    obtain ⟨W, hW⟩ := hrepT.trans htail
    exact le_csSup (bddAbove_exponents L) ⟨W, Y, hY, hW.symm⟩
theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]
theorem split_last_bad (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, x = 2 ∨ x = 3) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (c ≠ 2 ∧ c ≠ 3) ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : a = 2 ∨ a = 3
    · have hW' : ¬ ∀ x ∈ W, x = 2 ∨ x = 3 := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩
theorem binary_restart (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3) :
    ∃ j T, T ≠ [] ∧ (∀ x ∈ T, x = 2 ∨ x = 3) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, x = 2 ∨ x = 3
  · exact ⟨N, S L N, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.Curling0912.S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, x = 2 ∨ x = 3) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact (ih.2 c hm).elim hc.1 hc.2
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.Curling0912.S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact ((inv m).2 c hm).elim hc.1 hc.2)).symm
def Binary : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ x ∈ L, x = 2 ∨ x = 3) → ∃ m, k (S L m) = 1
def TailBound : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ m, k (S L m) ≠ 1) →
    ∃ N : ℕ, ∀ m ≥ N, k (S L m) ≤ 3

theorem fromTail : Binary → TailBound →
    ∀ L : List ℤ, L ≠ [] → ∃ m, k (S L m) = 1 := by
  intro binary upper L hL
  by_contra! never
  obtain ⟨N, hN⟩ := upper L hL never
  have hb (n : ℕ) (hn : N ≤ n) :
      (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3 := by
    have hlow := one_le_k (S_ne_nil hL n)
    have hhigh := hN n hn
    have hne := never n
    omega
  obtain ⟨j, T, ht, hT, same⟩ := binary_restart L hL N hb
  obtain ⟨m, hm⟩ := binary T ht hT
  exact never (j + m) ((same m).symm.trans hm)
end Restart

section

/- Periods, repeated suffixes and minimal witnesses -/

abbrev Line := ℤ → ℤ
def Pat (x : Line) (a b p : ℤ) : Prop :=
  ∀ i, a ≤ i → i+p < b → x i = x (i+p)
def Cyc (x : Line) (p : ℤ) : Prop :=
  ∀ i, x i = x (i+p)
def MinCyc (x : Line) (p : ℤ) : Prop :=
  0 < p ∧ Cyc x p ∧ ∀ e, 0 < e → e < p → ¬ Cyc x e
def Same (x y : Line) (a b : ℤ) : Prop :=
  ∀ i, a ≤ i → i < b → x i = y i
def SqAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-2*p) t p
def CuAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-3*p) t p
variable {x y z : Line} {p q a b c d t : ℤ}
lemma Pat.sub (h : Pat x a b p) (ac : a ≤ c) (db : d ≤ b) : Pat x c d p :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.flip (h : Same x y a b) : Same y x a b :=
  fun i hi hj => (h i hi hj).symm
lemma Same.sub (h : Same x y a b) (ac : a ≤ c) (db : d ≤ b) : Same x y c d :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.move (h : Same x y a b) (pos : 0 < p) (k : Pat x a b p) :
    Pat y a b p := by
  intro i lo hi
  rw [← h i lo (by omega), ← h (i+p) (by omega) hi, k i lo hi]
lemma Cyc.onSeg (h : Cyc x p) (a b : ℤ) : Pat x a b p := fun i _ _ => h i
lemma Cyc.back (h : Cyc x p) (i : ℤ) : x i = x (i-p) := by
  have e := h (i-p)
  rw [show i-p+p = i by omega] at e
  exact e.symm
lemma Cyc.diff (h : Cyc x p) (g : Cyc x q) : Cyc x (p-q) := by
  intro i
  rw [← add_sub_assoc, ← g.back (i+p), ← h i]
lemma spread {R : ℤ → Prop} (pos : 0 < p)
    (step : ∀ i, R i ↔ R (i+p)) (first : ∀ i, a ≤ i → i < a+p → R i) :
    ∀ i, R i := by
  have both (n : ℕ) (i : ℤ) (lo : a-n ≤ i) (hi : i < a+p+n) : R i := by
    induction n generalizing i with
    | zero => exact first i (by omega) (by omega)
    | succ n ih =>
      by_cases l : i < a
      · exact (step i).mpr (ih (i+p) (by omega) (by omega))
      by_cases r : i < a+p
      · exact first i (by omega) r
      have e := (step (i-p)).mp (ih (i-p) (by omega) (by omega))
      rwa [show i-p+p = i by omega] at e
  intro i
  exact both ((a-i).toNat+(i-a).toNat) i (by omega) (by omega)
lemma Cyc.allShift (h : Cyc x p) (pos : 0 < p)
    (loc : ∀ i, a ≤ i → i < a+p → x i = x (i+q)) : Cyc x q := by
  refine spread (R:=fun i => x i = x (i+q)) pos ?_ loc
  intro i
  rw [show i+p+q = i+q+p by omega, ← h i, ← h (i+q)]
lemma Cyc.ofPat (h : Cyc x p) (pos : 0 < p) (loc : Pat x a b q)
    (len : a+p+q ≤ b) : Cyc x q :=
  h.allShift (a:=a) pos (fun i lo hi => loc i lo (by omega))
lemma Pat.extend (h : Pat x a b p) (pos : 0 < p) :
    ∃ y, Cyc y p ∧ Same x y a b := by
  let y : Line := fun i => x (a+(i-a) % p)
  have per : Cyc y p := by
    intro i
    dsimp only [y]
    rw [show i+p-a = i-a+p by omega, Int.add_emod_right]
  refine ⟨y,per,?_⟩
  have aux (n : ℕ) (i : ℤ) (lo : a ≤ i) (hi : i < b) (bd : i-a ≤ n) :
      x i = y i := by
    induction n generalizing i with
    | zero =>
      have e : i = a := by omega
      subst i
      simp [y]
    | succ n ih =>
      by_cases l : i < a+p
      · dsimp only [y]
        rw [Int.emod_eq_of_lt (by omega : 0 ≤ i-a) (by omega : i-a< p),
          show a+(i-a) = i by omega]
      have e := h (i-p) (by omega) (by omega)
      rw [show i-p+p = i by omega] at e
      exact e.symm.trans ((ih (i-p) (by omega) (by omega) (by omega)).trans
        (per.back i).symm)
  exact fun i lo hi => aux (i-a).toNat i lo hi (by omega)
def Short (x : Line) (t d : ℤ) : Prop :=
  SqAt x t d ∧ ∀ e, e < d → ¬ SqAt x t e
def LeastCu (x : Line) (t p : ℤ) : Prop :=
  CuAt x t p ∧ ∀ e, e < p → ¬ CuAt x t e
lemma MinCyc.forbid (h : MinCyc x p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False :=
  h.2.2 q small lt (h.2.1.ofPat h.1 seg len)
lemma MinCyc.forbidAbove (h : MinCyc x p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False := by
  have g := h.2.1.ofPat h.1 seg len
  exact h.2.2 (q-p) (by omega) (by omega) (g.diff h.2.1)
lemma LeastCu.root (h : LeastCu x t p) :
    ∃ y, MinCyc y p ∧ Same x y (t-3*p) t := by
  obtain ⟨y,per,same⟩ := h.1.2.extend h.1.1
  refine ⟨y,⟨h.1.1,per,?_⟩,same⟩
  intro e ep ed ey
  exact h.2 e ed ⟨ep,(same.flip.sub (by omega) le_rfl).move ep (ey.onSeg _ _)⟩
lemma LeastCu.forbid (h : LeastCu x t p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  exact pr.forbid small lt ((eq.sub lo hi).move small seg) len
lemma LeastCu.forbidAbove (h : LeastCu x t p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  have pos := h.1.1
  exact pr.forbidAbove lt sm ((eq.sub lo hi).move (by omega) seg) len
lemma CuAt.step (h : CuAt x t p) (e : x (t-p) = x t) : CuAt x (t+1) p := by
  refine ⟨h.1,?_⟩
  intro i lo hi
  by_cases lt : i+p< t
  · exact h.2 i (by omega) lt
  · rw [show i+p = t by omega,show i = t-p by omega]
    exact e
lemma CuAt.square (h : CuAt x t p) (lo : t-p ≤ a) (hi : a ≤ t) :
    SqAt x a p := ⟨h.1,h.2.sub (by omega) hi⟩
lemma Pat.unite (h : Pat x a b p) (k : Pat x c d p)
    (middle : c+p ≤ b) : Pat x a d p := by
  intro i lo hi
  by_cases l : i< c
  · exact h i lo (by omega)
  · exact k i (by omega) hi
def offset (x : Line) (a : ℤ) : Line := fun i => x (a+i)
lemma offset_pat : Pat (offset x t) a b p ↔ Pat x (t+a) (t+b) p := by
  constructor
  · intro h i lo hi
    have e := h (i-t) (by omega) (by omega)
    change x (t+(i-t)) = x (t+(i-t+p)) at e
    rwa [show t+(i-t) = i by omega,show t+(i-t+p) = i+p by omega] at e
  · intro h i lo hi
    change x (t+i) = x (t+(i+p))
    rw [← add_assoc]
    exact h (t+i) (by omega) (by omega)
lemma offset_cube : CuAt (offset x t) a p ↔ CuAt x (t+a) p := by
  unfold CuAt
  rw [offset_pat,show t+(a-3*p) = t+a-3*p by omega]
lemma offset_square : SqAt (offset x t) a p ↔ SqAt x (t+a) p := by
  unfold SqAt
  rw [offset_pat,show t+(a-2*p) = t+a-2*p by omega]
lemma offset_least : LeastCu (offset x t) a p ↔ LeastCu x (t+a) p := by
  simp only [LeastCu,offset_cube]
lemma MinCyc.firstMismatch {Q : ℤ} (h : MinCyc x Q)
    (dp : 0< d) (lt : d< Q) (t : ℤ) :
    ∃ j : ℤ, 0≤ j ∧ x (t+j) ≠ x (t+j+d) ∧ Pat x t (t+j+d) d := by
  classical
  have ex : ∃ n : ℕ, x (t+n) ≠ x (t+n+d) := by
    by_contra! all
    apply h.2.2 d dp lt
    apply h.2.1.allShift (a:=t) h.1
    intro i lo _
    have e := all (i-t).toNat
    rwa [show t+((i-t).toNat:ℤ) = i by omega] at e
  refine ⟨Nat.find ex,by omega,Nat.find_spec ex,?_⟩
  intro i lo hi
  have n : ¬ (x (t+(i-t).toNat) ≠ x (t+(i-t).toNat+d)) :=
    Nat.find_min ex (by omega)
  rw [show t+((i-t).toNat:ℤ) = i by omega] at n
  exact not_not.mp n
end

section
section Rules
variable {x y z : Line} {t i j a b c d e k l s h r p q B M Q : ℤ}
def Tail (x y : Line) (i j h : ℤ) : Prop :=
  ∀ u, -h ≤ u → u < 0 → x (i+u) = y (j+u)
lemma Tail.flip (u : Tail x y i j h) : Tail y x j i h :=
  fun v lo hi => (u v lo hi).symm
lemma Tail.sub (u : Tail x y i j h) (le : l ≤ h) : Tail x y i j l :=
  fun v lo hi => u v (by omega) hi
lemma Tail.trans (u : Tail x y i j h) (v : Tail y z j k h) : Tail x z i k h :=
  fun n lo hi => (u n lo hi).trans (v n lo hi)
lemma Tail.refl (x : Line) (i h : ℤ) : Tail x x i i h := fun _ _ _ => rfl
lemma Same.tail (u : Same x y a b) (lo : a+h ≤ i) (hi : i ≤ b) :
    Tail x y i i h := fun v l r' => u _ (by omega) (by omega)
lemma Pat.tail (u : Pat x a b p) (lo : a+h ≤ i) (hi : i+p ≤ b) :
    Tail x x i (i+p) h := by
  intro v l r'
  rw [show i+p+v = i+v+p by omega]
  exact u _ (by omega) (by omega)
lemma Tail.pat (u : Tail x y i j h) (pos : 0 < p)
    (w : Pat x (i-l) i p) (le : l ≤ h) : Pat y (j-l) j p := by
  intro v lo hi
  have left := u (v-j) (by omega) (by omega)
  have right := u (v-j+p) (by omega) (by omega)
  rw [show j+(v-j) = v by omega] at left
  rw [show j+(v-j+p) = v+p by omega, ← add_assoc] at right
  rw [← left,← right]
  exact w _ (by omega) (by omega)
lemma Tail.cube (u : Tail x y i j h) (w : CuAt x i p) (le : 3*p ≤ h) :
    CuAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma Tail.sq (u : Tail x y i j h) (w : SqAt x i p) (le : 2*p ≤ h) :
    SqAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma SqAt.tail (w : SqAt x t p) : Tail x x (t-p) t p := by
  have u := w.2.tail (i:=t-p) (h:=p) (by omega) (by omega)
  rwa [show t-p+p = t by omega] at u
def Power (x : Line) (t r p : ℤ) : Prop := 0 < p ∧ Pat x (t-r*p) t p
lemma Power.cube (w : Power x t r p) (hr : 3 ≤ r) : CuAt x t p := by
  have e := mul_le_mul_of_nonneg_right hr w.1.le
  exact ⟨w.1,w.2.sub (by omega) le_rfl⟩

structure LocalRule (x : Line) (t B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
  lower : ∀ r p, 4 ≤ r → r*p ≤ B → Power x t r p → r ≤ x t
lemma LocalRule.copy (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (high : 4 ≤ x i) : x i ≤ y j := by
  obtain ⟨p,w,le⟩ := u.high high
  exact v.lower _ _ high le ⟨w.1,tail.pat w.1 w.2 le⟩
lemma LocalRule.mismatch (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (ne : x i ≠ y j) :
    (x i = 3 ∧ y j = 2) ∨ (x i = 2 ∧ y j = 3) := by
  have lo := u.bounds.1
  have hi := v.bounds.1
  have a := u.copy v tail
  have b' := v.copy u tail.flip
  omega

structure Rule (x : Line) (t Q B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  force : ∀ r p, 3 ≤ r → p < Q → Power x t r p → r ≤ x t
  mark : x t = 3 → ∃ p, p < Q ∧ CuAt x t p
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
def Window (x : Line) (i B M : ℤ) : Prop :=
  ∀ z : ℤ, 2 ≤ z → z ≤ M → ∃ j, i-B ≤ j ∧ j < i ∧ x j = z

structure Circle (x : Line) (Q B M : ℤ) : Prop where
  prim : MinCyc x Q
  bp : 0 < B
  bq : B < Q
  top : 2 ≤ M
  law : ∀ i, Rule x i Q B M
  windows : ∀ i, Window x i B M
lemma Rule.small (u : Rule x i Q B M) (bq : B < Q) : LocalRule x i B M := by
  refine ⟨u.bounds,u.high,?_⟩
  intro r p hr le w
  have pos := w.1
  have := mul_le_mul_of_nonneg_right hr pos.le
  exact u.force r p (by omega) (by omega) w
lemma Circle.localRule (g : Circle x Q B M) (i : ℤ) : LocalRule x i B M :=
  (g.law i).small g.bq
lemma Circle.force (g : Circle x Q B M) (lt : p < Q) (w : CuAt x i p) : 3 ≤ x i :=
  (g.law i).force 3 p le_rfl lt w
lemma Circle.ban (g : Circle x Q B M) (lt : p < Q) (low : x i = 2)
    (w : CuAt x i p) : False := by have := g.force lt w; omega
lemma Circle.two (g : Circle x Q B M) (a : ℤ) :
    ∃ i, a ≤ i ∧ i < a+B ∧ x i = 2 := by
  obtain ⟨i,lo,hi,e⟩ := g.windows (a+B) 2 le_rfl g.top
  exact ⟨i,by omega,hi,e⟩
lemma Circle.gap (g : Circle x Q B M) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) : b-a ≤ 3*p+B := by
  obtain ⟨i,lo,hi,two⟩ := g.two (a+3*p)
  by_contra! bad
  exact g.ban lt two ⟨pos,w.sub (by omega) (by omega)⟩
lemma leastCube (w : CuAt x i p) : ∃ r, r ≤ p ∧ LeastCu x i r := by
  classical
  have e : ∃ n : ℕ, CuAt x i n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : CuAt x i r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
lemma Circle.least (g : Circle x Q B M) (three : x i = 3) :
    ∃ p, p < Q ∧ LeastCu x i p := by
  obtain ⟨p,lt,w⟩ := (g.law i).mark three
  obtain ⟨r,le,v⟩ := leastCube w
  exact ⟨r,by omega,v⟩
lemma Circle.cubeSmall (g : Circle x Q B M) (lt : p < Q) (w : CuAt x t p) :
    2*p < Q := by
  by_contra! bad
  exact g.prim.forbid w.1 lt w.2 (by omega)
lemma MinCyc.fit (pr : MinCyc y p) (_pos : 3 ≤ r) (lt : d < p)
    (w : Power y i r d) : r*d < 2*p := by
  by_contra! bad
  exact pr.forbid w.1 lt w.2 (by omega)
lemma Cyc.shiftTail (per : Cyc x p) (i h : ℤ) : Tail x x i (i+p) h := by
  intro u _ _
  rw [show i+p+u = i+u+p by omega]
  exact per _
lemma Cyc.stepRule (per : Cyc x p) (i : ℤ) :
    Rule x i Q B M ↔ Rule x (i+p) Q B M := by
  have step (j k : ℤ) (eq : x j = x k) (u : ∀ h, Tail x x j k h)
      (v : ∀ h, Tail x x k j h) (w : Rule x j Q B M) : Rule x k Q B M := by
    refine ⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩
    · intro r d hr lt pow
      rw [← eq]
      exact w.force _ _ hr lt ⟨pow.1,(v (r*d)).pat pow.1 pow.2 le_rfl⟩
    · intro e
      obtain ⟨d,lt,cu⟩ := w.mark (eq.trans e)
      exact ⟨d,lt,(u (3*d)).cube cu le_rfl⟩
    · rw [← eq]
      intro hi
      obtain ⟨d,pow,le⟩ := w.high hi
      exact ⟨d,⟨pow.1,(u B).pat pow.1 pow.2 le⟩,le⟩
  exact ⟨step i _ (per i) (per.shiftTail i) (fun h => (per.shiftTail i h).flip),
    step _ i (per i).symm (fun h => (per.shiftTail i h).flip) (per.shiftTail i)⟩
lemma Cyc.stepWindow (per : Cyc x p) (i : ℤ) :
    Window x i B M ↔ Window x (i+p) B M := by
  constructor
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j+p,by omega,by omega,(per j).symm.trans e⟩
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j-p,by omega,by omega,(per.back j).symm.trans e⟩

structure LastTurn (x : Line) (i p B M : ℤ) : Prop where
  bounds : 2 ≤ x i ∧ x i ≤ M
  force : ∀ r d, 3 ≤ r → d < p → r*d ≤ 2*p → Power x i r d → r ≤ x i
  mark : x i = 3 → ∃ d, d < p ∧ CuAt x i d
  high : 4 ≤ x i → ∃ d, Power x i (x i) d ∧ x i*d ≤ B
  win : Window x i B M
lemma LastTurn.move (w : LastTurn x i p B M) (bp : B < p) (pr : MinCyc y p)
    (eq : x i = y i) (tail : Tail x y i i (2*p)) :
    Rule y i p B M ∧ Window y i B M := by
  have pos := pr.1
  refine ⟨⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩,?_⟩
  · intro r d hr lt pow
    have fit := pr.fit hr lt pow
    rw [← eq]
    exact w.force r d hr lt fit.le ⟨pow.1,tail.flip.pat pow.1 pow.2 fit.le⟩
  · intro three
    obtain ⟨d,lt,cu⟩ := w.mark (eq.trans three)
    have fit : 2*d < p := by
      by_contra! bad
      apply pr.forbid cu.1 lt (a:=i-min (3*d) (2*p)) (b:=i)
      · exact tail.pat cu.1 (cu.2.sub (by omega) le_rfl) (by omega)
      · omega
    exact ⟨d,lt,tail.cube cu (by omega)⟩
  · rw [← eq]
    intro hi
    obtain ⟨d,pow,le⟩ := w.high hi
    exact ⟨d,⟨pow.1,tail.pat pow.1 pow.2 (by omega)⟩,le⟩
  · intro z lo hi
    obtain ⟨j,l,u,e⟩ := w.win z lo hi
    have a' := tail (j-i) (by omega) (by omega)
    rw [show i+(j-i) = j by omega] at a'
    exact ⟨j,l,u,a'.symm.trans e⟩
lemma makeCircle (bp : 0 < B) (big : B < p) (top : 2 ≤ M) (pr : MinCyc y p)
    (matchY : Same x y (t-3*p) t)
    (test : ∀ i, t-p ≤ i → i < t → LastTurn x i p B M) :
    Circle y p B M := by
  have all (i : ℤ) (lo : t-p ≤ i) (hi : i < t-p+p) :
      Rule y i p B M ∧ Window y i B M :=
    (test i lo (by omega)).move big pr (matchY i (by omega) (by omega))
      (matchY.tail (by omega) (by omega))
  exact ⟨pr,bp,big,top,
    spread (a:=t-p) pr.1 pr.2.1.stepRule (fun i l u => (all i l u).1),
    spread (a:=t-p) pr.1 pr.2.1.stepWindow (fun i l u => (all i l u).2)⟩
end Rules
end

section
section Runs
variable {x y : Line} {Q B M a b i j t K p q r d h u : ℤ}

structure Run (x : Line) (a K p : ℤ) : Prop where
  pos : 0 < p
  pat : Pat x a K p
  left : x (a-1) ≠ x (a-1+p)
  right : x (K-p) ≠ x K
lemma MinCyc.maximal (pr : MinCyc x Q) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) (_len : a+p ≤ b) :
    ∃ l K, l ≤ a ∧ b ≤ K ∧ Run x l K p := by
  classical
  obtain ⟨j,jp,ne,pat⟩ := pr.firstMismatch pos lt (b-p)
  have ex : ∃ n : ℕ, x (a-1-n) ≠ x (a-1-n+p) := by
    by_contra! all
    apply pr.2.2 p pos lt
    refine pr.2.1.allShift (a:=a-Q) pr.1 ?_
    intro i lo hi
    have e := all (a-1-i).toNat
    rwa [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
  let l := a-(Nat.find ex : ℤ)
  let K := b-p+j+p
  have el : l-1 = a-1-Nat.find ex := by dsimp [l]; omega
  refine ⟨l,K,by dsimp [l]; omega,by dsimp [K]; omega,pos,?_,?_,?_⟩
  · intro i lo hi
    by_cases left : i < a
    · have e : ¬ x (a-1-(a-1-i).toNat) ≠ x (a-1-(a-1-i).toNat+p) :=
        Nat.find_min ex (by dsimp [l] at lo; omega)
      rw [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
      exact not_not.mp e
    by_cases early : i+p < b
    · exact w i (by omega) early
    exact pat i (by omega) hi
  · rw [el]
    exact Nat.find_spec ex
  · rw [show K-p = b-p+j by dsimp [K]; omega]
    exact ne
lemma Run.noEarlier (run : Run x a K p) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (cu : CuAt x i p) : False :=
  run.left (cu.2 _ (by omega) (by have := run.pos; omega))
lemma CuAt.earlier (w : CuAt x i p) (v : CuAt x i q) (lt : q < p) :
    ∃ d, d < p ∧ CuAt x (i-p) d := by
  have qp := v.1
  by_cases sm : 3*q ≤ 2*p
  · exact ⟨q,lt,w.2.tail (i:=i-p) (h:=3*q) (by omega) (by omega) |>.flip.cube
      (by rw [show i-p+p = i by omega]; exact v) le_rfl⟩
  refine ⟨p-q,by omega,by omega,?_⟩
  intro j lo hi
  rw [w.2 j (by omega) (by omega),show j+p = j+(p-q)+q by omega]
  exact (v.2 _ (by omega) (by omega)).symm

structure Departure (x : Line) (a K p B : ℤ) : Prop extends Run x a K p where
  length : a+3*p ≤ K
  bound : K ≤ a+3*p+B
  two : x (K-p) = 2
  three : x K = 3
  least : LeastCu x K p
  excess : ∀ i, a+3*p ≤ i → i < K → x i ≠ 2
lemma Circle.departure (g : Circle x Q B M) (run : Run x a K p)
    (big : B ≤ p) (lt : p < Q) (len : a+3*p ≤ K) :
    Departure x a K p B := by
  have pos := run.pos
  have cube : CuAt x K p := ⟨pos,run.pat.sub (by omega) le_rfl⟩
  have high := g.force lt cube
  have tail := run.pat.tail (i:=K-p) (h:=B) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  have mm := (g.localRule _).mismatch (g.localRule _) tail run.right
  have two : x (K-p) = 2 := by omega
  have bound := g.gap pos lt run.pat
  refine ⟨run,len,by omega,two,by omega,⟨cube,?_⟩,?_⟩
  · intro q qp v
    obtain ⟨d,dp,w⟩ := cube.earlier v qp
    exact g.ban (by omega) two w
  · intro i lo hi low
    exact g.ban lt low ⟨pos,run.pat.sub (by omega) (by omega)⟩
lemma Circle.enclose (g : Circle x Q B M) (cu : CuAt x t p)
    (big : B ≤ p) (lt : p < Q) :
    ∃ a K, a ≤ t-3*p ∧ t ≤ K ∧ Departure x a K p B := by
  have pos := cu.1
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal pos lt cu.2 (by omega)
  exact ⟨a,K,lo,hi,g.departure run big lt (by omega)⟩
lemma Departure.root (w : Departure x a K p B) :
    ∃ y, MinCyc y p ∧ Same x y a K := by
  obtain ⟨y,per,same⟩ := w.pat.extend w.pos
  refine ⟨y,⟨w.pos,per,?_⟩,same⟩
  intro q pos lt cyc
  have := w.length
  exact w.least.2 q lt ⟨pos,(same.flip.sub (by omega) le_rfl).move pos (cyc.onSeg _ _)⟩
lemma Departure.start (w : Departure x a K p B) : x (K-3*p) = 2 := by
  have pos := w.pos
  have len := w.length
  rw [w.pat _ (by omega) (by omega),w.pat (K-3*p+p) (by omega) (by omega),
    show K-3*p+p+p = K-p by omega,w.two]
lemma Departure.ratio (w : Departure x a K p B) (g : Circle x Q B M) (lt : p < Q) :
    5*p < 2*Q := by
  have small := g.cubeSmall lt w.least.1
  have pos := w.pos
  have len := w.length
  let d := Q-2*p
  let u := K-3*p
  have eq : u = K-3*p := rfl
  have ed : d = Q-2*p := rfl
  by_contra! bad
  have copy (i : ℤ) (lo : u-d ≤ i) (hi : i+d < u+p) : x i = x (i+d) := by
    rw [g.prim.2.1 i,w.pat (i+d) (by omega) (by omega),
      w.pat (i+d+p) (by omega) (by omega),show i+d+p+p = i+Q by omega]
  have low : x (u+2*d) = 2 := by
    by_cases e : 2*d = p
    · rw [show u+2*d = u+p by omega,← w.pat u (by omega) (by omega)]
      exact w.start
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact w.start
  apply g.ban (p:=d) (by omega) low
  exact ⟨by omega,fun i lo hi => copy _ (by omega) (by omega)⟩
lemma Circle.ratio (g : Circle x Q B M) (big : B ≤ p) (lt : p < Q)
    (cu : CuAt x t p) : 5*p < 2*Q := by
  obtain ⟨_,_,_,_,w⟩ := g.enclose cu big lt
  exact w.ratio g lt
lemma Departure.growth (w : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (gt : p < r) (cu : CuAt x i r) :
    3*p-B ≤ 2*r ∧ (2*r < 3*p → i < K-p) := by
  have len := w.length
  have bound := w.bound
  have pos := w.pos
  let d := r-p
  let u := K-3*p
  have ed : d = r-p := rfl
  have eu : u = K-3*p := rfl
  suffices fail : 2*d < p → u+p+2*d < i → False by
    constructor
    · by_contra! bad
      exact fail (by omega) (by omega)
    · intro low
      by_contra! bad
      exact fail (by omega) (by omega)
  intro small early
  have copy (j : ℤ) (l : u-d ≤ j) (h : j ≤ u+d) : x j = x (j+d) := by
    rw [cu.2 j (by omega) (by omega),show j+r = j+d+p by omega,
      ← w.pat (j+d) (by omega) (by omega)]
  have low : x (u+2*d) = 2 := by
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact w.start
  exact g.ban (p:=d) (by omega) low ⟨by omega,fun j l h => copy j (by omega) (by omega)⟩

structure Lift (x : Line) (a K p i r Q B : ℤ) : Prop where
  lo : a+2*p ≤ i
  hi : i < a+3*p
  gt : p < r
  lt : r < Q
  mark : x i = 3
  cube : LeastCu x i r
  grow : 3*p-B ≤ 2*r
  early : 2*r < 3*p → i < K-p
  margin : i < a+2*r
lemma Departure.lift (w : Departure x a K p B) (g : Circle x Q B M)
    (big : B < p) (lt : p < Q) (pr : MinCyc y p) (same : Same x y a K) :
    Circle y p B M ∨ ∃ i r, Lift x a K p i r Q B := by
  have pos := w.pos
  have len := w.length
  by_cases grow : ∃ i r, Lift x a K p i r Q B
  · exact Or.inr grow
  left
  apply makeCircle (x:=x) (t:=a+3*p) g.bp big g.top pr (same.sub (by omega) len)
  intro i lo hi
  have early : a+2*p ≤ i := by omega
  have law := g.law i
  refine ⟨law.bounds,fun r d hr dp _ pow => law.force r d hr (by omega) pow,
    ?_,law.high,g.windows i⟩
  intro hit
  obtain ⟨r,rq,cu⟩ := g.least hit
  by_cases small : r < p
  · exact ⟨r,small,cu.1⟩
  have gt : p < r := by
    by_contra! le
    have : r = p := by omega
    subst r
    exact w.toRun.noEarlier early hi cu.1
  have growth := w.growth g lt early hi gt cu.1
  have margin : i < a+2*r := by
    by_contra! bad
    exact cu.forbid pos gt (w.pat.sub le_rfl (show i ≤ K by omega))
      (by omega) le_rfl (by omega)
  exact False.elim (grow ⟨i,r,early,hi,gt,rq,hit,cu,growth.1,growth.2,margin⟩)
end Runs
end

section
section Caps
variable {x y : Line} {Q P B M t a b c i j k K p r h d : ℤ}

structure Cap (x : Line) (Q P : ℤ) : Prop where
  hit : ∃ i, x i = 3 ∧ P < Q ∧ LeastCu x i P
  upper : ∀ i p, x i = 3 → p < Q → LeastCu x i p → p ≤ P
lemma Circle.cap (g : Circle x Q B M) (top : 3 ≤ M) : ∃ P, Cap x Q P := by
  classical
  let Test := fun p => ∃ i, x i = 3 ∧ p < Q ∧ LeastCu x i p
  have ex : ∃ n : ℕ, Test (Q-n) := by
    obtain ⟨i,_,_,e⟩ := g.windows 0 3 (by omega) top
    obtain ⟨p,lt,cu⟩ := g.least e
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  refine ⟨_,Nat.find_spec ex,?_⟩
  intro i p e lt cu
  have test : Test (Q-(Q-p).toNat) := by
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  have := Nat.find_min' ex test
  omega
lemma Cap.ratio (cap : Cap x Q P) (g : Circle x Q B M) (big : B ≤ P) :
    5*P < 2*Q := by
  obtain ⟨_,_,lt,cu⟩ := cap.hit
  exact g.ratio big lt cu.1
lemma Departure.below (w : Departure x a K p B) (cap : Cap x Q P) (lt : p < Q) :
    p ≤ P := cap.upper _ _ w.three lt w.least
lemma Cap.root (cap : Cap x Q P) (g : Circle x Q B M) (big : B < P) :
    ∃ a K y, Departure x a K P B ∧ Circle y P B M ∧ Same x y a K := by
  obtain ⟨t,_,lt,cu⟩ := cap.hit
  obtain ⟨a,K,_,_,run⟩ := g.enclose cu.1 big.le lt
  obtain ⟨y,pr,same⟩ := run.root
  rcases run.lift g big lt pr same with good|⟨i,r,w⟩
  · exact ⟨a,K,y,run,good,same⟩
  · exact False.elim ((not_le_of_gt w.gt) (cap.upper _ _ w.mark w.lt w.cube))
lemma Cyc.translate (per : Cyc x Q) (i j : ℤ) (rel : Q ∣ j-i) :
    x i = x j := by
  obtain ⟨k,hk⟩ := rel
  suffices aux : ∀ n : ℕ, ∀ a, x a = x (a+Q*n) by
    by_cases pos : 0 ≤ k
    · have h := aux k.toNat i
      rw [Int.toNat_of_nonneg pos,← hk,show i+(j-i) = j by omega] at h
      exact h
    · have h := aux (-k).toNat j
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k),mul_neg,← hk,show j+ -(j-i) = i by omega] at h
      exact h.symm
  intro n a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,mul_add,mul_one,← add_assoc,← per _,← ih]
lemma Cyc.matchCut (per : Cyc x Q) (rel : Q ∣ j-i) (h : ℤ) : Tail x x i j h := by
  intro u _ _
  apply per.translate
  rwa [show j+u-(i+u) = j-i by omega]
lemma Cyc.moveLeast (per : Cyc x Q) (rel : Q ∣ j-i) (cu : LeastCu x i p) :
    LeastCu x j p := by
  refine ⟨(per.matchCut rel (3*p)).cube cu.1 le_rfl,?_⟩
  intro r rp w
  exact cu.2 _ rp ((per.matchCut rel (3*r)).flip.cube w le_rfl)
lemma Circle.shortMark (g : Circle x Q B M) (big : 5*B < 2*Q) (hit : x i = 3) :
    ∃ p, 5*p < 2*Q ∧ CuAt x i p := by
  obtain ⟨p,lt,cu⟩ := g.least hit
  by_cases le : B ≤ p
  · exact ⟨p,g.ratio le lt cu.1,cu.1⟩
  exact ⟨p,by omega,cu.1⟩
lemma Departure.space (w : Departure x a K p B) (good : Circle y p B M)
    (same : Same x y a K) (big : 5*B < 2*p)
    (hit : x i = 3) (cu : LeastCu x i r) (large : 2*p ≤ 5*r) (early : i < K) :
    9*p < 5*(K-i) := by
  have len := w.length
  have pos := w.pos
  by_contra! bad
  obtain ⟨d,small,sub⟩ := good.shortMark big ((same i (by omega) early).symm.trans hit)
  exact cu.2 d (by omega) ((same.flip.tail (h:=3*d) (by omega) early.le).cube sub le_rfl)
lemma Departure.apart {l v : ℤ} {z : Line}
    (g : Circle x Q B M) (w : Departure x a K p B) (v' : Departure x l v r B)
    (good : Circle y p B M) (same : Same x y a K)
    (good' : Circle z r B M) (same' : Same x z l v)
    (big : 5*B < 2*p) (pr : p < r) (near : r < 2*p) :
    9*(r+p) < 5*Q := by
  have qp := g.prim.1
  have pos := w.pos
  let h := (K-v) % Q
  have hn : 0 ≤ h := Int.emod_nonneg _ qp.ne'
  have hq : h < Q := Int.emod_lt_of_pos _ qp
  have rel : Q ∣ (K-h)-v := by
    rw [show K-h-v = K-v-h by omega]
    exact Int.dvd_self_sub_emod
  have hit := (g.prim.2.1.translate _ _ rel).symm.trans v'.three
  have cu := g.prim.2.1.moveLeast rel v'.least
  have ne : K-h ≠ K := by
    intro e
    rw [e] at cu
    exact cu.2 p pr w.least.1
  have b₁ := w.space good same big hit cu (by omega) (by omega)
  have rel' : Q ∣ (v+h-Q)-K := by
    rw [show v+h-Q-K= -((K-h)-v)-Q by omega]
    obtain ⟨m,hm⟩ := rel
    refine ⟨-m-1,?_⟩
    rw [mul_sub,mul_neg,mul_one,← hm]
  have hit' := (g.prim.2.1.translate _ _ rel').symm.trans w.three
  have cu' := g.prim.2.1.moveLeast rel' w.least
  have b₂ := v'.space good' same' (by omega) hit' cu' (by omega) (by omega)
  omega
lemma Circle.diverge (g : Circle x Q B M) (tail : Tail x x i j h)
    (big : B ≤ h) (ne : x i ≠ x j) :
    ∃ t p, ((t = i ∧ x j = 2) ∨ (t = j ∧ x i = 2)) ∧ x t = 3 ∧
      p < Q ∧ LeastCu x t p ∧ h < 3*p := by
  rcases (g.localRule i).mismatch (g.localRule j) (tail.sub big) ne with
    ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨p,lt,cu⟩ := g.least u
    exact ⟨i,p,Or.inl ⟨rfl,v⟩,u,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt v (tail.cube cu.1 fit))⟩
  · obtain ⟨p,lt,cu⟩ := g.least v
    exact ⟨j,p,Or.inr ⟨rfl,u⟩,v,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt u (tail.flip.cube cu.1 fit))⟩
lemma Cap.distinct (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) (pos : 0 < d) (lt : d < Q)
    (pat : Pat x a (a+h+d) d) : False := by
  obtain ⟨j,jp,ne,u⟩ := g.prim.firstMismatch pos lt (a+h)
  have w := pat.unite u (by omega)
  obtain ⟨t,p,_,hit,pq,cu,size⟩ := g.diverge (w.tail (i:=a+h+j) (h:=h) (by omega)
    (by omega)) big ne
  have := cap.upper _ _ hit pq cu
  omega
end Caps
end

section
namespace CurlingAudit

/- Completing a circle observed for two turns -/

abbrev Line := ℤ → ℤ
def Shift (x : Line) (p a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = x (i + p)
def MatchOn (x y : Line) (a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = y i

structure Root (y : Line) (p : ℤ) : Prop where
  pos : 0 < p
  step : ∀ i, y i = y (i + p)
  prim : ∀ a u, 0 < u → u < p → ¬ Shift y u a (a + p)
def Hole (x : Line) (Q t : ℤ) : Prop :=
  ∀ p, 0 < p → p < Q → ¬ Shift x p (t - 2*p) (t - p)
def Gap (x : Line) (Q B : ℤ) : Prop :=
  ∀ u a b, 0 < u → u < Q → Shift x u a b → b - a ≤ 2*u + B
def Cross (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a + v ≤ b → Shift x v a b →
    ∃ r y, Root y r ∧ r ≤ P ∧ b - a < 3*r ∧ MatchOn x y a b
def Lag (x : Line) (Q t h w : ℤ) : Prop :=
  0 < w ∧ w < Q ∧ h < 2*w ∧ Shift x w (t-h) (t-h+w+1)
def Lags (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q - b → ∃ w, Lag x Q t h w
variable {x y : Line} {P Q B a b c d i j k l m n p q r t u v w z : ℤ}

theorem Shift.atEq (s : Shift x p a b) (hi : a ≤ i) (hi' : i < b)
    (hj : j = i + p) : x i = x j := by
  rw [hj]
  exact s i hi hi'

theorem Shift.restrict (s : Shift x p a b) (h : a ≤ c) (h' : d ≤ b) :
    Shift x p c d := by
  intro i hi hi'
  exact s i (by omega) (by omega)

theorem Root.eq (hy : Root y p) (h : j = i+p) : y i = y j := by
  rw [h]
  exact hy.step i

theorem MatchOn.periodEq (h : MatchOn x y a b) (hy : Root y p)
    (hi : a ≤ i) (hj : j < b) (he : j = i+p) : x i = x j := by
  have pos := hy.pos
  exact (h i hi (by omega)).trans ((hy.eq he).trans (h j (by omega) hj).symm)

theorem Root.noExtra (hy : Root y p) (h₁ : p < u) (h₂ : u < 2*p)
    (s : Shift y u a (a+p)) : False := by
  apply hy.prim a (u-p) (by omega) (by omega)
  intro i hi hi'
  exact (s i hi hi').trans (hy.eq (i := i+(u-p)) (j := i+u) (by omega)).symm

theorem Shift.compare (su : Shift x u a (a+u)) (sv : Shift x v a (a+v))
    (lt : u < v) : Shift x (v-u) (a+u) (a+2*u) := by
  intro i hi hi'
  have h₁ : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
  have h₂ : x (i-u) = x (i+(v-u)) := sv.atEq (by omega) (by omega) (by omega)
  exact h₁.symm.trans h₂

theorem Gap.two (g : Gap x Q B) (su : Shift x u a (a+u))
    (sv : Shift x v a (a+v)) (hu : 0 < u) (lt : u < v) (hv : v < Q) :
    3*u ≤ 2*v+B := by
  have h := g (v-u) (a+u) (a+2*u) (by omega) (by omega) (su.compare sv lt)
  omega

theorem Cross.short (cr : Cross x P Q) (pd : P < d) (dq : d < Q)
    (pp : 0 ≤ P) (s : Shift x d a (a+d+P)) : False := by
  obtain ⟨r, y, hy, rp, len, same⟩ := cr d a (a+d+P) pd dq (by omega) s
  apply hy.noExtra (a := a) (u := d) (by omega) (by omega)
  intro i hi hi'
  exact (same i hi (by omega)).symm.trans
    ((s i hi (by omega)).trans (same (i+d) (by omega) (by omega)))

theorem reduced_one (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-r) a (a+n) := by
  intro i hi hi'
  have h : x (i+(u-r)) = x (i+u) :=
    same.periodEq hy (by omega) (by omega) (by omega)
  exact (su i hi (by omega)).trans h.symm

theorem reduced_two (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : 2*r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-2*r) a (a+n) := by
  intro i hi hi'
  have h := reduced_one su same hy (by have := hy.pos; omega) n₁ n₂
  have h' : x (i+(u-2*r)) = x (i+(u-r)) :=
    same.periodEq hy (by omega) (by have := hy.pos; omega) (by omega)
  exact (h i hi hi').trans h'.symm

theorem four_turns (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (eq : u = 2*r) (uv : u < v) :
    Shift x r a (a+3*r) := by
  have pos := hy.pos
  intro i hi hi'
  by_cases h : i < a+r
  · exact same.periodEq hy hi (by omega) rfl
  by_cases h' : i < a+2*r
  · have f : x (i-r) = x i := same.periodEq hy (by omega) (by omega) (by omega)
    have e : x (i-r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans e
  · have f : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
    have e : x (i-u) = x (i-u+r) :=
      same.periodEq hy (by omega) (by omega) rfl
    have h₃ : x (i-u+r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans (e.trans h₃)

theorem root_rectangle (hy : Root y r) (he : 0 < p) (pe : p < r)
    (_hl : 0 < l) (ld : 2*l ≤ r)
    (se : Shift y p a (a+r-l)) (sl : Shift y l (a-l) (a+p)) : False := by
  apply hy.prim (a-l) p he pe
  intro i hi hi'
  by_cases ai : a ≤ i
  · exact se i ai (by omega)
  · have h₁ := sl i hi (by omega)
    have h₂ := se (i+l) (by omega) (by omega)
    have h₃ : y (i+p) = y (i+l+p) := sl.atEq (by omega) (by omega) (by omega)
    exact h₁.trans (h₂.trans h₃.symm)

theorem two_squares (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (su : Shift x u a (a+u)) (sv : Shift x v a (a+v)) (uv : u < v)
    (vq : v < Q) (hy : Root y r) (ru : r < u) (vr : v < 3*r)
    (same : MatchOn x y a (a+v)) : False := by
  have rp := hy.pos
  have num := g.two su sv (by omega) uv vq
  let n := min u (v-u)
  have n₁ : n ≤ u := min_le_left _ _
  have n₂ : n ≤ v-u := min_le_right _ _
  have large : 3*B < n := lt_min (by omega) (by omega)
  have ur : u < 2*r := by
    by_contra! le
    rcases lt_or_eq_of_le le with h|h
    · have s := reduced_two su same hy h n₁ (by omega)
      have := g (u-2*r) a (a+n) (by omega) (by omega) s
      omega
    · have s := four_turns su same hy h.symm uv
      have := g r a (a+3*r) rp (by omega) s
      omega
  have se := reduced_one su same hy ru n₁ (by omega)
  have sep := g (u-r) a (a+n) (by omega) (by omega) se
  have small : v-u < r := by
    by_contra! h
    apply hy.noExtra (a := a) ru ur
    intro i hi hi'
    exact (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) (by omega)))
  let l := r-(v-u)
  have hl : 0 < l := by dsimp [l]; omega
  have ld : 2*l ≤ r := by dsimp [l]; omega
  apply root_rectangle (a := a) (p := u-r) hy (by omega) (by omega) hl ld
  · intro i hi hi'
    have h : i+u < a+v := by dsimp [l] at hi'; omega
    have h₁ := (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) h))
    exact h₁.trans (hy.eq (i := i+(u-r)) (j := i+u) (by omega)).symm
  · intro i hi hi'
    dsimp [l] at hi ⊢
    let j := i+(r-(v-u))
    have hj : a ≤ j := by dsimp [j]; omega
    have hj' : j+(v-u) < a+u := by dsimp [j]; omega
    have h₁ : x j = x (j+v) := sv j hj (by omega)
    have h₂ : x (j+(v-u)) = x (j+v) :=
      su.atEq (by omega) hj' (by omega)
    have h₃ : y j = y (j+(v-u)) :=
      (same j hj (by omega)).symm.trans
        ((h₁.trans h₂.symm).trans (same _ (by omega) (by omega)))
    have h₄ : y i = y (j+(v-u)) := hy.eq (by dsimp [j]; omega)
    exact h₄.trans h₃.symm

theorem extend_left (sl : Shift x l (a-l) (a+p)) (se : Shift x p (a-d) a)
    (lp : 0 < l) (pp : 0 < p) : Shift x l (a-d) (a+p) := by
  have step (N : ℕ) : ∀ i : ℤ, a-d ≤ i → i < a+p → a-i ≤ (N : ℤ) →
      x i = x (i+l) := by
    induction N with
    | zero =>
      intro i hi hi' hN
      exact sl i (by omega) hi'
    | succ N ih =>
      intro i hi hi' hN
      by_cases h : a-l ≤ i
      · exact sl i h hi'
      have f := se i hi (by omega)
      have s : x (i+l) = x (i+p+l) := se.atEq (by omega) (by omega) (by omega)
      exact f.trans ((ih (i+p) (by omega) (by omega) (by omega)).trans s.symm)
  intro i hi hi'
  exact step (a-i).toNat i hi hi' (by omega)

theorem switch_up (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (hy : Root y r) (same : MatchOn x y (a-d) (a+v))
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (ur : u < r) (rv : r < v) (vq : v < Q)
    (small : v < 2*u) (large : 2*(r-u) < d) : False := by
  have num := g.two su (sv.restrict (by omega) (by omega)) (by omega)
    (by omega : u < v) vq
  have se : Shift x (v-r) (a-d) a := by
    intro i hi hi'
    have s : x (i+(v-r)) = x (i+v) :=
      same.periodEq hy (by omega) (by omega) (by omega)
    exact (sv i hi (by omega)).trans s.symm
  have sl : Shift x (r-u) (a-(r-u)) (a+(v-r)) := by
    intro i hi hi'
    have e : x i = x (i+r) := same.periodEq hy (by omega) (by omega) rfl
    have s : x (i+(r-u)) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact e.trans s.symm
  have f := extend_left sl se (by omega) (by omega)
  have h₁ := g (r-u) (a-d) (a+(v-r)) (by omega) (by omega) f
  have h₂ := g (v-r) (a-d) a (by omega) (by omega) se
  omega

theorem switch_unique (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (pd : 0 < d) (ht : t = a+2*P-d) (short : d < P)
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (pv : P < v) (vq : v < Q) (uq : u < Q) (uh : 2*P-d < 2*u) :
    u = v := by
  have sub : Shift x v a (a+v) := sv.restrict (by omega) (by omega)
  rcases lt_trichotomy u v with uv|eq|vu
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr v (a-d) (a+v) pv vq (by omega) sv
    have pos := hy.pos
    have vh : v < 2*P-d := by
      by_contra! le
      apply hole r pos (by omega)
      intro i hi hi'
      exact same.periodEq hy (by omega) (by omega) rfl
    rcases lt_trichotomy r u with ru|ru|ur
    · have h : MatchOn x y a (a+v) :=
        fun i hi hi' => same i (by omega) hi'
      exact (two_squares g bp (by omega) su sub uv vq hy ru (by omega) h).elim
    · exfalso
      apply hole u (by omega) uq
      intro i hi hi'
      by_cases h : a ≤ i
      · exact su i h (by omega)
      · exact same.periodEq hy (by omega) (by omega) (by omega)
    · exact (switch_up g bp (by omega) hy same su sv ur (by omega)
        vq (by omega) (by omega)).elim
  · exact eq
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr u a (a+u) (by omega) uq (by omega) su
    exact (two_squares g bp (by omega) sub su vu uq hy (by omega)
      (by omega) same).elim

theorem big_center (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (lags : Lags x P Q t b) : Q-2*P < b := by
  by_contra! le
  obtain ⟨v, vp, vq, vh, s⟩ := lags (2*P) (by omega) (by omega)
  have pv : P < v := by omega
  let a := t-2*P
  have ha : a = t-2*P := rfl
  have all (N : ℕ) (hn : (N : ℤ) < P) :
      Shift x v a (a+v+1+(N : ℤ)) := by
    induction N with
    | zero =>
      exact s.restrict (by omega) (by omega)
    | succ N ih =>
      have prior := ih (by omega)
      let d : ℤ := (N : ℤ)+1
      have hd : d = (N : ℤ)+1 := rfl
      obtain ⟨u, _, uq, uh, su⟩ := lags (2*P-d) (by omega) (by omega)
      have su' : Shift x u (a+d) (a+d+u) := su.restrict (by omega) (by omega)
      have sv' : Shift x v (a+d-d) (a+d+v) :=
        prior.restrict (by omega) (by omega)
      have eq := switch_unique g cr bp big hole (by omega) (by omega)
        (by omega) su' sv' pv vq uq uh
      subst u
      intro i hi hi'
      by_cases h : i < a+d
      · exact prior i hi (by omega)
      · exact su i (by omega) (by omega)
  have result := all (P-1).toNat (by omega)
  exact cr.short (a := a) pv vq (by omega) (result.restrict (by omega) (by omega))

theorem long_at_start (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (kp : 0 < k) (km : 5*k ≤ 2*P)
    (wp : 2*P ≤ w) (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  obtain ⟨r,z,hz,rp,_,same⟩ :=
    cr w (a-k) (a-k+w+1) (by omega) wq (by omega) s
  have rpos := hz.pos
  have lt : r < P := by
    by_contra! le
    exact left (same.periodEq hz (by omega) (by omega) (by omega))
  let T := 2*P-k
  have et : T = 2*P-k := rfl
  by_cases h : r ≤ T-P
  · apply root.prim a r rpos lt
    intro i hi hi'
    have f : x i = x (i+r) := same.periodEq hz (by omega) (by omega) rfl
    exact (run i hi (by omega)).symm.trans
      (f.trans (run (i+r) (by omega) (by omega)))
  · have lag : Shift x (P-r) (a+r) (a+T) := by
      intro i hi hi'
      have f : x (i-r) = x i := same.periodEq hz (by omega) (by omega) (by omega)
      have e : x (i-r) = x (i+(P-r)) :=
        run.periodEq root (by omega) (by omega) (by omega)
      exact f.symm.trans e
    have := g (P-r) (a+r) (a+T) (by omega) (by omega) lag
    omega

theorem middle_at_start (g : Gap x Q B) (bp : 0 < B) (big : 100*B < P)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (pw : P < w) (wp : w < 2*P)
    (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  have eq (i : ℤ) (hi : a ≤ i) (hi' : i < a-k+w+1) (fit : i+w < a+3*P) :
      x i = x (i+(w-P)) := by
    have e : x (i+(w-P)) = x (i+w) :=
      run.periodEq root (by omega) fit (by omega)
    exact (s i (by omega) hi').trans e.symm
  by_cases h : k-1 ≤ w-P
  · apply root.prim a (w-P) (by omega) (by omega)
    intro i hi hi'
    exact (run i hi (by omega)).symm.trans
      ((eq i hi (by omega) (by omega)).trans (run (i+(w-P)) (by omega) (by omega)))
  · have lag : Shift x (w-P) a (a-k+w+1) := by
      intro i hi hi'
      exact eq i hi hi' (by omega)
    have := g (w-P) a (a-k+w+1) (by omega) (by omega) lag
    omega

theorem lag_at_start (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (pq : P < Q) (root : Root y P)
    (run : MatchOn x y a (a+3*P)) (left : x (a-1) ≠ x (a+P-1))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (wp : 0 < w) (wq : w < Q)
    (s : Shift x w (a-k) (a-k+w+1)) : 3*w ≤ 2*P+k+B := by
  have lt : w < P := by
    by_contra! pw
    rcases lt_or_eq_of_le pw with h|h
    · by_cases wlarge : 2*P ≤ w
      · exact long_at_start g cr bp big root run left kp km wlarge wq s
      · exact middle_at_start g bp big root run kp km h (by omega) wq s
    · exact left (s.atEq (by omega) (by omega) (by omega))
  have lag : Shift x (P-w) (a+w) (a-k+2*w+1) := by
    intro i hi hi'
    have f : x (i-w) = x i := s.atEq (by omega) (by omega) (by omega)
    have e : x (i-w) = x (i+(P-w)) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact f.symm.trans e
  have := g (P-w) (a+w) (a-k+2*w+1) (by omega) (by omega) lag
  omega

theorem near_lags (g : Gap x Q B) (big : 100*B < P) (bp : 0 < B)
    (kp : 2 ≤ k) (up : 0 < u) (uq : u < Q) (vp : 0 < v) (vq : v < Q)
    (low₁ : P+k ≤ 2*u) (low₂ : P+k ≤ 2*v)
    (hi₁ : 3*u ≤ 2*P+k+B) (hi₂ : 3*v ≤ 2*P+k+B)
    (s : Shift x u a (a+u)) (s' : Shift x v a (a+v)) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · have := g.two s s' up h vq
    omega
  · exact h
  · have := g.two s' s vp h uq
    omega

theorem last_switch (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (ratio : 5*P < 2*Q)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (zp : 0 ≤ z) (zg : z < Q-2*P)
    (lags : Lags x P Q (a+P+z) P) : False := by
  have obtainLag (k : ℤ) (kp : 1 ≤ k) (km : 5*k ≤ 2*P) (kg : z+k ≤ Q-2*P) :
      ∃ w, 0 < w ∧ w < Q ∧ P+z+k < 2*w ∧ 3*w ≤ 2*P+k+B ∧
        Shift x w (a-k) (a-k+w+1) := by
    obtain ⟨w,wp,wq,low,s⟩ := lags (P+z+k) (by omega) (by omega)
    have s' : Shift x w (a-k) (a-k+w+1) := s.restrict (by omega) (by omega)
    exact ⟨w,wp,wq,low,lag_at_start g cr bp big (by omega) root run left kp km wp wq s',s'⟩
  obtain ⟨v,vp,vq,low,hi,sv⟩ := obtainLag 1 (by omega) (by omega) (by omega)
  have extend (N : ℕ) (hm : 5*((N : ℤ)+1) ≤ 2*P)
      (hg : z+((N : ℤ)+1) ≤ Q-2*P) :
      P+z+((N : ℤ)+1) < 2*v ∧
      Shift x v (a-((N : ℤ)+1)) (a-((N : ℤ)+1)+v+1) := by
    induction N with
    | zero =>
      exact ⟨by omega, sv.restrict (by omega) (by omega)⟩
    | succ N ih =>
      obtain ⟨old,prior⟩ := ih (by omega) (by omega)
      let k := (N : ℤ)+2
      have hk : k = (N : ℤ)+2 := rfl
      obtain ⟨u,up,uq,low',hi',su⟩ := obtainLag k (by omega) (by omega) (by omega)
      have s₁ : Shift x u (a-k+1) (a-k+1+u) := su.restrict (by omega) (by omega)
      have s₂ : Shift x v (a-k+1) (a-k+1+v) := prior.restrict (by omega) (by omega)
      have eq := near_lags g big bp (by omega : 2 ≤ k) up uq vp vq
        (by omega) (by omega) hi' (by omega) s₁ s₂
      subst u
      exact ⟨by omega,su.restrict (by omega) (by omega)⟩
  have h := extend (2*v-P-z-1).toNat (by omega) (by omega)
  have := h.1
  omega

structure Center (x : Line) (P Q t b : ℤ) : Prop where
  le : b ≤ P
  apart : P < 2*b → b < P → 9*(P+b) < 5*Q
  atMax : b = P → ∃ a z y, t = a+P+z ∧ 0 ≤ z ∧ z < P ∧ Root y P ∧
    MatchOn x y a (a+3*P) ∧ x (a-1) ≠ x (a+P-1)

theorem exclude_hole (g : Gap x Q B) (cr : Cross x P Q)
    (circle : Root x Q) (bp : 0 < B) (big : 100*B < P) (ratio : 5*P < 2*Q)
    (hole : Hole x Q t) (center : Center x P Q t b) (lags : Lags x P Q t b) :
    False := by
  have high := big_center g cr bp big hole lags
  have eq : b = P := by
    have le := center.le
    by_contra ne
    have := center.apart (by omega) (by omega)
    omega
  obtain ⟨a,z,y,et,zp,zz,root,run,left⟩ := center.atMax eq
  have zg : z < Q-2*P := by
    by_contra! bad
    apply hole (Q-P) (by omega) (by omega)
    intro i hi hi'
    have e : x (i+(Q-P)) = x (i+Q) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact (circle.step i).trans e.symm
  rw [eq,et] at lags
  exact last_switch g cr bp big ratio root run left zp zg lags
def Discrepancies (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a+v ≤ b → Shift x v a b →
    x b ≠ x (b+v) → ∃ r y, Root y r ∧ r ≤ P ∧ b-a < 3*r ∧ MatchOn x y a b

theorem crossing (g : Gap x Q B) (mismatch : Discrepancies x P Q)
    (pp : 0 < P) : Cross x P Q := by
  intro v a b pv vq len s
  by_contra bad
  have all (N : ℕ) : Shift x v a (b+(N : ℤ)) := by
    induction N with
    | zero => exact s.restrict (by omega) (by omega)
    | succ N ih =>
      intro i hi hi'
      by_cases lt : i < b+(N : ℤ)
      · exact ih i hi lt
      have ei : i = b+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨r,y,hy,rp,num,same⟩ :=
        mismatch v a (b+(N : ℤ)) pv vq (by omega) ih ne
      exact bad ⟨r,y,hy,rp,by omega,fun j hj hj' => same j hj (by omega)⟩
  have := g v a _ (by omega) vq (all (2*v+B+1).toNat)
  omega
def First (w : Line) (t h : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → ¬ Shift w p (t-h-p) (t-p)
def SquareAt (w : Line) (t : ℤ) : Prop :=
  ∃ p : ℤ, 0 < p ∧ Shift w p (t-2*p) (t-p)
def CenterCap (x : Line) (Q t b : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → p < Q → Shift x p (t-p) t → p ≤ b
variable {W : Line} {h f : ℤ}

theorem First.short (first : First W t h) (pos : 0 < f)
    (s : Shift W f (t-2*f) (t-f)) : f < h := by
  by_contra! ge
  exact first f pos (s.restrict (by omega) (by omega))

theorem from_support (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (known : MatchOn W x (t-Q-m) t)
    (s : Shift W f (t-2*f) (t-f)) (fp : 0 < f) (fq : f < Q) (mp : 0 ≤ m) :
    m < Q-f ∧ Q-f ≤ b := by
  have far : Q+m < 2*f := by
    by_contra! le
    apply hole f fp fq
    intro i hi hi'
    exact (known i (by omega) (by omega)).symm.trans
      ((s i hi hi').trans (known (i+f) (by omega) (by omega)))
  have cen : Shift x (Q-f) (t-(Q-f)-m) t := by
    intro i hi hi'
    have h₁ : W (i-f) = W i := s.atEq (by omega) (by omega) (by omega)
    have h₂ : x (i-f) = x (i+(Q-f)) := circle.eq (by omega)
    exact (known i (by omega) hi').symm.trans
      (h₁.symm.trans ((known (i-f) (by omega) (by omega)).trans h₂))
  constructor
  · by_contra! ge
    exact hole (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))
  · exact cap (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))

theorem cannot_match (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (first : First W t h)
    (bh : b < h) (hq : h ≤ Q-b) (bn : 0 ≤ b) (sq : SquareAt W t)
    (sq' : SquareAt W (t+Q)) (full : MatchOn W x (t-h) (t-h+2*Q)) :
    False := by
  have qp := circle.pos
  obtain ⟨f,fp,s⟩ := sq'
  rcases lt_trichotomy f Q with lt|eq|gt
  · let V : Line := fun i => W (i+Q)
    have known : MatchOn V x (t-Q-h) t := by
      intro i hi hi'
      exact (full (i+Q) (by omega) (by omega)).trans (circle.step i).symm
    have s' : Shift V f (t-2*f) (t-f) := by
      intro i hi hi'
      show W (i+Q) = W (i+f+Q)
      exact s.atEq (by omega) (by omega) (by omega)
    have h₁ := from_support circle hole cap known s' fp lt (by omega)
    omega
  · subst f
    have known : MatchOn W x (t-Q-0) t := by
      intro i hi hi'
      exact (s i (by omega) (by omega)).trans
        ((full (i+Q) (by omega) (by omega)).trans (circle.step i).symm)
    obtain ⟨e,ep,se⟩ := sq
    have low := first.short ep se
    have h₁ := from_support circle hole cap known se ep (by omega) (by omega)
    omega
  · apply first (f-Q) (by omega)
    intro i hi hi'
    have h₁ := s i (by omega) (by omega)
    have h₂ : x (i+(f-Q)) = x (i+f) := circle.eq (by omega)
    exact h₁.trans ((full (i+f) (by omega) (by omega)).trans
      (h₂.symm.trans (full (i+(f-Q)) (by omega) (by omega)).symm))
def FirstMismatch (W x : Line) (Q t h : ℤ) : Prop :=
  ∀ j : ℤ, t ≤ j → j < t-h+2*Q → MatchOn W x (t-h) j → W j ≠ x j →
    ∃ p : ℤ, 0 < p ∧ j-(t-h) < 3*p ∧
      (Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p)))

theorem lag_of_mismatch (hole : Hole x Q t) (first : First W t h)
    (_p0 : 0 < h) (jt : t ≤ j) (jq : j < t-h+2*Q)
    (known : MatchOn W x (t-h) j) (pp : 0 < p) (size : j-(t-h) < 3*p)
    (choice : Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p))) :
    Lag x Q t h p := by
  have claim : 2*p < j-(t-h) ∧ Shift x p (t-h) (j-p) := by
    rcases choice with sw|⟨ph,pq,sx⟩
    · constructor
      · by_contra! le
        exact first p pp (sw.restrict (by omega) (by omega))
      · intro i hi hi'
        exact (known i hi (by omega)).symm.trans
          ((sw i (by omega) hi').trans (known (i+p) (by omega) (by omega)))
    · have late : p < j-t := by
        by_contra! le
        exact hole p pp pq (sx.restrict (by omega) (by omega))
      exact ⟨by omega,sx.restrict (by omega) (by omega)⟩
  obtain ⟨long,s⟩ := claim
  have pq : p < Q := by omega
  have hp : h < 2*p := by
    by_contra! le
    exact hole p pp pq (s.restrict (by omega) (by omega))
  exact ⟨pp,pq,hp,s.restrict (by omega) (by omega)⟩
def Observations (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q-b → ∃ W : Line, First W t h ∧ MatchOn W x (t-h) t ∧
    SquareAt W t ∧ SquareAt W (t+Q) ∧ FirstMismatch W x Q t h

theorem first_lags (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (bn : 0 ≤ b) (bp : b ≤ P)
    (obs : Observations x P Q t b) : Lags x P Q t b := by
  intro h ph hq
  obtain ⟨W,first,initial,sq,sq',mm⟩ := obs h ph hq
  by_contra bad
  have all (N : ℕ) (bound : t+(N : ℤ) ≤ t-h+2*Q) :
      MatchOn W x (t-h) (t+(N : ℤ)) := by
    induction N with
    | zero =>
      intro i hi hi'
      exact initial i hi (by omega)
    | succ N ih =>
      have prev := ih (by omega)
      intro i hi hi'
      by_cases lt : i < t+(N : ℤ)
      · exact prev i hi lt
      have ei : i = t+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨p,pp,size,choice⟩ := mm (t+(N : ℤ)) (by omega) (by omega) prev ne
      exact bad ⟨p,lag_of_mismatch hole first (by omega) (by omega)
        (by omega : t+(N : ℤ) < t-h+2*Q) prev pp size choice⟩
  have full := all (2*Q-h).toNat (by omega)
  exact cannot_match circle hole cap first (by omega) hq bn sq sq'
    (fun i hi hi' => full i hi (by omega))

theorem observed_holeless (circle : Root x Q) (bp : 0 < B) (big : 100*B < P)
    (ratio : 5*P < 2*Q) (gap : Gap x Q B) (mm : Discrepancies x P Q)
    (input : ∀ t, Hole x Q t → ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧
      Center x P Q t b ∧ Observations x P Q t b) :
    ∀ t, ∃ p : ℤ, 0 < p ∧ p < Q ∧ Shift x p (t-2*p) (t-p) := by
  intro t
  by_contra bad
  have hole : Hole x Q t := fun p pp pq s => bad ⟨p,pp,pq,s⟩
  obtain ⟨b,bn,cap,center,obs⟩ := input t hole
  have lags := first_lags circle hole cap bn center.le obs
  exact exclude_hole gap (crossing gap mm (by omega)) circle bp big ratio
    hole center lags
end CurlingAudit
end

section
section Centers
open CurlingAudit
variable {x y : Line} {a b c d h j i l r p q t u K Q P B M : ℤ}
lemma MinCyc.audit (g : MinCyc x Q) : Root x Q := by
  refine ⟨g.1,g.2.1,?_⟩
  intro a d pos lt shift
  exact g.2.2 d pos lt (g.2.1.allShift g.1 shift)
lemma Circle.auditGap (g : Circle x Q B M) : Gap x Q B := by
  intro d a b pos lt w
  have pat : Pat x a (b+d) d := fun i lo hi => w i lo (by omega)
  have := g.gap pos lt pat
  omega
lemma Cap.discrepancies (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ P) : Discrepancies x P Q := by
  intro v a b pv vq len pat ne
  have tail : Tail x x b (b+v) (b-a) := by
    intro i lo hi
    rw [show b+v+i = b+i+v by omega]
    exact pat _ (by omega) (by omega)
  obtain ⟨t,p,side,hit,lt,cu,size⟩ := g.diverge tail (by omega) ne
  obtain ⟨y,pr,same⟩ := cu.root
  have le := cap.upper _ _ hit lt cu
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨p,y,pr.audit,le,size,same.sub (by omega) le_rfl⟩
  · refine ⟨p,offset y v,?_,le,size,?_⟩
    · refine ⟨pr.1,?_,?_⟩
      · intro i
        change y (v+i) = y (v+(i+p))
        rw [← add_assoc]
        exact pr.2.1 _
      · intro c d pos dp w
        have u : Pat (offset y v) c (c+p+d) d := fun i lo hi => w i lo (by omega)
        exact pr.forbid pos dp (offset_pat.mp u) (by omega)
    · intro i lo hi
      change x i = y (v+i)
      rw [pat i lo hi,add_comm v i]
      exact same _ (by omega) (by omega)
lemma auditNoSq (hole : Hole x Q t) (lt : p < Q) (w : SqAt x t p) : False :=
  hole p w.1 lt (fun i lo hi => w.2 i lo (by omega))
lemma auditFar (hole : Hole x Q t) (lt : p < Q) (w : CuAt x i p) (after : t ≤ i) :
    t+p < i := by
  by_contra! bad
  exact auditNoSq hole lt (w.square (by omega) after)
lemma LeastCu.overlap (cu : LeastCu x t p) (pos : 0 < d) (small : d < 2*p)
    (run : Pat x a b d) (length : a+d+p ≤ t) (stop : t ≤ b) : d = p := by
  have tile : Pat x (t-d-p) t d := run.sub (by omega) stop
  rcases lt_trichotomy d p with lt|eq|gt
  · exact False.elim (cu.forbid pos lt tile (by omega) le_rfl (by omega))
  · exact eq
  · exact False.elim (cu.forbidAbove gt small tile (by omega) le_rfl (by omega))
lemma Run.complete (run : Run x a K p) (g : Circle x Q B M)
    (hole : Hole x Q t) (big : B < p) (_lt : p < Q)
    (lo : a+p ≤ t) (hi : t+p ≤ K) : a+3*p ≤ K := by
  have pos := run.pos
  by_contra! bad
  have tail := run.pat.tail (i:=K-p) (h:=K-p-a) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  obtain ⟨i,r,side,_,rq,cu,size⟩ := g.diverge tail (by omega) run.right
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · have far := auditFar hole rq cu.1 (by omega)
    have eq := cu.overlap pos (by omega) run.pat (by omega) (by omega)
    omega
  · have far := auditFar hole rq cu.1 (by omega)
    have longer : p < 2*r := by
      by_contra! short
      have sq := cu.1.square (a:=t+p) (by omega) (by omega)
      exact auditNoSq hole rq ((run.pat.tail (i:=t) (h:=p) (by omega)
        (by omega)).flip.sq sq short)
    have eq := cu.overlap pos longer run.pat (by omega) le_rfl
    subst r
    exact run.noEarlier (by omega) bad cu.1
lemma centered_circle (g : Circle x Q B M) (hole : Hole x Q t)
    (big : B < p) (lt : p < Q) (sq : Shift x p (t-p) t) :
    ∃ a K y, Departure x a K p B ∧ Circle y p B M ∧ Same x y a K ∧
      a+p ≤ t ∧ t < a+2*p := by
  have bp := g.bp
  have w : Pat x (t-p) (t+p) p := fun i l u => sq _ l (by omega)
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal (by omega) lt w (by omega)
  have bound : t < a+2*p := by
    by_contra! bad
    exact auditNoSq hole lt ⟨by omega,run.pat.sub (by omega) (by omega)⟩
  have dep := g.departure run big.le lt (run.complete g hole big lt (by omega) hi)
  obtain ⟨y,pr,same⟩ := dep.root
  rcases dep.lift g big lt pr same with good|⟨i,r,h⟩
  · exact ⟨a,K,y,dep,good,same,by omega,bound⟩
  · have gt := h.gt
    have st := h.lo
    have ed := h.hi
    have far := auditFar hole h.lt h.cube.1 (by omega)
    have len := dep.length
    have eq := h.cube.overlap run.pos (by omega) run.pat (by omega) (by omega)
    omega
lemma Cap.center (cap : Cap x Q P) (g : Circle x Q B M) (big : 100*B < P)
    (hole : Hole x Q t) : ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧ Center x P Q t b := by
  classical
  have bp := g.bp
  by_cases ex : ∃ n : ℕ, B < Q-n ∧ Q-n < Q ∧ Shift x (Q-n) (t-(Q-n)) t
  · let b := Q-(Nat.find ex : ℤ)
    have spec : B < b ∧ b < Q ∧ Shift x b (t-b) t := Nat.find_spec ex
    obtain ⟨bb,bq,sq⟩ := spec
    obtain ⟨a,K,y,dep,good,same,lo,hi⟩ := centered_circle g hole bb bq sq
    have le := dep.below cap bq
    refine ⟨b,by omega,?_,le,?_,?_⟩
    · intro p pos lt w
      by_contra! high
      have test : B < Q-(Q-p).toNat ∧ Q-(Q-p).toNat < Q ∧
          Shift x (Q-(Q-p).toNat) (t-(Q-(Q-p).toNat)) t := by
        rw [show Q-((Q-p).toNat:ℤ) = p by omega]
        exact ⟨by omega,lt,w⟩
      have := Nat.find_min' ex test
      dsimp [b] at high
      omega
    · intro near lt
      obtain ⟨l,v,z,other,good',same'⟩ := cap.root g (by omega)
      exact dep.apart g other good same good' same' (by omega) lt near
    · intro eq
      have len := dep.length
      refine ⟨a,t-a-P,y,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [← eq]
        exact good.prim.audit
      · exact same.sub le_rfl (by omega)
      · rw [show a+P-1 = a-1+b by omega]
        exact dep.left
  · refine ⟨B,bp.le,?_,by omega,by omega,by omega⟩
    intro p pos lt w
    by_contra! high
    apply ex
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨high,lt,w⟩
end Centers
end

section
section ObservedWords
open CurlingAudit
variable {w x y z : Line} {Q P B M i j t p r h a b l m n d : ℤ}

structure History (w : Line) (B M : ℤ) : Prop where
  bp : 0 < B
  pad : ∀ i, i < 0 → w i = 0
  law : ∀ i, B ≤ i → LocalRule w i B M
  support : ∀ i, B ≤ i → ∃ d, SqAt w i d
  force : ∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i
  mark : ∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p
def Block (w x : Line) (a b n : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < n → w (a+i) = x (b+i)
def Observed (w x : Line) (Q : ℤ) : Prop :=
  ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q)
def HoleFree (x : Line) (Q : ℤ) : Prop :=
  ∀ i, ∃ p, p < Q ∧ SqAt x i p
lemma Block.rotate (bl : Block w x a b n) (nn : 0 ≤ a) (pr : MinCyc x Q)
    (bound : h+Q ≤ n) (t : ℤ) :
    ∃ u, 0 ≤ u ∧ Block w x u t h := by
  let z := (t-b) % Q
  have zp : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have zq : z < Q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,?_⟩
  intro i lo hi
  rw [add_assoc,bl _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
lemma Observed.factor (obs : Observed w x Q) (pr : MinCyc x Q)
    (small : h ≤ Q) (t : ℤ) : ∃ u, 0 ≤ u ∧ Block w x u t h := by
  obtain ⟨a,b,nn,bl⟩ := obs
  exact bl.rotate nn pr (by omega) t
lemma Block.tail (bl : Block w x a b n) : Tail w x (a+n) (b+n) n := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  exact bl _ (by omega) (by omega)
lemma Block.agree (bl : Block w x a b n) :
    Same (offset w (a-b)) x b (b+n) := by
  intro i lo hi
  change w (a-b+i) = x i
  have e := bl (i-b) (by omega) (by omega)
  rwa [show a+(i-b) = a-b+i by omega,show b+(i-b) = i by omega] at e
lemma History.first (f : History w B M) (g : Circle x Q B M)
    (hp : 0 < h) (occ : ∃ u, 0 ≤ u ∧ Block w x u (t-h) h) :
    ∃ s, 0 ≤ s+(t-h) ∧ First (offset w s) t h ∧ Same (offset w s) x (t-h) t := by
  classical
  have ex : ∃ a : ℕ, Block w x a (t-h) h := by
    obtain ⟨u,nn,bl⟩ := occ
    exact ⟨u.toNat,by rwa [Int.toNat_of_nonneg nn]⟩
  let a := (Nat.find ex : ℤ)
  let s := a-(t-h)
  have eq : s+(t-h) = a := by dsimp [s]; omega
  have nn : 0 ≤ a := by dsimp [a]; omega
  have bl : Block w x a (t-h) h := Nat.find_spec ex
  have same : Same (offset w s) x (t-h) t := bl.agree.sub le_rfl (by omega)
  refine ⟨s,by omega,?_,same⟩
  intro p pp shift
  have earlier : Block w x (a-p) (t-h) h := by
    intro i lo hi
    have e := shift (t-h+i-p) (by omega) (by omega)
    rw [show t-h+i-p+p = t-h+i by omega,same (t-h+i) (by omega) (by omega)] at e
    change w (s+(t-h+i-p)) = _ at e
    rwa [show s+(t-h+i-p) = a-p+i by omega] at e
  have good : 0 ≤ a-p := by
    by_contra! bad
    have e := earlier 0 le_rfl hp
    rw [add_zero,add_zero,f.pad _ bad] at e
    have := (g.law (t-h)).bounds.1
    omega
  have v : Block w x ((a-p).toNat : ℤ) (t-h) h := by rwa [Int.toNat_of_nonneg good]
  have := Nat.find_min' ex v
  dsimp [a] at good
  dsimp [a] at *
  omega
lemma History.offsetLocal (f : History w B M) (hi : B ≤ a+t) :
    LocalRule (offset w a) t B M := by
  have u := f.law _ hi
  refine ⟨u.bounds,?_,?_⟩
  · intro high
    obtain ⟨p,pow,le⟩ := u.high high
    refine ⟨p,⟨pow.1,offset_pat.mpr ?_⟩,le⟩
    rw [show a+(t-offset w a t*p) = a+t-w (a+t)*p by change a+(t-w (a+t)*p) = _; omega]
    exact pow.2
  · intro r p hr le pow
    have v := offset_pat.mp pow.2
    rw [show a+(t-r*p) = a+t-r*p by omega] at v
    exact u.lower r p hr le ⟨pow.1,v⟩
lemma History.offsetSquare (f : History w B M) (hi : B ≤ a+t) :
    SquareAt (offset w a) t := by
  obtain ⟨d,sq⟩ := f.support _ hi
  have u : SqAt (offset w a) t d := offset_square.mpr sq
  exact ⟨d,u.1,fun i lo up => u.2 i lo (by omega)⟩
lemma History.differ (f : History w B M) (g : Circle x Q B M)
    (start : 0 ≤ a+b) (late : B ≤ j-b) (short : j-b < 3*Q)
    (same : Same (offset w a) x b j) (ne : offset w a j ≠ x j) :
    (∃ p, 3*p ≤ a+j ∧ CuAt (offset w a) j p ∧ j-b < 3*p) ∨
      (x j = 3 ∧ ∀ p, CuAt x j p → j-b < 3*p) := by
  have gen : B ≤ a+j := by omega
  have tail := same.tail (i:=j) (h:=j-b) (by omega) le_rfl
  rcases (f.offsetLocal gen).mismatch (g.localRule _) (tail.sub late) ne with
      ⟨hit,low⟩|⟨low,hit⟩
  · obtain ⟨p,fit,cu⟩ := f.mark _ gen hit
    have cube : CuAt (offset w a) j p := offset_cube.mpr cu
    left
    refine ⟨p,fit,cube,?_⟩
    by_contra! bad
    exact g.ban (by omega) low (tail.cube cube bad)
  · right
    refine ⟨hit,?_⟩
    intro p cu
    by_contra! bad
    have forced := f.force _ _ gen (by omega : 3*p ≤ a+j)
      (offset_cube.mp (tail.flip.cube cu bad))
    change w (a+j) = 2 at low
    omega
lemma History.observations (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : B ≤ P)
    (bn : 0 ≤ b) (t : ℤ) : Observations x P Q t b := by
  intro h ph hq
  have pos := g.bp
  have qp := g.prim.1
  obtain ⟨a,nn,first,same⟩ := f.first g (t:=t) (by omega : 0 < h)
    (obs.factor g.prim (by omega) _)
  refine ⟨offset w a,first,same,f.offsetSquare (by omega),
    f.offsetSquare (by omega),?_⟩
  intro j early late known ne
  rcases f.differ g nn (by omega) (by omega) known ne with ⟨p,_,cu,size⟩|⟨hit,no⟩
  · exact ⟨p,cu.1,size,Or.inl (fun i lo hi => cu.2 i lo (by omega))⟩
  · obtain ⟨p,lt,cu⟩ := g.least hit
    have le := cap.upper _ _ hit lt cu
    exact ⟨p,cu.1.1,no _ cu.1,Or.inr ⟨by omega,lt,
      fun i lo hi => cu.1.2 i lo (by omega)⟩⟩

theorem History.holeless (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : 100*B < P) :
    HoleFree x Q := by
  have bp := g.bp
  have free := observed_holeless g.prim.audit bp big (cap.ratio g (by omega))
    g.auditGap (cap.discrepancies g (by omega)) (by
      intro t hole
      obtain ⟨b,bn,cap',center⟩ := cap.center g big hole
      exact ⟨b,bn,cap',center,f.observations obs g cap (by omega) bn t⟩)
  intro i
  obtain ⟨p,pos,lt,shift⟩ := free i
  exact ⟨p,lt,pos,fun j lo hi => shift j lo (by omega)⟩
end ObservedWords
end

section
section Promotion
variable {w x y : Line} {Q R B M a b h n p : ℤ}
def Earliest (w x : Line) (a Q : ℤ) : Prop :=
  ∀ v u, 0 ≤ v → v < a → ¬ Block w x v u (2*Q)
lemma Observed.firstSquare (obs : Observed w x Q) :
    ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q) ∧ Earliest w x a Q := by
  classical
  obtain ⟨u,v,nn,bl⟩ := obs
  have ex : ∃ n : ℕ, ∃ j, Block w x n j (2*Q) :=
    ⟨u.toNat,v,by rwa [Int.toNat_of_nonneg nn]⟩
  obtain ⟨b,e⟩ := Nat.find_spec ex
  refine ⟨_,b,by omega,e,?_⟩
  intro i j nn' lt w'
  exact Nat.find_min ex (show i.toNat < Nat.find ex by omega)
    ⟨j,by rwa [Int.toNat_of_nonneg nn']⟩
lemma Earliest.outside (first : Earliest w x a Q)
    (pr : MinCyc x Q) (bl : Block w x a b n) (long : 2*Q ≤ n) (short : n < 3*Q)
    (fit : 3*p ≤ a+n) (cu : CuAt (offset w (a-b)) (b+n) p)
    (outside : n < 3*p) : False := by
  have pp := cu.1
  have qp := pr.1
  by_cases le : n ≤ 2*p
  · apply first (a-p) b (by omega) (by omega)
    intro i lo hi
    have eq := cu.2 (b+i-p) (by omega) (by omega)
    rw [show b+i-p+p = b+i by omega] at eq
    change w (a-b+(b+i-p)) = w (a-b+(b+i)) at eq
    rw [show a-b+(b+i-p) = a-p+i by omega,show a-b+(b+i) = a+i by omega] at eq
    exact eq.trans (bl i lo (by omega))
  have pat := bl.agree.move pp (cu.2.sub (by omega) le_rfl)
  have eq : p = Q := by
    rcases lt_trichotomy p Q with small|eq|large
    · exact False.elim (pr.forbid pp small pat (by omega))
    · exact eq
    · exact False.elim (pr.forbidAbove large (by omega) pat (by omega))
  subst p
  apply first (a-1) (b-1) (by omega) (by omega)
  intro i lo hi
  by_cases zero : i = 0
  · subst i
    have e := cu.2 (b-1) (by omega) (by omega)
    change w (a-b+(b-1)) = w (a-b+(b-1+Q)) at e
    rw [show a-b+(b-1) = a-1 by omega,show a-b+(b-1+Q) = a+(Q-1) by omega] at e
    rw [add_zero,add_zero,e,bl _ (by omega) (by omega),
      show b+(Q-1) = b-1+Q by omega,← pr.2.1 _]
  rw [show a-1+i = a+(i-1) by omega,show b-1+i = b+(i-1) by omega]
  exact bl _ (by omega) (by omega)
lemma Earliest.extend (first : Earliest w x a Q) (f : History w B M)
    (g : Circle x Q B M) (nn : 0 ≤ a) (bl : Block w x a b n)
    (long : 2*Q ≤ n) (short : n < 3*Q) : Block w x a b (n+1) := by
  intro i lo hi
  by_cases old : i < n
  · exact bl _ lo old
  have eq : i = n := by omega
  subst i
  by_contra ne
  have bq := g.bq
  have qp := g.prim.1
  have diff : offset w (a-b) (b+n) ≠ x (b+n) := by
    change w (a-b+(b+n)) ≠ _
    rwa [show a-b+(b+n) = a+n by omega]
  rcases f.differ g (by omega : 0 ≤ a-b+b) (by omega) (by omega) bl.agree diff with
      ⟨p,fit,cu,size⟩|⟨hit,forbid⟩
  · exact first.outside g.prim bl long short (by omega) cu (by omega)
  · obtain ⟨p,lt,cu⟩ := (g.law _).mark hit
    have := g.cubeSmall lt cu
    have := forbid _ cu
    omega

theorem Observed.promote (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) : ∃ a b, 0 ≤ a ∧ Block w x a b (3*Q) := by
  obtain ⟨a,b,nn,bl,first⟩ := obs.firstSquare
  have qp := g.prim.1
  have all (k : ℕ) (le : k ≤ Q) : Block w x a b (2*Q+k) := by
    induction k with
    | zero => simpa using bl
    | succ k ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact first.extend f g nn (ih (by omega)) (by omega) (by omega)
  refine ⟨a,b,nn,?_⟩
  have h := all Q.toNat (by omega)
  rwa [show 2*Q+(Q.toNat:ℤ) = 3*Q by omega] at h
def Inside (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+2*R)
def Cubed (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+3*R)
lemma Cubed.inside (h : Cubed x y R) (pos : 0 < R) : Inside x y R := by
  obtain ⟨a,e⟩ := h
  exact ⟨a,e.sub le_rfl (by omega)⟩
lemma Observed.subsquare (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) (small : R < Q) (sub : Inside x y R) :
    Observed w y R := by
  obtain ⟨a,b,nn,bl⟩ := obs.promote f g
  obtain ⟨t,e⟩ := sub
  obtain ⟨u,un,part⟩ := bl.rotate nn g.prim (by omega : 2*R+Q ≤ 3*Q) t
  exact ⟨u,t,un,fun i lo hi => (part i lo hi).trans (e _ (by omega) (by omega))⟩
end Promotion
end

section
section Closure
variable {w x y : Line} {Q P B M R h t p : ℤ}
lemma Cap.count (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) :
    Q.toNat ≤ (M-1).toNat ^ h.toNat := by
  let code : Fin Q.toNat → Fin h.toNat → Fin (M-1).toNat :=
    fun i j => ⟨(x (i.val+j.val : ℤ) - 2).toNat,by
      have := (g.law (i.val+j.val : ℤ)).bounds
      omega⟩
  have distinct (i j : Fin Q.toNat) (lt : i.val < j.val) (same : code i = code j) : False := by
    have jq := j.isLt
    apply cap.distinct g big len (d:=(j.val:ℤ)-i.val) (a:=i.val) (by omega) (by omega)
    intro u lo hi
    let v : Fin h.toNat := ⟨(u-i.val).toNat,by omega⟩
    have e := congrArg Fin.val (congrFun same v)
    change (x (i.val+v.val : ℤ)-2).toNat = (x (j.val+v.val : ℤ)-2).toNat at e
    have eq : (v.val:ℤ) = u-i.val := by dsimp [v]; omega
    rw [show (i.val+v.val : ℤ) = u by omega,
      show (j.val+v.val : ℤ) = u+(j.val-i.val) by omega] at e
    have := (g.law u).bounds
    have := (g.law (u+((j.val:ℤ)-i.val))).bounds
    omega
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (distinct _ _ lt e)
    · exact Fin.ext eq
    · exact False.elim (distinct _ _ gt e.symm)
  have count := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_pi_const,Fintype.card_fin,Fintype.card_fin] at count
def cutoff (B M : ℤ) : ℤ :=
  max (100*B) (((M-1).toNat ^ (300*B).toNat : ℕ) : ℤ)
lemma cutoff_ge (B M : ℤ) : 100*B ≤ cutoff B M := le_max_left _ _
lemma Cap.large (cap : Cap x Q P) (g : Circle x Q B M) (late : cutoff B M < Q) :
    100*B < P := by
  by_contra! bad
  have bp := g.bp
  have count := cap.count g (h:=300*B) (by omega) (by omega)
  unfold cutoff at late
  omega

theorem History.closed (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (late : cutoff B M < Q) :
    HoleFree x Q := by
  obtain ⟨P,cap⟩ := g.cap top
  exact f.holeless obs g cap (cap.large g late)
lemma leastSquare (w : SqAt x t p) : ∃ d, d ≤ p ∧ Short x t d := by
  classical
  have e : ∃ n : ℕ, SqAt x t n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : SqAt x t r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
end Closure
end

section
section Transport
variable {x y z : Line} {Q B M a K t c p m l r i b k : ℤ}
def Inherited (x : Line) (Q B M t l m : ℤ) : Prop :=
  ∃ y R j, m ≤ R ∧ R < Q ∧ 5*R < 2*Q ∧ (∀ P, Cap x Q P → R ≤ P) ∧
    Circle y R B M ∧ Cubed x y R ∧ Tail x y t j l
lemma Inherited.weaken (h : Inherited x Q B M t l m) (le : b ≤ m) (sz : k ≤ l) :
    Inherited x Q B M t k b := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail⟩ := h
  exact ⟨y,R,j,le.trans lo,lt,ratio,cap,g,cu,tail.sub sz⟩
lemma Inherited.ofTail (h : Inherited x Q B M c l m) (tail : Tail x x t c l) :
    Inherited x Q B M t l m := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,u⟩ := h
  exact ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail.trans u⟩
lemma Departure.send (dep : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (good : Circle y p B M) (same : Same x y a K)
    (lo : a+l ≤ c) (hi : c ≤ K) : Inherited x Q B M c l p :=
  ⟨y,p,c,le_rfl,lt,dep.ratio g lt,fun _ cap => dep.below cap lt,
    good,⟨a,same.sub le_rfl dep.length⟩,same.tail lo hi⟩
lemma Departure.rotate (dep : Departure x a K p B) (pr : MinCyc y p)
    (same : Same x y a K) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    ∃ v, a+l ≤ v ∧ v ≤ a+2*p ∧ Tail x x c v l := by
  let v := a+l+(c-(a+l)) % p
  have nn := Int.emod_nonneg (c-(a+l)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (c-(a+l)) pr.1
  have len := dep.length
  have pos := pr.1
  have rel : p ∣ c-v := by
    rw [show c-v = c-(a+l)-(c-(a+l)) % p by dsimp [v]; omega]
    exact Int.dvd_self_sub_emod
  have vl : a+l ≤ v := by dsimp [v]; omega
  have vh : v ≤ a+2*p := by dsimp [v]; omega
  exact ⟨v,vl,vh,(same.tail lo hi).trans
    ((pr.2.1.matchCut rel l).flip.trans (same.flip.tail vl (by omega)))⟩
lemma Departure.carry (g : Circle x Q B M) (dep : Departure x a K p B)
    (big : B < p) (lt : p < Q) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  suffices aux : ∀ n : ℕ, ∀ p a K c, Q-p ≤ n → Departure x a K p B →
      B < p → p < Q → a+l ≤ c → c ≤ K → l ≤ p → Inherited x Q B M c l p from
    aux (Q-p).toNat p a K c (by omega) dep big lt lo hi sz
  intro n
  induction n with
  | zero => intro p a K c bound _ _ lt; omega
  | succ n ih =>
    intro p a K c bound w bp pq lc ck lp
    obtain ⟨y,pr,same⟩ := w.root
    rcases w.lift g bp pq pr same with good|⟨i,r,v⟩
    · exact w.send g pq good same lc ck
    obtain ⟨j,jl,jh,tail⟩ := w.rotate pr same lc ck lp
    have gt := v.gt
    have st := v.lo
    have ed := v.hi
    obtain ⟨a',K',le,ge,dep'⟩ := g.enclose v.cube.1 (by omega) v.lt
    have h := ih r a' K' j (by omega) dep' (by omega) v.lt (by omega) (by omega) (by omega)
    exact (h.weaken gt.le le_rfl).ofTail tail
lemma CuAt.carry (cu : CuAt x i p) (g : Circle x Q B M)
    (bp : B < p) (pq : p < Q) (lo : i-3*p+l ≤ c) (hi : c ≤ i) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  obtain ⟨a,K,u,v,dep⟩ := g.enclose cu bp.le pq
  exact dep.carry g bp pq (by omega) (by omega) sz
lemma Cubed.realize (cu : Cubed x y r) (pr : MinCyc y r) (sz : l ≤ 2*r) (i : ℤ) :
    ∃ j, Tail y x i j l := by
  obtain ⟨a,same⟩ := cu
  let j := a+2*r+(i-(a+2*r)) % r
  have nn := Int.emod_nonneg (i-(a+2*r)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (i-(a+2*r)) pr.1
  have rel : r ∣ i-j := by
    rw [show i-j = i-(a+2*r)-(i-(a+2*r)) % r by dsimp [j]; omega]
    exact Int.dvd_self_sub_emod
  exact ⟨j,(pr.2.1.matchCut rel l).flip.trans
    (same.flip.tail (by dsimp [j]; omega) (by dsimp [j]; omega))⟩
end Transport
end

section
section LastGapBase
variable {x y : Line} {d Q B M p v a b t l k K r m u : ℤ}
def NoTwo (x : Line) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → x i ≠ 2
lemma NoTwo.sub (v : NoTwo x a b) (lo : a ≤ l) (hi : u ≤ b) : NoTwo x l u :=
  fun i left right => v i (lo.trans left) (lt_of_lt_of_le right hi)
lemma NoTwo.extend (v : NoTwo x (t-p) b) (pos : 0 < p)
    (pat : Pat x a t p) (endLe : t ≤ b) : NoTwo x a b := by
  suffices aux : ∀ n : ℕ, ∀ i, a ≤ i → i < b → t-p-i ≤ n → x i ≠ 2 from
    fun i lo hi => aux (t-p-i).toNat i lo hi (by omega)
  intro n
  induction n with
  | zero => intro i lo hi le; exact v i (by omega) hi
  | succ n ih =>
    intro i lo hi le
    by_cases late : t-p ≤ i
    · exact v i late hi
    rw [pat i lo (by omega)]
    exact ih _ (by omega) (by omega) (by omega)
end LastGapBase
end

section
section Terminal
variable {x y : Line} {Q B M d p a K b t i r s : ℤ}
lemma offset_power : Power (offset x a) i r p ↔ Power x (a+i) r p := by
  unfold Power
  rw [offset_pat,show a+(i-r*p) = a+i-r*p by omega]
end Terminal
end

section
section ChronologicalLift

/- The recurrence after a finite initial segment -/

structure Actual (w : Line) (B M : ℤ) : Prop extends History w B M where
  top : 3 ≤ M
  strong : ∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i
  windows : ∀ i, 2*B ≤ i → Window w i B M
variable {w x : Line} {a t B M p q d i j c l k h : ℤ}
lemma Actual.least (A : Actual w B M) (late : B ≤ i) (hit : w i = 3) :
    ∃ r, 3*r ≤ i ∧ LeastCu w i r := by
  obtain ⟨p,fit,cu⟩ := A.mark i late hit
  obtain ⟨r,le,least⟩ := leastCube cu
  exact ⟨r,by omega,least⟩

structure ContainsWord (w : Line) (c l t p : ℤ) : Prop where
  hit : w t = 3
  cube : LeastCu w t p
  fit : 3*p ≤ t
  long : l ≤ p
  part : ∃ j, t-3*p+l ≤ j ∧ j ≤ t ∧ Tail w w c j l
lemma ContainsWord.rotate (h : ContainsWord w c l t p) :
    ∃ j, t-3*p+l ≤ j ∧ j ≤ t-p ∧ Tail w w c j l := by
  obtain ⟨j,lo,hi,copy⟩ := h.part
  by_cases early : j ≤ t-p
  · exact ⟨j,lo,early,copy⟩
  have size := h.long
  have v := h.cube.1.2.tail (i:=j-p) (h:=l) (by omega) (by omega)
  rw [sub_add_cancel] at v
  exact ⟨j-p,by omega,by omega,copy.trans v.flip⟩
lemma Actual.earliest_root (A : Actual w B M) (big : B < l)
    (u : ContainsWord w c l t p)
    (first : ∀ i r, i < t → ¬ ContainsWord w c l i r) :
    ∃ y, Circle y p B M ∧ Same w y (t-3*p) t := by
  have len := u.long
  have fit := u.fit
  have bp := A.bp
  obtain ⟨y,pr,same⟩ := u.cube.root
  refine ⟨y,makeCircle A.bp (by omega) (by have := A.top; omega : 2 ≤ M)
    pr same ?_,same⟩
  intro i lo hi
  have law := A.law i (by omega)
  refine ⟨law.bounds,fun r d hr _ bound pow => A.strong i r d
    (by omega) hr (by omega) pow,?_,law.high,A.windows i (by omega)⟩
  intro hit
  obtain ⟨r,rfit,least⟩ := A.least (by omega : B ≤ i) hit
  by_cases small : r < p
  · exact ⟨r,small,least.1⟩
  obtain ⟨j,left,right,copy⟩ := u.rotate
  exact False.elim (first i r hi ⟨hit,least,rfit,by omega,j,by omega,by omega,copy⟩)

theorem Actual.lift (A : Actual w B M) (big : B < l)
    (u : ContainsWord w c l t p) :
    ∃ y r i j, i ≤ t ∧ w i = 3 ∧ 3*r ≤ i ∧ LeastCu w i r ∧ l ≤ r ∧
      Circle y r B M ∧ Observed w y r ∧ Tail w y c j l := by
  classical
  have fit := u.fit
  have pos := u.cube.1.1
  have ex : ∃ n : ℕ, ∃ r, ContainsWord w c l n r :=
    ⟨t.toNat,p,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ t)]⟩
  obtain ⟨r,v⟩ := Nat.find_spec ex
  have low := Nat.find_min' ex (m:=t.toNat)
    ⟨p,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ t)]⟩
  have first (i q : ℤ) (lt : i < Nat.find ex) (other : ContainsWord w c l i q) :
      False := by
    have start := other.fit
    have qp := other.cube.1.1
    exact Nat.find_min ex (show i.toNat < Nat.find ex by omega)
      ⟨q,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i)]⟩
  obtain ⟨y,g,e⟩ := A.earliest_root big v first
  obtain ⟨j,lo,hi,tail⟩ := v.part
  have st := v.fit
  have rp := g.prim.1
  exact ⟨y,r,_,j,by omega,v.hit,st,v.cube,v.long,g,
    ⟨(Nat.find ex:ℤ)-3*r,(Nat.find ex:ℤ)-3*r,by omega,
      fun _ l u => e _ (by omega) (by omega)⟩,tail.trans (e.tail lo hi)⟩
lemma Actual.expose (A : Actual w B M) (tail : Tail w w i j h)
    (big : B ≤ h) (lo : h ≤ i) (hi : h ≤ j) (ne : w i ≠ w j) :
    ∃ a p, (a = i ∨ a = j) ∧ w a = 3 ∧ 3*p ≤ a ∧ LeastCu w a p ∧ h < 3*p := by
  rcases (A.law i (by omega)).mismatch (A.law j (by omega))
      (tail.sub big) ne with ⟨hit,low⟩ | ⟨low,hit⟩
  · obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ i) hit
    refine ⟨i,p,Or.inl rfl,hit,fit,least,?_⟩
    by_contra! small
    have := A.force _ _ (by omega : B ≤ j) (by omega) (tail.cube least.1 small)
    omega
  obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ j) hit
  refine ⟨j,p,Or.inr rfl,hit,fit,least,?_⟩
  by_contra! small
  have := A.force _ _ (by omega : B ≤ i) (by omega) (tail.flip.cube least.1 small)
  omega
lemma Actual.mismatch (A : Actual w B M) (sq : SqAt w t d)
    (fit : 2*d ≤ t) (large : B < d) :
    ∃ j, 0 ≤ j ∧ j < d+B ∧ w (t-d+j) ≠ w (t-d+j+d) ∧
      Pat w (t-2*d) (t-d+j+d) d := by
  classical
  have pos := sq.1
  have bp := A.bp
  have top := A.top
  obtain ⟨u,lo,hi,low⟩ := A.windows (t+d+B) (by omega) 2 le_rfl (by omega)
  have ex : ∃ n : ℕ, (n:ℤ) < d+B ∧ w (t-d+n) ≠ w (t-d+n+d) := by
    by_contra! all
    have pattern : Pat w (t-d) (t+d+B) d := by
      intro i l h
      have e := all (i-(t-d)).toNat (by omega)
      rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega] at e
    have cu : CuAt w u d := ⟨pos,(sq.2.unite pattern (by omega)).sub (by omega) hi.le⟩
    have := A.force u d (by omega) (by omega) cu
    omega
  obtain ⟨lt,ne⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,by omega,lt,ne,sq.2.unite (c:=t-d) ?_ (by omega)⟩
  intro i l h
  by_contra bad
  refine Nat.find_min ex (show (i-(t-d)).toNat < Nat.find ex by omega) ⟨by omega,?_⟩
  rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega]
end ChronologicalLift
end

section
section Markers
variable {w x y : Line} {Q B M t m u v c i p : ℤ}
def Hard (x : Line) (t m : ℤ) : Prop :=
  ∀ j, Tail x x t j m → ∀ d, SqAt x j d → m ≤ d
lemma Hard.move (hard : Hard x t m) (cu : Cubed x y p) (pr : MinCyc y p)
    (len : m ≤ p) (tail : Tail x y t u m) : Hard y u m := by
  intro i copy d sq
  by_contra! small
  obtain ⟨j,atJ⟩ := cu.realize pr (le_refl (2*p)) i
  have pos := pr.1
  have old := (tail.trans copy).trans (atJ.sub (by omega))
  exact (not_le_of_gt small) (hard j old d (atJ.sq sq (by omega)))
lemma Tail.square (copy : Tail x x c (c+p) m) (pos : 0 < p) (len : p ≤ m) :
    SqAt x (c+p) p := by
  refine ⟨pos,?_⟩
  intro j lo hi
  have e := copy (j-c) (by omega) (by omega)
  rwa [show c+(j-c) = j by omega,show c+p+(j-c) = j+p by omega] at e
lemma Hard.period (hard : Hard x t m) (tail : Tail x x t c m)
    (cu : CuAt x i p) (lo : i-3*p+m ≤ c) (hi : c ≤ i) : m ≤ p := by
  by_cases fit : i-p ≤ c
  · exact hard c tail p (cu.square fit hi)
  by_contra! small
  have copy := cu.2.tail (i:=c) (h:=m) lo (by omega)
  exact (not_le_of_gt small) (hard _ (tail.trans copy) p (copy.square cu.1 small.le))
lemma Hard.descend (hard : Hard x t m) (g : Circle x Q B M)
    (free : HoleFree x Q) (big : B < m) :
    ∃ y r j, m ≤ r ∧ r < Q ∧ Circle y r B M ∧ Cubed x y r ∧ Hard y j m := by
  obtain ⟨d,dq,sq⟩ := free t
  have dp := sq.1
  have md := hard _ (Tail.refl _ _ _) _ sq
  obtain ⟨j,jp,ne,pat⟩ := g.prim.firstMismatch dp dq (t-d)
  have long := sq.2.unite pat (by omega)
  obtain ⟨i,p,side,_,lt,cu,size⟩ := g.diverge
    (long.tail (i:=t-d+j) (h:=m+j) (by omega) (by omega)) (by omega) ne
  have tail : Tail x x t (i-j) m := by
    rcases side with ⟨e,_⟩|⟨e,_⟩
    · rw [show i-j = t-d by omega]
      exact sq.tail.flip.sub md
    · rw [show i-j = t by omega]
      exact Tail.refl _ _ _
  have mp := hard.period tail cu.1 (by omega) (by omega)
  obtain ⟨y,r,u,pr,rq,_,_,good,cube,copy⟩ :=
    cu.1.carry g (by omega) lt (c:=i-j) (l:=m) (by omega) (by omega) mp
  exact ⟨y,r,u,mp.trans pr,rq,good,cube,hard.move cube good.prim (mp.trans pr)
    (tail.trans copy)⟩

theorem History.hard_bound (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (hard : Hard x t m) :
    m ≤ cutoff B M := by
  have sz := hard t (Tail.refl x t m) Q ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  by_contra! bad
  have bp := g.bp
  have k := cutoff_ge B M
  suffices aux : ∀ n : ℕ, ∀ x (Q t : ℤ), Q ≤ n → m ≤ Q → Observed w x Q →
      Circle x Q B M → Hard x t m → False from
    aux Q.toNat x Q t (by omega) sz obs g hard
  intro n
  induction n with
  | zero => intro x Q t le len; omega
  | succ n ih =>
    intro z R u le len seen good h
    have free := f.closed top seen good (by omega)
    obtain ⟨y,r,j,mr,lt,gy,cube,next⟩ := h.descend good free (by omega)
    exact ih y r j (by omega) mr (seen.subsquare f good lt (cube.inside gy.prim.1)) gy next

theorem History.completion (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (t : ℤ) (late : cutoff B M < m) :
    ∃ j d, Tail x x t j m ∧ d < m ∧ SqAt x j d := by
  by_contra no
  apply (not_le_of_gt late)
  refine f.hard_bound (t:=t) top obs g ?_
  intro j tail d sq
  exact le_of_not_gt (fun lt => no ⟨j,d,tail,lt,sq⟩)
end Markers
end

section
section HistoryPowers
variable {w : Line} {t j d B M P r p : ℤ}
lemma History.square_fits (f : History w B M) (late : 2*B ≤ t)
    (sq : SqAt w t d) : 2*d ≤ t := by
  have pos := sq.1
  have bp := f.bp
  by_contra! bad
  by_cases far : t ≤ d
  · have eq := sq.2 (t-1-d) (by omega) (by omega)
    rw [show t-1-d+d = t-1 by omega,f.pad _ (by omega)] at eq
    have := (f.law (t-1) (by omega)).bounds
    omega
  have eq := sq.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at eq
  have := (f.law (-1+d) (by omega)).bounds
  omega
end HistoryPowers
end

section
section Canonical
variable {x y z : Line} {Q P B M a b c m p d i j h R : ℤ}
lemma Block.flip (e : Block x y a b m) : Block y x b a m :=
  fun _ lo hi => (e _ lo hi).symm
lemma Block.sub (e : Block x y a b m) (le : h ≤ m) : Block x y a b h :=
  fun _ lo hi => e _ lo (hi.trans_le le)
lemma Block.trans (e : Block x y a b m) (g : Block y z b c m) : Block x z a c m :=
  fun _ lo hi => (e _ lo hi).trans (g _ lo hi)
lemma Tail.block (e : Tail x y (a+m) (b+m) m) : Block x y a b m := by
  intro i lo hi
  have cmp := e (i-m) (by omega) (by omega)
  rwa [show a+m+(i-m) = a+i by omega,show b+m+(i-m) = b+i by omega] at cmp
lemma Block.cube (e : Block x y a b m) (cu : CuAt x (a+j) p)
    (lo : 3*p ≤ j) (hi : j ≤ m) : CuAt y (b+j) p :=
  (e.sub hi).tail.cube cu lo
end Canonical
end

section
section RepeatedWords
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}
lemma Actual.diverge (A : Actual w B M) (low : m ≤ i) (big : B < m)
    (diff : i < j) (copy : Tail w w i j m) :
    ∃ k, 0 ≤ k ∧ w (i+k) ≠ w (j+k) ∧ Tail w w (i+k) (j+k) (m+k) := by
  classical
  have bp := A.bp
  have ex : ∃ n : ℕ, w (i+n) ≠ w (j+n) := by
    by_contra! all
    have top := A.top
    obtain ⟨z,lo,hi,two⟩ := A.windows (i+3*(j-i)+B) (by omega) 2 le_rfl (by omega)
    have cube : CuAt w z (j-i) := by
      refine ⟨by omega,?_⟩
      intro u left right
      have e := all (u-i).toNat
      rwa [show i+((u-i).toNat:ℤ) = u by omega,
        show j+((u-i).toNat:ℤ) = u+(j-i) by omega] at e
    have := A.force z (j-i) (by omega) (by omega) cube
    omega
  let k : ℤ := Nat.find ex
  refine ⟨k,by dsimp [k]; omega,Nat.find_spec ex,?_⟩
  intro u lo hi
  rw [add_assoc,add_assoc]
  by_cases neg : k+u < 0
  · exact copy _ (by omega) neg
  have eq : k = (Nat.find ex:ℤ) := rfl
  have v := not_not.mp (Nat.find_min ex (show (k+u).toNat < Nat.find ex by omega))
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ k+u)] at v
end RepeatedWords
end

section
section FirstDeparture
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}

structure Jump (w : Line) (a p : ℤ) : Prop where
  start : 0 ≤ a
  low : w a = 2
  high : w (a+3*p) = 3
  least : LeastCu w (a+3*p) p
end FirstDeparture
end

section
section DepartureBounds
variable {w : Line} {B M a p q : ℤ}
lemma Jump.double (u : Jump w a p) (v : Jump w a q) (lt : p < q) : 2*p < q := by
  by_contra! bad
  have pp := u.least.1.1
  have big := v.least.1.2
  have small := u.least.1.2
  have e := big (a+3*p-q) (by omega) (by omega)
  rw [sub_add_cancel,u.high] at e
  have f := small (a+2*p-q) (by omega) (by omega)
  rw [show a+2*p-q+p = a+3*p-q by omega,e] at f
  have h := big (a+2*p-q) (by omega) (by omega)
  rw [sub_add_cancel,f] at h
  have g := small (a+p) (by omega) (by omega)
  rw [show a+p+p = a+2*p by omega,← h] at g
  have z := small a (by omega) (by omega)
  rw [u.low,g] at z
  omega

theorem Actual.separate (A : Actual w B M) (u : Jump w a p) (v : Jump w a q)
    (large : 2*B ≤ p) (lt : p < q) : ¬ Tail w w (a+p) (a+q) B := by
  intro copy
  have bp := A.bp
  have nn := u.start
  have top := A.top
  have gap := u.double v lt
  obtain ⟨i,lo,hi,low⟩ := A.windows (a+p) (by omega) 2 le_rfl (by omega)
  have big := v.least.1.2
  have small := u.least.1.2
  have mirror : Pat w (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have eq := copy (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at eq
      exact eq.symm
    have eq := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at eq
    exact eq.symm.trans (small _ (by omega) (by omega))
  have cu : CuAt w (i+q+2*p) p := ⟨by omega,mirror.sub (by omega) (by omega)⟩
  have force := A.force _ _ (by omega : B ≤ i+q+2*p) (by omega) cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (small i (by omega) (by omega)).trans (small (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,low] at eq
  omega
lemma unique_bound {α : Type} (r : α → ℤ → Prop) (s : Finset α)
    (un : ∀ x p q, r x p → r x q → p = q) :
    ∃ N : ℤ, ∀ x ∈ s, ∀ p, r x p → p ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases yes : ∃ p, r a p
    · obtain ⟨p,hit⟩ := yes
      refine ⟨max N p,?_⟩
      intro x hx q v
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x
        rw [un _ _ _ v hit]
        exact le_max_right _ _
      exact (bound _ mem q v).trans (le_max_left _ _)
    refine ⟨N,?_⟩
    intro x hx q v
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x
      exact False.elim (yes ⟨q,v⟩)
    exact bound _ mem q v
lemma Actual.fixed (A : Actual w B M) (a : ℤ) :
    ∃ N : ℤ, ∀ p, Jump w a p → p ≤ N := by
  let digit := Fin B.toNat → Fin (M+1).toNat
  let R (x : digit) (p : ℤ) := Jump w a p ∧ 2*B ≤ p ∧
    ∀ i : Fin B.toNat, w (a+p-B+i.val) = (x i).val
  have same (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : Tail w w (a+p) (a+q) B := by
    intro i lo hi
    let k : Fin B.toNat := ⟨(B+i).toNat,by omega⟩
    have eq := (u.2.2 k).trans (v.2.2 k).symm
    have val : (k.val:ℤ) = B+i := by dsimp [k]; omega
    rwa [show a+p-B+k.val = a+p+i by omega,show a+q-B+k.val = a+q+i by omega] at eq
  have unique (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact False.elim (A.separate u.1 v.1 u.2.1 lt (same x p q u v))
    · exact eq
    exact False.elim (A.separate v.1 u.1 v.2.1 gt (same x q p v u))
  obtain ⟨N,all⟩ := unique_bound R Finset.univ unique
  refine ⟨max N (2*B),?_⟩
  intro p jump
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  have nn := jump.start
  have law (i : Fin B.toNat) := (A.law (a+p-B+i.val) (by omega)).bounds
  let x : digit := fun i => ⟨(w (a+p-B+i.val)).toNat,by have := law i; omega⟩
  refine (all x (Finset.mem_univ x) p ⟨jump,by omega,?_⟩).trans (le_max_left _ _)
  intro i
  dsimp [x]
  have := law i
  omega

theorem Actual.bounded_starts (A : Actual w B M) (n : ℕ) :
    ∃ N : ℤ, ∀ a p : ℤ, a ≤ n → Jump w a p → p ≤ N := by
  induction n with
  | zero =>
    obtain ⟨N,all⟩ := A.fixed 0
    refine ⟨N,?_⟩
    intro a p le h
    have := h.start
    rw [show a = 0 by omega] at h
    exact all p h
  | succ n ih =>
    obtain ⟨L,first⟩ := ih
    obtain ⟨N,all⟩ := A.fixed (n+1:ℕ)
    refine ⟨max L N,?_⟩
    intro a p le h
    by_cases earlier : a ≤ n
    · exact (first _ p earlier h).trans (le_max_left _ _)
    rw [show a = ((n+1:ℕ):ℤ) by omega] at h
    exact (all p h).trans (le_max_right _ _)
end DepartureBounds
end

section
section InternalSupport
variable {w : Line} {B M a p t d : ℤ}
lemma History.cube_fits (f : History w B M) (late : 2*B ≤ t)
    (cu : CuAt w t d) : 3*d ≤ t := by
  have sq := f.square_fits late (cu.square (a:=t) (by have := cu.1; omega) le_rfl)
  by_contra! bad
  have bp := f.bp
  have e := cu.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at e
  have u := cu.2 (-1+d) (by omega) (by omega)
  have := (f.law (-1+d+d) (by omega)).bounds
  omega
lemma Actual.slide (A : Actual w B M) (nn : 0 ≤ a) (big : 2*B ≤ p)
    (cu : CuAt w (a+3*p) p) : ∃ s, a ≤ s ∧ s < a+B ∧ Jump w s p := by
  classical
  have bp := A.bp
  have top := A.top
  obtain ⟨i,lo,hi,two⟩ := A.windows (a+3*p+B) (by omega) 2 le_rfl (by omega)
  have extend (k : ℤ) (kp : 0 ≤ k)
      (eq : ∀ j, 0 ≤ j → j < k → w (a+2*p+j) = w (a+3*p+j)) :
      CuAt w (a+3*p+k) p := by
    refine ⟨cu.1,?_⟩
    intro j l r
    by_cases early : j+p < a+3*p
    · exact cu.2 j (by omega) early
    have e := eq (j-(a+2*p)) (by omega) (by omega)
    rwa [show a+2*p+(j-(a+2*p)) = j by omega,show a+3*p+(j-(a+2*p)) = j+p by omega] at e
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ w (a+2*p+n) ≠ w (a+3*p+n) := by
    by_contra! all
    have v : CuAt w i p := by
      have h := extend (i-(a+3*p)) (by omega) (by
        intro j l r
        have e := all j.toNat (by omega)
        rwa [Int.toNat_of_nonneg l] at e)
      rwa [show a+3*p+(i-(a+3*p)) = i by omega] at h
    have := A.force i p (by omega) (by omega) v
    omega
  let k : ℤ := Nat.find ex
  have kn : k = (Nat.find ex:ℤ) := rfl
  obtain ⟨kb,ne⟩ := Nat.find_spec ex
  have v := extend k (by omega) (by
    intro j l r
    have eq : ¬ (w (a+2*p+j.toNat) ≠ w (a+3*p+j.toNat)) :=
      fun bad => Nat.find_min ex (show j.toNat < Nat.find ex by omega) ⟨by omega,bad⟩
    rw [Int.toNat_of_nonneg l] at eq
    exact not_not.mp eq)
  let u := a+3*p+k
  have un : u = a+3*p+k := rfl
  change CuAt w u p at v
  change w (a+2*p+k) ≠ w (a+3*p+k) at ne
  rw [show a+2*p+k = u-p by omega,← un] at ne
  have back := v.2.tail (i:=u-p) (h:=B) (by omega) (by omega)
  rw [sub_add_cancel] at back
  have diff := (A.law (u-p) (by omega)).mismatch (A.law u (by omega)) back ne
  have force := A.force u p (by omega) (by omega) v
  have low : w (u-p) = 2 := by omega
  have least : LeastCu w u p := by
    refine ⟨v,?_⟩
    intro r lt other
    obtain ⟨d,_,small⟩ := v.earlier other lt
    have room := A.cube_fits (by omega : 2*B ≤ u-p) small
    have := A.force _ _ (by omega) room small
    omega
  have start : w (u-3*p) = 2 := by
    rw [v.2 _ (by omega) (by omega),v.2 (u-3*p+p) (by omega) (by omega),
      show u-3*p+p+p = u-p by omega,low]
  exact ⟨u-3*p,by omega,by omega,by omega,start,by rw [sub_add_cancel]; omega,
    by rwa [sub_add_cancel]⟩

theorem Actual.initial_cubes (A : Actual w B M) (n : ℕ) :
    ∃ K : ℤ, 2*B ≤ K ∧ ∀ a p : ℤ, 0 ≤ a → a ≤ n → CuAt w (a+3*p) p → p ≤ K := by
  obtain ⟨L,bound⟩ := A.bounded_starts (n+B.toNat)
  refine ⟨max L (2*B),le_max_right _ _,?_⟩
  intro a p nn le cu
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  obtain ⟨s,_,hi,jump⟩ := A.slide nn (by omega) cu
  exact (bound s p (by omega) jump).trans (le_max_left _ _)

structure Internal (w : Line) (a K B : ℤ) : Prop where
  nn : 0 ≤ a
  bound : 2*B ≤ K
  cap : ∀ p, CuAt w (a+3*p) p → p ≤ K
  inside : ∀ j p, 3*K < j → CuAt w (a+j) p → 3*p < j

theorem Actual.internal (A : Actual w B M) (n : ℕ) :
    ∃ K, ∀ a : ℤ, 0 ≤ a → a ≤ n → Internal w a K B := by
  obtain ⟨K,ge,bound⟩ := A.initial_cubes n
  refine ⟨K,?_⟩
  intro a nn le
  refine ⟨nn,ge,fun p => bound a p nn le,?_⟩
  intro j p late cu
  have bp := A.bp
  have room := A.cube_fits (by omega : 2*B ≤ a+j) cu
  by_contra! bad
  have := bound (a+j-3*p) p (by omega) (by omega) (by rwa [sub_add_cancel])
  omega
end InternalSupport
end

section
section TailCoverage
variable {w : Line} {a b t n B M K : ℤ}
lemma Actual.later (A : Actual w B M) (n : ℤ) :
    ∃ N : ℤ, ∀ a, N < a → ∃ b, a < b ∧ Block w w a b n := by
  let Alphabet := Fin n.toNat → Fin (M+1).toNat
  let label (a : ℤ) (ha : B ≤ a) : Alphabet := fun k =>
    ⟨(w (a+k.val)).toNat,by
      have := (A.law (a+k.val) (by omega)).bounds
      omega⟩
  let last (x : Alphabet) (a : ℤ) := (∃ ha, label a ha = x) ∧
    ∀ b, a < b → ¬ Block w w a b n
  have order (x : Alphabet) (i j : ℤ) (l : last x i) (r : last x j) : j ≤ i := by
    by_contra! bad
    obtain ⟨⟨hi,u⟩,none⟩ := l
    obtain ⟨⟨hj,v⟩,_⟩ := r
    apply none _ bad
    intro k lo up
    let d : Fin n.toNat := ⟨k.toNat,by omega⟩
    have eq := congrArg Fin.val (congrFun (u.trans v.symm) d)
    change (w (i+k.toNat)).toNat = (w (j+k.toNat)).toNat at eq
    rw [Int.toNat_of_nonneg lo] at eq
    have := (A.law (i+k) (by omega)).bounds
    have := (A.law (j+k) (by omega)).bounds
    omega
  obtain ⟨L,high⟩ := unique_bound last Finset.univ fun x i j l r =>
    le_antisymm (order x j i r l) (order x i j l r)
  refine ⟨max B L,?_⟩
  intro a late
  have h : B ≤ a := by omega
  by_contra! bad
  have := high (label a h) (Finset.mem_univ _) a ⟨⟨h,rfl⟩,bad⟩
  omega
end TailCoverage
end

section
section LateOccurrences
variable {w x y : Line} {a b h n B M p q t : ℤ}
lemma Block.forward (u : Block w x a b n) (pr : MinCyc x q)
    (room : h+q ≤ n) (t : ℤ) : ∃ c, a ≤ c ∧ c < a+q ∧ Block w x c t h := by
  let z := (t-b) % q
  have low : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have high : z < q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,by omega,?_⟩
  intro i l r
  rw [add_assoc,u _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
def Repeats (w x : Line) (t h : ℤ) : Prop :=
  ∀ N : ℤ, ∃ a, N ≤ a ∧ Block w x a t h
lemma Actual.late_triple (A : Actual w B M) (N : ℤ) :
    ∃ L : ℤ, ∀ x q, L ≤ q → Circle x q B M → Observed w x q →
      ∃ a b, N ≤ a ∧ Block w x a b (3*q) := by
  obtain ⟨K,_,bound⟩ := A.initial_cubes N.toNat
  refine ⟨K+1,?_⟩
  intro x q big g obs
  obtain ⟨a,b,nn,bl⟩ := obs.promote A.toHistory g
  refine ⟨a,b,?_,bl⟩
  by_contra! bad
  have cu : CuAt x (b+3*q) q := ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  have := bound a q nn (by omega) (bl.flip.cube cu le_rfl le_rfl)
  omega
end LateOccurrences
end

section
section Nuclei
def TwoBefore (x : Line) (i d : ℤ) : Prop :=
  ∃ j, i-d ≤ j ∧ j < i ∧ x j = 2
end Nuclei

section InternalPromotion
variable {x y z : Line} {Q R P B M p q d a b t h i K D : ℤ}
lemma CuAt.meets (cu : CuAt x t p) (lo : t-3*p ≤ a) (hi : a < t) (low : x a = 2) :
    TwoBefore x t p := by
  by_contra bad
  have gap : NoTwo x (t-p) t := fun i l h v => bad ⟨i,l,h,v⟩
  exact gap.extend cu.1 cu.2 le_rfl a lo hi low
end InternalPromotion
end

section
section RootedSearch
variable {w x y : Line} {B M q p D K a i t : ℤ}
lemma Actual.enlarge (A : Actual w B M) (le : B ≤ D) : Actual w D M := by
  have bp := A.bp
  refine ⟨⟨by omega,A.pad,?_,fun i hi => A.support i (by omega),
    fun i p hi => A.force i p (by omega),fun i hi => A.mark i (by omega)⟩,
    A.top,fun i r p hi => A.strong i r p (by omega),?_⟩
  · intro i hi
    have law := A.law i (by omega)
    refine ⟨law.bounds,?_,?_⟩
    · intro high
      obtain ⟨d,pow,fit⟩ := law.high high
      exact ⟨d,pow,fit.trans le⟩
    · exact fun r p high fit => A.strong i r p (by omega) (by omega) (by omega)
  · intro i hi z lo up
    obtain ⟨j,l,h,hz⟩ := A.windows i (by omega) z lo up
    exact ⟨j,by omega,h,hz⟩
end RootedSearch
end

section
section Prediction

structure Predictor (x : Line) (L : ℤ) (N : ℕ) : Prop where
  low : ∀ i, L ≤ i → 2 ≤ x i
  force : ∀ i p, L ≤ i-3*p → 3*p ≤ (N:ℤ) → CuAt x i p → 3 ≤ x i
  high : ∀ a b i, L ≤ a → L ≤ b → x a = 2 → 0 < i → Block x x a b i →
    4 ≤ x (a+i) → x (a+i) ≤ x (b+i)
variable {x : Line} {L Q a b t B M p i : ℤ} {N m j n : ℕ}
lemma Actual.predict (A : Actual x B M) (large : 2*B ≤ L) (N : ℕ) : Predictor x L N := by
  have bp := A.bp
  refine ⟨fun i _ => (A.law i (by omega)).bounds.1,?_,?_⟩
  · intro i p _ _ cu
    have := cu.1
    exact A.force i p (by omega) (by omega) cu
  intro a b i la lb low pos copy high
  obtain ⟨p,pow,span⟩ := (A.law _ (by omega : B ≤ a+i)).high high
  have pp := pow.1
  have := mul_le_mul_of_nonneg_right high pp.le
  have tail : NoTwo x (a+i-p) (a+i) := by
    intro j lo hi hit
    have cu : CuAt x j p := ⟨pp,pow.2.sub (by omega) hi.le⟩
    have := A.force j p (by omega) (by omega) cu
    omega
  have gap := tail.extend pp pow.2 le_rfl
  have fit : x (a+i)*p ≤ i := by
    by_contra! bad
    exact gap a (by omega) (by omega) low
  exact (A.law (b+i) (by omega)).lower _ p high span
    ⟨pp,copy.tail.pat pp pow.2 fit⟩
lemma Predictor.inGap (g : Predictor x L N) (la : L ≤ a) (lb : L ≤ b)
    (low : x a = 2) (start : x b = 2) (gap : NoTwo x (a+1) (a+i))
    (other : NoTwo x (b+1) (b+i)) : Block x x a b i := by
  suffices h : ∀ j : ℕ, (j:ℤ) ≤ i → Block x x a b j from
    fun k lo hi => h (k+1).toNat (by omega) k lo (by omega)
  intro j
  induction j with
  | zero => intro _ _ _ _; omega
  | succ j ih =>
    intro size k lo hi
    have prev := ih (by omega)
    by_cases early : k < j
    · exact prev _ lo early
    by_cases first : k = 0
    · rw [first,add_zero,add_zero,low,start]
    have eq : k = (j:ℤ) := by omega
    subst k
    have := gap (a+j) (by omega) (by omega)
    have := other (b+j) (by omega) (by omega)
    have := g.low (a+j) (by omega)
    have := g.low (b+j) (by omega)
    have := g.high a b j la lb low (by omega) prev
    have := g.high b a j lb la start (by omega) prev.flip
    omega
end Prediction
end

section
section OrdinaryCuts
open Finset
variable {x : Line} {L a A : ℤ} {B N m k : ℕ}
def PriorTwo (x : Line) (a : ℤ) (m : ℕ) : Prop :=
  x a = 2 ∧ NoTwo x (a+1) (a+m)
lemma prior_exists (h : ∃ j, a-(B:ℤ) ≤ j ∧ j < a ∧ x j = 2) :
    ∃ d ∈ range B, PriorTwo x (a-↑(d+1)) (d+1) := by
  classical
  obtain ⟨j,l,r,e⟩ := h
  have hit : ∃ d : ℕ, d < B ∧ x (a-↑(d+1)) = 2 := by
    refine ⟨(a-j-1).toNat,by omega,?_⟩
    rwa [show a-↑((a-j-1).toNat+1) = j by omega]
  obtain ⟨lt,low⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,mem_range.mpr lt,low,?_⟩
  intro i lo hi eq
  apply Nat.find_min hit (show (a-i-1).toNat < Nat.find hit by omega)
  refine ⟨by omega,?_⟩
  rwa [show a-↑((a-i-1).toNat+1) = i by omega]
end OrdinaryCuts

section AlignExits

structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p
variable {x : Line} {a b B K M Q t p i : ℤ}
lemma ExitAt.start (h : ExitAt x t p) : x (t-3*p) = 2 := by
  have := h.least.1.1
  rw [h.least.1.2 _ (by omega) (by omega),h.least.1.2 (t-3*p+p) (by omega) (by omega),
    show t-3*p+p+p = t-p by omega,h.two]
def Aligns (x : Line) (t B p : ℤ) : Prop :=
  ∃ K, t ≤ K ∧ K < t+p ∧ K < t+B ∧ NoTwo x t (K+1) ∧ ExitAt x K p
lemma Actual.matched (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p)
    (ne : x (t-p) ≠ x t) : x (t-p) = 2 ∧ x t = 3 := by
  have bp := g.bp
  have pp := cu.1
  have high := g.force _ _ (by omega) fit cu
  have e := cu.2.tail (i:=t-p) (h:=2*p) (by omega) (by omega)
  rw [sub_add_cancel] at e
  by_cases big : B ≤ p
  · have := (g.law (t-p) (by omega)).mismatch (g.law t (by omega))
      (e.sub (by omega)) ne
    omega
  obtain ⟨j,l,r,low⟩ := two
  have start := cu.2 (j-p) (by omega) (by omega)
  rw [sub_add_cancel,low] at start
  have copy : Block x x (j-p) j (t-j) := by
    intro i lo hi
    have := cu.2 (j-p+i) (by omega) (by omega)
    rwa [show j-p+i+p = j+i by omega] at this
  have pred := g.predict le_rfl 0
  have left := pred.high _ _ _ (by omega) (by omega) start (by omega) copy
  have right := pred.high _ _ _ (by omega) (by omega) low (by omega) copy.flip
  rw [show j-p+(t-j) = t-p by omega,show j+(t-j) = t by omega] at left right
  have := (g.law (t-p) (by omega)).bounds.1
  omega
lemma Actual.align (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p) : Aligns x t B p := by
  classical
  have bp := g.bp
  have pos := cu.1
  have any : ∃ n : ℕ, x (t-p+n) = 2 := by
    obtain ⟨j,l,r,e⟩ := two
    exact ⟨(j-(t-p)).toNat,by rwa [show t-p+↑(j-(t-p)).toNat = j by omega]⟩
  let k : ℤ := Nat.find any
  have ke : k = (Nat.find any:ℤ) := rfl
  have kp : k < p := by
    obtain ⟨j,l,r,e⟩ := two
    have := Nat.find_min' any (m:=(j-(t-p)).toNat)
      (by rwa [show t-p+↑(j-(t-p)).toNat = j by omega])
    omega
  have low : x (t+k-p) = 2 := by
    rw [show t+k-p = t-p+Nat.find any by omega]
    exact Nat.find_spec any
  have extend (n : ℕ) (le : (n:ℤ) ≤ k) : CuAt x (t+n) p := by
    induction n with
    | zero => simpa using cu
    | succ n ih =>
      have v := ih (by omega)
      have same : x (t+n-p) = x (t+n) := by
        by_contra ne
        have meet : TwoBefore x (t+n) p := by
          refine v.meets (a:=t+k-p) (by omega) (by omega) low
        have l := (g.matched (by omega) (by omega) v meet ne).1
        exact Nat.find_min any (show n < Nat.find any by omega)
          (by rwa [show t-p+n = t+n-p by omega])
      simpa only [Nat.cast_succ,← add_assoc] using v.step same
  have last : CuAt x (t+k) p := extend _ le_rfl
  have force := g.force _ _ (by omega) (by omega) last
  have gap : NoTwo x t (t+k+1) := by
    intro i l h eq
    have v := extend (i-t).toNat (by omega)
    rw [show t+↑(i-t).toNat = i by omega] at v
    have := g.force i p (by omega) (by omega) v
    omega
  obtain ⟨j,l,r,e⟩ := g.windows (t+B) (by omega) 2 le_rfl (by have := g.top; omega)
  have kb : k < B := by
    by_contra! bad
    exact gap j (by omega) (by omega) e
  have hit := (g.matched (by omega) (by omega) last
    ⟨t+k-p,le_rfl,by omega,low⟩ (by omega)).2
  refine ⟨t+k,by omega,by omega,by omega,gap,hit,low,last,?_⟩
  intro q lt other
  obtain ⟨d,_,small⟩ := last.earlier other lt
  have room := g.cube_fits (by omega : 2*B ≤ t+k-p) small
  have := g.force _ _ (by omega) room small
  omega
end AlignExits
end

section
section GapLabels
variable {x : Line} {a b p q Q B M t : ℤ} {m n : ℕ}
def GapAtEnd (x : Line) (t : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ x (t-m) = 2 ∧ NoTwo x (t-m+1) t
lemma gap_label (w : ∃ j, t-B ≤ j ∧ j < t ∧ x j = 2) :
    ∃ m : ℕ, (m:ℤ) ≤ B ∧ GapAtEnd x t m := by
  have w' : ∃ j, t-(B.toNat:ℤ) ≤ j ∧ j < t ∧ x j = 2 := by
    obtain ⟨j,l,r,low⟩ := w
    exact ⟨j,by omega,r,low⟩
  obtain ⟨d,mem,low,gap⟩ := prior_exists w'
  have := Finset.mem_range.mp mem
  rw [sub_add_cancel] at gap
  exact ⟨d+1,by omega,by omega,low,gap⟩
lemma GapAtEnd.short (v : GapAtEnd x t m) (low : x a = 2) (lt : a < t) : a ≤ t-m := by
  by_contra! bad
  exact v.2.2 a (by omega) lt low
lemma GapAtEnd.tail (pred : Predictor x a 0)
    (u : GapAtEnd x (a+p) m) (v : GapAtEnd x (a+q) m)
    (low : x a = 2) (pp : 0 < p) (qp : 0 < q) :
    Tail x x (a+p) (a+q) m := by
  have l := u.short low (by omega)
  have r := v.short low (by omega)
  have e := pred.inGap (i:=m) l r u.2.1 v.2.1
    (by rw [sub_add_cancel]; exact u.2.2) (by rw [sub_add_cancel]; exact v.2.2)
  have h := e.tail
  rwa [sub_add_cancel,sub_add_cancel] at h
lemma ExitAt.baseJump (u : ExitAt x (a+3*p) p) : Jump (offset x a) 0 p := by
  have lo := u.start
  rw [show a+3*p-3*p = a by omega] at lo
  refine ⟨le_rfl,?_,?_,?_⟩
  · simpa only [offset,add_zero] using lo
  · rw [zero_add]
    exact u.three
  rw [zero_add,offset_least]
  exact u.least
lemma ExitAt.distinguish (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (lt : p < q) (pred : Predictor x a 0)
    (ban : ∀ i, a+3*p ≤ i → x i = 2 → ¬ CuAt x i p)
    (small : GapAtEnd x (a+p) m) (large : GapAtEnd x (a+q) m) : False := by
  have pp := u.least.1.1
  have low := u.start
  rw [show a+3*p-3*p = a by omega] at low
  have gap := u.baseJump.double v.baseJump lt
  have same := GapAtEnd.tail pred small large low pp (by omega)
  let i := a+p-m
  have ie : i = a+p-m := rfl
  have lo : a ≤ i := small.short low (by omega)
  have hi : i < a+p := by have := small.1; omega
  have two : x i = 2 := small.2.1
  have big := v.least.1.2
  have little := u.least.1.2
  have mirror : Pat x (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have h := same (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at h
      exact h.symm
    have h := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at h
    exact h.symm.trans (little _ (by omega) (by omega))
  have cu : CuAt x (i+q+2*p) p := ⟨pp,mirror.sub (by omega) (by omega)⟩
  apply ban _ (by omega) _ cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (little i (by omega) (by omega)).trans (little (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,two] at eq
  exact eq.symm
lemma Actual.labels (g : Actual x B M) (late : 2*B ≤ a)
    (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (sl : GapAtEnd x (a+p) m) (sr : GapAtEnd x (a+q) m) : p = q := by
  have bp := g.bp
  have pp := u.least.1.1
  have qp := v.least.1.1
  have ban (r : ℤ) (pos : 0 < r) (i : ℤ) (h : a+3*r ≤ i) (low : x i = 2) (cu : CuAt x i r) :
      False := by
    have := g.force _ _ (by omega) (by omega) cu
    omega
  rcases lt_trichotomy p q with less|equal|gt
  · exact False.elim (u.distinguish v less (g.predict late 0) (ban p pp) sl sr)
  · exact equal
  exact False.elim (v.distinguish u gt (g.predict late 0) (ban q qp) sr sl)
end GapLabels
end

section
section DisjointMarkers

structure Marker where
  stop : ℤ
  len : ℤ
def Marker.ends (A : Marker) (z : Line) (t : ℤ) := Tail z z A.stop t A.len

structure HardEnd (z : Line) (A : Marker) : Prop where
  pos : 0 < A.len
  low : z (A.stop-1) = 2
  hard : Hard z A.stop A.len
def Apart (z : Line) (A C : Marker) : Prop :=
  ∀ a c, A.ends z a → C.ends z c → a ≤ c-C.len ∨ c ≤ a-A.len

structure EndPair (z : Line) (A C : Marker) : Prop where
  left : HardEnd z A
  right : HardEnd z C
  apart : Apart z A C
variable {z : Line} {B M a b c d t : ℤ} {A C D E : Marker}
lemma Marker.here (A : Marker) (z : Line) : A.ends z A.stop := Tail.refl _ _ _
lemma Marker.ends.low (v : A.ends z a) (h : HardEnd z A) : z (a-1) = 2 := by
  have eq := v (-1) (by have := h.pos; omega) (by omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
  exact eq.symm
lemma Marker.ends.transfer (v : A.ends z a) (e : Tail z z a b d) (le : A.len ≤ d) :
    A.ends z b := Tail.trans v (e.sub le)
lemma Marker.ends.square (v : A.ends z a) (h : HardEnd z A) (sq : SqAt z a d) :
    A.len ≤ d ∧ A.ends z (a-d) := by
  have le := h.hard a v d sq
  exact ⟨le,v.transfer sq.tail.flip le⟩
lemma Apart.flip (u : Apart z A C) : Apart z C A := fun _ _ x y => (u _ _ y x).symm
lemma EndPair.flip (u : EndPair z A C) : EndPair z C A := ⟨u.right,u.left,u.apart.flip⟩
lemma two_marker (h : z (t-2) ≠ 2) (l : z (t-1) = 2) : HardEnd z ⟨t,2⟩ := by
  refine ⟨by change (0:ℤ) < 2; decide,l,?_⟩
  change Hard z t 2
  intro j e d sq
  by_contra! bad
  have := sq.1
  have eq : d = 1 := by omega
  subst d
  have f := e.flip.sq sq (by omega)
  have g := f.2 (t-2) (by omega) (by omega)
  rw [show t-2+1 = t-1 by omega,l] at g
  exact h g
end DisjointMarkers
end

section
section PrecedingWords
variable {z : Line} {A C D E : Marker} {a c d B M : ℤ}
def Clean (z : Line) (A D : Marker) : Prop :=
  A.len ≤ D.len ∧ A.ends z D.stop ∧
    ∀ u t, D.ends z t → A.ends z u → u < t → u ≤ t-D.len
lemma Clean.occurs (k : Clean z A D) (e : D.ends z a) : A.ends z a :=
  k.2.1.transfer e k.1
lemma Clean.hardEnd (k : Clean z A D) (h : HardEnd z A) : HardEnd z D := by
  refine ⟨h.pos.trans_le k.1,k.2.1.low h,?_⟩
  intro t copy d sq
  obtain ⟨_,prior⟩ := (k.occurs copy).square h sq
  have := sq.1
  have := k.2.2 _ _ copy prior (by omega)
  omega
end PrecedingWords
end

section
section MarkerCountdown
variable {z : Line} {A C D E : Marker} {a b c d t u r s m n B M : ℤ}

structure NextEnd (z : Line) (C : Marker) (a c : ℤ) : Prop where
  later : a < c
  hit : C.ends z c
  first : ∀ b, a < b → C.ends z b → c ≤ b

structure UntilEnd (z : Line) (A C : Marker) (a c : ℤ) : Prop extends NextEnd z C a c where
  fromA : A.ends z a
lemma UntilEnd.room (v : UntilEnd z A C a c) (g : EndPair z A C) : C.len ≤ c-a := by
  have := g.left.pos
  have := g.apart a c v.fromA v.hit
  have := v.later
  omega
lemma Marker.ends.copy (h : A.ends z a) (e : Tail z z c t m) (l : c-m ≤ a-A.len)
    (r : a ≤ c) : A.ends z (t-(c-a)) := by
  intro i lo hi
  rw [h _ lo hi,show a+i = c+(a-c+i) by omega,e _ (by omega) (by omega)]
  congr 1
  omega
lemma UntilEnd.transfer (u : UntilEnd z A C a c) (g : EndPair z A C)
    (copy : Tail z z c t (c-a+A.len)) : UntilEnd z A C (t-(c-a)) t := by
  have pos := g.left.pos
  have lt := u.later
  have fromA := u.fromA.copy copy (by omega) lt.le
  have span := u.room g
  refine ⟨⟨by omega,u.hit.transfer copy (by omega),?_⟩,fromA⟩
  intro b early h
  by_contra! bad
  have := g.apart _ _ fromA h
  have back := h.copy copy.flip (by omega) bad.le
  have := u.first _ (by omega) back
  omega

theorem UntilEnd.clean (u : UntilEnd z A C a c) (g : EndPair z A C) :
    Clean z C ⟨c,c-a+A.len⟩ := by
  have pos := g.left.pos
  have span := u.room g
  refine ⟨show C.len ≤ c-a+A.len by omega,u.hit,?_⟩
  intro b t copy h lt
  have v := u.transfer g copy
  have := g.apart _ _ v.fromA h
  change b ≤ t-(c-a+A.len)
  by_contra! bad
  have := g.right.pos
  have := v.first _ (by omega) h
  omega
end MarkerCountdown
end

section
section TwoRows

structure Row where
  text : Line
  len : ℤ
  a : ℤ
  c : ℤ
def Row.hit (R : Row) (x : Line) (t : ℤ) := Tail R.text x R.a t R.len
def Row.repeats (R : Row) : Prop :=
  ∃ i, R.a < i ∧ i < R.c ∧ R.hit R.text i
end TwoRows
end


end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3
