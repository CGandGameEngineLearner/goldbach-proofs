import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Correspondence

/-!
# Certificates for finite cyclic coordinates

A proposed polynomial relation and a table of powers give a divisor of
the multiplicative group polynomial. Its root in any field of the given
order realizes the table. The second table gives powers after subtracting one.
-/

namespace PaleyFinite
namespace Cyclic

open Polynomial

/-- A packed vector of unsigned integers of width b bits. -/
def atIndex (b w i : ℕ) : ℕ := (w >>> (i*b)) % (1 <<< b)

def allFrom (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allFrom test k && test k

lemma allFrom_spec {test : ℕ → Bool} {k : ℕ} (h : allFrom test k = true) :
    ∀ i < k, test i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih h1 i hlt
    · exact h2

/-- Add a multiple of a vector, reducing each coefficient modulo p. -/
def mix (p c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, a, b => (a % p + c * (b % p)) % p + p * mix p c k (a/p) (b/p)

def step (p k ξ a : ℕ) : ℕ :=
  mix p (a / p^k % p) (k+1) (p*a) ξ

variable {R : Type*} [CommRing R] {p k : ℕ}

def vec (x : R) (p : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | k+1, a => (a % p : ℕ) + x * vec x p k (a/p)

lemma vec_succ (x : R) (p k a : ℕ) :
    vec x p (k+1) a = (a % p : ℕ) + x * vec x p k (a/p) := rfl

lemma vec_zero (x : R) (p k : ℕ) : vec x p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [vec, ih]

lemma vec_small (x : R) (k a : ℕ) (h : a < p) :
    vec x p (k+1) a = (a : R) := by
  rw [vec, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, vec_zero, mul_zero, add_zero]

lemma vec_more (x : R) (p k a : ℕ) :
    vec x p (k+1) a = vec x p k a + x^k * (a / p^k % p : ℕ) := by
  induction k generalizing a with
  | zero => simp [vec]
  | succ k ih =>
    rw [vec, ih, vec_succ x p k a, Nat.div_div_eq_div_mul, pow_succ' p, pow_succ' x]
    ring

lemma vec_step [CharP R p] (x : R) (hp : 0 < p) (k a b c : ℕ) :
    vec x p k (mix p c k a b) = vec x p k a + (c : R)*vec x p k b := by
  induction k generalizing a b with
  | zero => simp [vec]
  | succ k ih =>
    have he (z : ℕ) : ((z % p : ℕ) : R) = (z : R) := by
      have hz := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div z p)
      simpa [CharP.cast_eq_zero R p] using hz
    rw [mix, vec, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add, ih, vec_succ x p k a, vec_succ x p k b]
    rw [he, he, Nat.cast_add, Nat.cast_mul]
    ring

lemma reduction [CharP R p] (x : R) (hp : 0 < p) (k ξ a : ℕ) :
    x * vec x p (k+1) a - vec x p (k+1) (step p k ξ a) =
      (x^(k+1) - vec x p (k+1) ξ) * (a / p^k % p : ℕ) := by
  rw [step, vec_step x hp, vec_succ x p k (p*a), Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ hp, Nat.cast_zero, vec_more x p k a, pow_succ']
  ring

variable {E : Type*} [Field E]

lemma vec_bound (p k a : ℕ) : (vec (X : E[X]) p (k+1) a).natDegree ≤ k := by
  induction k generalizing a with
  | zero => simp [vec]
  | succ k ih =>
    rw [vec]
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_le).trans (by rw [natDegree_X]; have := ih (a/p); omega)

lemma eval_vec (x : E) (p k a : ℕ) :
    eval x (vec (X : E[X]) p k a) = vec x p k a := by
  induction k generalizing a with
  | zero => simp [vec]
  | succ k ih => simp [vec, eval_add, eval_mul, ih]

/-- Only integer identities are needed for the certificate. -/
def Table (p k n ξ b w z m : ℕ) : Prop :=
  atIndex b w 0 = 1 ∧ atIndex b w (2*n) = 1 ∧ atIndex b w n = p-1 ∧
  allFrom (fun i => step p k ξ (atIndex b w i) == atIndex b w (i+1)) (2*n) = true ∧
  allFrom (fun j =>
    let i := j+1
    let r := atIndex b z i
    decide (r < 2*n) && (mix p 1 (k+1) 1 (atIndex b w r) == atIndex b w (2*i)) &&
      (decide (r % 2 = 1) || m.testBit i)) (n-1) = true

instance (p k n ξ b w z m : ℕ) : Decidable (Table p k n ξ b w z m) := by
  unfold Table
  infer_instance

variable {n ξ b w z m : ℕ}

theorem root [Fintype E] [CharP E p] (hp : 1 < p) (hn : 0 < n)
    (hcard : Fintype.card E = 2*n+1) (h : Table p k n ξ b w z m) :
    ∃ g : E, ∀ i ≤ 2*n, g^i = vec g p (k+1) (atIndex b w i) := by
  let F := (X : E[X])^(k+1) - vec X p (k+1) ξ
  have hf : F.natDegree = k+1 := by
    have hl := vec_bound (E := E) p k ξ
    unfold F
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  have hd (i : ℕ) (hi : i ≤ 2*n) :
      F ∣ X^i - vec X p (k+1) (atIndex b w i) := by
    induction i with
    | zero => rw [h.1, pow_zero, vec_small X k 1 hp, Nat.cast_one, sub_self]; exact dvd_zero _
    | succ i ih =>
      have he : step p k ξ (atIndex b w i) = atIndex b w (i+1) :=
        eq_of_beq (allFrom_spec h.2.2.2.1 i hi)
      have heq := reduction (X : E[X]) (by omega : 0 < p) k ξ (atIndex b w i)
      rw [he] at heq
      rw [pow_succ', ← sub_add_sub_cancel _ (X * vec X p (k+1) (atIndex b w i)), heq, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right (ih (by omega)) _) (dvd_mul_right _ _)
  have hlast := hd (2*n) le_rfl
  rw [h.2.1, vec_small X k 1 hp, Nat.cast_one] at hlast
  have hdiv : F ∣ X^Fintype.card E - X := by
    rw [hcard, pow_succ, ← sub_one_mul]
    exact dvd_mul_of_dvd_left hlast _
  have hs : (X^Fintype.card E - X : E[X]).Splits := by
    rw [← Nat.card_eq_fintype_card]
    exact splits_X_pow_nat_card_sub_X
  have hsplit := hs.of_dvd
    (X_pow_sub_X_ne_zero (R := E) (by omega : 1 < Fintype.card E)) hdiv
  obtain ⟨g,hg⟩ := hsplit.exists_eval_eq_zero (by
    intro h0
    have hh : F.natDegree = 0 := natDegree_eq_of_degree_eq_some (n := 0) h0
    omega)
  refine ⟨g, fun i hi => ?_⟩
  have := eval_eq_zero_of_dvd_of_eval_eq_zero (hd i hi) hg
  rwa [eval_sub, eval_X_pow, eval_vec, sub_eq_zero] at this


def pt (g : E) (i : ℕ) : E := g^(2*i)

structure Model (n b z m : ℕ) (g : E) : Prop where
  size : 0 < n
  unit : g^(2*n) = 1
  half : g^n = -1
  distinct : (-1 : E) ≠ 1
  minus : ∀ i, 0 < i → i < n →
    pt g i - 1 = g^(atIndex b z i) ∧
      (atIndex b z i % 2 = 1 ∨ m.testBit i = true)

theorem exists_model [Fintype E] [CharP E p] (hp : 2 < p) (hn : 0 < n)
    (hc : Fintype.card E = 2*n+1) (h : Table p k n ξ b w z m) :
    ∃ g : E, Model n b z m g := by
  obtain ⟨g,hg⟩ := root (by omega) hn hc h
  refine ⟨g,hn,?_,?_,?_,?_⟩
  · rw [hg (2*n) le_rfl, h.2.1, vec_small g k 1 (by omega : 1 < p), Nat.cast_one]
  · rw [hg n (by omega), h.2.2.1, vec_small g k (p-1) (by omega : p-1 < p),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, CharP.cast_eq_zero E p, zero_sub]
  · intro e
    have htwo : ((2 : ℕ) : E) = 0 := by push_cast; linear_combination -e
    have hd := (CharP.cast_eq_zero_iff E p 2).mp htwo
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · intro i hi him
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hf := allFrom_spec h.2.2.2.2 j (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hf
    refine ⟨?_,hf.2⟩
    rw [pt, hg _ (by omega), ← hf.1.2, vec_step g (by omega : 0 < p),
      vec_small g k 1 (by omega : 1 < p), Nat.cast_one, one_mul, hg _ hf.1.1.le]
    ring

variable {g : E} {i j : ℕ}

lemma Model.nonzero (h : Model n b z m g) : g ≠ 0 := by
  intro he
  have hh := h.unit
  rw [he, zero_pow (by have := h.size; omega)] at hh
  exact zero_ne_one hh

lemma Model.ne_one (h : Model n b z m g) (hi : 0 < i) (hin : i < n) : pt g i ≠ 1 := by
  intro he
  have e := (h.minus i hi hin).1
  rw [he, sub_self] at e
  exact pow_ne_zero _ h.nonzero e.symm

lemma pt_add (g : E) (i j : ℕ) : pt g (i+j) = pt g i * pt g j := by
  rw [pt, mul_add, pow_add, pt, pt]

lemma Model.period (h : Model n b z m g) (i : ℕ) : pt g (i % n) = pt g i := by
  conv_rhs => rw [← Nat.mod_add_div i n, pt_add]
  rw [show pt g (n * (i/n)) = g ^ (2 * (n*(i/n))) from rfl, ← mul_assoc, pow_mul, h.unit, one_pow, mul_one]

lemma Model.diff (h : Model n b z m g) (hi : i < n) (j : ℕ) :
    pt g ((n-i+j) % n) = pt g j / pt g i := by
  rw [h.period, eq_div_iff (by exact pow_ne_zero _ h.nonzero : pt g i ≠ 0),
    ← pt_add, show n-i+j+i = n+j by omega, pt_add, show pt g n = g ^ (2*n) from rfl, h.unit, one_mul]

lemma Model.inj (h : Model n b z m g) :
    Set.InjOn (pt g) ↑(Finset.range n) := by
  have hlt (i j : ℕ) (hl : i < j) (hj : j < n) (he : pt g i = pt g j) : False := by
    apply h.ne_one (by omega : 0 < j-i) (by omega)
    apply mul_left_cancel₀ (show pt g i ≠ 0 from pow_ne_zero _ h.nonzero)
    rw [← pt_add, Nat.add_sub_of_le hl.le, mul_one, he]
  intro i hi j hj he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (hlt i j h' (Finset.mem_range.mp hj) he).elim
  · exact h'
  · exact (hlt j i h' (Finset.mem_range.mp hi) he.symm).elim

lemma Model.lift [Fintype E] (h : Model n b z m g)
    (hc : Fintype.card E = 2*n+1) {x : E} (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ i < n, pt g i = x := by
  classical
  let P := (X : E[X])^n - C 1
  have hdeg : P.natDegree = n := natDegree_X_pow_sub_C _
  have hn : P ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hdeg
    exact h.size.ne' hdeg.symm
  have hmem (y : E) (hy : y^n = 1) : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot, show P = (X : E[X])^n - C 1 from rfl, eval_sub,
      eval_X_pow, eval_C, hy, sub_self]
  have hsub : (Finset.range n).image (pt g) ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    apply hmem
    rw [pt, ← pow_mul, show 2*i*n = 2*n*i from by ring, pow_mul, h.unit, one_pow]
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn h.inj, Finset.card_range, ← hdeg]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P))
  have hx' : x^n = 1 := by
    obtain ⟨a,rfl⟩ := (isSquare_iff_exists_sq _).mp hs
    have hn' : a ≠ 0 := by intro e; simp [e] at hx
    rw [← pow_mul, ← show Fintype.card E - 1 = 2*n by omega]
    exact FiniteField.pow_card_sub_one_eq_one a hn'
  have := hmem x hx'
  rw [← he, Finset.mem_image] at this
  obtain ⟨i, hi, he⟩ := this
  exact ⟨i, Finset.mem_range.mp hi, he⟩

lemma Model.edge [Fintype E] (h : Model n b z m g)
    (hc : Fintype.card E = 2*n+1) (hi : 0 < i) (hin : i < n)
    (hs : IsSquare (pt g i - 1)) : m.testBit i = true := by
  obtain ⟨he,ho⟩ := h.minus i hi hin
  rcases ho with ha|ha
  · obtain ⟨j,_,hje⟩ := h.lift hc (sub_ne_zero.mpr (h.ne_one hi hin)) hs
    apply False.elim
    apply h.distinct
    have hodd := Nat.odd_iff.mpr ha
    calc
      _ = (g^n)^(atIndex b z i) := by rw [h.half, hodd.neg_one_pow]
      _ = (g^(atIndex b z i))^n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := by
        rw [← he, ← hje, pt, ← pow_mul, show 2*j*n = 2*n*j from by ring, pow_mul,
          h.unit, one_pow]
  · exact ha

end Cyclic
end PaleyFinite

/-!
# Independent sets and branch elimination on a cyclic graph

All vertex subsets are represented by bits of natural numbers.
Each round of pruning removes an independent set. A clique with
more vertices than rounds must have a surviving vertex.
-/

namespace PaleyFinite
namespace Search

open Finset

def flip (x i : ℕ) : ℕ := x ^^^ (1 <<< i)

/-- Isolate the lowest set bit by comparing a number with its predecessor. -/
def leaf (x : ℕ) := x &&& (x ^^^ (x-1))

/-- Shift using a one-bit mask, with no logarithm computation. -/
def adjacent (n d mask : ℕ) : ℕ := (d*mask) >>> n

def neighbors (n d i : ℕ) : ℕ := adjacent n d (1 <<< i)

def doubled (n m : ℕ) : ℕ := m ||| (m <<< n)

/-- Exclude the selected vertex and all its neighbors from a color class. -/
def skip (n d v i : ℕ) : ℕ :=
  let u := flip v i
  u ^^^ (u &&& neighbors n d i)

def strip (n d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => p
  | t+1, p, v =>
    if v = 0 then p else
    let c := leaf v
    let u := v ^^^ c
    strip n d t (p ^^^ c) (u ^^^ (u &&& adjacent n d c))

def colors (n d : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | b+1, p => colors n d b (strip n d 20 p p)

/-- Search the surviving vertices, discarding each after its own branch. -/
def children (n d : ℕ) (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => r == 0
  | t+1, p, r =>
    if r = 0 then true else
    let c := leaf r
    let u := p ^^^ c
    f (u &&& adjacent n d c) && children n d f t u (r ^^^ c)

def clear (n d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | b+1, p => children n d (clear n d b) n p (colors n d b p)

def Fits (s : Finset ℕ) (p : ℕ) : Prop :=
  ∀ i ∈ s, p.testBit i = true

def Joined (n d : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (neighbors n d i).testBit j = true

variable {n d p r v i j t b : ℕ} {s : Finset ℕ}

lemma leaf_spec (hv : v ≠ 0) : ∃ i : ℕ, leaf v = 1 <<< i ∧ v.testBit i = true := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h : v % 2 = 1
    · refine ⟨0,?_,by simp [Nat.testBit_zero,h]⟩
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero =>
        rw [leaf,Nat.testBit_and,Nat.testBit_xor]
        simp [Nat.testBit_zero,h,show (v-1) % 2 = 0 by omega]
      | succ j =>
        rw [leaf,Nat.testBit_and,Nat.testBit_xor]
        simp [Nat.testBit_succ,show (v-1)/2 = v/2 by omega]
    obtain ⟨i,hi,hv'⟩ := ih (v/2) (by omega) (by omega)
    refine ⟨i+1,?_,by rwa [Nat.testBit_succ]⟩
    rw [Nat.shiftLeft_add,← hi]
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [leaf,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft]
      simp [Nat.testBit_zero,h]
    | succ j =>
      rw [leaf,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft]
      simp [leaf,Nat.testBit_succ,show (v-1)/2 = v/2-1 by omega]

lemma other (h : i ≠ j) (p : ℕ) : (flip p i).testBit j = p.testBit j := by
  simp [flip, Nat.one_shiftLeft, Nat.testBit_xor, h]

lemma neighbor_of_bit {m : ℕ} (hi : i < n) (hj : j < n)
    (he : m.testBit ((n-i+j) % n) = true) :
    (neighbors n (doubled n m) i).testBit j = true := by
  have heq : neighbors n (doubled n m) i = (doubled n m) >>> (n-i) := by
    rw [neighbors,adjacent,Nat.one_shiftLeft,← Nat.shiftLeft_eq]
    conv_lhs => arg 2; rw [← Nat.add_sub_of_le hi.le]
    rw [Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
  rw [heq, Nat.testBit_shiftRight, doubled, Nat.testBit_or]
  by_cases h : n-i+j < n
  · rw [Nat.mod_eq_of_lt h] at he
    simp [he]
  · have h' : n-i+j ≥ n := by omega
    rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : n-i+j-n < n)] at he
    rw [Nat.testBit_shiftLeft]
    simp [h', he]

lemma outside (t : ℕ) (hp : p.testBit i = true) (hv : v.testBit i = false) :
    (strip n d t p v).testBit i = true := by
  induction t generalizing p v with
  | zero => exact hp
  | succ t ih =>
    rw [strip]
    split
    · exact hp
    · rename_i hne
      obtain ⟨a,ha,hbit⟩ := leaf_spec hne
      rw [ha]
      change (strip n d t (flip p a) (skip n d v a)).testBit i = true
      have hni : a ≠ i := by
        intro e
        rw [← e,hbit] at hv
        contradiction
      apply ih
      · rwa [other hni]
      · simp [skip, Nat.testBit_xor, Nat.testBit_and, other hni, hv]

lemma pair (t : ℕ) (hpi : p.testBit i = true) (hpj : p.testBit j = true)
    (hij : (neighbors n d i).testBit j = true)
    (hji : (neighbors n d j).testBit i = true) (hne : i ≠ j) :
    (strip n d t p v).testBit i = true ∨ (strip n d t p v).testBit j = true := by
  induction t generalizing p v with
  | zero => exact Or.inl hpi
  | succ t ih =>
    rw [strip]
    split
    · exact Or.inl hpi
    · rename_i hv
      obtain ⟨a,ha,_⟩ := leaf_spec hv
      rw [ha]
      change (strip n d t (flip p a) (skip n d v a)).testBit i = true ∨
        (strip n d t (flip p a) (skip n d v a)).testBit j = true
      by_cases hi : a = i
      · right
        rw [hi]
        apply outside t (by rwa [other hne])
        simp [skip, Nat.testBit_xor, Nat.testBit_and, hij]
      by_cases hj : a = j
      · left
        rw [hj]
        apply outside t (by rwa [other hne.symm])
        simp [skip, Nat.testBit_xor, Nat.testBit_and, hji]
      exact ih (by rwa [other hi]) (by rwa [other hj])

lemma survives (hj : Joined n d s) (hp : Fits s p) (hb : b < s.card) :
    ∃ i ∈ s, (colors n d b p).testBit i = true := by
  induction b generalizing p s with
  | zero =>
    obtain ⟨i, hi⟩ := card_pos.mp hb
    exact ⟨i, hi, hp i hi⟩
  | succ b ih =>
    let P := strip n d 20 p p
    let ok i := P.testBit i = true
    have hsmall : (s.filter (fun i => ¬ok i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj'
      obtain ⟨hi, hni⟩ := mem_filter.mp hi
      obtain ⟨hj', hnj⟩ := mem_filter.mp hj'
      by_contra hne
      exact (pair (v := p) 20 (hp i hi) (hp j hj') (hj i hi j hj' hne)
        (hj j hj' i hi (Ne.symm hne)) hne).elim hni hnj
    have hbig : b < (s.filter ok).card := by
      have := card_filter_add_card_filter_not (s := s) ok
      omega
    obtain ⟨i, hi, he⟩ := ih (s := s.filter ok) (p := P)
      (fun a ha c hc => hj a (mem_filter.mp ha).1 c (mem_filter.mp hc).1)
      (fun _ ha => (mem_filter.mp ha).2) hbig
    exact ⟨i, (mem_filter.mp hi).1, he⟩

def Valid (n d b : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ p, f p = true → ∀ s, Joined n d s → Fits s p → b ≤ s.card → False

lemma branches {f : ℕ → Bool} (hf : Valid n d b f)
    (hc : children n d f t p r = true) (hj : Joined n d s)
    (hp : Fits s p) (hb : b < s.card) (hi : i ∈ s) (hr : r.testBit i = true) : False := by
  induction t generalizing p r with
  | zero =>
    have : r = 0 := by simpa [children] using hc
    simp [this] at hr
  | succ t ih =>
    have hn : r ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨l,hl,_⟩ := leaf_spec hn
    simp only [children, hn, ↓reduceIte,hl] at hc
    change (f (flip p l &&& neighbors n d l) && children n d f t (flip p l) (flip r l)) = true at hc
    obtain ⟨hfirst, hmore⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hx : l ∈ s
    · apply hf _ hfirst (s.erase l)
      · exact fun a ha c he => hj a (mem_of_mem_erase ha) c (mem_of_mem_erase he)
      · intro j hje
        obtain ⟨hne, hjs⟩ := mem_erase.mp hje
        rw [Nat.testBit_and, other hne.symm, hp j hjs, hj _ hx _ hjs hne.symm]
        rfl
      · rw [card_erase_of_mem hx]
        omega
    have hdiff (j : ℕ) (hj' : j ∈ s) : l ≠ j := by
      intro e
      exact hx (e.symm ▸ hj')
    apply ih hmore
    · intro j hjs
      rw [other (hdiff _ hjs), hp _ hjs]
    · rwa [other (hdiff _ hi)]

theorem sound (n d b : ℕ) : Valid n d b (clear n d b) := by
  induction b with
  | zero => simp [Valid, clear]
  | succ b ih =>
    intro p hc s hj hp hb
    obtain ⟨i, hi, hr⟩ := survives hj hp (show b < s.card from hb)
    exact branches ih hc hj hp hb hi hr

end Search
end PaleyFinite

/-!
# Elimination of normalized triples

A mask contains all possible nontrivial third coordinates of a large
clique containing zero and one. Normalizing the other ordered pairs
forces graph edges in the current mask as well.
-/

namespace PaleyFinite

open Finset Cyclic Search

variable {E : Type*} [Field E] {g : E}
variable {n p b z m v need i j : ℕ}

def Compatible (S : Finset E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)

def Possible (need : ℕ) (x : E) : Prop :=
  ∃ S : Finset E, Compatible S ∧ 0 ∈ S ∧ 1 ∈ S ∧ need+3 ≤ S.card ∧ x ∈ S

theorem rebase {S : Finset E} (hs : Compatible S) {a b : E}
    (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a) :
    ∃ T : Finset E, Compatible T ∧ 0 ∈ T ∧ 1 ∈ T ∧ S.card = T.card ∧
      ∀ x ∈ S, (x-a)/(b-a) ∈ T := by
  classical
  let f : E → E := fun x => (x-a)/(b-a)
  have hd := sub_ne_zero.mpr hne
  have hi : Function.Injective f := fun _ _ h => sub_left_inj.mp ((div_left_inj₀ hd).mp h)
  refine ⟨S.image f, ?_, mem_image.mpr ⟨a,ha,by simp [f]⟩,
    mem_image.mpr ⟨b,hb,div_self hd⟩, (card_image_of_injective _ hi).symm,
    fun x hx => mem_image.mpr ⟨x,hx,rfl⟩⟩
  intro x hx y hy hxy
  obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
  have he : x ≠ y := fun hc => hxy (congrArg f hc)
  dsimp only [f]
  rw [← sub_div, sub_sub_sub_cancel_right]
  exact (hs x hxs y hys he).div (hs b hb a ha hne)

theorem ratio_possible {S : Finset E} (hs : Compatible S) (h0 : 0 ∈ S)
    (hc : need+3 ≤ S.card) {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ 0) :
    Possible need (y/x) := by
  obtain ⟨T,hT,h0',h1',ht,hmem⟩ := rebase hs h0 hx hne
  exact ⟨T,hT,h0',h1',hc.trans_eq ht,by simpa using hmem y hy⟩

theorem Possible.complement {x : E} (hx : Possible need x) : Possible need (1-x) := by
  obtain ⟨S,hs,h0,h1,hc,hx⟩ := hx
  obtain ⟨T,hT,h0',h1',ht,hmem⟩ := rebase hs h1 h0 zero_ne_one
  refine ⟨T,hT,h0',h1',hc.trans_eq ht,?_⟩
  rw [show 1-x = (x-1)/(0-1) by ring]
  exact hmem x hx

theorem Possible.power [Fact p.Prime] [CharP E p] {x : E}
    (hx : Possible need x) : Possible need (x^p) := by
  classical
  obtain ⟨S,hs,h0,h1,hc,hx⟩ := hx
  let f := frobenius E p
  refine ⟨S.image f, ?_, mem_image.mpr ⟨0,h0,map_zero _⟩,
    mem_image.mpr ⟨1,h1,map_one _⟩, by rwa [card_image_of_injective S f.injective],
    mem_image.mpr ⟨x,hx,frobenius_def _ _⟩⟩
  intro a ha b hb hab
  obtain ⟨a,has',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hbs,rfl⟩ := mem_image.mp hb
  rw [← map_sub]
  exact IsSquare.map f (hs a has' b hbs (fun e => hab (congrArg f e)))

def Covers (g : E) (n need v : ℕ) : Prop :=
  ∀ i, 0 < i → i < n → Possible need (pt g i) → v.testBit i = true

variable [Fintype E]

theorem initial (h : Model n b z m g) (hc : Fintype.card E = 2*n+1) :
    Covers g n need m := by
  intro i hi hin hpos
  obtain ⟨S,hs,_,h1,_,hxi⟩ := hpos
  exact h.edge hc hi hin (hs _ hxi _ h1 (h.ne_one hi hin))

omit [Fintype E] in
lemma link_bit (h : Model n b z m g) (hcov : Covers g n need v)
    {S : Finset E} (hs : Compatible S) (h0 : 0 ∈ S) (hsize : need+3 ≤ S.card)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (hxi : pt g i ∈ S) (hxj : pt g j ∈ S) :
    v.testBit ((n-i+j) % n) = true := by
  have hne : pt g i ≠ 0 := pow_ne_zero _ h.nonzero
  apply hcov _ _ (Nat.mod_lt _ h.size)
  · rw [h.diff hi]
    exact ratio_possible hs h0 hsize hxi hxj hne
  · by_contra! hzero
    have he := h.diff hi j
    rw [Nat.eq_zero_of_le_zero hzero, show pt g 0 = 1 by simp [pt]] at he
    exact hij (h.inj (mem_range.mpr hi) (mem_range.mpr hj) ((div_eq_one_iff_eq hne).mp he.symm).symm)

omit [Fintype E] in
lemma linked (h : Model n b z m g) (hcov : Covers g n need v)
    {S : Finset E} (hs : Compatible S) (h0 : 0 ∈ S) (hsize : need+3 ≤ S.card)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (hxi : pt g i ∈ S) (hxj : pt g j ∈ S) :
    (neighbors n (doubled n v) i).testBit j = true :=
  neighbor_of_bit hi hj (link_bit h hcov hs h0 hsize hi hj hij hxi hxj)

def test (n need v i : ℕ) : Bool :=
  let d := doubled n v
  clear n d need (v &&& neighbors n d i)

theorem indices (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hi : 0 < i) (hin : i < n)
    (hpos : Possible need (pt g i)) :
    ∃ (S : Finset E) (A : Finset ℕ), Compatible S ∧ 0 ∈ S ∧ 1 ∈ S ∧
      need+3 ≤ S.card ∧ pt g i ∈ S ∧ need ≤ A.card ∧
      ∀ j ∈ A, j < n ∧ pt g j ≠ pt g i ∧ pt g j ≠ 1 ∧ pt g j ∈ S := by
  classical
  obtain ⟨S,hs,h0,h1,hsize,hxi⟩ := hpos
  let T := ((S.erase 0).erase 1).erase (pt g i)
  have ht (x : E) (hx : x ∈ T) : x ≠ pt g i ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ∈ S := by
    simpa only [T, mem_erase] using hx
  have hT : need ≤ T.card := by
    have hne : pt g i ≠ 0 := pow_ne_zero _ h.nonzero
    have ha : 1 ∈ S.erase 0 := mem_erase.mpr ⟨one_ne_zero,h1⟩
    have hb : pt g i ∈ (S.erase 0).erase 1 :=
      mem_erase.mpr ⟨h.ne_one hi hin, mem_erase.mpr ⟨hne,hxi⟩⟩
    unfold T
    rw [card_erase_of_mem hb, card_erase_of_mem ha, card_erase_of_mem h0]
    omega
  let A := (range n).filter (fun j => pt g j ∈ T)
  have ha {j : ℕ} (hj : j ∈ A) : j < n ∧ pt g j ∈ T := by
    simpa only [A, mem_filter, mem_range] using hj
  have hcard : need ≤ A.card := by
    have hsub : T ⊆ A.image (pt g) := by
      intro x hx
      obtain ⟨_,_,hne,hxs⟩ := ht x hx
      obtain ⟨j,hj,rfl⟩ := h.lift hc hne (by simpa using hs x hxs 0 h0 hne)
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj,hx⟩,rfl⟩
    exact hT.trans ((card_le_card hsub).trans card_image_le)
  refine ⟨S,A,hs,h0,h1,hsize,hxi,hcard,?_⟩
  intro j hj
  obtain ⟨hji,hj1,_,hjs⟩ := ht _ (ha hj).2
  exact ⟨(ha hj).1,hji,hj1,hjs⟩

theorem removed (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hcov : Covers g n need v) (hi : 0 < i) (hin : i < n)
    (hpos : Possible need (pt g i)) (he : test n need v i = true) : False := by
  obtain ⟨S,A,hs,h0,h1,hsize,hxi,hcard,ha⟩ := indices h hc hi hin hpos
  apply sound n (doubled n v) need _ he A _ _ hcard
  · intro j hj l hl hjl
    exact linked h hcov hs h0 hsize (ha j hj).1 (ha l hl).1 hjl
      (ha j hj).2.2.2 (ha l hl).2.2.2
  · intro j hj
    obtain ⟨hjn,hneq,hn1,hjs⟩ := ha j hj
    have hpos' : 0 < j := by
      by_contra! hz
      exact hn1 (by simp [pt, Nat.eq_zero_of_le_zero hz])
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hcov j hpos' hjn ⟨S,hs,h0,h1,hsize,hjs⟩,
      linked h hcov hs h0 hsize hin hjn (fun e => hneq (congrArg (pt g) e.symm)) hxi hjs⟩

end PaleyFinite

/-!
# Propagating exclusions among normalized triples

Inversion, complementation and the prime Frobenius carry a possible
triple to another possible triple. A failed membership test thus rules
out the original triple without another search.
-/

namespace PaleyFinite

open Finset Cyclic Search

def allowed (n v i : ℕ) : Bool :=
  (i % n == 0) || v.testBit (i % n)

def transforms (p n b z v i : ℕ) : Bool :=
  let u := n + atIndex b z i
  allowed n v (n-i) && allowed n v (i*p) &&
    (decide (u % 2 = 1) || allowed n v (u/2))

/-- A packed list specifies the order of elimination. -/
def exhaust (p q n b z need order : ℕ) : ℕ → ℕ → Bool
  | 0, v => allFrom (fun i => !v.testBit i || (i*q % n == i)) n
  | k+1, v =>
    let i := atIndex b order k
    (!transforms p n b z v i || test n need v i) &&
      exhaust p q n b z need order k (flip v i)

variable {E : Type*} [Field E] {g : E}
variable {n p q b z m v need i j k order : ℕ}

lemma permit (h : Model n b z m g) (hc : Covers g n need v)
    (hi : Possible need (pt g i)) : allowed n v i = true := by
  unfold allowed
  by_cases he : i % n = 0
  · simp [he]
  · rw [← h.period i] at hi
    simp [hc _ (Nat.pos_of_ne_zero he) (Nat.mod_lt _ h.size) hi]

variable [Fact p.Prime] [CharP E p]

lemma transform_ok (h : Model n b z m g) (hc : Covers g n need v)
    (hi : 0 < i) (hin : i < n) (ha : Possible need (pt g i)) :
    transforms p n b z v i = true := by
  dsimp only [transforms]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨permit h hc ?_, permit h hc ?_⟩, ?_⟩
  · have hr : pt g (n-i) = 1 / pt g i := by
      have he := h.diff hin 0
      rw [h.period, add_zero, show pt g 0 = 1 by simp [pt]] at he
      exact he
    obtain ⟨S,hS,h0,h1,hn,hxi⟩ := ha
    rw [hr]
    exact ratio_possible hS h0 hn hxi h1 (pow_ne_zero _ h.nonzero)
  · rw [pt, ← mul_assoc, pow_mul]
    exact ha.power
  · by_cases he : (n + atIndex b z i) % 2 = 1
    · exact Or.inl he
    right
    apply permit h hc
    rw [pt, show 2*((n + atIndex b z i)/2) = n + atIndex b z i by omega,
      pow_add, h.half, ← (h.minus i hi hin).1, neg_one_mul, neg_sub]
    exact ha.complement

variable [Fintype E]

theorem holds (h : Model n b z m g) (hcard : Fintype.card E = 2*n+1)
    (hc : Covers g n need v) (he : exhaust p q n b z need order k v = true) :
    ∀ i, 0 < i → i < n → Possible need (pt g i) → i*q % n = i := by
  induction k generalizing v with
  | zero =>
    intro i hi hin ha
    have hf := allFrom_spec he i hin
    simpa [hc i hi hin ha] using hf
  | succ k ih =>
    rw [exhaust] at he
    obtain ⟨hfirst,hnext⟩ := Bool.and_eq_true_iff.mp he
    apply ih _ hnext
    intro i hi hin ha
    by_cases hei : atIndex b order k = i
    · rw [hei, transform_ok h hc hi hin ha] at hfirst
      exact (removed h hcard hc hi hin ha hfirst).elim
    · rw [other hei]
      exact hc i hi hin ha

def OnLine (E : Type*) [Field E] (q need : ℕ) : Prop :=
  ∀ S : Finset E, Compatible S → 0 ∈ S → 1 ∈ S → need+3 ≤ S.card →
    ∀ x ∈ S, x^q = x

theorem conclude (hq : 0 < q) (hg : Model n b z m g)
    (hcard : Fintype.card E = 2*n+1) (hcov : Covers g n need v)
    {count : ℕ} (he : exhaust p q n b z need order count v = true) :
    OnLine E q need := by
  intro S hs h0 h1 hc x hx
  by_cases hz : x = 0
  · simp [hz,zero_pow hq.ne']
  by_cases hx1 : x = 1
  · simp [hx1]
  obtain ⟨i, hi, rfl⟩ := hg.lift hcard hz (by simpa using hs _ hx _ h0 hz)
  have hpos : 0 < i := by
    by_contra! hle
    exact hx1 (by simp [pt,Nat.eq_zero_of_le_zero hle])
  have ht' := holds hg hcard hcov he i hpos hi ⟨S,hs,h0,h1,hc,hx⟩
  calc
    _ = pt g (i*q) := by rw [pt, pt, ← pow_mul, mul_assoc]
    _ = _ := by rw [← hg.period (i*q), ht']

theorem certify (hp : 2 < p) (hq : 0 < q) (hn : 0 < n)
    (hcard : Fintype.card E = 2*n+1)
    {ξ w : ℕ} (ht : Table p k n ξ b w z m)
    {count : ℕ} (he : exhaust p q n b z need order count m = true) :
    OnLine E q need := by
  obtain ⟨g,hg⟩ := exists_model hp hn hcard ht
  exact conclude hq hg hcard (initial hg hcard) he

end PaleyFinite

/-!
# Covering a cyclic neighborhood by almost independent sets

We give a collection of subsets, called colors, and check that a clique
of the target size meets each color at most once. Any edge within such
a color is tested by a search with two fewer vertices. The colors also
cover the other half of the neighborhood after a reflection.
-/

namespace PaleyFinite

open Finset Cyclic Search

def candidates (n v x : ℕ) := v &&& neighbors n (doubled n v) x

def mirror (n x i : ℕ) := (n-i+x) % n

/-- Look for a clique meeting a color twice. -/
def clashes (n d u b : ℕ) : ℕ → ℕ → Bool
  | 0, c => c == 0
  | t+1, c =>
    if c = 0 then true else
    let m := leaf c
    let k := adjacent n d m
    let r := c ^^^ m
    children n d (clear n d b) 64 (u &&& k) (r &&& k) && clashes n d u b t r

def batch (n v x b : ℕ) (cs : List ℕ) : Bool :=
  cs.all (clashes n (doubled n v) (candidates n v x) b 64)

def total (cs : List ℕ) : ℕ := cs.foldr (· ||| ·) 0

def Includes (c i : ℕ) : Prop := c.testBit i = true

instance (c i : ℕ) : Decidable (Includes c i) := by unfold Includes; infer_instance

def Bound (n v x b k c : ℕ) : Prop :=
  ∀ s, Joined n (doubled n v) s → Fits s (candidates n v x) → b+2 ≤ s.card →
    (s.filter (Includes c)).card ≤ k

def both (n v x c : ℕ) : Bool :=
  allFrom (fun i => !(candidates n v x).testBit i ||
    c.testBit i || c.testBit (mirror n x i)) n

def Blocked (n v x need : ℕ) : Prop :=
  ∀ s, (∀ i ∈ s, i < n) → Joined n (doubled n v) s → Fits s (candidates n v x) →
    need ≤ s.card → Joined n (doubled n v) (s.image (mirror n x)) →
    Fits (s.image (mirror n x)) (candidates n v x) → False

variable {n d u b x v t i j k l c e : ℕ} {s : Finset ℕ}

lemma no_double (hc : clashes n d u b t c = true) (hj : Joined n d s)
    (hp : Fits s u) (hb : b+2 ≤ s.card) (hi : i ∈ s) (hi' : Includes c i)
    (hj' : j ∈ s) (hj'' : Includes c j) (hne : i ≠ j) : False := by
  induction t generalizing c with
  | zero =>
    have h : c = 0 := by simpa [clashes] using hc
    simp [Includes,h] at hi'
  | succ t ih =>
    have hn : c ≠ 0 := by rintro rfl; simp [Includes] at hi'
    obtain ⟨l,hl,_⟩ := leaf_spec hn
    simp only [clashes,hn,hl,↓reduceIte,Bool.and_eq_true] at hc
    change children n d (clear n d b) 64 (u &&& neighbors n d l)
      (flip c l &&& neighbors n d l) = true ∧ clashes n d u b t (flip c l) = true at hc
    have extract (a : ℕ) (ha : a ∈ s) (hcol : Includes c a)
        (hc' : l ∈ s) (hh : l ≠ a) : False := by
      apply branches (sound n d b) hc.1 (s := s.erase l) _ _ _ (i := a)
      · exact mem_erase.mpr ⟨hh.symm,ha⟩
      · rw [Nat.testBit_and, other hh, hj _ hc' _ ha hh]
        exact Bool.and_eq_true_iff.mpr ⟨hcol,rfl⟩
      · exact fun p hq q hr => hj _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr)
      · intro z hz
        obtain ⟨hne', hz'⟩ := mem_erase.mp hz
        rw [Nat.testBit_and,hp _ hz',hj _ hc' _ hz' hne'.symm]
        rfl
      · rw [card_erase_of_mem hc']
        omega
    by_cases h1 : l = i
    · exact extract j hj' hj'' (h1 ▸ hi) (h1 ▸ hne)
    by_cases h2 : l = j
    · exact extract i hi hi' (h2 ▸ hj') (h2 ▸ hne.symm)
    exact ih hc.2 (by rwa [Includes, other h1]) (by rwa [Includes, other h2])

lemma Bound.add (hc : Bound n v x b k c) (he : Bound n v x b l e) :
    Bound n v x b (k+l) (c ||| e) := by
  intro s hj hp hb
  have h : s.filter (Includes (c ||| e)) ⊆ s.filter (Includes c) ∪ s.filter (Includes e) := by
    intro i hi
    simp only [Includes, mem_filter, mem_union, Nat.testBit_or, Bool.or_eq_true] at hi ⊢
    tauto
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add
    (hc _ hj hp hb) (he _ hj hp hb)))

theorem checked {cs : List ℕ} (h : batch n v x b cs = true) :
    Bound n v x b cs.length (total cs) := by
  induction cs with
  | nil =>
    intro s _ _ _
    simp [total]
    apply eq_empty_of_forall_notMem
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Includes] at hi'
  | cons c cs ih =>
    simp only [batch,List.all_cons,Bool.and_eq_true] at h
    have first : Bound n v x b 1 c := by
      intro s hj hp hb
      apply card_le_one.mpr
      intro i hi j hj'
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj',hj''⟩ := mem_filter.mp hj'
      exact by_contra (no_double h.1 hj hp hb hi hi' hj' hj'')
    rw [List.length_cons,Nat.add_comm]
    exact first.add (ih h.2)

lemma mirror_cast (n x i : ℕ) (hi : i < n) : (mirror n x i : ZMod n) = x - i := by
  rw [mirror,ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub hi.le,ZMod.natCast_self]
  ring

lemma mirror_inj (x : ℕ) (h : ∀ i ∈ s, i < n) : Set.InjOn (mirror n x) ↑s := by
  intro i hi j hj e
  have he := congrArg (Nat.cast : ℕ → ZMod n) e
  rw [mirror_cast _ _ _ (h i hi),mirror_cast _ _ _ (h j hj)] at he
  have he' := (ZMod.natCast_eq_natCast_iff i j n).mp (sub_right_injective he)
  change i % n = j % n at he'
  rwa [Nat.mod_eq_of_lt (h i hi), Nat.mod_eq_of_lt (h j hj)] at he'

theorem block (hc : Bound n v x b k c) (hboth : both n v x c = true) (hk : 2*k < b+2) :
    Blocked n v x (b+2) := by
  intro s hn hj hp hb hj' hp'
  have he := card_image_of_injOn (mirror_inj x hn)
  have h1 := hc s hj hp hb
  have h2 := hc _ hj' hp' (hb.trans_eq he.symm)
  let T := s.filter (fun i => ¬ Includes c i)
  have hsub : T.image (mirror n x) ⊆ (s.image (mirror n x)).filter (Includes c) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨his,hic⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_image_of_mem _ his,?_⟩
    have ht := allFrom_spec hboth _ (hn i his)
    simp [hp _ his] at ht
    exact ht.resolve_left hic
  have ht := (card_le_card hsub).trans h2
  rw [card_image_of_injOn (mirror_inj x (fun i hi => hn i (mem_filter.mp hi).1))] at ht
  have he' := card_filter_add_card_filter_not (s := s) (Includes c)
  change T.card ≤ k at ht
  dsimp [T] at ht
  omega

end PaleyFinite

/-! Using covered color classes to exclude whole orbits. -/

namespace PaleyFinite
open Finset Cyclic Search

variable {n p b z m v w i x y need order k : ℕ}

lemma reverse_diff (x : ℕ) (hi : i < n) (hy : y < n) :
    (n-mirror n x i+mirror n x y) % n = (n-y+i) % n := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hm : mirror n x i < n := Nat.mod_lt (n-i+x) (show 0 < n by omega)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hm.le,Nat.cast_sub hy.le,
    mirror_cast _ _ _ hi,mirror_cast _ _ _ hy]
  ring

lemma reverse_link (hi : i < n) (hx : x < n) :
    (n-x+mirror n x i) % n = (n-i+0) % n := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hx.le,Nat.cast_sub hi.le,mirror_cast _ _ _ hi]
  ring

variable {E : Type*} [Field E] [Fintype E] {g : E}

theorem painted (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hcov : Covers g n need v) (hi : 0 < i) (hin : i < n)
    (hpos : Possible need (pt g i)) (hb : Blocked n v i need) : False := by
  obtain ⟨S,A,hs,h0,h1,hsize,hxi,hcard,ha⟩ := indices h hc hi hin hpos
  have he (j : ℕ) (hj : j ∈ A) : j ≠ 0 := by
    intro e
    exact (ha j hj).2.2.1 (by simp [pt,e])
  have hx (j : ℕ) (hj : j ∈ A) : j ≠ i := by
    intro e
    exact (ha j hj).2.1 (congrArg (pt g) e)
  have hmir (j : ℕ) : mirror n i j < n := Nat.mod_lt _ h.size
  apply hb A (fun j hj => (ha j hj).1) _ _ hcard
  · intro r hr s hst hrs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hst
    apply neighbor_of_bit (hmir j) (hmir l)
    rw [reverse_diff i (ha j hj).1 (ha l hl).1]
    exact link_bit h hcov hs h0 hsize (ha l hl).1 (ha j hj).1
      (fun e => hrs (congrArg (mirror n i) e.symm)) (ha l hl).2.2.2 (ha j hj).2.2.2
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨hjn,_,_,hjs⟩ := ha j hj
    rw [candidates,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨link_bit h hcov hs h0 hsize hjn hin (hx j hj) hjs hxi,?_⟩
    apply neighbor_of_bit hin (hmir j)
    rw [reverse_link hjn hin]
    exact link_bit h hcov hs h0 hsize hjn h.size (he j hj) hjs (by simpa [pt] using h1)
  · intro j hj l hl hjl
    exact linked h hcov hs h0 hsize (ha j hj).1 (ha l hl).1 hjl
      (ha j hj).2.2.2 (ha l hl).2.2.2
  · intro j hj
    obtain ⟨hjn,_,_,hjs⟩ := ha j hj
    rw [candidates,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hcov j (Nat.pos_of_ne_zero (he j hj)) hjn ⟨S,hs,h0,h1,hsize,hjs⟩,
      linked h hcov hs h0 hsize hin hjn (hx j hj).symm hxi hjs⟩

/-- The first orbit member is ruled out by a color certificate,
the remaining members by the three elementary transformations. -/
def shrink (p n b z order w : ℕ) : ℕ → ℕ → Bool
  | 0,v => v == w
  | k+1,v =>
    let i := atIndex b order k
    !transforms p n b z v i && shrink p n b z order w k (flip v i)

variable [Fact p.Prime] [CharP E p]

omit [Fintype E] in
theorem shrink_valid (h : Model n b z m g) (hc : Covers g n need v)
    (he : shrink p n b z order w k v = true) : Covers g n need w := by
  induction k generalizing v with
  | zero =>
    have hv : v = w := eq_of_beq he
    rwa [← hv]
  | succ k ih =>
    obtain ⟨hfirst,hrest⟩ := Bool.and_eq_true_iff.mp he
    apply ih _ hrest
    intro i hi hin hpos
    by_cases h' : atIndex b order k = i
    · change (!transforms p n b z v (atIndex b order k)) = true at hfirst
      rw [h',transform_ok h hc hi hin hpos] at hfirst
      contradiction
    · rw [other h']
      exact hc i hi hin hpos

theorem advance (h : Model n b z m g) (hc : Fintype.card E = 2*n+1)
    (hcov : Covers g n need v) (hb : Blocked n v i need)
    (he : shrink p n b z order w k (flip v i) = true) : Covers g n need w := by
  apply shrink_valid h _ he
  intro j hj hjn hpos
  by_cases h' : i = j
  · subst j
    exact (painted h hc hcov hj hjn hpos hb).elim
  rw [other h']
  exact hcov j hj hjn hpos

end PaleyFinite

/-! Partition a long table into independently checked ranges of indices. -/

namespace PaleyFinite
namespace Cyclic

def powerStep (p k ξ b w i : ℕ) : Bool :=
  step p k ξ (atIndex b w i) == atIndex b w (i+1)

def logStep (p k n b w z m j : ℕ) : Bool :=
  let i := j+1
  let r := atIndex b z i
  decide (r < 2*n) && (mix p 1 (k+1) 1 (atIndex b w r) == atIndex b w (2*i)) &&
    (decide (r % 2 = 1) || m.testBit i)

theorem append {f : ℕ → Bool} {a : ℕ} (k : ℕ) (ha : allFrom f a = true)
    (hb : allFrom (fun j => f (a+j)) k = true) : allFrom f (a+k) = true := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hb
    exact Bool.and_eq_true_iff.mpr ⟨ih h1,h2⟩

/-- A compact list of vertex indices, with the least significant digit first. -/
def unpack (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c =>
    if c = 0 then 0 else (1 <<< (c % n)) ||| unpack n k (c/n)

def palette (n : ℕ) (cs : List ℕ) := cs.map (unpack n 64)

end Cyclic
end PaleyFinite

/-! A verified line criterion rules out an intermediate maximal clique. -/

namespace PaleyFinite

open Finset

variable {E : Type*} [Field E] [Fintype E] {q need : ℕ}

theorem of_onLine (ho : Fintype.card E = q^2) (hq : IsPrimePow q) (hodd : Odd q)
    (hsize : need+2 = (q+q % 4)/2) (hl : OnLine E q need) :
    SquareFields.Gap E q := by
  classical
  intro S hs hmax h
  obtain ⟨hlo,hhi⟩ := h
  have hc : need+3 ≤ S.card := by omega
  obtain ⟨b,hb,a,ha,hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨T,hT,h₀,h₁,hc',ht⟩ := rebase hs ha hb hne
  have hmem (x : E) (hx : x ∈ S) : ((x-a)/(b-a))^q = (x-a)/(b-a) :=
    hl T hT h₀ h₁ (hc.trans_eq hc') _ (ht _ hx)
  obtain ⟨σ,hσ⟩ := SquareFields.conjugation ho hq
  let L := univ.filter fun x : E => σ ((x-a)/(b-a)) = (x-a)/(b-a)
  have hL (x : E) : x ∈ L ↔ σ ((x-a)/(b-a)) = (x-a)/(b-a) := by simp [L]
  have hd := sub_ne_zero.mpr hne
  have hq' := hq.one_lt
  let d := (q+1)/2
  have hodd' := Nat.odd_iff.mp hodd
  have he : 2*d = q+1 := by unfold d; omega
  have hcard : Fintype.card E - 1 = 2*((q-1)*d) := by
    rw [ho, mul_left_comm, he]
    zify [show 1 ≤ q^2 from Nat.one_le_pow _ _ (by omega), show 1 ≤ q by omega]
    ring
  have hLS : L = S := by
    apply hmax L _ (fun x hx => (hL _).mpr ((hσ _).trans (hmem x hx)))
    intro x hx y hy hxy
    have hf := congrArg₂ (· - ·) ((hL _).mp hx) ((hL _).mp hy)
    rw [← map_sub, ← sub_div, sub_sub_sub_cancel_right, hσ] at hf
    have hn := div_ne_zero (sub_ne_zero.mpr hxy) hd
    have hfix : ((x-y)/(b-a))^(q-1) = 1 := by
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), hf, one_mul]
    have hsq : IsSquare ((x-y)/(b-a)) := by
      apply (isSquare_iff_exists_sq _).mpr
      apply PrimePowerCliques.extract (Nat.mul_pos (Nat.sub_pos_of_lt hq') (by omega : 0 < d))
        hcard hn
      rw [pow_mul, hfix, one_pow]
    simpa only [div_mul_cancel₀ _ hd] using hsq.mul (hs b hb a ha hne)
  obtain ⟨U,hU,hu⟩ := SquareFields.fixed ho hq'
  let f := fun z : E => a + z*(b-a)
  have hi : Function.Injective f :=
    fun _ _ heq => mul_right_cancel₀ hd (add_left_cancel heq)
  have hsub : U.image f ⊆ L := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    apply (hL _).mpr
    rw [hσ]
    simpa [f, hd] using hu z hz
  rw [hLS] at hsub
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hi, hU] at hle
  exact hhi.not_ge hle

theorem small_gap (ho : Fintype.card E = q^2) {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hq : p^e = q) (hodd : q % 2 = 1) (hsize : need+2 = (q+q % 4)/2)
    (hl : ∀ [CharP E p], Fintype.card E = q^2 → OnLine E q need) :
    SquareFields.Gap E q := by
  let : CharP E p := SquareFields.characteristic (t := e*2) hp
    (by rw [Nat.card_eq_fintype_card, ho, pow_mul, hq])
  exact of_onLine ho ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,hq⟩)
    (Nat.odd_iff.mpr hodd) hsize (hl ho)

end PaleyFinite
