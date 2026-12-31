import Conjectures.TriangleLogSaving.Lp08.Prime
import Conjectures.TriangleLogSaving.Dn03.Sieve

namespace LP08

open Finset DN03

def raw (bits count code : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ f x => (x % (1 <<< bits)) :: f (x >>> bits)) count code

def flags (l : List ℕ) : ℕ :=
  l.foldr (fun z m => (1 <<< (z % 262144)) ||| m) 0

lemma flags_bit (l : List ℕ) (m : ℕ) :
    (flags l).testBit m = true ↔ ∃ z ∈ l, z % 262144 = m := by
  induction l with
  | nil => simp [flags]
  | cons z l ih =>
    have h : (1 <<< (z % 262144) : ℕ).testBit m = true ↔ z % 262144 = m := by
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    change ((1 <<< (z % 262144)) ||| flags l).testBit m = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true,h,ih]
    simp

def loc (r z : ℕ) := r + 15015*(z % 262144)

def failAt (r z : ℕ) : Bool :=
  let j := loc r z
  let c := z >>> 18
  if c = 2 then (cell j 0).sqrt ^ 2 == cell j 0
  else
    let x := N - cell j (c % 3)
    let d := c / 3
    decide (1 < d ∧ d < x ∧ x % d = 0)

lemma excluded {r z : ℕ} (h : failAt r z = true) : loc r z ∉ A := by
  intro hj
  have hc (i : ℕ) (hi : i < 3) :=
    (mem_filter.mp hj).2 (cell (loc r z) i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  unfold failAt at h
  dsimp only at h
  split at h
  · exact (hc 0 (by decide)).2.2.2.2 (beq_iff_eq.mp h)
  have hp := (hc ((z >>> 18) % 3) (Nat.mod_lt _ (by decide))).2.2.1
  obtain ⟨hl,hu,hd⟩ := of_decide_eq_true h
  rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd) with e|e
  · exact hl.ne e.symm
  · exact hu.ne e

def passAt (r z : ℕ) : Bool :=
  let j := loc r z
  decide (j < k) && [0,1,2].all fun i =>
    let x := cell j i
    decide (N ≤ 4*x ∧ 2*x < N ∧ x.sqrt^2 ≠ x)

def triples (f : ℕ → ℕ) (r z : ℕ) :=
  ([0,1,2].map fun i => f (cell (loc r z) i)).prod

def batch (r : ℕ) (l : List ℕ) : Bool :=
  l.all (passAt r) &&
  decide (Nat.Coprime (l.map (triples id r)).prod lowPrimes) &&
  decide (Nat.Coprime (l.map (triples (N-·) r)).prod highPrimes)

lemma certified (ok : Covered) {r z : ℕ} {l : List ℕ} (h : batch r l = true) (hz : z ∈ l) :
    loc r z ∈ A := by
  simp only [batch,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := List.all_eq_true.mp h.1.1 z hz
  simp only [passAt,Bool.and_eq_true,decide_eq_true_eq] at he
  refine mem_filter.mpr ⟨mem_range.mpr he.1,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := mem_range.mp hi
  have hm : i ∈ [0,1,2] := by simp; omega
  let a := cell (loc r z) i
  have hd (f : ℕ → ℕ) : f a ∣ (l.map (triples f r)).prod :=
    dvd_trans (List.dvd_prod (List.mem_map.mpr ⟨i,hm,rfl⟩) :
      f a ∣ triples f r z) (List.dvd_prod (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hv : N ≤ 4*a ∧ 2*a < N ∧ a.sqrt^2 ≠ a :=
    of_decide_eq_true (List.all_eq_true.mp he.2 i hm)
  have hn : N = 82990547640 := rfl
  refine ⟨hv.1,hv.2.1,?_,?_,hv.2.2⟩
  · apply prime_of_batch ok (x := N-a) _ _ (hd (N-·)) h.2 <;> omega
  · apply rough_of_batch (x := a) _ (hd id) h.1.2
    omega

def checkSlot (r front ng good nb bad : ℕ) : Bool :=
  let gl := raw 18 ng good
  let bl := raw 38 nb bad
  let rem := mask r
  (front == flags gl) && batch r gl &&
    (rem &&& (front ||| flags bl) == rem) && bl.all (failAt r)

def Slot (r front : ℕ) : Prop :=
  ∀ t : ℕ, front.testBit t = true ↔ r + 15015*t ∈ A

lemma checkSlot_ok (ok : Covered) {r front ng good nb bad : ℕ} (hr : r < 15015)
    (h : checkSlot r front ng good nb bad = true) : Slot r front := by
  simp only [checkSlot,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hg,hp⟩,hm⟩,he⟩ := h
  intro t
  constructor
  · intro hf
    rw [hg,flags_bit] at hf
    obtain ⟨z,hz,rfl⟩ := hf
    exact certified ok hp hz
  · intro hj
    have hbit := (coverA hj).2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hr,zero_add] at hbit
    have hl := congrArg (fun b : ℕ => b.testBit t) hm
    simp only [Nat.testBit_and,Nat.testBit_or,hbit,Bool.true_and,Bool.or_eq_true] at hl
    rcases hl with hl|hl
    · exact hl
    obtain ⟨z,hz,rfl⟩ := (flags_bit _ _).mp hl
    exact False.elim (excluded (List.all_eq_true.mp he z hz) hj)

end LP08
