import Mathlib

/-! Uniform bounds for the number of ordered representations of a target as a sum
of powers of a fixed base. Exponents may repeat. -/

namespace Conjectures.Goldbach.OrderedPowerSumFibers_aux

open Finset

def total (b : ℕ) (l : List ℕ) : ℕ := (l.map (fun a => b ^ a)).sum

/-- The possible largest exponents of a nonempty representation. -/
def largestChoices (b r s : ℕ) : Finset ℕ :=
  Icc (Nat.log b s - Nat.log b r) (Nat.log b s)

theorem largestChoices_card (b r s : ℕ) :
    (largestChoices b r s).card ≤ Nat.log b r + 1 := by
  simp only [largestChoices, Nat.card_Icc]
  omega

/-- A finite search tree obtained by removing a largest term. -/
def candidates (b : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, s => (largestChoices b (n + 1) s).biUnion fun m =>
      (candidates b n (s - b ^ m)).biUnion fun t =>
        (range (n + 1)).image fun i => t.take i ++ m :: t.drop i

/-- An explicit bound independent of the target. -/
def bound (b r : ℕ) : ℕ :=
  r.factorial * ∏ j ∈ range r, (Nat.log b (j + 1) + 1)

theorem bound_succ (b n : ℕ) :
    bound b (n + 1) = (Nat.log b (n + 1) + 1) * (bound b n * (n + 1)) := by
  simp only [bound, Nat.factorial_succ, prod_range_succ]
  ring

theorem candidates_card (b n s : ℕ) : (candidates b n s).card ≤ bound b n := by
  induction n generalizing s with
  | zero => simp [candidates, bound]
  | succ n ih =>
    have inner (m : ℕ) : ((candidates b n (s - b ^ m)).biUnion fun t =>
        (range (n + 1)).image fun i => t.take i ++ m :: t.drop i).card ≤
          bound b n * (n + 1) := by
      apply (card_biUnion_le_card_mul _ _ (n + 1) (fun _ _ =>
        card_image_le.trans (card_range _).le)).trans
      exact Nat.mul_le_mul_right _ (ih _)
    calc
      (candidates b (n + 1) s).card ≤
          (largestChoices b (n + 1) s).card * (bound b n * (n + 1)) :=
        card_biUnion_le_card_mul _ _ _ (fun m _ => inner m)
      _ ≤ (Nat.log b (n + 1) + 1) * (bound b n * (n + 1)) :=
        Nat.mul_le_mul_right _ (largestChoices_card ..)
      _ = _ := (bound_succ b n).symm

theorem mem_candidates {b : ℕ} (hb : 1 < b) (l : List ℕ) :
    l ∈ candidates b l.length (total b l) := by
  suffices h : ∀ n, ∀ l : List ℕ, l.length = n → l ∈ candidates b n (total b l) from h _ l rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp [candidates]
  | succ n ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; simp [h] at hl
    let m := l.max hne
    obtain ⟨u, v, hsplit⟩ := List.append_of_mem (show m ∈ l from List.max_mem hne)
    have hlen : (u ++ v).length = n := by simp [hsplit] at hl; simp; omega
    have hsum : total b l = b ^ m + total b (u ++ v) := by simp [total, hsplit]; omega
    have hlo : b ^ m ≤ total b l := by omega
    have hu : total b l ≤ (n + 1) * b ^ m := by
      have h := (l.map (fun a => b ^ a)).sum_le_length_nsmul (b ^ m) (by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        exact Nat.pow_le_pow_right (by omega) (List.le_max_of_mem ha))
      simpa [total, hl] using h
    have hpow : 0 < b ^ m := pow_pos (by omega) _
    have hhi : total b l < b ^ (Nat.log b (n + 1) + 1 + m) := by
      rw [pow_add]
      exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self hb (n + 1)) hpow)
    have hr := Nat.log_lt_of_lt_pow (by omega : total b l ≠ 0) hhi
    have hm : m ∈ largestChoices b (n + 1) (total b l) :=
      mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le hb hlo⟩
    have hrest : total b l - b ^ m = total b (u ++ v) := by omega
    have hi : u.length ∈ range (n + 1) := by simp at hlen; apply mem_range.mpr; omega
    apply mem_biUnion.mpr
    refine ⟨m, hm, mem_biUnion.mpr ⟨u ++ v, hrest ▸ ih _ hlen, mem_image.mpr ⟨u.length, hi, ?_⟩⟩⟩
    simpa using hsplit.symm

/-- All ordered exponent lists of the prescribed length and total. -/
def representations (b r s : ℕ) : Finset (List ℕ) :=
  (candidates b r s).filter fun l => l.length = r ∧ total b l = s

@[simp] theorem mem_representations {b r s : ℕ} (hb : 1 < b) (l : List ℕ) :
    l ∈ representations b r s ↔ l.length = r ∧ total b l = s := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact mem_filter.mpr ⟨mem_candidates hb l, rfl, rfl⟩

theorem card_representations_le (b r s : ℕ) : (representations b r s).card ≤ bound b r :=
  (card_le_card (filter_subset _ _)).trans (candidates_card b r s)

/-- Count the members of any finite family whose target lies in a prescribed set. -/
theorem card_targets_le {b r : ℕ} (hb : 1 < b) (A : Finset (List ℕ)) (D : Finset ℕ)
    (hlen : ∀ l ∈ A, l.length = r) :
    (A.filter fun l => total b l ∈ D).card ≤ D.card * bound b r := by
  have hsub : (A.filter fun l => total b l ∈ D) ⊆ D.biUnion (representations b r) := by
    intro l hl
    obtain ⟨ha, hd⟩ := mem_filter.mp hl
    exact mem_biUnion.mpr ⟨_, hd, (mem_representations hb l).mpr ⟨hlen l ha, rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun s _ => card_representations_le ..))

theorem six_binary_bound : bound 2 6 = 77760 := by decide

end Conjectures.Goldbach.OrderedPowerSumFibers_aux

/-- The ordered exponent lists of a given length with a given power sum form
a finite set with an explicit bound independent of the target. -/
theorem Conjectures.Goldbach.OrderedPowerSumFibers (b r s : ℕ) (hb : 1 < b) :
    ∃ S : Finset (List ℕ),
      (∀ l : List ℕ, l ∈ S ↔ l.length = r ∧ (l.map (fun a => b ^ a)).sum = s) ∧
      S.card ≤ r.factorial * ∏ j ∈ Finset.range r, (Nat.log b (j + 1) + 1) := by
  exact ⟨OrderedPowerSumFibers_aux.representations b r s,
    OrderedPowerSumFibers_aux.mem_representations hb, OrderedPowerSumFibers_aux.card_representations_le ..⟩
