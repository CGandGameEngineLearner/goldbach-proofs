
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card


/-!
# Triangularity of the minuscule recursions

For a nonnegative dominant weight remove a column of height equal to the
number of its positive entries. Among all ways of adding this column
back, placing the boxes in the first rows has strictly largest height.
This gives an induction that is independent of the eigenvalues. Negative
weights are reached by descending along the central cocharacter.
-/

open Finset

namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ}

/-- Height of nonnegative partitions for column induction. -/
def columnHeight (μ : Fin n → ℤ) : ℕ :=
  ∑ i, (n - i.val) * (μ i).toNat

theorem columnHeight_add {μ : Fin n → ℤ} (hμ : ∀ i, 0 ≤ μ i) (S : Finset (Fin n)) :
    columnHeight (fun i => μ i + if i ∈ S then 1 else 0) =
      columnHeight μ + ∑ i ∈ S, (n - i.val) := by
  have h (i : Fin n) :
      (n - i.val) * (μ i + if i ∈ S then 1 else 0).toNat =
        (n - i.val) * (μ i).toNat + if i ∈ S then n - i.val else 0 := by
    by_cases hi : i ∈ S
    · simp [hi, Int.toNat_add (hμ i) (show (0 : ℤ) ≤ 1 by decide), Nat.mul_add]
    · simp [hi]
  simp_rw [columnHeight, h, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Strict maximality of a prefx among subsets of its size. -/
theorem column_lt_prefix {S T : Finset (Fin n)}
    (initial : ∀ i j, i ≤ j → j ∈ S → i ∈ S)
    (hs : S.Nonempty) (hsize : T.card = S.card) (hne : T ≠ S) :
    (∑ i ∈ T, (n - i.val)) < ∑ i ∈ S, (n - i.val) := by
  let a := S.max' hs
  have ha : a ∈ S := max'_mem S hs
  have ht : (T \ S).Nonempty :=
    sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hsize.ge)
  have hdiff : (∑ i ∈ T \ S, (n - i.val)) < ∑ i ∈ S \ T, (n - i.val) := by
    calc
      _ < ∑ _i ∈ T \ S, (n - a.val) := by
        apply sum_lt_sum_of_nonempty ht
        intro i hi
        have hia : ¬ i ≤ a := fun h => (mem_sdiff.mp hi).2 (initial i a h ha)
        omega
      _ = ∑ _i ∈ S \ T, (n - a.val) := by rw [sum_const, sum_const, card_sdiff_comm hsize]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hia : i ≤ a := le_max' S i (mem_sdiff.mp hi).1
        omega
  have h₁ : T \ (S ∩ T) = T \ S := by ext; simp
  have h₂ : S \ (S ∩ T) = S \ T := by ext; simp
  rw [← sum_sdiff (inter_subset_right (s₁ := S) (s₂ := T)),
      ← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)), h₁, h₂]
  exact Nat.add_lt_add_right hdiff _

/-- Removing the leftmost column has strictly smaller height, as does
putting it back in any positions except the first rows. -/
theorem column_induction (P : (Fin n → ℤ) → Prop) (zero : P 0)
    (vanish : ∀ μ, ¬Antitone μ → P μ)
    (step : ∀ μ, Antitone μ → P μ → ∀ S : Finset (Fin n), S.Nonempty →
      (∀ T : Finset (Fin n), T.card = S.card → T ≠ S →
        P (fun i => μ i + if i ∈ T then 1 else 0)) →
      P (fun i => μ i + if i ∈ S then 1 else 0))
    (μ : Fin n → ℤ) (hn : ∀ i, 0 ≤ μ i) : P μ := by
  generalize hd : columnHeight μ = d
  induction d using Nat.strong_induction_on generalizing μ with
  | ind d ih =>
    by_cases hz : μ = 0
    · exact hz.symm ▸ zero
    by_cases hm : Antitone μ
    · let S := univ.filter (fun i => 0 < μ i)
      have mem (i : Fin n) : i ∈ S ↔ 0 < μ i := by simp [S]
      have hs : S.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
        exact ⟨i, (mem i).mpr (lt_of_le_of_ne (hn i) (Ne.symm hi))⟩
      have hp : ∀ i j, i ≤ j → j ∈ S → i ∈ S := fun i j hij hj =>
        (mem i).mpr (lt_of_lt_of_le ((mem j).mp hj) (hm hij))
      let ν : Fin n → ℤ := fun i => max (μ i - 1) 0
      have hv : Antitone ν := fun _ _ hij => max_le_max (sub_le_sub_right (hm hij) _) le_rfl
      have hvn : ∀ i, 0 ≤ ν i := fun _ => le_max_right _ _
      have e : (fun i => ν i + if i ∈ S then 1 else 0) = μ := by
        funext i
        have := hn i
        simp only [ν, mem]
        split <;> omega
      have ed := columnHeight_add hvn S
      rw [e, hd] at ed
      have hvlt : columnHeight ν < d := by
        have hpos : 0 < ∑ i ∈ S, (n - i.val) := sum_pos (fun i _ => by omega) hs
        omega
      rw [← e]
      refine step ν hv (ih _ hvlt ν hvn rfl) S hs ?_
      intro T ht hne
      have hlt : columnHeight (fun i => ν i + if i ∈ T then 1 else 0) < d := by
        rw [columnHeight_add hvn, ed]
        exact Nat.add_lt_add_left (column_lt_prefix hp hs ht hne) _
      exact ih _ hlt _ (fun i => add_nonneg (hvn i) (by split <;> decide)) rfl
    · exact vanish μ hm

/-- Induction on all integral weights, with one extra central step. -/
theorem coweight_induction (P : (Fin n → ℤ) → Prop) (zero : P 0)
    (vanish : ∀ μ, ¬Antitone μ → P μ)
    (next : ∀ μ, Antitone μ → P (fun i => μ i + 1) → P μ)
    (step : ∀ μ, Antitone μ → P μ → ∀ S : Finset (Fin n), S.Nonempty →
      (∀ T : Finset (Fin n), T.card = S.card → T ≠ S →
        P (fun i => μ i + if i ∈ T then 1 else 0)) →
      P (fun i => μ i + if i ∈ S then 1 else 0)) : ∀ μ, P μ := by
  have aux (d : ℕ) (μ : Fin n → ℤ) (hd : ∀ i, -(d : ℤ) ≤ μ i) : P μ := by
    induction d generalizing μ with
    | zero => exact column_induction P zero vanish step μ (by simpa using hd)
    | succ d ih =>
      by_cases hm : Antitone μ
      · apply next μ hm
        exact ih _ fun i => by have := hd i; omega
      · exact vanish μ hm
  intro μ
  refine aux (∑ i, (-μ i).toNat) μ ?_
  intro i
  have hh := single_le_sum (f := fun j => (-μ j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- The determinant cocharacter shifts every row and has just one term. -/
theorem shift {f : (Fin n → ℤ) → ℂ} {e : ℕ → ℂ}
    (rf : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = e r * f μ)
    (hn : n ≠ 0) {μ : Fin n → ℤ} (hm : Antitone μ) :
    f (fun i => μ i + 1) = e n * f μ := by
  have eq : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simpa [eq] using rf μ hm n (Nat.pos_of_ne_zero hn) le_rfl

/-- Uniqueness on the entire coweight lattice. Only the top eigenvalue
must be a unit. The prescribed value at the identity is allowed to vanish. -/
theorem unique (hn : n ≠ 0) {e : ℕ → ℂ} (he : e n ≠ 0)
    {f g : (Fin n → ℤ) → ℂ}
    (hf : ∀ μ, ¬Antitone μ → f μ = 0)
    (hg : ∀ μ, ¬Antitone μ → g μ = 0)
    (rf : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = e r * f μ)
    (rg : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        g (fun i => μ i + if i ∈ S then 1 else 0)) = e r * g μ)
    (h : f 0 = g 0) : f = g := by
  apply funext
  refine coweight_induction (fun μ => f μ = g μ) h ?_ ?_ ?_
  · exact fun μ hm => (hf μ hm).trans (hg μ hm).symm
  · intro μ hm ih
    exact mul_left_cancel₀ he ((shift rf hn hm).symm.trans (ih.trans (shift rg hn hm)))
  intro μ hm ih S hs other
  let U := (univ : Finset (Fin n)).powersetCard S.card
  let F (T : Finset (Fin n)) := fun i => μ i + if i ∈ T then 1 else 0
  have hmem : S ∈ U := mem_powersetCard.mpr ⟨subset_univ S, rfl⟩
  have hpos : 1 ≤ S.card := card_pos.mpr hs
  have hle : S.card ≤ n := by simpa using card_le_univ S
  have hsum : (∑ T ∈ U, f (F T)) = ∑ T ∈ U, g (F T) := by
    exact (rf μ hm S.card hpos hle).trans
      ((congrArg (e S.card * ·) ih).trans (rg μ hm S.card hpos hle).symm)
  have herase : (∑ T ∈ U.erase S, f (F T)) = ∑ T ∈ U.erase S, g (F T) := by
    apply sum_congr rfl
    intro T ht
    obtain ⟨hne, h₁⟩ := mem_erase.mp ht
    exact other T (mem_powersetCard.mp h₁).2 hne
  rw [← sum_erase_add U (fun T => f (F T)) hmem,
      ← sum_erase_add U (fun T => g (F T)) hmem, herase] at hsum
  exact add_left_cancel hsum

end LanglandsAutomorphic.GodementJacquetCS.CS
