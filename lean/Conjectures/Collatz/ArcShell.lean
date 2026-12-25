import Mathlib
import Conjectures.Collatz.ArcAncestor
import Conjectures.Collatz.ArcEndpoint

open Finset

private def arcWord (n : ℕ) (a : ℕ → ℕ) (i : ℕ) (j : Fin n) : Fin 2 :=
  Fin.ofNat 2 (a (i - n + j.val) - 1)

private def arcExp {n : ℕ} (w : Fin n → Fin 2) (j : ℕ) : ℕ :=
  if h : j < n then 1 + (w ⟨j, h⟩).val else 0

private lemma arcExp_sum {n : ℕ} (w : Fin n → Fin 2) :
    ∑ j ∈ range n, arcExp w j = n + ∑ j : Fin n, (w j).val := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [arcExp, sum_add_distrib]

private lemma arcWindow {K n i : ℕ} {x a : ℕ → ℕ}
    (ho : ∀ j ≤ K - 1, x j % 2 = 1)
    (hs : ∀ j < K - 1, 0 < a j ∧ 2 ^ a j * x (j + 1) = 3 * x j + 1)
    (ha : ∀ j < K - 1, a j ≤ 2) (hi : i < K) (hn : n ≤ i) :
    (∀ j ≤ n, x (i - n + j) % 2 = 1) ∧
    (∀ j < n, 0 < arcExp (arcWord n a i) j ∧
      2 ^ arcExp (arcWord n a i) j * x (i - n + (j + 1)) = 3 * x (i - n + j) + 1) := by
  refine ⟨fun j hj => ho _ (by omega), ?_⟩
  intro j hj
  have hk : i - n + j < K - 1 := by omega
  have step := hs _ hk
  have bound := ha _ hk
  simpa only [arcExp, dite_eq_left hj, arcWord, Fin.val_ofNat,
    show 1 + (a (i - n + j) - 1) % 2 = a (i - n + j) by omega, ← Nat.add_assoc] using step

theorem Conjectures.Collatz.ArcShell : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
      (∀ i : ℕ, i < K - 1 → a i ≤ 2) →
      let B : ℕ → ℕ := fun m => ((Finset.range K).filter fun i => x i < 2 * 3 ^ m).card;
      ∀ n : ℕ, 0 < n →
        let N := (Finset.univ.filter fun w : Fin n → Fin 2 =>
          (3 : ℕ) ^ (n - 1) < 2 ^ (n + ∑ i : Fin n, (w i).val)).card;
        B n ≤ B (n - 1) + N + n)) := by
  intro seg arc K x a harc ha B n hn N
  let S := (range K).filter fun i => x i < 2 * 3 ^ n
  refine (card_filter_add_card_filter_not (s := S) (fun i => n ≤ i)).symm.le.trans
    (Nat.add_le_add ?_ ?_)
  refine (card_filter_add_card_filter_not (s := S.filter (fun i => n ≤ i))
    (fun i => x (i - n) < 2 * 3 ^ (n - 1))).symm.le.trans (Nat.add_le_add ?_ ?_)
  -- Small ancestors are counted by their indices.
  · refine card_le_card_of_injOn (fun i => i - n) ?_ ?_
    · simp only [Set.MapsTo, mem_coe, S, mem_filter, mem_range]
      exact fun i hi => ⟨lt_of_le_of_lt (Nat.sub_le i n) hi.1.1.1, hi.2⟩
    · simp only [Set.InjOn, mem_coe, mem_filter]
      exact fun i hi j hj hij => by omega
  -- Large ancestors give qualifying words, each determining its endpoint.
  · refine card_le_card_of_injOn (arcWord n a) ?_ ?_
    · simp only [Set.MapsTo, mem_coe, S, mem_filter, mem_range, mem_univ, true_and, not_lt]
      rintro i ⟨⟨⟨hi, hix⟩, hni⟩, hbig⟩
      rw [← arcExp_sum]
      exact Conjectures.Collatz.ArcAncestor n (fun j => x (i - n + j)) _ hn
        (arcWindow harc.2.1.1 harc.2.1.2 ha hi hni) hbig
        (by simpa only [Nat.sub_add_cancel hni] using hix)
    · simp only [Set.InjOn, mem_coe, S, mem_filter, mem_range]
      rintro i ⟨⟨⟨hi, hix⟩, hni⟩, -⟩ j ⟨⟨⟨hj, hjx⟩, hnj⟩, -⟩ hij
      have si := arcWindow harc.2.1.1 harc.2.1.2 ha hi hni
      rw [hij] at si
      have eq := Conjectures.Collatz.ArcEndpoint n (fun k => x (i - n + k))
        (fun k => x (j - n + k)) _ si (arcWindow harc.2.1.1 harc.2.1.2 ha hj hnj)
        (by simpa only [Nat.sub_add_cancel hni] using hix)
        (by simpa only [Nat.sub_add_cancel hnj] using hjx)
      exact harc.2.2 hi hj (by simpa only [Nat.sub_add_cancel hni, Nat.sub_add_cancel hnj] using eq)
  · exact (card_le_card (t := range n) fun i hi =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)).trans_eq (card_range n)
