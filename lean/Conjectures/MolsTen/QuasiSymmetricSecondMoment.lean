import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Tauto

open Finset

theorem Conjectures.MolsTen.QuasiSymmetricSecondMoment : (∀ (v b k lam : ℕ) (B : Fin b → Finset (Fin v)) (t : Fin b), (∀ i : Fin b, (B i).card = k) → (∀ p q : Fin v, p ≠ q → (Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i)).card = lam) → 1 ≤ lam → ∑ i ∈ Finset.univ.erase t, (B i ∩ B t).card * ((B i ∩ B t).card - 1) = k * (k - 1) * (lam - 1)) := by
  intro v b k lam B t hk hpair _
  let R (i : Fin b) (p : Fin v × Fin v) := p.1 ∈ B i ∧ p.2 ∈ B i
  have he (i : Fin b) : (B i ∩ B t).card * ((B i ∩ B t).card - 1) =
      ∑ p ∈ (B t).offDiag, if R i p then 1 else 0 := by
    have hset : (B t).offDiag.filter (R i) = (B i ∩ B t).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag,mem_inter,R]
      tauto
    rw [← sum_filter, hset, sum_const, nsmul_eq_mul,Nat.cast_id, mul_one, offDiag_card, Nat.mul_sub, mul_one]
  simp_rw [he]
  rw [sum_comm]
  have e (p : Fin v × Fin v) (hp : p ∈ (B t).offDiag) :
      (∑ i ∈ univ.erase t, if R i p then 1 else 0 : ℕ) = lam - 1 := by
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp hp
    let D := univ.filter (fun i => R i p)
    have hd : D.card = lam := hpair _ _ h3
    have ht : t ∈ D := mem_filter.mpr ⟨mem_univ _,h1,h2⟩
    have eq : (univ.erase t).filter (fun i => R i p) = D.erase t := by
      ext i
      simp [D, and_assoc]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem ht,hd]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,Nat.cast_id,offDiag_card,hk,Nat.mul_sub k k 1,mul_one]
