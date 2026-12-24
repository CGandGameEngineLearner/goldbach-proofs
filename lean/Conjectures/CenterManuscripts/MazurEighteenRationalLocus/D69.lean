import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenSelmerSieve.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenSelmerSieve

theorem subgroup_eq_bot_of_sixteen_representatives
    {G : Type*} [Group G]
    (T global localCondition : Subgroup G)
    (representative : Fin 16 → global)
    (hglobal : T ≤ global)
    (hlocal : T ≤ localCondition)
    (hsurjective : Function.Surjective representative)
    (hone : representative 0 = 1)
    (hexclude : ∀ i, (representative i : G) ∈ localCondition → i = 0) :
    T = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨i, hi⟩ := hsurjective ⟨x, hglobal hx⟩
  have hiLocal : (representative i : G) ∈ localCondition := by
    rw [hi]
    exact hlocal hx
  have hiZero : i = 0 := hexclude i hiLocal
  subst i
  rw [hone] at hi
  have hxOne : x = 1 := by
    simpa only [Subgroup.coe_one] using congrArg Subtype.val hi.symm
  simpa only [Subgroup.mem_bot] using hxOne

theorem kernel_representatives_bijective_of_card_256
    {G H A : Type*} [Group G] [Group H] [Group A]
    (N : G →* H)
    (representative : Fin 16 → N.ker)
    (rangeWitness : A → N.range)
    (hG : Nat.card G = 256)
    (hA : Nat.card A = 16)
    (hRepresentative : Function.Injective representative)
    (hRangeWitness : Function.Injective rangeWitness) :
    Function.Bijective representative := by
  letI : Finite G :=
    Nat.finite_of_card_ne_zero (hG.trans_ne (by norm_num))
  letI : Finite N.ker :=
    Finite.of_injective (fun x : N.ker ↦ (x : G)) Subtype.val_injective
  letI : Finite N.range :=
    Finite.of_surjective N.rangeRestrict N.rangeRestrict_surjective
  letI : Finite A :=
    Nat.finite_of_card_ne_zero (hA.trans_ne (by norm_num))
  have hkernelRange : Nat.card N.ker * Nat.card N.range = 256 := by
    rw [← Subgroup.index_ker N, N.ker.card_mul_index, hG]
  have hkernelLower : 16 ≤ Nat.card N.ker := by
    simpa only [Nat.card_fin] using
      Nat.card_le_card_of_injective representative hRepresentative
  have hrangeLower : 16 ≤ Nat.card N.range := by
    rw [← hA]
    exact Nat.card_le_card_of_injective rangeWitness hRangeWitness
  have hscaled : 16 * Nat.card N.ker ≤ 256 := by
    calc
      16 * Nat.card N.ker ≤ Nat.card N.range * Nat.card N.ker :=
        Nat.mul_le_mul_right (Nat.card N.ker) hrangeLower
      _ = Nat.card N.ker * Nat.card N.range := Nat.mul_comm _ _
      _ = 256 := hkernelRange
  have hkernelCard : Nat.card N.ker = 16 := by omega
  exact (Nat.bijective_iff_injective_and_card representative).2
    ⟨hRepresentative, by simpa only [Nat.card_fin] using hkernelCard.symm⟩

end MazurTorsion.XOneEighteenSelmerSieve
