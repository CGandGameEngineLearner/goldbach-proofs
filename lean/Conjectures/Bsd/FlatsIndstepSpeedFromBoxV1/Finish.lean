import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance

/-
Compaction, resizing and combining worker messages with explicit circuit bounds.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Finish.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Operations on guess-and-check finishes
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire Radix

variable {n w : ℕ}

/-- Truncate or pad a slot array with disabled slots -/
def resize {k : ℕ} (l : ℕ) (x : Fin k → Query n w) (i : Fin l) : Query n w :=
  if h : i.val < k then x ⟨i.val, h⟩ else none

lemma prod_resize {k : ℕ} (l : ℕ) (x : Fin k → Query n w)
    (h : ∀ i : Fin k, ¬ i.val < l → x i = none) :
    ∏ i, valid (resize l x i) = ∏ i, valid (x i) := by
  rcases le_total l k with e | e
  · apply Fintype.prod_of_injective _ (Fin.castLE_injective e)
    · intro i hi
      rw [h i (fun p => hi ⟨⟨_, p⟩, rfl⟩), valid_none]
    · intro i
      rw [resize, dite_eq_left (i.isLt.trans_le e)]
      rfl
  · symm
    apply Fintype.prod_of_injective _ (Fin.castLE_injective e)
    · intro i hi
      have : ¬ i.val < k := fun p => hi ⟨⟨_, p⟩, rfl⟩
      rw [resize, dite_eq_right this, valid_none]
    · simp [resize]

variable {I J : Type}

/-- Combine one finish per component, with sign -/
def combine [Fintype I] (s : SignType) (x : I → Finish n w J) : Finish n w (I × J) :=
  (s * ∏ i, (x i).1, fun p => (x p.1).2 p.2)

lemma combine_gates [Fintype I] [Finite J] :
    Gates (fun p : SignType × (I → Finish n w J) => combine p.1 p.2)
      (2 ^ 32 * (1 + Nat.card I)) := by
  let v := Cost.own (SignType × (I → Finish n w J))
  have h : Cost (.own (SignType × (I → Finish n w J))) (fun p i => (p.2 i).1) 0 :=
    Cost.piZero fun i => (v.snd.eval i).fst
  have d : Cost (.own (SignType × (I → Finish n w J)))
      (fun p (i : I × J) => (p.2 i.1).2 i.2) 0 :=
    Cost.piZero fun i => (v.snd.eval i.1).snd.eval i.2
  refine (((v.fst.pair (h.map (product_signs Finset.univ))).map multiply_signs).pair d).le ?_
  rw [Nat.card_eq_fintype_card, Finset.card_univ]
  omega

section
variable [Fintype I] [Fintype J]

lemma weight_combine (s : SignType) (x : I → Finish n w J) :
    weight (combine s x) = s * ∏ i, weight (x i) := by
  simp only [weight, combine, SignType.coe_mul, cast_sign_prod, Fintype.prod_prod_type,
    Finset.prod_mul_distrib, mul_assoc]

omit [Fintype J] in
lemma visits_combine [Finite J] (s : SignType) (x : I → Finish n w J) :
    visits (combine s x) = ∑ i, visits (x i) := by
  let := Fintype.ofFinite J
  simp only [visits, pop_eq, combine, Fintype.sum_prod_type]

lemma visits_combine_le (s : SignType) (x : I → Finish n w J) (r : I → ℕ)
    (h : ∀ i, weight (x i) ≠ 0 → visits (x i) ≤ r i)
    (nz : weight (combine s x) ≠ 0) :
    visits (combine s x) ≤ ∑ i, r i := by
  rw [visits_combine]
  rw [weight_combine] at nz
  have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz)
  exact Finset.sum_le_sum fun i hi => h i (this i hi)

lemma sum_weight_combine {K : Type} [Fintype K] [DecidableEq I]
    (s : SignType) (x : I → K → Finish n w J) :
    (∑ u : I → K, weight (combine s (fun i => x i (u i)))) =
      s * ∏ i, ∑ k, weight (x i k) := by
  simp only [weight_combine, ← Finset.mul_sum, Fintype.prod_sum]

end

lemma weight_coeff [Fintype I] (x : Finish n w I) : Coeff 0 (weight x) := by
  refine (Coeff.sign x.1).mul (n := 0) (Coeff.prod_zero ?_)
  intro i
  simp only [valid, Call.eval]
  split
  · exact Coeff.one
  · exact Coeff.zero

section
variable [Fintype I]

/-- Compact enabled slots to an initial segment and fit to the required slot count.
Mask the sign if we'd lose any enabled slots (so zero weights become zero
weights without any visit bound). -/
def squeeze (k : ℕ) (x : Finish n w I) : Finish n w (Fin k) :=
  let packed := pack (fun i => (x.2 i).isSome) x.2
  (if visits x ≤ k then x.1 else 0, resize k packed)

lemma weight_squeeze (k : ℕ) (x : Finish n w I) (h : weight x ≠ 0 → visits x ≤ k) :
    weight (squeeze k x) = weight x := by
  simp only [squeeze, weight] -- also unfolds RHS
  split
  next le =>
    let p : I → Prop := fun i => (x.2 i).isSome
    rw [prod_resize]
    · congr 1
      exact (compact p).symm.prod_comp (fun i => valid (x.2 i))
    · intro i hi
      have : ¬ p ((compact p).symm i) :=
        fun e => hi (((compact_symm p i).mp e).trans_le le)
      exact Option.not_isSome_iff_eq_none.mp this
  next le =>
    rw [SignType.coe_zero, zero_mul]
    exact (not_ne_iff.mp (mt h le)).symm

lemma resize_gates {a : ℕ} (k : ℕ) :
    Gates (resize (n := n) (w := w) (k := a) k) 0 := by
  apply Cost.piZero
  intro i
  by_cases e : i.val < a
  · simp only [resize, dite_eq_left e]
    exact (Cost.own (Fin a → Query n w)).eval ⟨i.val, e⟩
  · simp only [resize, dite_eq_right e]
    exact Cost.const _ _

omit [Fintype I] in
lemma compact_lower {α : Type} [Bus α] :
    (1 + Nat.card I) * (1 + Nat.clog 2 (Nat.card I)) ≤ compactCost I α := by
  apply Nat.mul_le_mul
  · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  · omega

lemma squeeze_gates (k : ℕ) :
    Gates (squeeze (n := n) (w := w) (I := I) k)
      (2 ^ 32 * compactCost I (Query n w) + 2 ^ 32 * Nat.clog 2 k) := by
  let v := Cost.own (Finish n w I)
  have mask : Cost (.own (Finish n w I)) (fun p i => (p.2 i).isSome = true) 0 :=
    Cost.piZero fun i => (v.snd.eval i).isSomeWire
  have packs := ((mask.pair v.snd).map pack_gates).map (resize_gates k)
  have test : Cost (.own (Finish n w I)) (fun p => visits p ≤ k)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) + 8 * (Nat.clog 2 (Nat.card I) + 1) + 1) := by
    by_cases hk : k ≤ Nat.card I
    · exact ((mask.map (RadixWire.Gates.lt_pop_const k hk)).notProp.congr
        (fun p => propext not_lt)).le (by omega)
    · refine ((Cost.const (.own (Finish n w I)) True).congr ?_).le (Nat.zero_le _)
      intro p
      exact propext (iff_of_true trivial ((pop_le _).trans (le_of_not_ge hk)))
  refine ((test.itePin v.fst (Cost.const _ 0)).pair packs).le ?_
  rw [widthSign, mul_assoc 4096]
  have le := compact_lower (I := I) (α := Query n w)
  rw [add_mul, one_mul] at le
  omega

end
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
