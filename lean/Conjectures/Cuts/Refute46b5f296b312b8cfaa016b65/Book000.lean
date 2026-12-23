import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Ring
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

structure Raw (K S : Type) where
  leg : S → Type
  term : Type
  [fleg : ∀ s, Fintype (leg s)]
  [fterm : Fintype term]
  factor : term → (s : S) → leg s → K

instance proofInstance000_1 : ProjectionType (@Raw.fleg) := @Raw.fleg
instance proofInstance000_2 : ProjectionType (@Raw.fterm) := @Raw.fterm

namespace Raw

variable {K S : Type} [Field K] [Fintype S]

def coeff (A : Raw K S) (x : ∀ s, A.leg s) : K :=
  ∑ i : A.term, ∏ s, A.factor i s (x s)

def Restricts (A B : Raw K S) : Prop :=
  ∃ L : (s : S) → B.leg s → A.leg s → K, ∀ x : ∀ s, B.leg s,
    B.coeff x = ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

instance : Zero (Raw K S) :=
  ⟨⟨fun _ => Empty, Empty, fun i => i.elim⟩⟩

instance : One (Raw K S) :=
  ⟨⟨fun _ => Unit, Unit, fun _ _ _ => 1⟩⟩

instance : Add (Raw K S) where
  add A B := ⟨fun s => A.leg s ⊕ B.leg s, A.term ⊕ B.term,
    fun i s => Sum.elim
      (fun j => Sum.elim (A.factor j s) (fun _ => 0))
      (fun j => Sum.elim (fun _ => 0) (B.factor j s)) i⟩

instance : Mul (Raw K S) where
  mul A B := ⟨fun s => A.leg s × B.leg s, A.term × B.term,
    fun i s x => A.factor i.1 s x.1 * B.factor i.2 s x.2⟩

variable {A B C : Raw K S}

theorem Restricts.pullback (f : ∀ s, B.leg s → A.leg s)
    (h : ∀ x, B.coeff x = A.coeff (fun s => f s (x s))) : A.Restricts B := by
  classical
  refine ⟨fun s x y => if y = f s x then 1 else 0, fun x => ?_⟩
  rw [h]
  simp [coeff, ite_mul]

theorem Restricts.refl (A : Raw K S) : A.Restricts A :=
  Restricts.pullback (fun _ x => x) (fun _ => rfl)

theorem expand [DecidableEq S] (A : Raw K S) (v : ∀ s, A.leg s → K) :
    (∑ i : A.term, ∏ s, ∑ y : A.leg s, v s y * A.factor i s y) =
      ∑ y : ∀ s, A.leg s, (∏ s, v s (y s)) * A.coeff y := by
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, coeff, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem restricts_iff [DecidableEq S] (A B : Raw K S) :
    A.Restricts B ↔
      ∃ L : (s : S) → B.leg s → A.leg s → K, ∀ x : ∀ s, B.leg s,
        B.coeff x = ∑ y : ∀ s, A.leg s, (∏ s, L s (x s) (y s)) * A.coeff y := by
  simp only [Restricts, expand]

theorem Restricts.trans (h : A.Restricts B) (g : B.Restricts C) : A.Restricts C := by
  classical
  obtain ⟨L, hL⟩ := h
  obtain ⟨P, hP⟩ := (restricts_iff B C).mp g
  refine ⟨fun s x z => ∑ y, P s x y * L s y z, fun x => ?_⟩
  rw [hP]
  simp only [hL, Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.prod_sum (fun s y => ∑ z, P s (x s) y * (L s y z * A.factor i s z))]
  apply Finset.prod_congr rfl
  intro s _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

instance : Setoid (Raw K S) where
  r A B := A.Restricts B ∧ B.Restricts A
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

theorem equiv_coeff (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ x, A.coeff x = B.coeff (fun s => f s (x s))) : A ≈ B := by
  refine ⟨Restricts.pullback (fun s => (f s).symm) ?_, Restricts.pullback (fun s => f s) h⟩
  intro x
  simp only [h, Equiv.apply_symm_apply]

theorem relabel (e : A.term ≃ B.term) (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ i s x, A.factor i s x = B.factor (e i) s (f s x)) : A ≈ B := by
  refine equiv_coeff f fun x => ?_
  simp only [coeff, h]
  exact e.sum_comp (fun i => ∏ s, B.factor i s (f s (x s)))

end Raw
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] {A B C D : Raw K S}

theorem coeff_mul (A B : Raw K S) (x : ∀ s, (A * B).leg s) :
    (A * B).coeff x = A.coeff (fun s => (x s).1) * B.coeff (fun s => (x s).2) := by
  change (∑ i : A.term × B.term, ∏ s, A.factor i.1 s (x s).1 * B.factor i.2 s (x s).2) = _
  simp only [coeff, Fintype.sum_prod_type, Finset.prod_mul_distrib, Finset.sum_mul_sum]

theorem Restricts.mul (h : A.Restricts B) (g : C.Restricts D) :
    (A * C).Restricts (B * D) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := g
  refine ⟨fun s x y => L s x.1 y.1 * M s x.2 y.2, fun x => ?_⟩
  rw [coeff_mul, hL, hM]
  change _ = ∑ i : A.term × C.term, ∏ s, ∑ y : A.leg s × C.leg s,
    L s (x s).1 y.1 * M s (x s).2 y.2 * (A.factor i.1 s y.1 * C.factor i.2 s y.2)
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem extend {I J : Type} [Fintype I] [Fintype J] {Z : S → Type}
    (f : I → (s : S) → Z s → K) (g : J → (s : S) → Z s → K)
    (h : ∀ x : ∀ s, Z s, (∑ i, ∏ s, f i s (x s)) = ∑ j, ∏ s, g j s (x s))
    {u : I → S → K} {v : J → S → K}
    (huv : ∀ s, (∃ z, (∀ i, u i s = f i s z) ∧ (∀ j, v j s = g j s z)) ∨
      ((∀ i, u i s = 0) ∧ (∀ j, v j s = 0))) :
    (∑ i, ∏ s, u i s) = ∑ j, ∏ s, v j s := by
  classical
  by_cases he : ∃ s, (∀ i, u i s = 0) ∧ (∀ j, v j s = 0)
  · obtain ⟨s, hu, hv⟩ := he
    exact (Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ s) (hu i)).trans
      (Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ s) (hv j)).symm
  · have hx (s : S) := (huv s).resolve_right fun hs => he ⟨s, hs⟩
    choose x hu hv using hx
    simp only [hu, hv, h]

theorem Restricts.add (h : A.Restricts B) (g : C.Restricts D) :
    (A + C).Restricts (B + D) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := g
  let N (s : S) : B.leg s ⊕ D.leg s → A.leg s ⊕ C.leg s → K :=
    Sum.elim (fun b => Sum.elim (L s b) (fun _ => 0))
      (fun d => Sum.elim (fun _ => 0) (M s d))
  have left (i : A.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inl i) s y = Sum.elim (A.factor i s) (fun _ => 0) y := rfl
  have right (i : C.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inr i) s y = Sum.elim (fun _ => 0) (C.factor i s) y := rfl
  refine ⟨N, fun x => ?_⟩
  change (∑ i : B.term ⊕ D.term, ∏ s, (B + D).factor i s (x s)) =
    ∑ i : A.term ⊕ C.term, ∏ s, ∑ y : A.leg s ⊕ C.leg s,
      N s (x s) y * (A + C).factor i s y
  simp only [Fintype.sum_sum_type, left, right]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine extend B.factor (fun i s z => ∑ y, L s z y * A.factor i s y) hL ?_
    intro s
    cases x s with
    | inl z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
  · refine extend D.factor (fun i s z => ∑ y, M s z y * C.factor i s y) hM ?_
    intro s
    cases x s with
    | inl z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (A B C : Raw K S)

theorem comm_add : A + B ≈ B + A := by
  refine relabel (Equiv.sumComm _ _) (fun _ => Equiv.sumComm _ _) ?_
  rintro (i | i) s (x | x) <;> rfl

theorem assoc_add : (A + B) + C ≈ A + (B + C) := by
  refine relabel (Equiv.sumAssoc _ _ _) (fun _ => Equiv.sumAssoc _ _ _) ?_
  rintro ((i | i) | i) s ((x | x) | x) <;> rfl

theorem nil_add : 0 + A ≈ A := by
  refine relabel (Equiv.emptySum Empty _) (fun _ => Equiv.emptySum Empty _) ?_
  rintro (i | i)
  · exact i.elim
  rintro s (x | x)
  · exact x.elim
  rfl

theorem comm_mul : A * B ≈ B * A := by
  refine relabel (Equiv.prodComm _ _) (fun _ => Equiv.prodComm _ _) ?_
  intro i s x
  exact mul_comm _ _

theorem assoc_mul : (A * B) * C ≈ A * (B * C) := by
  refine relabel (Equiv.prodAssoc _ _ _) (fun _ => Equiv.prodAssoc _ _ _) ?_
  intro i s x
  exact mul_assoc _ _ _

theorem unit_mul : 1 * A ≈ A := by
  refine relabel (Equiv.punitProd _) (fun _ => Equiv.punitProd _) ?_
  intro i s x
  exact one_mul _

theorem nil_mul : 0 * A ≈ 0 := by
  refine relabel (Equiv.emptyProd _) (fun _ => Equiv.emptyProd _) ?_
  intro i
  exact i.1.elim

theorem distrib_left : A * (B + C) ≈ A * B + A * C := by
  refine relabel (Equiv.prodSumDistrib _ _ _) (fun _ => Equiv.prodSumDistrib _ _ _) ?_
  rintro ⟨i, j | j⟩ s ⟨x, y | y⟩
  · rfl
  · exact mul_zero _
  · exact mul_zero _
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

def Tensor (K S : Type) [Field K] [Fintype S] :=
  Quotient (inferInstance : Setoid (Raw K S))

namespace Tensor

variable {K S : Type} [Field K] [Fintype S]

def ofRaw (A : Raw K S) : Tensor K S := Quotient.mk _ A

theorem ofRaw_eq {A B : Raw K S} (h : A ≈ B) : ofRaw A = ofRaw B :=
  Quotient.sound h

instance : LE (Tensor K S) :=
  ⟨Quotient.lift₂ (fun a b => b.Restricts a) fun _ _ _ _ h g => propext
    ⟨fun t => g.2.trans (t.trans h.1), fun t => g.1.trans (t.trans h.2)⟩⟩

theorem ofRaw_le (A B : Raw K S) : ofRaw A ≤ ofRaw B ↔ B.Restricts A := Iff.rfl

instance : PartialOrder (Tensor K S) where
  le := (· ≤ ·)
  le_refl A := Quotient.inductionOn A (fun a => Raw.Restricts.refl a)
  le_trans A B C := Quotient.inductionOn₃ A B C fun _ _ _ h g => Raw.Restricts.trans g h
  le_antisymm A B := Quotient.inductionOn₂ A B fun _ _ h g => Quotient.sound ⟨g, h⟩

instance : Zero (Tensor K S) := ⟨ofRaw 0⟩
instance : One (Tensor K S) := ⟨ofRaw 1⟩

instance : Add (Tensor K S) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ g => ⟨h.1.add g.1, h.2.add g.2⟩⟩

instance : Mul (Tensor K S) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ g => ⟨h.1.mul g.1, h.2.mul g.2⟩⟩

theorem ofRaw_add (A B : Raw K S) : ofRaw (A + B) = ofRaw A + ofRaw B := rfl
theorem ofRaw_mul (A B : Raw K S) : ofRaw (A * B) = ofRaw A * ofRaw B := rfl

private theorem comm_add (A B : Tensor K S) : A + B = B + A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.comm_add a b)

private theorem comm_mul (A B : Tensor K S) : A * B = B * A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.comm_mul a b)

private theorem distrib_left (A B C : Tensor K S) : A * (B + C) = A * B + A * C :=
  Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.distrib_left a b c)

instance : CommSemiring (Tensor K S) where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec; add_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.assoc_add a b c); add_comm := comm_add
  zero_add A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_add a); add_zero A := (comm_add A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_add a))
  mul_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.assoc_mul a b c)
  mul_comm := comm_mul
  one_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.unit_mul a)
  mul_one A := (comm_mul A 1).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.unit_mul a))
  zero_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_mul a)
  mul_zero A := (comm_mul A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_mul a))
  left_distrib := distrib_left
  right_distrib A B C := by rw [comm_mul, distrib_left, comm_mul C A, comm_mul C B]

theorem add_le_add_right (A B C : Tensor K S) : A ≤ B → A + C ≤ B + C :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Raw.Restricts.add h (.refl c)

theorem mul_le_mul_left (A B C : Tensor K S) : A ≤ B → C * A ≤ C * B :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Raw.Restricts.mul (.refl c) h

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

open Classical in
private def selector {X : S → Type} (x : ∀ s, X s) (a : K) (s : S) (y : X s) : K :=
  if y = x s then if s = Classical.arbitrary S then a else 1 else 0

open Classical in
private theorem prod_selector {X : S → Type} (x y : ∀ s, X s) (a : K) :
    (∏ s, selector x a s (y s)) = if y = x then a else 0 := by
  by_cases h : y = x
  · subst y
    simp [selector]
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

variable (X : S → Type) [∀ s, Fintype (X s)]

def ofTable (f : (∀ s, X s) → K) : Raw K S := by
  classical
  exact ⟨X, ∀ s, X s, fun i => selector i (f i)⟩

@[simp] theorem coeff_ofTable (f : (∀ s, X s) → K) (x : ∀ s, X s) :
    (ofTable X f).coeff x = f x := by
  classical
  change (∑ i : ∀ s, X s, ∏ s, selector i (f i) s (x s)) = _
  simp [prod_selector]

theorem restricts_one (A : Raw K S) (h : ∃ x, A.coeff x ≠ 0) : A.Restricts 1 := by
  classical
  obtain ⟨x, hx⟩ := h
  refine (restricts_iff _ _).mpr ⟨fun s _ => selector x (A.coeff x)⁻¹ s, fun _ => ?_⟩
  change (∑ _ : Unit, ∏ _ : S, (1 : K)) = _
  simp [prod_selector, ite_mul, hx]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable {K S : Type} [Field K] [Fintype S] (O : Subring K)
variable {A B C D : Raw K S}

def Restricts (A B : Raw K S) : Prop :=
  ∃ L : (s : S) → B.leg s → A.leg s → K, (∀ s x y, L s x y ∈ O) ∧
    ∀ x, B.coeff x = ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

variable {O}

theorem top_restricts (h : A.Restricts B) : Restricts ⊤ A B := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun _ _ _ => trivial, hL⟩

theorem restricts_iff [DecidableEq S] (A B : Raw K S) :
    Restricts O A B ↔
      ∃ L : (s : S) → B.leg s → A.leg s → K, (∀ s x y, L s x y ∈ O) ∧
        ∀ x, B.coeff x = ∑ y : ∀ s, A.leg s, (∏ s, L s (x s) (y s)) * A.coeff y := by
  simp only [Restricts, Raw.expand]

theorem Restricts.forget (h : Restricts O A B) : A.Restricts B := by
  obtain ⟨L, _, hh⟩ := h
  exact ⟨L, hh⟩

theorem Restricts.pullback (f : ∀ s, B.leg s → A.leg s)
    (h : ∀ x, B.coeff x = A.coeff (fun s => f s (x s))) : Restricts O A B := by
  classical
  refine ⟨fun s x y => if y = f s x then 1 else 0, ?_, fun x => ?_⟩
  · intro s x y
    by_cases h : y = f s x <;> simp [h]
  · rw [h]
    simp [Raw.coeff, ite_mul]

theorem Restricts.refl (A : Raw K S) : Restricts O A A :=
  Restricts.pullback (fun _ x => x) (fun _ => rfl)

theorem Restricts.trans (h : Restricts O A B) (g : Restricts O B C) : Restricts O A C := by
  classical
  obtain ⟨L, hl, h⟩ := h
  obtain ⟨M, hm, g⟩ := g
  refine ⟨fun s x z => ∑ y, M s x y * L s y z,
    fun s x z => O.sum_mem (fun y _ => O.mul_mem (hm s x y) (hl s y z)), fun x => ?_⟩
  rw [g, B.expand]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s y => M s (x s) y * ∑ z, L s y z * A.factor i s z)]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

def equiv (O : Subring K) : Setoid (Raw K S) where
  r A B := Restricts O A B ∧ Restricts O B A
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

theorem forget_equiv (h : (equiv O).r A B) : A ≈ B := ⟨h.1.forget, h.2.forget⟩

theorem equiv_coeff (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ x, A.coeff x = B.coeff (fun s => f s (x s))) : (equiv O).r A B := by
  refine ⟨Restricts.pullback (fun s => (f s).symm) ?_, Restricts.pullback (fun s => f s) h⟩
  intro x
  simp only [h, Equiv.apply_symm_apply]

theorem relabel (e : A.term ≃ B.term) (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ i s x, A.factor i s x = B.factor (e i) s (f s x)) : (equiv O).r A B := by
  refine equiv_coeff f fun x => ?_
  simp only [Raw.coeff, h]
  exact e.sum_comp (fun i => ∏ s, B.factor i s (f s (x s)))

theorem Restricts.mul (h : Restricts O A B) (g : Restricts O C D) :
    Restricts O (A * C) (B * D) := by
  obtain ⟨L, hl, hL⟩ := h
  obtain ⟨M, hm, hM⟩ := g
  refine ⟨fun s x y => L s x.1 y.1 * M s x.2 y.2,
    fun s x y => O.mul_mem (hl _ _ _) (hm _ _ _), fun x => ?_⟩
  rw [Raw.coeff_mul, hL, hM]
  change _ = ∑ i : A.term × C.term, ∏ s, ∑ y : A.leg s × C.leg s,
    L s (x s).1 y.1 * M s (x s).2 y.2 * (A.factor i.1 s y.1 * C.factor i.2 s y.2)
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem Restricts.add (h : Restricts O A B) (g : Restricts O C D) :
    Restricts O (A + C) (B + D) := by
  obtain ⟨L, hl, hL⟩ := h
  obtain ⟨M, hm, hM⟩ := g
  let N (s : S) : B.leg s ⊕ D.leg s → A.leg s ⊕ C.leg s → K :=
    Sum.elim (fun b => Sum.elim (L s b) (fun _ => 0))
      (fun d => Sum.elim (fun _ => 0) (M s d))
  have left (i : A.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inl i) s y = Sum.elim (A.factor i s) (fun _ => 0) y := rfl
  have right (i : C.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inr i) s y = Sum.elim (fun _ => 0) (C.factor i s) y := rfl
  refine ⟨N, ?_, fun x => ?_⟩
  · rintro s (x | x) (y | y) <;> simp [N, hl, hm]
  change (∑ i : B.term ⊕ D.term, ∏ s, (B + D).factor i s (x s)) =
    ∑ i : A.term ⊕ C.term, ∏ s, ∑ y : A.leg s ⊕ C.leg s,
      N s (x s) y * (A + C).factor i s y
  simp only [Fintype.sum_sum_type, left, right]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Raw.extend B.factor (fun i s z => ∑ y, L s z y * A.factor i s y) hL ?_
    intro s
    cases x s with
    | inl z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
  · refine Raw.extend D.factor (fun i s z => ∑ y, M s z y * C.factor i s y) hM ?_
    intro s
    cases x s with
    | inl z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩

end OAI.LinearAlgebra.MatrixExponent.Valued
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w

def Seed (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ w : ℕ in atTop, ∃ m : ℕ,
    P w 1 m ∧ (m : ℝ) ≤ C * listBits w * (w : ℝ) ^ 2

def ManyList (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
    1 ≤ t → t ≤ listBits w → P w t m →
    (t : ℝ) * listBits w * (w : ℝ) ^ σ < 3 * m

def Compression (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ, 1 ≤ t → P w t m →
    (m : ℝ) ≤ (listBits w : ℝ) ^ (21 / 20 : ℝ) →
    ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (listBits w : ℝ) ^ δ ∧
      P w (t * d) m' ∧
      let h : ℝ := Nat.clog 2 (listBits w)
      (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + t * (listBits w : ℝ) * h ^ η)

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

inductive Wire
  | bit
  | unit
  | pair (a b : Wire)

abbrev Val : Wire → Type
  | .bit => Bool
  | .unit => Unit
  | .pair a b => Val a × Val b

instance valFintype : (a : Wire) → Fintype (Val a)
  | .bit => inferInstanceAs (Fintype Bool)
  | .unit => inferInstanceAs (Fintype Unit)
  | .pair a b =>
    letI := valFintype a
    letI := valFintype b
    inferInstanceAs (Fintype (Val a × Val b))

instance valDecidableEq : (a : Wire) → DecidableEq (Val a)
  | .bit => inferInstanceAs (DecidableEq Bool)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .pair a b =>
    letI := valDecidableEq a
    letI := valDecidableEq b
    inferInstanceAs (DecidableEq (Val a × Val b))

def wd : Wire → ℕ
  | .bit => 1
  | .unit => 0
  | .pair a b => wd a + wd b

inductive Rewire : (a b : Wire) → (Val a → Val b) → Prop
  | id (a) : Rewire a a (fun x => x)
  | swap (a b) : Rewire (.pair a b) (.pair b a) (fun x => (x.2, x.1))
  | assoc (a b c) : Rewire (.pair (.pair a b) c) (.pair a (.pair b c))
      (fun x => (x.1.1, x.1.2, x.2))
  | assoc' (a b c) : Rewire (.pair a (.pair b c)) (.pair (.pair a b) c)
      (fun x => ((x.1, x.2.1), x.2.2))
  | unit (a) : Rewire (.pair a .unit) a (fun x => x.1)
  | unit' (a) : Rewire a (.pair a .unit) (fun x => (x, ()))
  | comp {a b c f g} : Rewire a b f → Rewire b c g → Rewire a c (fun x => g (f x))
  | par {a b c d f g} : Rewire a b f → Rewire c d g →
      Rewire (.pair a c) (.pair b d) (fun x => (f x.1, g x.2))

inductive Net (F : Type) [Field F] : (a b : Wire) → (Val a → Val b → F) → ℕ → Prop
  | empty : Net F .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → F) (h : wd a + wd b ≤ 3) : Net F a b k 1
  | par {a b c d k l m n} : Net F a b k m → Net F c d l n →
      Net F (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Net F a b k m → Net F b c l n →
      Net F a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Net F (.pair a c) (.pair b c) k m →
      Net F a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Net F b c k m → Rewire a b f →
      Net F a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Net F a b k m → Rewire c b f →
      Net F a c (fun x y => k x (f y)) m

abbrev word : ℕ → Wire
  | 0 => .unit
  | n + 1 => .pair .bit (word n)

abbrev tree : ℕ → Wire → Wire
  | 0, a => a
  | w + 1, a => .pair (tree w a) (tree w a)

def flatten {a : Wire} : (w : ℕ) → Val (tree w a) → List (Val a)
  | 0, x => [x]
  | w + 1, x => flatten w x.1 ++ flatten w x.2

abbrev lists (w : ℕ) : ℕ → Wire
  | 0 => .unit
  | t + 1 => .pair (tree w (word (2 * w))) (lists w t)

def distinctPower (F : Type) [Field F] (w : ℕ) : (t : ℕ) → Val (lists w t) → F
  | 0, _ => 1
  | t + 1, x => (if (flatten w x.1).Nodup then 1 else 0) * distinctPower F w t x.2

def Realizes (F : Type) [Field F] (w t m : ℕ) : Prop :=
  ∃ v, Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v ∧ m = v + t * listBits w

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {a b c d : Wire}

theorem Rewire.middle (a b c d : Wire) :
    Rewire (.pair (.pair a b) (.pair c d)) (.pair (.pair a c) (.pair b d))
      (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) :=
  (Rewire.assoc a b _).comp <|
    ((Rewire.id a).par <| (Rewire.assoc' b c d).comp <|
      ((Rewire.swap b c).par (Rewire.id d)).comp (Rewire.assoc c b d)).comp <|
        Rewire.assoc' a c _

theorem Rewire.inverse {f : Val a → Val b} (h : Rewire a b f) :
    ∃ g, Rewire b a g ∧ ∀ x y, f x = y ↔ x = g y := by
  induction h with
  | id a => exact ⟨_, .id a, fun _ _ => Iff.rfl⟩
  | swap a b => exact ⟨_, .swap b a, by simp [Prod.ext_iff, and_comm]⟩
  | assoc a b c => exact ⟨_, .assoc' a b c, by simp [Prod.ext_iff, and_assoc]⟩
  | assoc' a b c => exact ⟨_, .assoc a b c, by simp [Prod.ext_iff, and_assoc]⟩
  | unit a => exact ⟨_, .unit' a, by simp [Prod.ext_iff]⟩
  | unit' a => exact ⟨_, .unit a, by simp [Prod.ext_iff]⟩
  | comp _ _ ih ik =>
    obtain ⟨_, h₁, e₁⟩ := ih
    obtain ⟨_, h₂, e₂⟩ := ik
    exact ⟨_, h₂.comp h₁, fun _ _ => (e₂ _ _).trans (e₁ _ _)⟩
  | par _ _ ih ik =>
    obtain ⟨_, h₁, e₁⟩ := ih
    obtain ⟨_, h₂, e₂⟩ := ik
    exact ⟨_, h₁.par h₂, by simp [Prod.ext_iff, e₁, e₂]⟩

def DNet (F : Type) [Field F] (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ v ≤ m, Net F a b (fun x y => if f x = y then 1 else 0) v

namespace DNet

variable {F : Type} [Field F] {m n : ℕ} {f : Val a → Val b}

theorem mono (h : DNet F a b f m) (hm : m ≤ n) : DNet F a b f n := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv.trans hm, h⟩

theorem table (F : Type) [Field F] (a b : Wire) (f : Val a → Val b)
    (h : wd a + wd b ≤ 3) : DNet F a b f 1 :=
  ⟨1, le_rfl, .table a b _ h⟩

theorem pre {g : Val b → Val c} (h : DNet F b c g m) (k : Rewire a b f) :
    DNet F a c (fun x => g (f x)) m := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, h.pre k⟩

theorem post {g : Val b → Val c} (h : DNet F a b f m) (k : Rewire b c g) :
    DNet F a c (fun x => g (f x)) m := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨l, hl, he⟩ := k.inverse
  exact ⟨v, hv, by simpa only [he] using h.post hl⟩

theorem comp {g : Val b → Val c} (h : DNet F a b f m) (k : DNet F b c g n) :
    DNet F a c (fun x => g (f x)) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hu, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using h.comp k

theorem par {g : Val c → Val d} (h : DNet F a b f m) (k : DNet F c d g n) :
    DNet F (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hu, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h.par k

private theorem empty (F : Type) [Field F] : DNet F .unit .unit (fun x => x) 0 :=
  ⟨0, le_rfl, .empty⟩

theorem id (F : Type) [Field F] (a : Wire) : DNet F a a (fun x => x) (wd a) := by
  induction a with
  | unit => exact empty F
  | bit => exact table F .bit .bit _ (by decide)
  | pair a b ha hb => exact ha.par hb

theorem dup (F : Type) [Field F] (a : Wire) :
    DNet F a (.pair a a) (fun x => (x, x)) (wd a) := by
  induction a with
  | unit => exact (empty F).post (.unit' _)
  | bit => exact table F .bit (.pair .bit .bit) _ (by decide)
  | pair a b ha hb => exact (ha.par hb).post (.middle a a b b)

theorem discard (F : Type) [Field F] (a : Wire) :
    DNet F a .unit (fun _ => ()) (wd a) := by
  induction a with
  | unit => exact empty F
  | bit => exact table F .bit .unit _ (by decide)
  | pair a b ha hb => exact (ha.par hb).post (.unit _)

theorem fst (F : Type) [Field F] (a b : Wire) :
    DNet F (.pair a b) a (fun x => x.1) (wd (.pair a b)) :=
  ((id F a).par (discard F b)).post (.unit _)

theorem snd (F : Type) [Field F] (a b : Wire) :
    DNet F (.pair a b) b (fun x => x.2) (wd (.pair a b)) :=
  ((discard F a).par (id F b)).post ((Rewire.swap _ _).comp (.unit _))

theorem pair {g : Val a → Val c} (h : DNet F a b f m) (k : DNet F a c g n) :
    DNet F a (.pair b c) (fun x => (f x, g x)) (wd a + m + n) := by
  rw [Nat.add_assoc]
  exact (dup F a).comp (h.par k)

end DNet
end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

@[simp] theorem wd_word (n : ℕ) : wd (word n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih, Nat.add_comm]

instance wordOrder : (n : ℕ) → LinearOrder (Val (word n))
  | 0 => inferInstanceAs (LinearOrder Unit)
  | n + 1 => @Prod.Lex.instLinearOrder Bool (Val (word n)) _ (wordOrder n)

private theorem word_lt_succ (n : ℕ) (x y : Val (word (n + 1))) :
    @LT.lt _ (wordOrder (n + 1)).toLT x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  exact Prod.Lex.toLex_lt_toLex (x := x) (y := y)

variable (F : Type) [Field F]

private abbrev two := Wire.pair .bit .bit

private theorem selectBit :
    DNet F (.pair two .bit) .bit (fun x => if x.2 then x.1.1 else x.1.2) 6 := by
  have dup := ((DNet.id F two).par (DNet.dup F .bit)).post (.middle .bit .bit .bit .bit)
  have yes := DNet.table F two .bit (fun x => x.1 && x.2) (by decide)
  have no := DNet.table F two .bit (fun x => x.1 && !x.2) (by decide)
  have join := DNet.table F two .bit (fun x => x.1 || x.2) (by decide)
  convert (dup.comp (yes.par no)).comp join using 1 <;> try rfl
  funext ⟨⟨p, q⟩, b⟩
  cases b <;> simp

private theorem ternary (f : Val (.pair two .bit) → Bool) :
    DNet F (.pair two .bit) .bit f 11 := by
  have branch (b : Bool) := DNet.table F two .bit (fun x => f (x, b)) (by decide)
  convert (((branch true).pair (branch false)).par (DNet.id F .bit)).comp (selectBit F) using 1 <;> try rfl
  funext ⟨x, b⟩
  cases b <;> rfl

theorem compare_lt (n : ℕ) :
    DNet F (.pair (word n) (word n)) .bit (fun x => decide (x.1 < x.2)) (100 * (n + 1)) := by
  induction n with
  | zero => exact (DNet.table F _ _ _ (by decide)).mono (by decide)
  | succ n ih =>
    have step := ternary F (fun x => decide (x.1.1 < x.1.2 ∨ x.1.1 = x.1.2 ∧ x.2 = true))
    have h := (((DNet.id F two).par ih).pre (.middle .bit (word n) .bit (word n))).comp step
    convert h.mono (n := 100 * (n + 1 + 1)) (by simp only [wd]; omega) using 1
    funext ⟨x, y⟩
    simp only [decide_eq_true_eq, decide_eq_decide]
    exact word_lt_succ n x y

private def repeatBit : (n : ℕ) → Bool → Val (word n)
  | 0, _ => ()
  | n + 1, b => (b, repeatBit n b)

private theorem broadcast (n : ℕ) : DNet F .bit (word n) (repeatBit n) (2 * n + 1) := by
  induction n with
  | zero => exact DNet.discard F .bit
  | succ n ih => exact ((DNet.id F .bit).pair ih).mono (by simp only [wd]; omega)

private def selectBits : (n : ℕ) → Val (word n) → Val (word n) → Val (word n) → Val (word n)
  | 0, _, _, _ => ()
  | n + 1, x, y, mask =>
    (if mask.1 then x.1 else y.1, selectBits n x.2 y.2 mask.2)

private theorem selectBits_repeat (n : ℕ) (x y : Val (word n)) (b : Bool) :
    selectBits n x y (repeatBit n b) = if b then x else y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectBits, repeatBit, ih]; cases b <;> rfl

private abbrev inputs (n : ℕ) := Wire.pair (word n) (word n)

private theorem selectParallel (n : ℕ) :
    DNet F (.pair (inputs n) (word n)) (word n)
      (fun x => selectBits n x.1.1 x.1.2 x.2) (6 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have r := ((Rewire.middle .bit (word n) .bit (word n)).par (Rewire.id (word (n + 1)))).comp
      (Rewire.middle two (inputs n) .bit (word n))
    exact (((selectBit F).par ih).pre r).mono (by omega)

theorem selectWord (n : ℕ) :
    DNet F (.pair (inputs n) .bit) (word n)
      (fun x => if x.2 then x.1.1 else x.1.2) (10 * n + 2) := by
  have h := ((DNet.id F (inputs n)).par (broadcast F n)).comp (selectParallel F n)
  simpa only [selectBits_repeat] using
    h.mono (n := 10 * n + 2) (by simp only [wd, wd_word]; omega)

theorem compare_exchange (n : ℕ) :
    DNet F (.pair (word n) (word n)) (.pair (word n) (word n))
      (fun x => (min x.1 x.2, max x.1 x.2)) (200 * (n + 1)) := by
  have compare := (DNet.id F (inputs n)).pair (compare_lt F n)
  have lower := selectWord F n
  have upper := lower.pre ((Rewire.swap (word n) (word n)).par (.id .bit))
  have h := compare.comp (lower.pair upper)
  convert h.mono (n := 200 * (n + 1)) (by simp only [wd, wd_word]; omega) using 1
  funext ⟨x, y⟩
  by_cases hxy : x < y
  · simp [hxy, min_eq_left hxy.le, max_eq_right hxy.le]
  · simp [hxy, min_eq_right (le_of_not_gt hxy), max_eq_left (le_of_not_gt hxy)]

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

def reverseTree {a : Wire} : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x => (reverseTree w x.2, reverseTree w x.1)

theorem flatten_reverseTree {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    flatten w (reverseTree w x) = (flatten w x).reverse := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [reverseTree, flatten, List.reverse_append, ih]

variable {a : Wire} [LinearOrder (Val a)]

def splitTree : (w : ℕ) → Val (tree (w + 1) a) → Val (tree (w + 1) a)
  | 0, x => (min x.1 x.2, max x.1 x.2)
  | w + 1, x =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    ((p.1, q.1), (p.2, q.2))

def mergeTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    let p := splitTree w x
    (mergeTree w p.1, mergeTree w p.2)

def sortTree : (w : ℕ) → Val (tree w a) → Val (tree w a)
  | 0, x => x
  | w + 1, x =>
    mergeTree (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))

private theorem perm_swap_middle {α : Type} (l₁ l₂ l₃ l₄ : List α) :
    ((l₁ ++ l₂) ++ (l₃ ++ l₄)).Perm ((l₁ ++ l₃) ++ (l₂ ++ l₄)) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm_assoc l₂ l₃ l₄).append_left l₁

theorem splitTree_perm (w : ℕ) (x : Val (tree (w + 1) a)) :
    (flatten (w + 1) (splitTree w x)).Perm (flatten (w + 1) x) := by
  induction w with
  | zero =>
    change [min x.1 x.2, max x.1 x.2].Perm [x.1, x.2]
    rcases le_total x.1 x.2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact List.Perm.swap ..
  | succ w ih =>
    let p := splitTree w (x.1.1, x.2.1)
    let q := splitTree w (x.1.2, x.2.2)
    exact (perm_swap_middle (flatten w p.1) (flatten w q.1)
      (flatten w p.2) (flatten w q.2)).trans
      (((ih (x.1.1, x.2.1)).append (ih (x.1.2, x.2.2))).trans
        (perm_swap_middle (flatten w x.1.1) (flatten w x.2.1)
          (flatten w x.1.2) (flatten w x.2.2)))

theorem mergeTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (mergeTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    exact ((ih (splitTree w x).1).append (ih (splitTree w x).2)).trans (splitTree_perm w x)

theorem sortTree_perm (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Perm (flatten w x) := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ w ih =>
    apply (mergeTree_perm (w + 1) (sortTree w x.1, reverseTree w (sortTree w x.2))).trans
    simp only [flatten, flatten_reverseTree]
    exact (ih x.1).append ((List.reverse_perm _).trans (ih x.2))

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

private theorem rewire_reverseTree (w : ℕ) (a : Wire) :
    Rewire (tree w a) (tree w a) (reverseTree w) := by
  induction w with
  | zero => exact Rewire.id a
  | succ w ih => exact (Rewire.swap _ _).comp (ih.par ih)

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)] {k : ℕ}
    (h : DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) k)

include h

private theorem splitTree_net (w : ℕ) :
    DNet F (tree (w + 1) a) (tree (w + 1) a) (splitTree w) (2 ^ w * k) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    have hm := Rewire.middle (tree w a) (tree w a) (tree w a) (tree w a)
    rw [show 2 ^ (w + 1) * k = 2 ^ w * k + 2 ^ w * k by ring]
    exact ((ih.par ih).pre hm).post hm

private theorem mergeTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (mergeTree w) (2 ^ w * (w * k + wd a)) := by
  induction w with
  | zero =>
    rw [pow_zero, one_mul, zero_mul, zero_add]
    exact DNet.id F a
  | succ w ih =>
    refine ((splitTree_net h w).comp (ih.par ih)).mono ?_
    ring_nf
    omega

theorem sortTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (sortTree w) (2 ^ w * (w + 1) ^ 2 * (k + wd a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by simp)
  | succ w ih =>
    have hp := ih.par (ih.post (rewire_reverseTree w a))
    refine (hp.comp (mergeTree_net h (w + 1))).mono ?_
    ring_nf
    omega

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {a : Wire}

private def read : (w : ℕ) → Val (tree w a) → ℕ → Val a
  | 0, x, _ => x
  | w + 1, x, i =>
    if i < 2 ^ w then read w x.1 i else read w x.2 (i - 2 ^ w)

private theorem read_left (w : ℕ) (x : Val (tree (w + 1) a)) {i : ℕ} (h : i < 2 ^ w) :
    read (w + 1) x i = read w x.1 i := by
  simp [read, h]

private theorem read_right (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read (w + 1) x (2 ^ w + i) = read w x.2 i := by
  simp [read]

private theorem mem_flatten (w : ℕ) (x : Val (tree w a)) (y : Val a) :
    y ∈ flatten w x ↔ ∃ i < 2 ^ w, read w x i = y := by
  induction w with
  | zero => simp [read, flatten, eq_comm]
  | succ w ih =>
    rw [flatten, List.mem_append, ih, ih, pow_succ]
    constructor
    · rintro (⟨i, hi, hy⟩ | ⟨i, hi, hy⟩)
      · exact ⟨i, by omega, (read_left w x hi).trans hy⟩
      · exact ⟨2 ^ w + i, by omega, (read_right w x i).trans hy⟩
    · rintro ⟨i, hi, hy⟩
      rw [read] at hy
      split at hy
      · exact .inl ⟨i, by omega, hy⟩
      · exact .inr ⟨i - 2 ^ w, by omega, hy⟩

private theorem read_pairwise (w : ℕ) (x : Val (tree w a)) {R : Val a → Val a → Prop}
    (h : (flatten w x).Pairwise R) {i j : ℕ} (hij : i < j) (hj : j < 2 ^ w) :
    R (read w x i) (read w x j) := by
  induction w generalizing i j with
  | zero => simp at hj; omega
  | succ w ih =>
    rw [flatten, List.pairwise_append] at h
    rw [pow_succ] at hj
    rw [read, read]
    split <;> split
    · exact ih _ h.1 hij (by omega)
    · exact h.2.2 _ ((mem_flatten ..).2 ⟨i, by omega, rfl⟩)
        _ ((mem_flatten ..).2 ⟨j - 2 ^ w, by omega, rfl⟩)
    · omega
    · exact ih _ h.2.1 (by omega) (by omega)

variable [LinearOrder (Val a)]

private theorem read_split (w : ℕ) (x : Val (tree (w + 1) a)) (i : ℕ) :
    read w (splitTree w x).1 i = min (read w x.1 i) (read w x.2 i) ∧
    read w (splitTree w x).2 i = max (read w x.1 i) (read w x.2 i) := by
  induction w generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ w ih =>
    by_cases h : i < 2 ^ w
    · simpa [read, h, splitTree] using ih (x.1.1, x.2.1) i
    · simpa [read, h, splitTree] using ih (x.1.2, x.2.2) (i - 2 ^ w)

private def NoAlt (u v s t : Prop) : Prop :=
  (u → s → v ∨ t) ∧ (v → t → u ∨ s)

private def Bitonic (w : ℕ) (x : Val (tree w a)) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l < 2 ^ w → ∀ b : Val a,
    NoAlt (read w x i ≤ b) (read w x j ≤ b) (read w x k ≤ b) (read w x l ≤ b)

private theorem split_cuts {p q r s t u v z : Prop}
    (h₁ : NoAlt p q r s) (h₂ : NoAlt p q r z)
    (h₃ : NoAlt s t u v) (h₄ : NoAlt t u v z)
    (h₅ : NoAlt p q v z) (h₆ : NoAlt r s t u) :
    NoAlt (p ∨ t) (q ∨ u) (r ∨ v) (s ∨ z) ∧
    NoAlt (p ∧ t) (q ∧ u) (r ∧ v) (s ∧ z) := by
  unfold NoAlt at *
  grind

private theorem bitonic_split (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x) :
    Bitonic w (splitTree w x).1 ∧ Bitonic w (splitTree w x).2 := by
  have both (i j k l : ℕ) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < 2 ^ w)
      (b : Val a) :
      let cut := fun y => NoAlt (read w y i ≤ b) (read w y j ≤ b)
        (read w y k ≤ b) (read w y l ≤ b)
      cut (splitTree w x).1 ∧ cut (splitTree w x).2 := by
    have hi : i < 2 ^ w := by omega
    have hj : j < 2 ^ w := by omega
    have hk : k < 2 ^ w := by omega
    have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
    have H := split_cuts
      (hx i j k l h₁ h₂ h₃ (by omega) b)
      (hx i j k (2 ^ w + l) h₁ h₂ (by omega) (by omega) b)
      (hx l (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (by omega) (by omega) (by omega) (by omega) b)
      (hx (2 ^ w + i) (2 ^ w + j) (2 ^ w + k) (2 ^ w + l) (by omega) (by omega) (by omega) (by omega) b)
      (hx i j (2 ^ w + k) (2 ^ w + l) h₁ (by omega) (by omega) (by omega) b)
      (hx k l (2 ^ w + i) (2 ^ w + j) h₃ (by omega) (by omega) (by omega) b)
    simpa only [read_split, min_le_iff, max_le_iff, read_left w x hi, read_left w x hj,
      read_left w x hk, read_left w x h₄, read_right] using H
  exact ⟨fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).1,
    fun i j k l h₁ h₂ h₃ h₄ b => (both i j k l h₁ h₂ h₃ h₄ b).2⟩

private theorem split_le (w : ℕ) (x : Val (tree (w + 1) a)) (hx : Bitonic (w + 1) x)
    (u : Val a) (hu : u ∈ flatten w (splitTree w x).1)
    (v : Val a) (hv : v ∈ flatten w (splitTree w x).2) : u ≤ v := by
  obtain ⟨i, hi, rfl⟩ := (mem_flatten ..).1 hu
  obtain ⟨j, hj, rfl⟩ := (mem_flatten ..).1 hv
  rw [(read_split ..).1, (read_split ..).2, min_le_iff]
  have hw : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ ..
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := hx i j (2 ^ w + i) (2 ^ w + j) hij (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.2 (le_max_left ..) (le_max_right ..)
  · exact Or.inl (le_max_left ..)
  · have h := hx j i (2 ^ w + j) (2 ^ w + i) hji (by omega) (by omega) (by omega)
      (max (read w x.1 j) (read w x.2 j))
    rw [read_left w x hi, read_left w x hj, read_right, read_right] at h
    exact h.1 (le_max_left ..) (le_max_right ..)

private theorem bitonic_of_pairwise (w : ℕ) (x : Val (tree (w + 1) a))
    (hl : (flatten w x.1).Pairwise (· ≤ ·)) (hr : (flatten w x.2).Pairwise (· ≥ ·)) :
    Bitonic (w + 1) x := by
  intro i j k l h₁ h₂ h₃ h₄ b
  rw [pow_succ] at h₄
  have prevOrNext (p q r : ℕ) (hp : p < q) (hq : q < r) (hr' : r < 2 ^ w * 2)
      (hb : read (w + 1) x q ≤ b) : read (w + 1) x p ≤ b ∨ read (w + 1) x r ≤ b := by
    by_cases hq' : q < 2 ^ w
    · left
      rw [read_left w x hq'] at hb
      rw [read_left w x (by omega : p < 2 ^ w)]
      exact (read_pairwise w x.1 hl hp hq').trans hb
    · right
      rw [read, ite_eq_right hq'] at hb
      rw [read, ite_eq_right (by omega : ¬ r < 2 ^ w)]
      exact (read_pairwise w x.2 hr (by omega : q - 2 ^ w < r - 2 ^ w) (by omega)).trans hb
  exact ⟨fun _ hk => prevOrNext j k l h₂ h₃ h₄ hk,
    fun hj _ => prevOrNext i j k h₁ h₂ (by omega) hj⟩

private theorem mergeTree_sorted (w : ℕ) (x : Val (tree w a)) (hx : Bitonic w x) :
    (flatten w (mergeTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [mergeTree, flatten, List.pairwise_append]
    obtain ⟨hl, hr⟩ := bitonic_split w x hx
    refine ⟨ih _ hl, ih _ hr, fun u hu v hv => ?_⟩
    exact split_le w x hx u ((mergeTree_perm ..).mem_iff.mp hu)
      v ((mergeTree_perm ..).mem_iff.mp hv)

theorem sortTree_sorted (w : ℕ) (x : Val (tree w a)) :
    (flatten w (sortTree w x)).Pairwise (· ≤ ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    rw [sortTree]
    apply mergeTree_sorted
    apply bitonic_of_pairwise
    · exact ih _
    · rw [flatten_reverseTree, List.pairwise_reverse]
      exact ih _

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {a : Wire}

theorem wd_tree (w : ℕ) (a : Wire) : wd (tree w a) = 2 ^ w * wd a := by
  induction w with
  | zero => simp [tree]
  | succ w ih =>
    change wd (tree w a) + wd (tree w a) = _
    rw [ih, pow_succ]
    ring

private def edge (right : Bool) : (w : ℕ) → Val (tree w a) → Val a
  | 0, x => x
  | w + 1, x => edge right w (if right then x.2 else x.1)

private theorem edge_net (F : Type) [Field F] (right : Bool) (w : ℕ) :
    DNet F (tree w a) a (edge right w) (2 * wd (tree w a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by change wd a ≤ 2 * wd a; omega)
  | succ w ih =>
    have h : DNet F (tree (w + 1) a) (tree w a)
        (fun x => if right then x.2 else x.1) (wd (tree (w + 1) a)) := by
      cases right
      · exact DNet.fst F _ _
      · exact DNet.snd F _ _
    apply (h.comp ih).mono
    change _ + 2 * wd (tree w a) ≤ 2 * (wd (tree w a) + wd (tree w a))
    simp only [wd]
    omega

variable [LinearOrder (Val a)]

private theorem edges (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    edge false w x ∈ flatten w x ∧ edge true w x ∈ flatten w x ∧
      ∀ z ∈ flatten w x, edge false w x ≤ z ∧ z ≤ edge true w x := by
  induction w with
  | zero => simp [edge, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨hmin, _, hb⟩ := ih x.1 hl
    obtain ⟨_, hmax, hc⟩ := ih x.2 hr
    refine ⟨List.mem_append_left _ hmin, List.mem_append_right _ hmax, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ⟨(hb z hz).1, hcross _ hz _ hmax⟩
    · exact ⟨hcross _ hmin _ hz, (hc z hz).2⟩

def adjacent : (w : ℕ) → Val (tree w a) → Bool
  | 0, _ => true
  | w + 1, x => (adjacent w x.1 && adjacent w x.2) &&
      decide (edge true w x.1 < edge false w x.2)

theorem adjacent_iff (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    adjacent w x = true ↔ (flatten w x).Nodup := by
  induction w with
  | zero => simp [adjacent, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨_, hmax, hb⟩ := edges w x.1 hl
    obtain ⟨hmin, _, hc⟩ := edges w x.2 hr
    rw [adjacent, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih _ hl, ih _ hr,
      flatten, List.nodup_append, and_assoc]
    apply and_congr_right'
    apply and_congr_right'
    constructor
    · intro h z hz y hy
      exact ne_of_lt (((hb z hz).2.trans_lt h).trans_le (hc y hy).1)
    · intro h
      exact lt_of_le_of_ne (hcross _ hmax _ hmin) (h _ hmax _ hmin)

theorem adjacent_net {F : Type} [Field F] {k : ℕ}
    (h : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) (w : ℕ) :
    DNet F (tree w a) .bit (adjacent w) (2 ^ w * (w + 1) * (8 * wd a + k + 4)) := by
  induction w with
  | zero =>
    apply ((DNet.discard F a).comp (DNet.table F .unit .bit (fun _ => true) (by decide))).mono
    simp
    omega
  | succ w ih =>
    let gate := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have children := (ih.par ih).comp gate
    have boundary := ((edge_net (a := a) F true w).par (edge_net F false w)).comp h
    apply ((children.pair boundary).comp gate).mono
    simp only [wd, wd_tree, pow_succ]
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right k hp]

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

theorem wd_lists (w t : ℕ) : wd (lists w t) = t * listBits w := by
  induction t with
  | zero => simp [wd]
  | succ t ih =>
    change wd (tree w (word (2 * w))) + wd (lists w t) = _
    rw [wd_tree, wd_word, ih]
    unfold listBits
    ring

variable (F : Type) [Field F]

private theorem pin {a : Wire} {f : Val a → Bool} {m : ℕ} (h : DNet F a .bit f m) :
    ∃ v ≤ m + 1, Net F a .unit (fun x _ => if f x = true then 1 else 0) v := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v + 1, Nat.add_le_add_right hv 1, ?_⟩
  have ht := Net.table (F := F) .bit .unit (fun b _ => if b = true then 1 else 0) (by decide)
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using h.comp ht

private theorem seed_size (w : ℕ) (hw : 1 ≤ w) :
    ∃ m, Realizes F w 1 m ∧ m ≤ 2000 * listBits w * w ^ 2 := by
  have sort := sortTree_net (compare_exchange F (2 * w)) w
  have test := adjacent_net (compare_lt F (2 * w)) w
  obtain ⟨v, hv, h⟩ := pin F (sort.comp test)
  refine ⟨v + listBits w, ⟨v, ?_, by simp⟩, ?_⟩
  · have ok (x : Val (tree w (word (2 * w)))) :
        adjacent w (sortTree w x) = true ↔ (flatten w x).Nodup :=
      (adjacent_iff _ _ (sortTree_sorted w x)).trans (sortTree_perm w x).nodup_iff
    simpa only [distinctPower, mul_one, ok] using h.pre (.unit _)
  · refine (Nat.add_le_add_right hv _).trans ?_
    rw [wd_word]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    unfold listBits
    rw [Nat.succ_eq_add_one, pow_succ 2 j]
    have hp : 0 < 2 ^ j := by positivity
    ring_nf
    omega

theorem seed : Seed (Realizes F) := by
  refine ⟨2000, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with w hw
  obtain ⟨m, h, hm⟩ := seed_size F w hw
  exact ⟨m, h, by exact_mod_cast hm⟩

end OAI.LinearAlgebra.MatrixExponent
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent

abbrev copies (a : Wire) : ℕ → Wire
  | 0 => .unit
  | d + 1 => .pair a (copies a d)

@[simp] theorem wd_copies (a : Wire) (d : ℕ) : wd (copies a d) = d * wd a := by
  induction d with
  | zero => simp [wd]
  | succ d ih => simp [wd, ih, Nat.succ_mul, Nat.add_comm]

def unitCopies : (d : ℕ) → Val (copies .unit d)
  | 0 => ()
  | d + 1 => ((), unitCopies d)

theorem Rewire.unitCopies (d : ℕ) : Rewire .unit (copies .unit d) (fun _ => MatrixExponent.unitCopies d) := by
  induction d with
  | zero => exact .id .unit
  | succ d ih => exact (Rewire.unit' .unit).comp ((Rewire.id .unit).par ih)

theorem Rewire.copiesUnit (d : ℕ) : Rewire (copies .unit d) .unit (fun _ => ()) := by
  obtain ⟨_, h, _⟩ := (unitCopies d).inverse
  exact h

theorem eq_unitCopies (d : ℕ) (x : Val (copies .unit d)) : x = unitCopies d := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

variable {F : Type} [Field F] {a b c d : Wire}

theorem Net.rewire {k : Val a → Val b → F} {l : Val c → Val d → F}
    {f : Val a → Val c} {g : Val b → Val d} {m : ℕ}
    (h : Net F a b k m) (hf : Rewire a c f) (hg : Rewire b d g)
    (he : ∀ x y, l (f x) (g y) = k x y) : Net F c d l m := by
  obtain ⟨f', hf', ef⟩ := hf.inverse
  obtain ⟨g', hg', eg⟩ := hg.inverse
  have hl : l = fun x y => k (f' x) (g' y) := by
    funext x y
    rw [← he, (ef _ x).mpr rfl, (eg _ y).mpr rfl]
  rw [hl]
  exact (h.pre hf').post hg'

def power (k : Val a → Val b → F) : (d : ℕ) → Val (copies a d) → Val (copies b d) → F
  | 0, _, _ => 1
  | d + 1, x, y => k x.1 y.1 * power k d x.2 y.2

theorem Net.power {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) (d : ℕ) :
    Net F (copies a d) (copies b d) (MatrixExponent.power k d) (d * m) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ d ih => rw [Nat.succ_mul, Nat.add_comm (d * m) m]; exact h.par ih

def zipCopies (a b : Wire) :
    (t : ℕ) → Val (.pair (copies a t) (copies b t)) → Val (copies (.pair a b) t)
  | 0, _ => ()
  | t + 1, x => ((x.1.1, x.2.1), zipCopies a b t (x.1.2, x.2.2))

theorem Rewire.zipCopies (a b : Wire) (t : ℕ) :
    Rewire (.pair (copies a t) (copies b t)) (copies (.pair a b) t) (MatrixExponent.zipCopies a b t) := by
  induction t with
  | zero => exact .unit .unit
  | succ t ih =>
    exact (Rewire.middle a _ b _).comp ((Rewire.id (.pair a b)).par ih)

theorem power_zip (k : Val a → Val b → F) (l : Val c → Val d → F) (t : ℕ)
    (x : Val (.pair (copies a t) (copies c t))) (y : Val (.pair (copies b t) (copies d t))) :
    power (fun (s : Val (.pair a c)) (u : Val (.pair b d)) => k s.1 u.1 * l s.2 u.2) t
      (zipCopies a c t x) (zipCopies b d t y) = power k t x.1 y.1 * power l t x.2 y.2 := by
  induction t with
  | zero => simp [power]
  | succ t ih =>
    simp only [power, zipCopies, ih]
    exact mul_mul_mul_comm _ _ _ _

def appendCopies (a : Wire) :
    (m n : ℕ) → Val (.pair (copies a m) (copies a n)) → Val (copies a (n + m))
  | 0, _, x => x.2
  | m + 1, n, x => (x.1.1, appendCopies a m n (x.1.2, x.2))

theorem Rewire.appendCopies (a : Wire) (m n : ℕ) :
    Rewire (.pair (copies a m) (copies a n)) (copies a (n + m)) (MatrixExponent.appendCopies a m n) := by
  induction m with
  | zero => exact (Rewire.swap .unit _).comp (.unit _)
  | succ m ih => exact (Rewire.assoc a _ _).comp ((Rewire.id a).par ih)

theorem power_append (k : Val a → Val b → F) (m n : ℕ)
    (x : Val (.pair (copies a m) (copies a n))) (y : Val (.pair (copies b m) (copies b n))) :
    power k (n + m) (appendCopies a m n x) (appendCopies b m n y) =
      power k m x.1 y.1 * power k n x.2 y.2 := by
  induction m with
  | zero => simp [appendCopies, power]
  | succ m ih =>
    change k x.1.1 y.1.1 * power k (n + m) (appendCopies a m n _) (appendCopies b m n _) = _
    rw [ih]
    exact (mul_assoc _ _ _).symm

def joinCopies (a : Wire) (d : ℕ) :
    (t : ℕ) → Val (copies (copies a d) t) → Val (copies a (d * t))
  | 0, _ => ()
  | t + 1, x => appendCopies a d (d * t) (x.1, joinCopies a d t x.2)

theorem Rewire.joinCopies (a : Wire) (d t : ℕ) :
    Rewire (copies (copies a d) t) (copies a (d * t)) (MatrixExponent.joinCopies a d t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact ((Rewire.id _).par ih).comp (appendCopies a d (d * t))

theorem power_join (k : Val a → Val b → F) (d t : ℕ)
    (x : Val (copies (copies a d) t)) (y : Val (copies (copies b d) t)) :
    power k (d * t) (joinCopies a d t x) (joinCopies b d t y) = power (power k d) t x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change power k (d * t + d) (appendCopies a d (d * t) _) (appendCopies b d (d * t) _) = _
    rw [power_append, ih]
    rfl

def mapCopies (f : Val a → Val b) : (t : ℕ) → Val (copies a t) → Val (copies b t)
  | 0, _ => ()
  | t + 1, x => (f x.1, mapCopies f t x.2)

theorem Rewire.mapCopies {f : Val a → Val b} (h : Rewire a b f) (t : ℕ) :
    Rewire (copies a t) (copies b t) (MatrixExponent.mapCopies f t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact h.par ih

theorem power_map {f : Val a → Val c} {g : Val b → Val d}
    {k : Val a → Val b → F} {l : Val c → Val d → F}
    (he : ∀ x y, l (f x) (g y) = k x y) (t : ℕ) (x : Val (copies a t)) (y : Val (copies b t)) :
    power l t (mapCopies f t x) (mapCopies g t y) = power k t x y := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [power, mapCopies, he, ih]

def listCopies (w : ℕ) :
    (t : ℕ) → Val (lists w t) → Val (copies (tree w (word (2 * w))) t)
  | 0, _ => ()
  | t + 1, x => (x.1, listCopies w t x.2)

theorem Rewire.listCopies (w t : ℕ) :
    Rewire (lists w t) (copies (tree w (word (2 * w))) t) (MatrixExponent.listCopies w t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact (Rewire.id _).par ih

theorem power_distinct (F : Type) [Field F] (w t : ℕ) (x : Val (lists w t))
    (y : Val (copies .unit t)) :
    power (fun (z : Val (tree w (word (2 * w)))) (_ : Val .unit) =>
      if (flatten w z).Nodup then (1 : F) else 0) t (listCopies w t x) y =
        distinctPower F w t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [power, listCopies, distinctPower, ih]
    rfl

theorem Net.power_lists {w t d v : ℕ}
    (h : Net F (copies (lists w t) d) (copies .unit d)
      (MatrixExponent.power (fun x (_ : Val .unit) => distinctPower F w t x) d) v) :
    Net F (lists w (t * d)) .unit (fun x _ => distinctPower F w (t * d) x) v := by
  let a := tree w (word (2 * w))
  let k (z : Val a) (_ : Val .unit) : F := if (flatten w z).Nodup then 1 else 0
  have h₁ : Net F (copies (copies a t) d) (copies (copies .unit t) d)
      (MatrixExponent.power (MatrixExponent.power k t) d) v :=
    h.rewire ((Rewire.listCopies w t).mapCopies d) ((Rewire.unitCopies t).mapCopies d)
      (power_map (fun x _ => power_distinct F w t x (unitCopies t)) d)
  have h₂ := h₁.rewire (Rewire.joinCopies a t d) (Rewire.joinCopies .unit t d) (power_join k t d)
  have h₃ := (h₂.pre (Rewire.listCopies w (t * d))).post (Rewire.unitCopies (t * d))
  have e : (fun x (_ : Val .unit) =>
      MatrixExponent.power k (t * d) (listCopies w (t * d) x) (unitCopies (t * d))) =
      (fun x _ => distinctPower F w (t * d) x) := by
    funext x y
    exact power_distinct F w (t * d) x (unitCopies (t * d))
  rw [← e]
  exact h₃

private def castCopies (a : Wire) {m n : ℕ} (h : m = n) (x : Val (copies a m)) :
    Val (copies a n) := h ▸ x

private theorem rewire_castCopies (a : Wire) {m n : ℕ} (h : m = n) :
    Rewire (copies a m) (copies a n) (castCopies a h) := by
  subst n
  exact .id _

private theorem power_cast (k : Val a → Val .unit → F) {m n : ℕ} (h : m = n) x y :
    power k n (castCopies a h x) y = power k m x (unitCopies m) := by
  subst n
  rw [eq_unitCopies _ y]
  rfl

private theorem two_pow_add (u : ℕ) : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [pow_succ, mul_two]

def treeCopies (a : Wire) : (u : ℕ) → Val (tree u a) → Val (copies a (2 ^ u))
  | 0, x => (x, ())
  | u + 1, x => castCopies a (two_pow_add u)
      (appendCopies a (2 ^ u) (2 ^ u) (treeCopies a u x.1, treeCopies a u x.2))

theorem Rewire.treeCopies (a : Wire) (u : ℕ) :
    Rewire (tree u a) (copies a (2 ^ u)) (MatrixExponent.treeCopies a u) := by
  induction u with
  | zero => exact .unit' a
  | succ u ih =>
    exact ((ih.par ih).comp (appendCopies a _ _)).comp (rewire_castCopies a (two_pow_add u))

theorem power_tree (k : Val a → Val .unit → F) (u : ℕ)
    (x : Val (tree u a)) (y : Val (copies .unit (2 ^ u))) :
    power k (2 ^ u) (treeCopies a u x) y = ((flatten u x).map (fun z => k z ())).prod := by
  induction u with
  | zero =>
    change k x () * 1 = _
    simp [flatten]
  | succ u ih =>
    let z := unitCopies (2 ^ u)
    rw [treeCopies, power_cast, ← eq_unitCopies _ (appendCopies .unit (2 ^ u) (2 ^ u) (z, z)),
      power_append, ih, ih, flatten, List.map_append, List.prod_append]

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

section
variable {F K : Type} [Field F] [Field K] {a b : Wire}
variable {k : Val a → Val b → F} {m : ℕ}

theorem Net.map (h : Net F a b k m) (f : F →+* K) :
    Net K a b (fun x y => f (k x y)) m := by
  induction h with
  | empty => simpa only [map_one] using (Net.empty (F := K))
  | table _ _ _ ht => exact .table _ _ _ ht
  | par _ _ ih ig => simpa only [map_mul] using ih.par ig
  | comp _ _ ih ig => simpa only [map_sum, map_mul] using ih.comp ig
  | trace _ ih => simpa only [map_sum] using ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Rewire.width {f : Val a → Val b} (h : Rewire a b f) : wd a = wd b := by
  induction h <;> simp_all only [wd] <;> omega

end

abbrev Table (K : Type) := Σ a b : Wire, Val a → Val b → K

inductive Wide (K : Type) [Field K] (u : ℕ) (labels : Set (Table K)) :
    (a b : Wire) → (Val a → Val b → K) → ℕ → Prop
  | empty : Wide K u labels .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → K) (arity : wd a + wd b ≤ u)
      (label : wd a + wd b ≤ 3 ∨ ⟨a, b, k⟩ ∈ labels) :
      Wide K u labels a b k (1 + (wd a + wd b))
  | par {a b c d k l m n} : Wide K u labels a b k m → Wide K u labels c d l n →
      Wide K u labels (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Wide K u labels a b k m → Wide K u labels b c l n →
      Wide K u labels a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Wide K u labels (.pair a c) (.pair b c) k m →
      Wide K u labels a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Wide K u labels b c k m → Rewire a b f →
      Wide K u labels a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Wide K u labels a b k m → Rewire c b f →
      Wide K u labels a c (fun x y => k x (f y)) m

variable {F : Type} [Field F] {a b : Wire} {k : Val a → Val b → F} {m : ℕ}

theorem Wide.width {u : ℕ} {L : Set (Table F)} (h : Wide F u L a b k m) :
    wd a + wd b ≤ m := by
  induction h with
  | empty => simp [wd]
  | table => omega
  | par _ _ ih ig => simp only [wd]; omega
  | comp _ _ ih ig => omega
  | trace _ ih => simp only [wd] at ih; omega
  | pre _ hf ih => rwa [hf.width]
  | post _ hf ih => rwa [hf.width]

theorem Net.wide (h : Net F a b k m) : ∃ s ≤ 4 * m, Wide F 3 ∅ a b k s := by
  induction h with
  | empty => exact ⟨_, le_rfl, .empty⟩
  | table _ _ _ ht => exact ⟨_, by omega, .table _ _ _ ht (.inl ht)⟩
  | par _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.par g⟩
  | comp _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.comp g⟩
  | trace _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.trace⟩
  | pre _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.pre hr⟩
  | post _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.post hr⟩

end OAI.LinearAlgebra.MatrixExponent
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent

abbrev slots : Wire → Type
  | .bit => Unit
  | .unit => Empty
  | .pair a b => slots a ⊕ slots b

instance slotsFintype : (a : Wire) → Fintype (slots a)
  | .bit => inferInstanceAs (Fintype Unit)
  | .unit => inferInstanceAs (Fintype Empty)
  | .pair a b =>
    letI := slotsFintype a
    letI := slotsFintype b
    inferInstanceAs (Fintype (slots a ⊕ slots b))

instance slotsDecidableEq : (a : Wire) → DecidableEq (slots a)
  | .bit => inferInstanceAs (DecidableEq Unit)
  | .unit => inferInstanceAs (DecidableEq Empty)
  | .pair a b =>
    letI := slotsDecidableEq a
    letI := slotsDecidableEq b
    inferInstanceAs (DecidableEq (slots a ⊕ slots b))

@[simp] theorem card_slots (a : Wire) : Fintype.card (slots a) = wd a := by
  induction a with
  | bit => rfl
  | unit => rfl
  | pair a b ha hb => simpa [slots, wd] using congrArg₂ (· + ·) ha hb

def bits : (a : Wire) → Val a ≃ (slots a → Bool)
  | .bit => ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩
  | .unit => ⟨fun _ => Empty.elim, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim⟩
  | .pair a b => ((bits a).prodCongr (bits b)).trans
      (Equiv.sumPiEquivProdPi (fun _ : slots a ⊕ slots b => Bool)).symm

variable {a b : Wire}

def reindex (e : slots b ≃ slots a) (x : Val a) : Val b :=
  (bits b).symm (fun i => bits a x (e i))

@[simp] theorem bits_reindex (e : slots b ≃ slots a) (x : Val a) (i : slots b) :
    bits b (reindex e x) i = bits a x (e i) :=
  congrFun ((bits b).apply_symm_apply _) i

private theorem pluck (a : Wire) (i : slots a) :
    ∃ (b : Wire) (e : Unit ⊕ slots b ≃ slots a) (f : Val a → Val (.pair .bit b)),
      Rewire a (.pair .bit b) f ∧ e (.inl ()) = i ∧
        ∀ x j, bits (.pair .bit b) (f x) j = bits a x (e j) := by
  induction a with
  | bit =>
    refine ⟨.unit, Equiv.sumEmpty Unit Empty, _, .unit' _, rfl, ?_⟩
    intro x j
    cases j with
    | inl => rfl
    | inr k => exact k.elim
  | unit => exact i.elim
  | pair a b ha hb =>
    cases i with
    | inl i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := ha i
      refine ⟨.pair c b, (Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _)),
        _, (hf.par (.id b)).comp (.assoc _ _ _), congrArg Sum.inl hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.1 (.inl j)
      · exact he x.1 (.inr j)
      · rfl
    | inr i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := hb i
      refine ⟨.pair c a, ((Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _))).trans
          (Equiv.sumComm _ _), _, (Rewire.swap a b).comp ((hf.par (.id a)).comp (.assoc _ _ _)),
        congrArg Sum.inr hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.2 (.inl j)
      · exact he x.2 (.inr j)
      · rfl

private theorem matchRest {α β γ : Type} (e : Unit ⊕ α ≃ γ) (d : Unit ⊕ β ≃ γ)
    (h : d (.inl ()) = e (.inl ())) :
    ∃ q : α ≃ β, ∀ i, d (.inr (q i)) = e (.inr i) := by
  have ex (i : α) : ∃ j : β, d (.inr j) = e (.inr i) := by
    obtain ⟨_ | j, hj⟩ := d.surjective (e (.inr i))
    · cases e.injective (h.symm.trans hj)
    · exact ⟨j, hj⟩
  choose q hq using ex
  have bij : Function.Bijective q := by
    constructor
    · intro i j hij
      apply Sum.inr.inj
      apply e.injective
      rw [← hq, ← hq, hij]
    · intro j
      obtain ⟨_ | i, hi⟩ := e.surjective (d (.inr j))
      · cases d.injective (h.trans hi)
      · exact ⟨i, Sum.inr.inj (d.injective ((hq i).trans hi))⟩
  exact ⟨Equiv.ofBijective q bij, hq⟩

private theorem extract (b : Wire) {a : Wire} {α : Type} (e : slots b ⊕ α ≃ slots a) :
    ∃ (c : Wire) (q : α ≃ slots c) (f : Val a → Val (.pair b c)),
      Rewire a (.pair b c) f ∧
      (∀ x i, bits b (f x).1 i = bits a x (e (.inl i))) ∧
      (∀ x i, bits c (f x).2 (q i) = bits a x (e (.inr i))) := by
  induction b generalizing a α with
  | unit =>
    exact ⟨a, (Equiv.emptySum Empty α).symm.trans e, _, (Rewire.unit' a).comp (.swap _ _),
      fun _ i => i.elim, fun _ _ => rfl⟩
  | bit =>
    obtain ⟨c, d, f, hf, hi, hd⟩ := pluck a (e (.inl ()))
    obtain ⟨q, hq⟩ := matchRest e d hi
    exact ⟨c, q, f, hf, fun x i => (hd x (.inl i)).trans (congrArg (bits a x) hi),
      fun x i => (hd x (.inr (q i))).trans (congrArg (bits a x) (hq i))⟩
  | pair b c hb hc =>
    obtain ⟨d, p, f, hf, hf₁, hf₂⟩ := hb ((Equiv.sumAssoc _ _ _).symm.trans e)
    obtain ⟨g, q, k, hk, hk₁, hk₂⟩ := hc p
    refine ⟨g, q, _, (hf.comp ((Rewire.id b).par hk)).comp (.assoc' _ _ _), ?_, ?_⟩
    · rintro x (i | i)
      · exact hf₁ x i
      · exact (hk₁ (f x).2 i).trans (hf₂ x (.inl i))
    · exact fun x i => (hk₂ (f x).2 i).trans (hf₂ x (.inr i))

private theorem empty_rewire (a : Wire) (h : slots a → Empty) :
    Rewire a .unit (fun _ => ()) := by
  induction a with
  | bit => exact (h ()).elim
  | unit => exact .id _
  | pair a b ha hb => exact ((ha (h ∘ Sum.inl)).par (hb (h ∘ Sum.inr))).comp (.unit _)

theorem rewire_reindex (e : slots b ≃ slots a) : Rewire a b (reindex e) := by
  obtain ⟨c, q, f, hf, hi, _⟩ := extract b ((Equiv.sumEmpty _ Empty).trans e)
  have he : reindex e = fun x => (f x).1 := by
    funext x
    apply (bits b).injective
    funext i
    rw [bits_reindex]
    exact (hi x i).symm
  rw [he]
  exact (hf.comp ((Rewire.id b).par (empty_rewire c q.symm))).comp (.unit b)

theorem Rewire.exists_of_width (h : wd a = wd b) :
    ∃ f, Rewire a b f ∧ Function.Injective f := by
  let e : slots b ≃ slots a := Fintype.equivOfCardEq (by simp [h])
  refine ⟨reindex e, rewire_reindex e, ?_⟩
  intro x y hxy
  apply (bits a).injective
  funext i
  simpa using congrArg (fun z => bits b z (e.symm i)) hxy

theorem Rewire.reindex_exists {f : Val a → Val b} (h : Rewire a b f) :
    ∃ e : slots b ≃ slots a, f = reindex e := by
  suffices ∃ e : slots b ≃ slots a, ∀ x i, bits b (f x) i = bits a x (e i) by
    obtain ⟨e, he⟩ := this
    refine ⟨e, funext fun x => (bits b).injective (funext fun i => ?_)⟩
    rw [bits_reindex, he]
  induction h with
  | id a => exact ⟨.refl _, fun _ _ => rfl⟩
  | swap a b => exact ⟨Equiv.sumComm _ _, by rintro x (i | i) <;> rfl⟩
  | assoc a b c => exact ⟨(Equiv.sumAssoc _ _ _).symm, by rintro x (i | i | i) <;> rfl⟩
  | assoc' a b c => exact ⟨Equiv.sumAssoc _ _ _, by rintro x ((i | i) | i) <;> rfl⟩
  | unit a => exact ⟨(Equiv.sumEmpty _ Empty).symm, fun _ _ => rfl⟩
  | unit' a =>
    refine ⟨Equiv.sumEmpty _ Empty, ?_⟩
    rintro x (i | i)
    · rfl
    · exact i.elim
  | comp _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨d.trans e, fun x i => (hd _ i).trans (he x (d i))⟩
  | par _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    refine ⟨e.sumCongr d, ?_⟩
    rintro x (i | i)
    · exact he x.1 i
    · exact hd x.2 i

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

structure Diagram (F : Type) (a b : Wire) where
  V : Type
  [fv : Fintype V]
  E : Type
  [fe : Fintype E]
  table : V → Table F
  src : (Σ v, slots (table v).1) ≃ slots a ⊕ E
  dst : (Σ v, slots (table v).2.1) ≃ slots b ⊕ E

instance proofInstance000_3 : ProjectionType (@Diagram.fv) := @Diagram.fv
instance proofInstance000_4 : ProjectionType (@Diagram.fe) := @Diagram.fe

namespace Diagram
variable {F : Type} {a b : Wire} (G : Diagram F a b)

def arity (v : G.V) : ℕ := wd (G.table v).1 + wd (G.table v).2.1
def cost : ℕ := ∑ v, (1 + G.arity v)

def Trivalent : Prop := ∀ v, G.arity v ≤ 3
def Admits (u : ℕ) (L : Set (Table F)) : Prop :=
  ∀ v, G.arity v ≤ u ∧ (G.arity v ≤ 3 ∨ G.table v ∈ L)

def source (e : G.E) : G.V := (G.src.symm (.inr e)).1
def target (e : G.E) : G.V := (G.dst.symm (.inr e)).1

def vertex (x : Val a) (y : Val b) (z : G.E → Bool) (v : G.V) : F :=
  (G.table v).2.2
    ((bits (G.table v).1).symm (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩)))
    ((bits (G.table v).2.1).symm (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩)))

noncomputable def eval [Field F] (x : Val a) (y : Val b) : F := by
  classical
  exact ∑ z : G.E → Bool, ∏ v, G.vertex x y z v

end Diagram
end OAI.LinearAlgebra.MatrixExponent
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {V : Type} (T : V → Wire)

private structure Bundle (s : Finset V) where
  wire : Wire
  slot : slots wire → Σ v, slots (T v)
  inj : Function.Injective slot
  image : ∀ i, (∃ j, slot j = i) ↔ i.1 ∈ s

namespace Bundle

private def empty : Bundle T ∅ where
  wire := .unit
  slot := Empty.elim
  inj i := i.elim
  image i := by simp

variable {T} {s : Finset V}

private def cons [DecidableEq V] (v : V) (hv : v ∉ s) (b : Bundle T s) :
    Bundle T (insert v s) where
  wire := .pair (T v) b.wire
  slot := Sum.elim (fun i => ⟨v, i⟩) b.slot
  inj := by
    have h (i) : (b.slot i).1 ≠ v := fun e => hv (e ▸ (b.image _).mp ⟨i, rfl⟩)
    rintro (i | i) (j | j) he
    · cases he; rfl
    · exact (h j (congrArg Sigma.fst he.symm)).elim
    · exact (h i (congrArg Sigma.fst he)).elim
    · exact congrArg Sum.inr (b.inj he)
  image := by
    rintro ⟨w, i⟩
    rw [Finset.mem_insert, ← b.image]
    constructor
    · rintro ⟨j | j, he⟩
      · exact .inl (congrArg Sigma.fst he.symm)
      · exact .inr ⟨j, he⟩
    · rintro (rfl | ⟨j, he⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr j, he⟩

private def read (b : Bundle T s) (x : (Σ v, slots (T v)) → Bool) : Val b.wire :=
  (bits b.wire).symm (x ∘ b.slot)

private noncomputable def equiv [Fintype V] (b : Bundle T Finset.univ) :
    slots b.wire ≃ Σ v, slots (T v) :=
  Equiv.ofBijective b.slot ⟨b.inj, fun i => (b.image i).mpr (Finset.mem_univ _)⟩

end Bundle

variable {F : Type} [Field F] {a b : Wire}

theorem realize
    (N : (a b : Wire) → (Val a → Val b → F) → ℕ → Prop)
    (empty : N .unit .unit (fun _ _ => 1) 0)
    (par : ∀ {a b c d k l m n}, N a b k m → N c d l n →
      N (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n))
    (pre : ∀ {a b c f k m}, N b c k m → Rewire a b f → N a c (fun x y => k (f x) y) m)
    (post : ∀ {a b c f k m}, N a b k m → Rewire c b f → N a c (fun x y => k x (f y)) m)
    (trace : ∀ {a b c k m}, N (.pair a c) (.pair b c) k m →
      N a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m)
    (G : Diagram F a b) (m : G.V → ℕ)
    (ht : ∀ v, N (G.table v).1 (G.table v).2.1 (G.table v).2.2 (m v)) :
    N a b G.eval (∑ v, m v) := by
  classical
  let A v := (G.table v).1
  let B v := (G.table v).2.1
  have collect (s : Finset G.V) :
      ∃ (u : Bundle A s) (v : Bundle B s) (k : Val u.wire → Val v.wire → F),
        N u.wire v.wire k (∑ i ∈ s, m i) ∧
        ∀ x y z, k (u.read (Sum.elim (bits a x) z ∘ G.src))
          (v.read (Sum.elim (bits b y) z ∘ G.dst)) = ∏ i ∈ s, G.vertex x y z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.empty A, .empty B, _, empty, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨u, v, k, hk, he⟩ := ih
      rw [Finset.sum_insert hi]
      refine ⟨u.cons i hi, v.cons i hi, _, par (ht i) hk, ?_⟩
      intro x y z
      rw [Finset.prod_insert hi, ← he]
      rfl
  obtain ⟨u, v, k, hk, he⟩ := collect Finset.univ
  obtain ⟨c, hc⟩ : ∃ c, wd c = Fintype.card G.E := ⟨_, wd_word _⟩
  let e : G.E ≃ slots c := Fintype.equivOfCardEq ((card_slots c).trans hc).symm
  let h := (bits c).trans (e.symm.arrowCongr (Equiv.refl Bool))
  let index {T : G.V → Wire} {d : Wire} (w : Bundle T Finset.univ)
      (t : (Σ v, slots (T v)) ≃ slots d ⊕ G.E) : slots w.wire ≃ slots (.pair d c) :=
    (w.equiv.trans t).trans ((Equiv.refl _).sumCongr e)
  have read {T : G.V → Wire} {d : Wire} (w : Bundle T Finset.univ)
      (t : (Σ v, slots (T v)) ≃ slots d ⊕ G.E) (x : Val d) (z : Val c) :
      reindex (index w t) (x, z) = w.read (Sum.elim (bits d x) (h z) ∘ t) := by
    unfold reindex Bundle.read
    congr 1
    funext i
    change Sum.elim (bits d x) (bits c z) ((Sum.map id e) (t (w.slot i))) =
      Sum.elim (bits d x) (h z) (t (w.slot i))
    cases t (w.slot i) <;> rfl
  have eqn : G.eval = fun x y => ∑ z : Val c,
      k (reindex (index u G.src) (x, z)) (reindex (index v G.dst) (y, z)) := by
    funext x y
    simp_rw [read, he]
    exact (Equiv.sum_comp h _).symm
  rw [eqn]
  exact trace (post (pre hk (rewire_reindex (index u G.src))) (rewire_reindex (index v G.dst)))

theorem net (G : Diagram F a b) (h : G.Trivalent) :
    Net F a b G.eval (Fintype.card G.V) := by
  simpa using realize (Net F) Net.empty Net.par Net.pre Net.post Net.trace G
    (fun _ => 1) (fun i => Net.table _ _ _ (h i))

theorem wide (G : Diagram F a b) {u : ℕ} {L : Set (Table F)} (h : G.Admits u L) :
    Wide F u L a b G.eval G.cost :=
  realize (Wide F u L) Wide.empty Wide.par Wide.pre Wide.post Wide.trace G
    (fun i => 1 + G.arity i) (fun i => Wide.table _ _ _ (h i).1 (h i).2)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b c d : Wire} (G : Diagram F a b) (H : Diagram F c d)

abbrev par : Diagram F (.pair a c) (.pair b d) where
  V := G.V ⊕ H.V
  E := G.E ⊕ H.E
  table := Sum.elim G.table H.table
  src := (Equiv.sumSigmaDistrib _).trans ((G.src.sumCongr H.src).trans (Equiv.sumSumSumComm _ _ _ _))
  dst := (Equiv.sumSigmaDistrib _).trans ((G.dst.sumCongr H.dst).trans (Equiv.sumSumSumComm _ _ _ _))

theorem cost_par : (G.par H).cost = G.cost + H.cost :=
  Fintype.sum_sum_type _

theorem card_par : Fintype.card (G.par H).V = Fintype.card G.V + Fintype.card H.V :=
  Fintype.card_sum

theorem admits_par {u : ℕ} {L : Set (Table F)} (hg : G.Admits u L) (hh : H.Admits u L) :
    (G.par H).Admits u L := by
  rintro (i | i)
  · exact hg i
  · exact hh i

theorem trivalent_par (hg : G.Trivalent) (hh : H.Trivalent) : (G.par H).Trivalent := by
  rintro (i | i)
  · exact hg i
  · exact hh i

private theorem value_left {A B : Wire} {X Y : Type} (x : Val (.pair A B))
    (s : X → Bool) (t : Y → Bool) (i : slots A ⊕ X) :
    Sum.elim (bits (.pair A B) x) (Sum.elim s t)
      (Equiv.sumSumSumComm (slots A) X (slots B) Y (.inl i)) = Sum.elim (bits A x.1) s i := by
  cases i <;> rfl

private theorem value_right {A B : Wire} {X Y : Type} (x : Val (.pair A B))
    (s : X → Bool) (t : Y → Bool) (i : slots B ⊕ Y) :
    Sum.elim (bits (.pair A B) x) (Sum.elim s t)
      (Equiv.sumSumSumComm (slots A) X (slots B) Y (.inr i)) = Sum.elim (bits B x.2) t i := by
  cases i <;> rfl

theorem vertex_left (x : Val (.pair a c)) (y : Val (.pair b d))
    (s : G.E → Bool) (t : H.E → Bool) (v : G.V) :
    (G.par H).vertex x y (Sum.elim s t) (.inl v) = G.vertex x.1 y.1 s v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_left x s t (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_left y s t (G.dst ⟨v, i⟩))

theorem vertex_right (x : Val (.pair a c)) (y : Val (.pair b d))
    (s : G.E → Bool) (t : H.E → Bool) (v : H.V) :
    (G.par H).vertex x y (Sum.elim s t) (.inr v) = H.vertex x.2 y.2 t v := by
  unfold vertex
  apply congrArg₂ (H.table v).2.2
  · exact congrArg (bits (H.table v).1).symm (funext fun i => value_right x s t (H.src ⟨v, i⟩))
  · exact congrArg (bits (H.table v).2.1).symm (funext fun i => value_right y s t (H.dst ⟨v, i⟩))

theorem eval_par [Field F] (x : Val (.pair a c)) (y : Val (.pair b d)) :
    (G.par H).eval x y = G.eval x.1 y.1 * H.eval x.2 y.2 := by
  classical
  unfold eval
  let _ : DecidableEq (G.E ⊕ H.E) := fun _ _ => Classical.propDecidable _
  let e := (Equiv.sumPiEquivProdPi (fun _ : G.E ⊕ H.E => Bool)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change (∏ v, (G.par H).vertex x y (Sum.elim s t) v) = _
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun v _ => vertex_left G H x y s t v))
    (Finset.prod_congr rfl (fun v _ => vertex_right G H x y s t v))

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b c d : Wire}

abbrev close (G : Diagram F (.pair a c) (.pair b c)) : Diagram F a b where
  V := G.V
  E := slots c ⊕ G.E
  table := G.table
  src := G.src.trans (Equiv.sumAssoc _ _ _)
  dst := G.dst.trans (Equiv.sumAssoc _ _ _)

private theorem value_close {E : Type} (x : Val a) (z : Val c)
    (s : E → Bool) (i : (slots a ⊕ slots c) ⊕ E) :
    Sum.elim (bits a x) (Sum.elim (bits c z) s) (Equiv.sumAssoc _ _ _ i) =
      Sum.elim (bits (.pair a c) (x, z)) s i := by
  rcases i with (i | i) | i <;> rfl

theorem vertex_close (G : Diagram F (.pair a c) (.pair b c))
    (x : Val a) (y : Val b) (z : Val c) (s : G.E → Bool) (v : G.V) :
    G.close.vertex x y (Sum.elim (bits c z) s) v = G.vertex (x, z) (y, z) s v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_close x z s (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_close y z s (G.dst ⟨v, i⟩))

theorem eval_close [Field F] (G : Diagram F (.pair a c) (.pair b c)) (x : Val a) (y : Val b) :
    G.close.eval x y = ∑ z : Val c, G.eval (x, z) (y, z) := by
  classical
  unfold eval
  let _ : DecidableEq (slots c ⊕ G.E) := fun _ _ => Classical.propDecidable _
  let e := ((bits c).prodCongr (Equiv.refl (G.E → Bool))).trans
    (Equiv.sumPiEquivProdPi (fun _ : slots c ⊕ G.E => Bool)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.prod_congr rfl (fun v _ => vertex_close G x y z s v)

abbrev rename (G : Diagram F a b) (f : slots a ≃ slots c) (g : slots b ≃ slots d) :
    Diagram F c d where
  V := G.V
  E := G.E
  table := G.table
  src := G.src.trans (f.sumCongr (.refl _))
  dst := G.dst.trans (g.sumCongr (.refl _))

private theorem value_rename {E : Type} (f : slots a ≃ slots c) (x : Val c)
    (s : E → Bool) (i : slots a ⊕ E) :
    Sum.elim (bits c x) s ((f.sumCongr (.refl _)) i) = Sum.elim (bits a (reindex f x)) s i := by
  rcases i with i | i
  · exact (bits_reindex f x i).symm
  · rfl

theorem eval_rename [Field F] (G : Diagram F a b) (f : slots a ≃ slots c) (g : slots b ≃ slots d)
    (x : Val c) (y : Val d) : (G.rename f g).eval x y = G.eval (reindex f x) (reindex g y) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro v _
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · exact congrArg (bits (G.table v).1).symm (funext fun i => value_rename f x s (G.src ⟨v, i⟩))
  · exact congrArg (bits (G.table v).2.1).symm (funext fun i => value_rename g y s (G.dst ⟨v, i⟩))

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire}

abbrev empty (F : Type) : Diagram F .unit .unit where
  V := Empty
  E := Empty
  table := Empty.elim
  src := ⟨fun i => i.1.elim, Sum.elim Empty.elim Empty.elim,
    fun i => i.1.elim, fun i => (Sum.elim id id i).elim⟩
  dst := ⟨fun i => i.1.elim, Sum.elim Empty.elim Empty.elim,
    fun i => i.1.elim, fun i => (Sum.elim id id i).elim⟩

theorem eval_empty [Field F] (x y : Val .unit) : (empty F).eval x y = 1 := by
  simp [eval]

private def singlePort (X : Type) : (Σ _ : Unit, X) ≃ X ⊕ Empty :=
  ⟨fun i => .inl i.2, Sum.elim (fun i => ⟨(), i⟩) Empty.elim,
    fun _ => rfl, by rintro (i|i); rfl; exact i.elim⟩

abbrev single (k : Val a → Val b → F) : Diagram F a b where
  V := Unit
  E := Empty
  table _ := ⟨a, b, k⟩
  src := singlePort _
  dst := singlePort _

theorem eval_single [Field F] (k : Val a → Val b → F) (x : Val a) (y : Val b) :
    (single k).eval x y = k x y := by
  unfold eval
  rw [Fintype.sum_unique, Fintype.prod_unique]
  change k ((bits a).symm (bits a x)) ((bits b).symm (bits b y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F] {a b c d : Wire} {m n : ℕ}

private def Presents (P : Table F → Prop) (price : Table F → ℕ)
    (a b : Wire) (k : Val a → Val b → F) (m : ℕ) : Prop :=
  ∃ G : Diagram F a b, G.eval = k ∧ (∀ v, P (G.table v)) ∧ ∑ v, price (G.table v) = m

namespace Presents

variable {P : Table F → Prop} {price : Table F → ℕ} {k : Val a → Val b → F}

private theorem empty : Presents P price .unit .unit (fun _ _ => 1) 0 :=
  ⟨.empty F, funext fun x => funext (Diagram.eval_empty x), fun v => v.elim, by simp⟩

private theorem table (h : P ⟨a, b, k⟩) : Presents P price a b k (price ⟨a, b, k⟩) :=
  ⟨.single k, funext fun x => funext (Diagram.eval_single k x), fun _ => h, Fintype.sum_unique _⟩

private theorem par {l : Val c → Val d → F}
    (h : Presents P price a b k m) (g : Presents P price c d l n) :
    Presents P price (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n) := by
  obtain ⟨G, rfl, hk, rfl⟩ := h
  obtain ⟨H, rfl, hl, rfl⟩ := g
  refine ⟨G.par H, funext fun x => funext (Diagram.eval_par G H x), ?_, Fintype.sum_sum_type _⟩
  rintro (v | v)
  · exact hk v
  · exact hl v

private theorem trace {l : Val (.pair a c) → Val (.pair b c) → F}
    (h : Presents P price (.pair a c) (.pair b c) l m) :
    Presents P price a b (fun x y => ∑ z : Val c, l (x, z) (y, z)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  exact ⟨G.close, funext fun x => funext (G.eval_close x), hp, hm⟩

private theorem rename {f : Val c → Val a} {g : Val d → Val b}
    (h : Presents P price a b k m) (hf : Rewire c a f) (hg : Rewire d b g) :
    Presents P price c d (fun x y => k (f x) (g y)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  obtain ⟨f, rfl⟩ := hf.reindex_exists
  obtain ⟨g, rfl⟩ := hg.reindex_exists
  exact ⟨G.rename f g, funext fun x => funext (G.eval_rename f g x), hp, hm⟩

private theorem comp {l : Val b → Val c → F}
    (h : Presents P price a b k m) (g : Presents P price b c l n) :
    Presents P price a c (fun x y => ∑ z : Val b, k x z * l z y) (m + n) :=
  ((h.par g).rename (.id _) (.swap _ _)).trace

end Presents

private def arity (A : Table F) := wd A.1 + wd A.2.1

variable {k : Val a → Val b → F}

theorem Net.diagram (h : Net F a b k m) :
    ∃ G : Diagram F a b, G.eval = k ∧ G.Trivalent ∧ Fintype.card G.V = m := by
  have hp : Presents (fun A => arity A ≤ 3) (fun _ => 1) a b k m := by
    induction h with
    | empty => exact .empty
    | table _ _ _ h => exact .table h
    | par _ _ ih ig => exact ih.par ig
    | comp _ _ ih ig => exact ih.comp ig
    | trace _ ih => exact ih.trace
    | pre _ hr ih => exact ih.rename hr (.id _)
    | post _ hr ih => exact ih.rename (.id _) hr
  obtain ⟨G, hg, ht, hm⟩ := hp
  exact ⟨G, hg, ht, by simpa using hm⟩

theorem Wide.diagram {u : ℕ} {L : Set (Table F)} (h : Wide F u L a b k m) :
    ∃ G : Diagram F a b, G.eval = k ∧ G.Admits u L ∧ G.cost = m := by
  change Presents (fun A => arity A ≤ u ∧ (arity A ≤ 3 ∨ A ∈ L))
    (fun A => 1 + arity A) a b k m
  induction h with
  | empty => exact .empty
  | table _ _ _ ht hl => exact .table ⟨ht, hl⟩
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.rename hr (.id _)
  | post _ hr ih => exact ih.rename (.id _) hr

end OAI.LinearAlgebra.MatrixExponent
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent
variable {F : Type} [Field F] {a b c : Wire}

theorem power_comp (k : Val a → Val b → F) (l : Val b → Val c → F) (d : ℕ)
    (x : Val (copies a d)) (z : Val (copies c d)) :
    power (fun s t => ∑ y : Val b, k s y * l y t) d x z =
      ∑ y : Val (copies b d), power k d x y * power l d y z := by
  induction d with
  | zero => simp [power]
  | succ d ih =>
    rw [power, ih, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro v _
    exact mul_mul_mul_comm _ _ _ _

theorem power_trace (k : Val (.pair a c) → Val (.pair b c) → F) (d : ℕ)
    (x : Val (copies a d)) (y : Val (copies b d)) :
    power (fun (s : Val a) (t : Val b) => ∑ z : Val c, k (s, z) (t, z)) d x y =
      ∑ z : Val (copies c d), power k d (zipCopies a c d (x, z)) (zipCopies b c d (y, z)) := by
  induction d with
  | zero => simp [power]
  | succ d ih =>
    rw [power, ih, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rfl

private theorem power_pre (k : Val b → Val c → F) (f : Val a → Val b) (d : ℕ)
    (x : Val (copies a d)) (y : Val (copies c d)) :
    power (fun s t => k (f s) t) d x y = power k d (mapCopies f d x) y := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [power, mapCopies, ih]

private theorem power_post (k : Val a → Val b → F) (f : Val c → Val b) (d : ℕ)
    (x : Val (copies a d)) (y : Val (copies c d)) :
    power (fun s t => k s (f t)) d x y = power k d x (mapCopies f d y) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [power, mapCopies, ih]

theorem Wide.substitute {u d m : ℕ} {C : ℝ} {L : Set (Table F)} {k : Val a → Val b → F}
    (h : Wide F u L a b k m)
    (ht : ∀ A B : Wire, ∀ k : Val A → Val B → F, wd A + wd B ≤ u →
      ∃ v, Net F (copies A d) (copies B d) (power k d) v ∧
        (v : ℝ) ≤ C * (1 + (wd A + wd B : ℕ))) :
    ∃ v, Net F (copies a d) (copies b d) (power k d) v ∧ (v : ℝ) ≤ C * m := by
  induction h with
  | empty => exact ⟨_, Net.empty.power d, by simp⟩
  | table a b k ha _ => simpa only [Nat.cast_add, Nat.cast_one] using ht a b k ha
  | @par a b c e k l m n _ _ ih ig =>
    obtain ⟨v, hv, ev⟩ := ih
    obtain ⟨w, hw, ew⟩ := ig
    refine ⟨v + w, (hv.par hw).rewire (.zipCopies a c d) (.zipCopies b e d) (power_zip k l d), ?_⟩
    simpa only [Nat.cast_add, mul_add] using add_le_add ev ew
  | @comp a b c k l m n _ _ ih ig =>
    obtain ⟨v, hv, ev⟩ := ih
    obtain ⟨w, hw, ew⟩ := ig
    refine ⟨v + w, ?_, ?_⟩
    · simpa only [← power_comp] using hv.comp hw
    · simpa only [Nat.cast_add, mul_add] using add_le_add ev ew
  | @trace a b c k m _ ih =>
    obtain ⟨v, hv, ev⟩ := ih
    refine ⟨v, ?_, ev⟩
    simpa only [← power_trace] using ((hv.pre (.zipCopies a c d)).post (.zipCopies b c d)).trace
  | pre _ hf ih =>
    obtain ⟨v, hv, ev⟩ := ih
    exact ⟨v, by simpa only [← power_pre] using hv.pre (hf.mapCopies d), ev⟩
  | post _ hf ih =>
    obtain ⟨v, hv, ev⟩ := ih
    exact ⟨v, by simpa only [← power_post] using hv.post (hf.mapCopies d), ev⟩

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

private def nextPort {α β : Type} {d : ℕ} (e : β ≃ Fin d × α) :
    α ⊕ β ≃ Fin (d + 1) × α where
  toFun := Sum.elim (fun i => (0, i)) (fun j => ((e j).1.succ, (e j).2))
  invFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (e.symm (i, p.2))) p.1
  left_inv := by rintro (i | j) <;> simp
  right_inv := by
    rintro ⟨j, i⟩
    induction j using Fin.cases <;> simp

def port (a : Wire) : (d : ℕ) → slots (copies a d) ≃ Fin d × slots a
  | 0 => (Equiv.equivEmpty _).symm
  | d + 1 => nextPort (port a d)

def bundle (a : Wire) : (d : ℕ) → (Fin d → Val a) → Val (copies a d)
  | 0, _ => ()
  | d + 1, x => (x 0, bundle a d (fun i => x i.succ))

theorem bits_bundle (a : Wire) (d : ℕ) (x : Fin d → Val a) (i : slots (copies a d)) :
    bits (copies a d) (bundle a d x) i = bits a (x (port a d i).1) (port a d i).2 := by
  induction d with
  | zero => exact i.elim
  | succ d ih =>
    cases i with
    | inl i => rfl
    | inr i => exact ih (fun j => x j.succ) i

theorem power_bundle {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F)
    (d : ℕ) (x : Fin d → Val a) (y : Fin d → Val b) :
    power k d (bundle a d x) (bundle b d y) = ∏ i, k (x i) (y i) := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [Fin.prod_univ_succ, bundle, bundle, power, ih]

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {a b c : Wire}

def mapRows (f : Val a → Val b) : (w : ℕ) → Val (tree w a) → Val (tree w b)
  | 0, x => f x
  | w + 1, x => (mapRows f w x.1, mapRows f w x.2)

def zipRows (f : Val a → Val b → Val c) :
    (w : ℕ) → Val (tree w a) → Val (tree w b) → Val (tree w c)
  | 0, x, y => f x y
  | w + 1, x, y => (zipRows f w x.1 y.1, zipRows f w x.2 y.2)

def sign (F : Type) [Field F] : (w : ℕ) → Val (tree w .bit) → F
  | 0, z => if z = true then 1 else -1
  | w + 1, z => sign F w z.1 * sign F w z.2

def tested (E : Val .bit → Val a → Val b) (w : ℕ) (A B : Val (tree w a))
    (z : Val (tree w .bit)) : Val (tree (w + 1) b) :=
  (mapRows (E false) w B, zipRows E w z A)

def permuted (F : Type) [Field F] (w : ℕ) (A B : Val (tree w a)) : F :=
  if (flatten w B).Perm (flatten w A) then 1 else 0

theorem length_flatten (w : ℕ) (x : Val (tree w a)) : (flatten w x).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [flatten, ih, pow_succ, mul_two]

theorem flatten_mapRows (f : Val a → Val b) (w : ℕ) (x : Val (tree w a)) :
    flatten w (mapRows f w x) = (flatten w x).map f := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [flatten, mapRows, List.map_append, ih]

theorem mem_zipRows (f : Val a → Val b → Val c) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) {v : Val c}
    (h : v ∈ flatten w (zipRows f w x y)) :
    ∃ p ∈ flatten w x, ∃ q ∈ flatten w y, f p q = v := by
  induction w with
  | zero => exact ⟨x, by simp [flatten], y, by simp [flatten], (List.mem_singleton.mp h).symm⟩
  | succ w ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_left _ hp, q, List.mem_append_left _ hq, he⟩
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_right _ hp, q, List.mem_append_right _ hq, he⟩

theorem nodup_zipRows (f : Val a → Val b → Val c)
    (hf : ∀ p q x y, f p x = f q y → x = y) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) (hy : (flatten w y).Nodup) :
    (flatten w (zipRows f w x y)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.mp hy
    refine List.nodup_append.mpr ⟨ih _ _ h₁, ih _ _ h₂, ?_⟩
    intro u hu v hv he
    obtain ⟨p, _, i, hi, rfl⟩ := mem_zipRows f _ _ _ hu
    obtain ⟨q, _, j, hj, rfl⟩ := mem_zipRows f _ _ _ hv
    exact h₃ _ hi _ hj (hf _ _ _ _ he)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

abbrev row (w : ℕ) (a : Wire) := Wire.pair (word w) a

abbrev inputs (w : ℕ) (a : Wire) := Wire.pair (tree w a) (tree w (row w a))

def indices : (w : ℕ) → Val (tree w (word w))
  | 0 => ()
  | w + 1 =>
    (mapRows (a := word w) (b := word (w + 1)) (fun i => (false, i)) w (indices w),
     mapRows (a := word w) (b := word (w + 1)) (fun i => (true, i)) w (indices w))

theorem indices_nodup (w : ℕ) : (flatten w (indices w)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    simp only [indices, flatten, flatten_mapRows, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => congrArg Prod.snd h), ih.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact fun h => Bool.false_ne_true (congrArg Prod.fst h)

def label {a : Wire} (w : ℕ) (x : Val (tree w a)) : Val (tree w (row w a)) :=
  zipRows (c := row w a) (fun y i => (i, y)) w x (indices w)

theorem label_nodup {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).Nodup :=
  nodup_zipRows _ (fun _ _ _ _ h => congrArg Prod.fst h) _ _ _ (indices_nodup w)

def tag (F : Type) [Field F] (w : ℕ) (a : Wire)
    (x : Val (inputs w a)) (_ : Val .unit) : F :=
  permuted F w (label w x.1) x.2

end OAI.LinearAlgebra.MatrixExponent.Tagged
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Tagged
open Filter

def Hard (F : Type) [Field F] : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ m,
    Net F (inputs w (word w)) .unit (tag F w (word w)) m →
    (2 : ℝ) ^ w * w * (w : ℝ) ^ σ ≤ m

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

private theorem clog_bounds {w : ℕ} (hw : 2 ≤ w) :
    w ≤ Nat.clog 2 (listBits w) ∧ Nat.clog 2 (listBits w) ≤ w ^ 2 := by
  have h : 2 * w ≤ 2 ^ w := by
    induction w, hw using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  constructor
  · have hh := Nat.clog_mono_right 2
      (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_left _ (by omega))
    rwa [Nat.clog_pow 2 w (by decide)] at hh
  · apply le_trans (b := w + w) _ (by nlinarith)
    apply Nat.clog_le_of_le_pow
    rw [listBits, pow_add]
    exact Nat.mul_le_mul_right _ h

private theorem large {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ C ≤ (w : ℝ) ∧ 4 ≤ (w : ℝ) ^ b ∧
      (w : ℝ) ^ (3 : ℝ) ≤ (listBits w : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop 3 (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop C,
    ((tendsto_rpow_atTop hb).comp ht).eventually_ge_atTop 4,
    ht.eventually he.eventuallyLE] with w hw hC hb' he'
  refine ⟨hw, hC, hb', ?_⟩
  calc
    (w : ℝ) ^ (3 : ℝ) ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ (3 : ℝ)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = ((2 : ℝ) ^ w) ^ (1 / 40 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_left _ (by omega))

private theorem absorb {w h e m γ σ b : ℝ} (hw : 1 ≤ w)
    (hh : w ≤ h) (hh' : h ≤ w ^ 2) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hlarge : 4 ≤ w ^ b) (hb : 0 < b) (hg : 2 * b ≤ γ) (hs : 2 * b ≤ σ / 2)
    (hlower : e * w ^ σ ≤ 3 * m) :
    m * h ^ (-γ) + e * h ^ (σ / 4) ≤ m * w ^ (-b) := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hleft : m * h ^ (-γ) ≤ m * w ^ (-(2 * b)) :=
    mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hw' hh (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hg))) hm
  have hright : e * h ^ (σ / 4) ≤ 3 * m * w ^ (-(2 * b)) := by
    calc
      _ ≤ e * (w ^ 2) ^ (σ / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hw'.le.trans hh) hh' (by linarith)) he
      _ = (e * w ^ σ) * w ^ (-(σ / 2)) := by
        rw [← Real.rpow_natCast_mul hw'.le, mul_assoc, ← Real.rpow_add hw']
        congr 2
        ring
      _ ≤ 3 * m * w ^ (-(σ / 2)) := mul_le_mul_of_nonneg_right hlower (by positivity)
      _ ≤ 3 * m * w ^ (-(2 * b)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hs))
          (by positivity)
  calc
    _ ≤ 4 * (m * w ^ (-(2 * b))) := by linarith
    _ ≤ w ^ b * (m * w ^ (-(2 * b))) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = m * w ^ (-b) := by
      rw [mul_left_comm, ← Real.rpow_add hw', show b + -(2 * b) = -b by ring]

theorem incompatible {P : ℕ → ℕ → ℕ → Prop}
    (seed : Seed P) (lower : ManyList P) (compress : Compression P) : False := by
  obtain ⟨C, hseed⟩ := seed
  obtain ⟨σ, hs, hlower⟩ := lower
  obtain ⟨γ, hg, hcompress⟩ := compress (σ / 4) (by positivity)
  let b := min γ (σ / 2) / 2
  have hb : 0 < b := half_pos (lt_min hg (half_pos hs))
  have hbg : 2 * b ≤ γ := by dsimp [b]; linarith [min_le_left γ (σ / 2)]
  have hbs : 2 * b ≤ σ / 2 := by dsimp [b]; linarith [min_le_right γ (σ / 2)]
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / b)
  have hstop : 3 < (J : ℝ) * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let δ := (1 / 40 : ℝ) / J
  have hδ : 0 < δ := div_pos (by norm_num) hJpos
  obtain ⟨w, ⟨hw, hC, hbpow, hcube⟩, ⟨m₀, h₀, hm₀⟩, hl, hc⟩ :=
    ((large hb C).and (hseed.and (hlower.and (hcompress δ hδ)))).exists
  let n := listBits w
  let h : ℝ := Nat.clog 2 n
  have hh : (w : ℝ) ≤ h := by unfold h; exact_mod_cast (clog_bounds hw).1
  have hh' : h ≤ (w : ℝ) ^ 2 := by unfold h; exact_mod_cast (clog_bounds hw).2
  have hw₁ : 1 ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hw₀ : 0 < (w : ℝ) := zero_lt_one.trans_le hw₁
  have hn : 0 < n := by unfold n listBits; positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have copies {j t : ℕ} (hj : j ≤ J) (ht : (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ)) :
      (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    apply ht.trans (Real.rpow_le_rpow_of_exponent_le hn₁ ?_)
    calc
      _ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
      _ = 1 / 40 := by unfold δ; field_simp
  have within {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ)) : t ≤ n := by
    have h : (n : ℝ) ^ (1 / 40 : ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 40 : ℝ) ≤ 1)
    exact_mod_cast ht.trans h
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t m : ℕ, 1 ≤ t ∧ P w t m ∧ (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ) ∧
        (m : ℝ) ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, m₀, le_rfl, h₀, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, sub_zero, one_mul]
      calc
        _ ≤ C * (n : ℝ) * (w : ℝ) ^ 2 := hm₀
        _ ≤ (w : ℝ) * n * (w : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) * (w : ℝ) ^ (3 : ℝ) := by norm_num; ring
    | succ j ih =>
      have hj' : j ≤ J := Nat.le_of_succ_le hj
      obtain ⟨t, m, ht, hp, htj, hmj⟩ := ih hj'
      have ht' := copies hj' htj
      have hl' := hl t m ht (within ht') hp
      have hper : (w : ℝ) ^ (3 - j * b) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hw₁ (sub_le_self _ (by positivity))).trans hcube
      have hsize : (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := hmj
          _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * n * (n : ℝ) ^ (1 / 40 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht' hn₀.le) hper (by positivity) (by positivity)
          _ = (n : ℝ) ^ (21 / 20 : ℝ) := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_one]
      obtain ⟨d, m', hd, hdδ, hp', hm'⟩ := hc t m ht hp hsize
      refine ⟨t * d, m', Nat.mul_pos ht hd, hp', ?_, ?_⟩
      · rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hn₀]
        exact mul_le_mul htj hdδ (by positivity) (by positivity)
      · calc
          _ ≤ (d : ℝ) * ((m : ℝ) * h ^ (-γ) + t * (n : ℝ) * h ^ (σ / 4)) := hm'
          _ ≤ (d : ℝ) * ((m : ℝ) * (w : ℝ) ^ (-b)) :=
            mul_le_mul_of_nonneg_left
              (absorb hw₁ hh hh' (by positivity) (by positivity) hbpow hb hbg hbs hl'.le)
              (by positivity)
          _ ≤ (d : ℝ) * ((t : ℝ) * n * (w : ℝ) ^ (3 - j * b) * (w : ℝ) ^ (-b)) := by gcongr
          _ = ((t * d : ℕ) : ℝ) * n * (w : ℝ) ^ (3 - (j.succ : ℝ) * b) := by
            rw [Nat.cast_mul, Nat.cast_succ, show 3 - ((j : ℝ) + 1) * b =
              (3 - (j : ℝ) * b) + -b by ring, Real.rpow_add hw₀]
            ring
  obtain ⟨t, m, ht, hp, htJ, hmJ⟩ := iterate J le_rfl
  apply (hl t m ht (within (copies le_rfl htJ)) hp).not_ge
  have hfinal : (m : ℝ) ≤ (t : ℝ) * n := by
    apply hmJ.trans
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hw₁ (by linarith))
  have hthree : 3 ≤ (w : ℝ) ^ σ := (by linarith : 3 ≤ (w : ℝ) ^ b).trans
    (Real.rpow_le_rpow_of_exponent_le hw₁ (by linarith))
  calc
    3 * (m : ℝ) = (m : ℝ) * 3 := mul_comm _ _
    _ ≤ (t : ℝ) * n * (w : ℝ) ^ σ := mul_le_mul hfinal hthree (by norm_num) (by positivity)

end OAI.LinearAlgebra.MatrixExponent
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Lookup

def ShortTag (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∃ v : ℕ,
    Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) v ∧
    (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Radix

def Tag (F : Type) [Field F] (w v m : ℕ) : Prop :=
  Net F (Tagged.inputs w (word v)) .unit (Tagged.tag F w (word v)) m

def WideTag (F : Type) [Field F] : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ A : ℕ, 2 ≤ A ∧ ∃ C : ℝ, ∀ w v : ℕ, 1 ≤ w → w ^ A ≤ v →
    ∃ m : ℕ, Tag F w v m ∧ (m : ℝ) ≤ C * (2 : ℝ) ^ w * v * (w : ℝ) ^ ζ

end OAI.LinearAlgebra.MatrixExponent.Radix
end
