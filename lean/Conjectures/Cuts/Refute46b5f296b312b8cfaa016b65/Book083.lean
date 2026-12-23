import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book066
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book077
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.FinCases
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper
namespace CoefficientTensor

variable {X Y Z U V W : Type*}

def swapXY (T : Tensor Coeff X Y Z) : Tensor Coeff Y X Z := fun y x z => T x y z
def swapYZ (T : Tensor Coeff X Y Z) : Tensor Coeff X Z Y := fun x z y => T x y z

theorem Restricts.swapXY [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    Restricts (swapXY T) (swapXY S) := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨b, a, c, ?_⟩
  funext y x z
  simp only [CoefficientTensor.swapXY, Tensor.restrict]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem Restricts.swapYZ [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    Restricts (swapYZ T) (swapYZ S) := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨a, c, b, ?_⟩
  funext x z y
  simp only [CoefficientTensor.swapYZ, Tensor.restrict]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem swapXY_blockSum (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    swapXY (blockSum T S) = blockSum (swapXY T) (swapXY S) := by
  funext x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl

theorem swapYZ_blockSum (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    swapYZ (blockSum T S) = blockSum (swapYZ T) (swapYZ S) := by
  funext x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl

theorem swapXY_product (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    swapXY (Tensor.product T S) = Tensor.product (swapXY T) (swapXY S) := rfl

theorem swapYZ_product (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    swapYZ (Tensor.product T S) = Tensor.product (swapYZ T) (swapYZ S) := rfl

end CoefficientTensor

namespace TensorRep

def swapXY (T : TensorRep) : TensorRep where
  xDim := T.yDim
  yDim := T.xDim
  zDim := T.zDim
  coeff := CoefficientTensor.swapXY T.coeff

def swapYZ (T : TensorRep) : TensorRep where
  xDim := T.xDim
  yDim := T.zDim
  zDim := T.yDim
  coeff := CoefficientTensor.swapYZ T.coeff

theorem Restricts.swapXY {T S : TensorRep} (h : Restricts T S) :
    Restricts (swapXY T) (swapXY S) := CoefficientTensor.Restricts.swapXY h

theorem Restricts.swapYZ {T S : TensorRep} (h : Restricts T S) :
    Restricts (swapYZ T) (swapYZ S) := CoefficientTensor.Restricts.swapYZ h

end TensorRep

namespace TensorClass

def swapXY : TensorClass → TensorClass :=
  Quotient.map TensorRep.swapXY (fun _ _ h => ⟨h.1.swapXY, h.2.swapXY⟩)

def swapYZ : TensorClass → TensorClass :=
  Quotient.map TensorRep.swapYZ (fun _ _ h => ⟨h.1.swapYZ, h.2.swapYZ⟩)

@[simp] theorem swapXY_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) :
    swapXY (ofTensor T) = ofTensor (CoefficientTensor.swapXY T) := rfl

@[simp] theorem swapYZ_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) :
    swapYZ (ofTensor T) = ofTensor (CoefficientTensor.swapYZ T) := rfl

@[simp] theorem swapXY_swapXY (T : TensorClass) : swapXY (swapXY T) = T := by
  induction T using Quotient.inductionOn with | h T => rfl

@[simp] theorem swapYZ_swapYZ (T : TensorClass) : swapYZ (swapYZ T) = T := by
  induction T using Quotient.inductionOn with | h T => rfl

theorem swap_braid (T : TensorClass) :
    swapXY (swapYZ (swapXY T)) = swapYZ (swapXY (swapYZ T)) := by
  induction T using Quotient.inductionOn with | h T => rfl

theorem swapXY_mono : Monotone swapXY := by
  intro A B h
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.swapXY h

theorem swapYZ_mono : Monotone swapYZ := by
  intro A B h
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.swapYZ h

@[simp] theorem swapXY_zero : swapXY (0 : TensorClass) = 0 := by
  change swapXY (ofTensor emptyTensor) = ofTensor emptyTensor
  rw [swapXY_ofTensor]
  congr 1
  funext x
  exact x.elim

@[simp] theorem swapYZ_zero : swapYZ (0 : TensorClass) = 0 := by
  change swapYZ (ofTensor emptyTensor) = ofTensor emptyTensor
  rw [swapYZ_ofTensor]
  congr 1
  funext x
  exact x.elim

@[simp] theorem swapXY_one : swapXY (1 : TensorClass) = 1 := rfl
@[simp] theorem swapYZ_one : swapYZ (1 : TensorClass) = 1 := rfl

@[simp] theorem swapXY_add (A B : TensorClass) : swapXY (A + B) = swapXY A + swapXY B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapXY (ofRep A + ofRep B) = swapXY (ofRep A) + swapXY (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_add, swapXY_ofTensor, CoefficientTensor.swapXY_blockSum]

@[simp] theorem swapYZ_add (A B : TensorClass) : swapYZ (A + B) = swapYZ A + swapYZ B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapYZ (ofRep A + ofRep B) = swapYZ (ofRep A) + swapYZ (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_add, swapYZ_ofTensor, CoefficientTensor.swapYZ_blockSum]

@[simp] theorem swapXY_mul (A B : TensorClass) : swapXY (A * B) = swapXY A * swapXY B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapXY (ofRep A * ofRep B) = swapXY (ofRep A) * swapXY (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_mul, swapXY_ofTensor, CoefficientTensor.swapXY_product]

@[simp] theorem swapYZ_mul (A B : TensorClass) : swapYZ (A * B) = swapYZ A * swapYZ B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapYZ (ofRep A * ofRep B) = swapYZ (ofRep A) * swapYZ (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_mul, swapYZ_ofTensor, CoefficientTensor.swapYZ_product]

def swapXYHom : TensorClass →+* TensorClass where
  toFun := swapXY
  map_zero' := swapXY_zero
  map_one' := swapXY_one
  map_add' := swapXY_add
  map_mul' := swapXY_mul

def swapYZHom : TensorClass →+* TensorClass where
  toFun := swapYZ
  map_zero' := swapYZ_zero
  map_one' := swapYZ_one
  map_add' := swapYZ_add
  map_mul' := swapYZ_mul

def permuteHom : Fin 6 → TensorClass →+* TensorClass :=
  ![RingHom.id _, swapXYHom, swapYZHom, swapXYHom.comp swapYZHom,
    swapYZHom.comp swapXYHom, swapXYHom.comp (swapYZHom.comp swapXYHom)]

def permute (i : Fin 6) (T : TensorClass) : TensorClass := permuteHom i T

theorem permute_mono (i : Fin 6) : Monotone (permute i) := by
  fin_cases i
  · exact monotone_id
  · exact swapXY_mono
  · exact swapYZ_mono
  · exact swapXY_mono.comp swapYZ_mono
  · exact swapYZ_mono.comp swapXY_mono
  · exact swapXY_mono.comp (swapYZ_mono.comp swapXY_mono)

def Character.permuted (f : Character) (i : Fin 6) : Character where
  toHom := f.toHom.comp (permuteHom i)
  monotone' := f.monotone'.comp (permute_mono i)

@[simp] theorem Character.permuted_apply (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i T = f (permute i T) := rfl

def permuteSwapXY : Fin 6 ≃ Fin 6 where
  toFun := ![1, 0, 4, 5, 2, 3]
  invFun := ![1, 0, 4, 5, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def permuteSwapYZ : Fin 6 ≃ Fin 6 where
  toFun := ![2, 3, 0, 1, 5, 4]
  invFun := ![2, 3, 0, 1, 5, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem permute_swapXY (i : Fin 6) (T : TensorClass) :
    permute i (swapXY T) = permute (permuteSwapXY i) T := by
  fin_cases i <;>
    simp [permute, permuteHom, permuteSwapXY, swapXYHom, swapYZHom]

theorem permute_swapYZ (i : Fin 6) (T : TensorClass) :
    permute i (swapYZ T) = permute (permuteSwapYZ i) T := by
  fin_cases i <;>
    simp [permute, permuteHom, permuteSwapYZ, swapXYHom, swapYZHom, swap_braid]

theorem Character.permuted_swapXY (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i (swapXY T) = f.permuted (permuteSwapXY i) T := by
  simp only [Character.permuted_apply, permute_swapXY]

theorem Character.permuted_swapYZ (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i (swapYZ T) = f.permuted (permuteSwapYZ i) T := by
  simp only [Character.permuted_apply, permute_swapYZ]

def Character.sixValues (f : Character) (T : TensorClass) : Multiset ℝ≥0 :=
  {f T} + {f (swapXY T)} + {f (swapYZ T)} +
    {f (swapXY (swapYZ T))} + {f (swapYZ (swapXY T))} +
    {f (swapXY (swapYZ (swapXY T)))}

theorem Character.sixValues_swapXY (f : Character) (T : TensorClass) :
    f.sixValues (swapXY T) = f.sixValues T := by
  simp only [Character.sixValues, swapXY_swapXY]
  ac_rfl

theorem Character.sixValues_swapYZ (f : Character) (T : TensorClass) :
    f.sixValues (swapYZ T) = f.sixValues T := by
  have hfour : swapXY (swapYZ (swapXY (swapYZ T))) = swapYZ (swapXY T) := by
    rw [swap_braid, swapYZ_swapYZ]
  rw [Character.sixValues, hfour]
  simp only [Character.sixValues, swapYZ_swapYZ, ← swap_braid]
  ac_rfl

theorem swapXY_polynomialTensor (a b : ℕ) :
    swapXY (ofTensor (polynomialTensor a b)) = ofTensor (polynomialTensor b a) := by
  rw [swapXY_ofTensor]
  let e : Fin (a + b - 1) ≃ Fin (b + a - 1) := finCongr (by omega)
  have h : CoefficientTensor.swapXY (polynomialTensor a b) =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e (polynomialTensor b a) := by
    funext j i k
    simp [CoefficientTensor.swapXY, Tensor.pullback, polynomialTensor, e, Nat.add_comm]
  rw [h]
  exact ofTensor_pullback_equiv _ _ _ _

theorem Character.sixValues_polynomialTensor_swap (f : Character) (a b : ℕ) :
    f.sixValues (ofTensor (polynomialTensor a b)) =
      f.sixValues (ofTensor (polynomialTensor b a)) := by
  rw [← swapXY_polynomialTensor a b, f.sixValues_swapXY]

@[simp] theorem swapXY_dotX (n : ℕ) : swapXY (dotX n) = dotY n := by
  rw [dotX, swapXY_ofTensor]
  rfl

@[simp] theorem swapXY_dotY (n : ℕ) : swapXY (dotY n) = dotX n := by
  rw [← swapXY_dotX, swapXY_swapXY]

@[simp] theorem swapXY_dotZ (n : ℕ) : swapXY (dotZ n) = dotZ n := by
  rw [dotZ, swapXY_ofTensor]
  congr 1
  funext x y z
  simp [CoefficientTensor.swapXY, CoefficientTensor.dotZCoeff, eq_comm]

@[simp] theorem swapYZ_dotX (n : ℕ) : swapYZ (dotX n) = dotX n := by
  rw [dotX, swapYZ_ofTensor]
  congr 1
  funext x y z
  simp [CoefficientTensor.swapYZ, CoefficientTensor.dotXCoeff, eq_comm]

@[simp] theorem swapYZ_dotY (n : ℕ) : swapYZ (dotY n) = dotZ n := by
  rw [dotY, swapYZ_ofTensor]
  rfl

@[simp] theorem swapYZ_dotZ (n : ℕ) : swapYZ (dotZ n) = dotY n := by
  rw [← swapYZ_dotY, swapYZ_swapYZ]

@[simp] theorem swapXY_square (n : ℕ) : swapXY (square n) = square n := by
  rw [← dotX_mul_dotY_mul_dotZ]
  simp only [swapXY_mul, swapXY_dotX, swapXY_dotY, swapXY_dotZ]
  ac_rfl

@[simp] theorem swapYZ_square (n : ℕ) : swapYZ (square n) = square n := by
  rw [← dotX_mul_dotY_mul_dotZ]
  simp only [swapYZ_mul, swapYZ_dotX, swapYZ_dotY, swapYZ_dotZ]
  ac_rfl

@[simp] theorem permute_square (i : Fin 6) (n : ℕ) : permute i (square n) = square n := by
  fin_cases i <;>
    simp [permute, permuteHom, swapXYHom, swapYZHom]

@[simp] theorem Character.permuted_square (f : Character) (i : Fin 6) (n : ℕ) :
    f.permuted i (square n) = f (square n) := by
  rw [Character.permuted_apply, permute_square]

theorem Character.permuted_dotX (f : Character) (i : Fin 6) (n : ℕ) :
    f.permuted i (dotX n) = ![f (dotX n), f (dotY n), f (dotX n),
      f (dotY n), f (dotZ n), f (dotZ n)] i := by
  fin_cases i <;>
    simp [Character.permuted_apply, permute, permuteHom, swapXYHom, swapYZHom]

theorem Character.sixValues_dotX (f : Character) (n : ℕ) :
    f.sixValues (dotX n) =
      ({f (dotX n)} + {f (dotY n)} + {f (dotZ n)}) +
      ({f (dotX n)} + {f (dotY n)} + {f (dotZ n)}) := by
  simp only [Character.sixValues, swapXY_dotX, swapYZ_dotX, swapYZ_dotY, swapXY_dotZ]
  ac_rfl

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)

private theorem bit_exists (t : S.Span) (j : ℕ) (hj : j < S.borderLen x t) :
    ∃ i, (p.boundary i).val.1 = t ∧ (p.boundary i).val.2.val = j := by
  unfold borderLen at hj
  split_ifs at hj with he
  · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨j, hj⟩⟩, he⟩
    exact ⟨i, by rw [hi], by rw [hi]⟩
  · omega

private theorem bit_lt (i : slots a ⊕ slots b) :
    (p.boundary i).val.2.val < S.borderLen x (p.boundary i).val.1 := by
  rw [S.len_at]
  exact (p.boundary i).val.2.isLt

structure Pull (f : U.Span → S.Span) : Prop where
  span : ∀ i, f (q.boundary i).val.1 = (p.boundary i).val.1
  bit : ∀ i, (q.boundary i).val.2.val = (p.boundary i).val.2.val

namespace Pull
variable {p q} {f : U.Span → S.Span} (h : p.Pull q f)

include h in
theorem inj {s t : U.Span} (hs : 0 < U.borderLen y s) (ht : 0 < U.borderLen y t) (e : f s = f t) :
    s = t := by
  obtain ⟨i, rfl, hi⟩ := bit_exists q s 0 hs
  obtain ⟨j, rfl, hj⟩ := bit_exists q t 0 ht
  rw [h.span, h.span] at e
  have hb := (h.bit i).symm.trans (hi.trans (hj.symm.trans (h.bit j)))
  have he : p.boundary i = p.boundary j :=
    Subtype.ext (Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr hb))
  rw [p.boundary.injective he]

def shift (_ : p.Pull q f) (t : S.Span) : U.Span :=
  if ht : 0 < S.borderLen x t then (q.boundary ((p.border_pos t).mp ht).choose).val.1 else ((0, 0, 0), 0)

theorem shift_pos (t : S.Span) (ht : 0 < S.borderLen x t) :
    0 < U.borderLen y (h.shift t) := by
  rw [shift, dite_eq_left ht]
  exact (q.border_pos _).mpr ⟨_, rfl⟩

theorem left_inv (t : S.Span) (ht : 0 < S.borderLen x t) : f (h.shift t) = t := by
  rw [shift, dite_eq_left ht, h.span]
  exact ((p.border_pos t).mp ht).choose_spec

include h in
theorem pos (s : U.Span) (hs : 0 < U.borderLen y s) : 0 < S.borderLen x (f s) := by
  obtain ⟨i, rfl⟩ := (q.border_pos s).mp hs
  exact (p.border_pos _).mpr ⟨i, (h.span i).symm⟩

theorem right_inv (s : U.Span) (hs : 0 < U.borderLen y s) : h.shift (f s) = s :=
  h.inj (h.shift_pos _ (h.pos s hs)) hs (h.left_inv _ (h.pos s hs))

theorem at_pin (i : slots a ⊕ slots b) :
    h.shift (p.boundary i).val.1 = (q.boundary i).val.1 := by
  rw [← h.span i]
  exact h.right_inv _ ((q.border_pos _).mpr ⟨i, rfl⟩)

theorem length (t : S.Span) (ht : 0 < S.borderLen x t) :
    U.borderLen y (h.shift t) = S.borderLen x t := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists q _ _ hh
    have hb := p.bit_lt i
    rw [← h.bit i, hj, ← h.span i, hi, h.left_inv t ht] at hb
    exact hb.false
  · intro hh
    obtain ⟨i, hi, hj⟩ := bit_exists p _ _ hh
    have hb := q.bit_lt i
    rw [h.bit i, hj, ← h.at_pin i, hi] at hb
    exact hb.false

end Pull
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F)
  (k z height : ℕ)

abbrev carryRows := max (D.scheme.h + (A.k + A.e)) (Y.scheme.h + (k + A.spanBits Y))

namespace Carry

abbrev Ask := Format.pair (.addr (A.transport Y k).ℓ) (.vec k A.pointer)
abbrev Reply := Format.vec k (.vec (A.spanBits Y) (SpanPlan.header (height + 1) z (A.carryRows Y k)))
abbrev Grid (M : Format) := Format.vec Y.scheme.m (.vec Y.scheme.h M)
abbrev Entry := SpanPlan.entries (height + 1) z (A.carryRows Y k)

def left (i : A.scheme.Span) : B (A.carryRows Y k) :=
  (A.scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_left ..))

def right (i : (A.transport Y k).scheme.Span) : B (A.carryRows Y k) :=
  ((A.transport Y k).scheme.spanOrd i).castLE (Nat.pow_le_pow_right (by decide) (le_max_right ..))

def source (s : B D.scheme.m) (v : A.pointer.obj) (b : B (A.spanBits Y)) : A.scheme.Span :=
  ((s, v.2), Fin.ofNat _ b.val)

def reply (x : (Ask A Y k).obj) : (Reply A Y k z height).obj := fun j b =>
  let r := (A.transport Y k).decode x.1
  let w := if r.peer j b = none then r.width j b else 0
  (0, Fin.ofNat _ w, left A Y k (source A Y 0 (x.2 j) b))

end Carry
open Carry

def carryWidth := (Ask A Y k).width + (Reply A Y k z height).width

def carryGate := weightTable (A := Ask A Y k) (D := Reply A Y k z height)
  (reply A Y k z height) (fun _ => (1 : F))

theorem carry_arity : wd (A.carryGate Y k z height).1 + wd (A.carryGate Y k z height).2.1 =
    A.carryWidth Y k z height := by
  simp only [carryGate, carryWidth, weightTable, lookup, wd_word]

abbrev carryInput (p : ℕ) := (A.Requests Y k p).pair (A.transport Y k).format

def carryPrep (p : ℕ) :=
  let n := A.carryRows Y k
  1000 * ((A.carryInput Y k p).width + 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * (1 + A.carryWidth Y k z height) +
    (2 ^ Y.scheme.m + 2 ^ D.scheme.m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + height)) ^ 200 +
    SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z n)

def carryCost (A : Attachment D) (Y : Template F) (k p z : ℕ)
    (x y : Wire) (height : ℕ) (W : Rounds.Contraction.Prices F) :=
  A.carryPrep Y k z height p +
    W.shipment (A.transport Y k).format.width D.scheme.m (volume x y D.scheme.m) height
      Y.scheme.m (volume x y Y.scheme.m) height z (height + 1) (A.carryRows Y k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}

def ask (x : (A.carryInput Y k p).obj) : (Grid Y (Ask A Y k)).obj :=
  fun v b => (x.2.2 v b, (x.1.2.2 v b).2.2)

def list (x : (Grid Y (Reply A Y k z height)).obj) : SpanPlan.Entries Y.scheme.m (height + 1) z (A.carryRows Y k) :=
  fun v j => if h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) then
    let t := ((scheme (A.transport Y k))).spanItem v ⟨j.val, h⟩
    x v t.1.2.1 t.1.2.2 t.2
  else (0, 0, 0)

def take (z height : ℕ) (x : (A.carryInput Y k p).obj) :=
  list (A := A) (Y := Y) (k := k) (z := z) (height := height)
    (fun v b => reply A Y k z height (ask x v b))

theorem list_at (x : (Grid Y (Reply A Y k z height)).obj) (t : ((scheme (A.transport Y k))).Span) :
    list x t.1.1 (right A Y k t) = x t.1.1 t.1.2.1 t.1.2.2 t.2 := by
  unfold list
  have ht : (right A Y k t).val < 2 ^ (Y.scheme.h + (k + A.spanBits Y)) := (((scheme (A.transport Y k))).spanOrd t).isLt
  rw [dite_eq_left ht]
  change (let s := ((scheme (A.transport Y k))).spanItem t.1.1 (((scheme (A.transport Y k))).spanOrd t); x t.1.1 s.1.2.1 s.1.2.2 s.2) = _
  rw [Scheme.spanItem_spanOrd]

theorem list_cover (x : (Grid Y (Reply A Y k z height)).obj) (v : B Y.scheme.m) (i : B (A.carryRows Y k))
    (hi : 0 < (list x v i).2.1.val) : ∃ t : ((scheme (A.transport Y k))).Span, t.1.1 = v ∧ right A Y k t = i := by
  unfold list at hi
  split at hi
  · rename_i he
    refine ⟨((scheme (A.transport Y k))).spanItem v ⟨i.val, he⟩, rfl, ?_⟩
    apply Fin.ext
    change (((scheme (A.transport Y k))).spanOrd _).val = _
    rw [Scheme.spanOrd_spanItem]
  · simp at hi

def pull (R : A.Relocation Y k) (t : ((scheme (A.transport Y k))).Span) : A.scheme.Span :=
  source A Y (R.parent t.1.1) (R.flags t.1.1 t.1.2.1 t.1.2.2) t.2

theorem pull_at (R : A.Relocation Y k) (old : A.format.obj) (t : ((scheme (A.transport Y k))).Span) (s : A.scheme.Span)
    (hk : R.kept old t.1 = some s.1) (hs : t.2 = A.outer Y s.2) : pull R t = s := by
  obtain ⟨v, hv, hp⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp hk).1
  unfold pull source Relocation.flags
  apply Prod.ext
  · rw [hv]
    exact hp
  · apply Fin.ext
    change t.2.val % 2 ^ A.e = s.2.val
    rw [hs]
    exact Nat.mod_eq_of_lt s.2.isLt

theorem message (Q : A.Query Y k p) (r : ((A.transport Y k)).format.obj)
    {size : ℕ} (fit : ((scheme (A.transport Y k))).Fits (((A.transport Y k)).rows r) size height) (t : ((scheme (A.transport Y k))).Span) :
    let v := take z height (Q.requests, r) t.1.1 (right A Y k t)
    v.1 = 0 ∧ v.2.1.val = ((scheme (A.transport Y k))).borderLen (((A.transport Y k)).rows r) t ∧ v.2.2 = left A Y k (pull Q.R t) := by
  have len : ((scheme (A.transport Y k))).borderLen (((A.transport Y k)).rows r) t < 2 ^ (height + 1) :=
    ((((scheme (A.transport Y k))).border_le _ t).trans (fit.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  unfold take
  rw [list_at]
  refine ⟨rfl, ?_, rfl⟩
  let label := ((A.transport Y k)).decode (r.2 t.1.1 t.1.2.1)
  let w := if label.peer t.1.2.2 t.2 = none then label.width t.1.2.2 t.2 else 0
  have eq : ((scheme (A.transport Y k))).borderLen (((A.transport Y k)).rows r) t = w := by
    unfold Scheme.borderLen Scheme.peer
    simp only [Option.map_eq_none_iff]
    rfl
  change w % 2 ^ (height + 1) = _
  rw [← eq, Nat.mod_eq_of_lt len]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {m m' w z n : ℕ}

def family (child : B m' ≃ B m × B z) (take : Entries m' w z n) (v : B m) :
    (Scatter.Family w z n).obj := fun c => take (child.symm (v, c))

def returnTo (child : B m' ≃ B m × B z) (take : Entries m' w z n) : Entries m w z n :=
  fun v => Scatter.run (family child take v)

theorem spec_of_pull {f : U.Span → S.Span} (h : p.Pull q f)
    (child : B U.m ≃ B S.m × B z) (left : S.Span → B n) (right : U.Span → B n)
    (take : Entries U.m w z n)
    (hl : ∀ i, (left i).val = (S.spanOrd i).val) (hr : ∀ i, (right i).val = (U.spanOrd i).val)
    (parent : ∀ t, (child t.1.1).1 = (f t).1.1)
    (message : ∀ t, let v := take t.1.1 (right t)
      v.1 = 0 ∧ v.2.1.val = U.borderLen y t ∧ v.2.2 = left (f t))
    (cover : ∀ v i, 0 < (take v i).2.1.val → ∃ t, t.1.1 = v ∧ right t = i) :
    Spec p q child h.shift (fun _ => 0) left (right ∘ h.shift) (returnTo child take) take := by
  have owner (t) (ht : 0 < S.borderLen x t) : (child (h.shift t).1.1).1 = t.1.1 := by
    rw [parent, h.left_inv t ht]
  have incoming (v i) (hi : 0 < (take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ (h.shift t).1.1 = v ∧ right (h.shift t) = i := by
    obtain ⟨s, rfl, rfl⟩ := cover v i hi
    rw [(message s).2.1] at hi
    exact ⟨f s, h.pos s hi, by rw [h.right_inv s hi], by rw [h.right_inv s hi]⟩
  have msg (t) (ht : 0 < S.borderLen x t) :
      let v := take (h.shift t).1.1 (right (h.shift t))
      v.1 = 0 ∧ v.2.1.val = S.borderLen x t ∧ v.2.2 = left t := by
    simpa only [h.left_inv t ht, h.length t ht] using message (h.shift t)
  have source (v i) (hi : 0 < (returnTo child take v i).2.1.val) :
      ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i ∧
        returnTo child take v i = ((child (h.shift t).1.1).2, (take (h.shift t).1.1 (right (h.shift t))).2) := by
    obtain ⟨c, j, hj, hk, he⟩ := Scatter.origin (family child take v) i hi
    obtain ⟨t, ht, hv, hj'⟩ := incoming _ _ hj
    have eq : child (h.shift t).1.1 = (v, c) := (congrArg child hv).trans (child.apply_symm_apply _)
    refine ⟨t, ht, (owner t ht).symm.trans (congrArg Prod.fst eq), ?_, ?_⟩
    · rw [← (msg t ht).2.2, hv, hj']
      exact hk
    · rw [eq, hv, hj']
      exact he
  refine ⟨owner, fun i => ⟨(h.at_pin i).symm, by simpa using h.bit i⟩, ?_, ?_, ?_, msg, ?_, incoming⟩
  · intro i j _ _ _ he
    change (left i).val < (left j).val
    rwa [hl, hl]
  · intro i j _ _ _ he
    left
    change (right (h.shift i)).val < (right (h.shift j)).val at he
    rwa [hr, hr] at he
  · intro t ht
    let c := (child (h.shift t).1.1).2
    have he : child.symm (t.1.1, c) = (h.shift t).1.1 := by
      rw [← owner t ht]
      exact child.symm_apply_apply _
    have hm := msg t ht
    have hv : 0 < (returnTo child take t.1.1 (left t)).2.1.val := by
      rw [← hm.2.2, ← he]
      apply Scatter.positive (family child take t.1.1) c (right (h.shift t))
      unfold family
      rw [he, hm.2.1]
      exact ht
    obtain ⟨s, hs, ho, hl', hi⟩ := source _ _ hv
    have eq : s = t := S.ext_span ho (Fin.ext ((hl s).symm.trans ((congrArg Fin.val hl').trans (hl t))))
    subst s
    rw [hi]
    exact ⟨rfl, hm.2⟩
  · intro v i hi
    obtain ⟨t, ht, hv, hj, _⟩ := source v i hi
    exact ⟨t, ht, hv, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

def returnBudget (m m' w z n : ℕ) :=
  (2 ^ m' + 2 ^ m * 2 ^ z) * 2 ^ n * (110 + 4 * (z + n + w)) ^ 200

variable (F : Type) [Field F] {m m' w z n : ℕ} (child : B m' ≃ B m × B z)

private theorem cap_header : (header (w + 1) z n).width ≤ (110 + 4 * (z + n + w)) ^ 200 := by
  calc
    _ ≤ 110 + 4 * (z + n + w) := by rw [header, Format.width_pair, Format.width_pair, Format.width_addr z, Format.width_addr (w + 1), Format.width_addr n]; omega
    _ ≤ _ := by exact Nat.le_self_pow (by decide) _

theorem return_width : ((Format.vec m' (entries (w + 1) z n))).width ≤ (returnBudget m m' w z n) := by
  simp only [entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) cap_header

private theorem family_width : ((Format.vec m (Scatter.Family (w + 1) z n))).width ≤ (returnBudget m m' w z n) := by
  simp only [Scatter.Family, entries, Format.width_vec, returnBudget, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) cap_header

theorem return_net : Circuit F (Format.vec m' (entries (w + 1) z n)) (Ports m m' (entries (w + 1) z n) (entries (w + 1) z n)) (fun x => (returnTo child x, x)) (16 * (returnBudget m m' w z n)) := by
  let budget := 2 ^ (Scatter.depth z n) * (110 + 4 * (z + n + w)) ^ 200
  have one : Circuit F (Scatter.Family (w + 1) z n) (entries (w + 1) z n) Scatter.run budget := by
    obtain ⟨c, hc, ht⟩ := Scatter.cheap F (w + 1) z n
    apply hc.mono
    calc
      _ ≤ 2 ^ (Scatter.depth z n) * (100 + (4 + 3 * (z + n + (w + 1)))) ^ 200 := (Nat.le_add_left _ _).trans ht
      _ ≤ budget := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have split : Circuit F (Format.vec m' (entries (w + 1) z n)) (Format.vec m (Scatter.Family (w + 1) z n)) (family child) (((Format.vec m' (entries (w + 1) z n))).width + 2 * ((Format.vec m (Scatter.Family (w + 1) z n))).width) := by
    exact Circuit.project (fun i => (child.symm (i.1, i.2.1), i.2.2)) (fun _ _ => rfl)
  have move := (split.comp (Circuit.map _ (fun _ : B m => one))).pair (Circuit.id F (Format.vec m' (entries (w + 1) z n)))
  have hw : 2 ^ m * budget ≤ 2 * (returnBudget m m' w z n) := by
    simp only [budget, Scatter.depth, returnBudget, pow_add, pow_one]
    rw [show ∀ v : ℕ, 2 ^ m * (2 * (2 ^ z * 2 ^ n) * v) = 2 * ((2 ^ m * 2 ^ z) * 2 ^ n * v) by intro v; ac_rfl]
    gcongr
    exact Nat.le_add_left ..
  have hi : ((Format.vec m' (entries (w + 1) z n))).width ≤ (returnBudget m m' w z n) := return_width
  have hp : ((Format.vec m (Scatter.Family (w + 1) z n))).width ≤ (returnBudget m m' w z n) := family_width
  exact move.mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev skip (q : S.Span) := start S r q.1 q.2

private theorem left_order (t u : S.Span) (h : S.spanOrd t < S.spanOrd u) :
    pos S r false t < pos S r false u := by
  simpa [pos, slot, cat, Scheme.rowIndex_lt, Scheme.spanOrd, Scheme.row] using h

private theorem right_order (t u : S.Span) (ht : 0 < S.borderLen r t) (hu : 0 < S.borderLen r u)
    (he : t.1.1 = u.1.1) (h : pos S r true t < pos S r true u) :
    (scheme S).spanOrd (span S r t) < (scheme S).spanOrd (span S r u) ∨
      (span S r t = span S r u ∧ skip S r t + S.borderLen r t ≤ skip S r u) := by
  obtain ⟨v, i⟩ := t
  obtain ⟨w, j⟩ := u
  simp only [pos, slot, cat, Scheme.rowIndex_lt, ite_true] at h
  have go : v.2.1 < w.2.1 ∨ v.2.1 = w.2.1 ∧
      (v.2.2 < w.2.2 ∨ v.2.2 = w.2.2 ∧ band S r v i < band S r w j) →
      (scheme S).spanOrd (span S r (v, i)) < (scheme S).spanOrd (span S r (w, j)) := by
    intro h
    simpa [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, span] using h
  rcases h with h|⟨a, h|⟨b, h|⟨c, h⟩⟩⟩
  · exact .inl (go (.inl h))
  · exact .inl (go (.inr ⟨a, .inl h⟩))
  · exact .inl (go (.inr ⟨a, .inr ⟨b, h⟩⟩))
  · have he' : v = w := Prod.ext he (Prod.ext a b)
    subst w
    have border (q : S.Span) (hq : 0 < S.borderLen r q) : S.peer r q = none := by
      by_contra hh; simp [Scheme.borderLen, hh] at hq
    refine .inr ⟨Prod.ext rfl c, ?_⟩
    rw [Scheme.borderLen, ite_eq_left (border _ ht)]
    exact ordered S r (border _ ht) (border _ hu) c h

variable [Field F] {x y : Wire} {D : Template F} {data : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents data P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e) (hk : D.scheme.k = 0)

theorem boundary (i : slots x ⊕ slots y) :
    let a := (p.pres.boundary i).val
    let b := ((present p hl hk).pres.boundary i).val
    b.1 = span D.scheme data.1 a.1 ∧ b.2.val = skip D.scheme data.1 a.1 + a.2.val := by
  cases i with
  | inl i => exact ends p hl hk (.inl (.inl i))
  | inr i => exact ends p hl hk (.inr (.inl i))

include p hl hk in
theorem load (i : B D.scheme.m) :
    (scheme D.scheme).load (rows D.scheme data.1) i = D.scheme.load data.1 i := by
  let e := ((present p hl hk).pres.boundary.symm.trans p.pres.boundary)
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro a
  obtain ⟨t, rfl⟩ := (present p hl hk).pres.boundary.surjective a
  have he := congrArg (fun p => p.1.1) (boundary p hl hk t).1
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (· = i) he)

theorem spec {w K V : ℕ} (fit : D.scheme.Fits data.1 V K) (hw : K < w) :
    SpanPlan.Spec p.pres (present p hl hk).pres (Match.rowIndex D.scheme.m 0)
      (span D.scheme data.1) (skip D.scheme data.1) (pos D.scheme data.1 false) (pos D.scheme data.1 true)
      ((program D.scheme w).send data.1) ((program D.scheme w).take data.1) := by
  let S := D.scheme
  let r := data.1
  have width (q : S.Span) : S.borderLen r q < 2 ^ w := (S.border_le r q).trans_lt
    ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  rw [send, take]
  refine ⟨?_, boundary p hl hk, fun t u _ _ _ => left_order _ _ t u, right_order S r, ?_, ?_, ?_, ?_⟩
  · intro t _; rw [no_suffix]; rfl
  · intro t _
    rw [row_entry, no_suffix]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · intro t _
    change let a := list S r w true t.1.1 (pos S r true t)
      a.1 = 0 ∧ a.2.1.val = S.borderLen r t ∧ a.2.2 = pos S r false t
    rw [row_entry]
    exact ⟨rfl, Nat.mod_eq_of_lt (width t), rfl⟩
  · exact row_cover S r w false
  · exact row_cover S r w true

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (L : Layer F x y)
  (hl : L.Loopless) (hk : L.template.scheme.k = 0)

abbrev layer : Layer F x y where
  template := template ((L.template))
  volume := L.volume
  height := L.height
  State := L.State
  board := L.board
  data i := record ((L.template)) (L.data i)
  presents i := present (L.presents i) (hl i) hk
  fits i := by
    have he := funext (load (L.presents i) (hl i) hk)
    change (scheme ((L.template.scheme))).Fits (rows ((L.template.scheme)) (L.data i).1) _ _
    unfold Scheme.Fits
    rw [he]
    exact L.fits i

theorem ready {g T : ℕ} {H θ : ℝ} (h : L.Ready g T H θ) :
    (layer L hl hk).Ready g T H θ := h

theorem loopless : (layer L hl hk).Loopless := hl

abbrev script := program ((L.template.scheme)) (L.height + 1)

theorem supplies (i : L.State) :
    (L.presents i).pres.Supplies ((layer L hl hk).presents i).pres
      (L.fits i) ((layer L hl hk).fits i) ((script L).commands (L.data i).1) := by
  have hd := spec (L.presents i) (hl i) hk (L.fits i) (Nat.lt_succ_self _)
  have h := hd.supplies (L.fits i) ((layer L hl hk).fits i)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  simp only [Equiv.symm_apply_apply] at h
  exact h

variable (W : Contraction.Prices F)

def controlCost := 20 * ((L.template)).format.width + (4 * cost ((L.template)) +
  (4 * (((L.template)).format.width + 2 * ((L.template.scheme)).format.width) + SpanProgram.cost ((L.template.scheme)) 0 (L.height + 1) (dim ((L.template.scheme)))))

def layerCost := controlCost L + W.shipment (template ((L.template))).format.width
  (L.template.scheme.m) L.volume L.height (L.template.scheme.m) L.volume L.height 0 (L.height + 1) (((L.template.scheme)).h + dim ((L.template.scheme)))

variable {u : ℕ} {A : Set (Table F)} (hu : 3 ≤ u)
  (size : SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ u)
  (gate : (script L).gate ∈ A)

include hu size gate in
private theorem controls :
    Computes F u A ((L.template)).format
      ((template ((L.template))).format.pair (Payload.Script (L.template.scheme.m) (L.template.scheme.m) 0 (L.height + 1) (((L.template.scheme)).h + dim ((L.template.scheme)))))
      L.data (fun i => (record ((L.template)) (L.data i), (script L).commands (L.data i).1))
      (fun _ => 1) (controlCost L) := by
  have rows : Circuit F ((L.template)).format ((L.template.scheme)).format Prod.fst (((L.template)).format.width + 2 * ((L.template.scheme)).format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have metaNet := Map.circuit (L := A) hu (record_net ((L.template)))
  have cmd := (Map.circuit (L := A) hu rows).comp ((script L).action hu size gate)
  have h := Computes.pair hu (Computes.of_map (x := L.data) (y := record ((L.template)) ∘ L.data) metaNet (fun _ => rfl))
    (Computes.of_map (x := L.data) (y := fun i => (script L).commands (L.data i).1) cmd (fun _ => rfl))
  simp only [mul_one] at h
  exact h

include hu size gate in
theorem transforms (hm : 1 ≤ (L.template.scheme.m)) (ht : (L.height + 1) * (2 ^ (L.template.scheme.m) + 2 ^ (L.template.scheme.m)) < 2 ^ W.w) :
    Transforms F u A L.snapshot (layer L hl hk).snapshot (layerCost L W) := by
  let J := L.State × Val x × Val y
  let Q := layer L hl hk
  have hp := (controls L hu size gate).restrict (fun i : J => i.1)
  have hs := W.ship (p := 0) (k := L.height) (k' := L.height)
    (V := L.volume) (V' := L.volume) hu hm hm (by simpa using ht)
    (y := fun i : J => Q.data i.1) (cmd := fun i : J => (script L).commands (L.data i.1).1)
    (f := fun i : J => (L.encoding.frame i.1 i.2.1 i.2.2).2)
    (g := fun i : J => (Q.encoding.frame i.1 i.2.1 i.2.2).2)
    hp (fun i b => (supplies L hl hk i.1).carries i.2.1 i.2.2 b)
  exact Transforms.deterministic id (fun _ => rfl) hs

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}

def peer {m m' z : ℕ} (child : B m' ≃ B m × B z) (i : B (m + z)) :=
  (Match.rowIndex m' z).symm (child.symm (Match.rowIndex m z i), 0)

variable (child : B Y.scheme.m ≃ B D.scheme.m × B z)

def commands (height : ℕ) (i : (A.carryInput Y k p).obj) :
    (Payload.Script D.scheme.m Y.scheme.m z (height + 1) (A.carryRows Y k)).obj :=
  let t := take z height i
  SpanPlan.emit (peer child) (SpanPlan.returnTo child t, t)

variable {x y : Wire} {v v' : ℕ} (Q : A.Query Y k p) (X : A.Data x y v) (Z : Data (A.transport Y k) x y v')

def Preserved : Prop := ∀ i, let j := (Z.q.pres.boundary i).val; let t := (X.q.pres.boundary i).val
  Q.R.kept Q.old j.1.1 = some t.1.1 ∧ j.1.2 = A.outer Y t.1.2 ∧ j.2.val = t.2.val

theorem supplies (hx : X.Fits height) (hz : Z.Fits height)
    (parent : ∀ i, Q.R.parent i = (child i).1) (ok : Preserved Q X Z) :
    X.q.pres.Supplies Z.q.pres hx hz (commands child height (Q.requests, Z.raw)) := by
  have h : X.q.pres.Pull Z.q.pres (pull Q.R) :=
    ⟨fun i => pull_at Q.R Q.old _ _ (ok i).1 (ok i).2.1, fun i => (ok i).2.2⟩
  have spec := SpanPlan.spec_of_pull h child (left A Y k) (right A Y k)
    (take z height (Q.requests, Z.raw)) (fun _ => rfl) (fun _ => rfl)
    (fun t => (parent t.1.1).symm) (message Q _ hz) (list_cover _)
  exact spec.supplies hx hz (Nat.lt_succ_self _) (Nat.lt_succ_self _)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}

private theorem ask_net : Circuit F (A.carryInput Y k p) (Grid Y (Ask A Y k)) ask (((A.carryInput Y k p)).width + 2 * (Grid Y (Ask A Y k)).width) := by
  let tap : (Grid Y (Ask A Y k)).pins → ((A.carryInput Y k p)).pins
    | (v, b, .inl i) => .inr (.inr (v, b, i))
    | (v, b, .inr i) => .inl (.inr (.inr (v, b, .inr (.inr i))))
  exact Circuit.project tap (by rintro _ ⟨v, b, i|i⟩ <;> rfl)

private theorem list_net : Circuit F (Grid Y (Reply A Y k z height)) (Format.vec Y.scheme.m (Entry A Y k z height)) list ((Grid Y (Reply A Y k z height)).width + 34 * ((Format.vec Y.scheme.m (Entry A Y k z height))).width) := by
  let H := SpanPlan.header (height + 1) z (A.carryRows Y k)
  apply Window.Tile.project_const
  rintro ⟨v, j, i⟩
  by_cases h : j.val < 2 ^ (Y.scheme.h + (k + A.spanBits Y))
  · let t := ((A.transport Y k)).scheme.spanItem v ⟨j.val, h⟩
    refine .inl ⟨(v, t.1.2.1, t.1.2.2, t.2, i), ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dite_eq_left h]
    rfl
  · refine .inr ⟨H.code (0, 0, 0) i, ?_⟩
    intro x
    change H.code (list x v j) i = _
    rw [list, dite_eq_right h]

omit [Field F] in
private theorem grid_width (R : Format) : (Grid Y R).width = 2 ^ Y.scheme.m * 2 ^ Y.scheme.h * R.width := by
  rw [Grid, Format.width_vec, Format.width_vec, mul_assoc]

theorem prepare {J : Type*} {u : ℕ} {L : Set (Table F)}
    (child : B Y.scheme.m ≃ B D.scheme.m × B z) (x : J → ((A.carryInput Y k p)).obj)
    (hu : 3 ≤ u) (hw : A.carryWidth Y k z height ≤ u) (hg : A.carryGate Y k z height ∈ L) :
    Assembly.Computes F u L (A.carryInput Y k p) (.pair ((A.transport Y k)).format (Payload.Script D.scheme.m Y.scheme.m z (height + 1) (A.carryRows Y k))) x (fun i => ((x i).2, commands child height (x i)))
      (fun _ => 1) (A.carryPrep Y k z height p) := by
  let r := SpanPlan.returnBudget D.scheme.m Y.scheme.m height z (A.carryRows Y k)
  let e := SpanPlan.emitCost D.scheme.m Y.scheme.m (height + 1) z (A.carryRows Y k)
  let a := 2 ^ Y.scheme.m * 2 ^ Y.scheme.h
  have one : Map F u L (Ask A Y k) (Reply A Y k z height) (reply A Y k z height) (1 + ((Ask A Y k)).width + ((Reply A Y k z height)).width) :=
    Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B Y.scheme.m => Map.vec _ (fun _ : B Y.scheme.h => one))
  have start := Map.circuit (L := L) hu (ask_net (A := A) (Y := Y) (k := k) (p := p))
  have end' := (list_net (A := A) (Y := Y) (k := k) (z := z) (height := height)).comp
    ((SpanPlan.return_net F (w := height) (n := (A.carryRows Y k)) child).comp (SpanPlan.emit_net (peer child) F))
  have map' := (start.comp all).comp (Map.circuit hu end')
  have cmd := Computes.of_map (x := x) (y := fun i => commands child height (x i)) map' (fun _ => rfl)
  have back : Circuit F (A.carryInput Y k p) ((A.transport Y k)).format Prod.snd (((A.carryInput Y k p)).width + 2 * ((A.transport Y k)).format.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have keep := Computes.of_map (x := x) (L := L) (Map.circuit hu back) (fun _ => rfl)
  have both := keep.pair hu cmd
  simp only [mul_one] at both
  refine both.mono ?_
  have he : ((Format.vec Y.scheme.m (Entry A Y k z height))).width ≤ r := SpanPlan.return_width
  have hy : ((A.transport Y k)).format.width ≤ ((A.carryInput Y k p)).width :=
    (Nat.le_add_left _ _).trans_eq (Format.width_pair (A.Requests Y k p) ((A.transport Y k)).format).symm
  rw [grid_width, grid_width, ← mul_assoc (2 ^ Y.scheme.m)]
  change 20 * ((A.carryInput Y k p)).width + (4 * (((A.carryInput Y k p)).width + 2 * ((A.transport Y k)).format.width)+
    (4 * (((A.carryInput Y k p)).width + 2 * (a * ((Ask A Y k)).width)) + a * (1 + ((Ask A Y k)).width + ((Reply A Y k z height)).width)+
    4 * (a * ((Reply A Y k z height)).width + 34 * ((Format.vec Y.scheme.m (Entry A Y k z height))).width + (16 * r + e)))) ≤
    1000 * (((A.carryInput Y k p)).width + a * (1 + (((Ask A Y k)).width + ((Reply A Y k z height)).width)) + r + e)
  simp only [mul_add, mul_one]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Carry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p z height : ℕ}
  {x y : Wire} {v v' u : ℕ} {L : Set (Table F)} {W : Rounds.Contraction.Prices F}

theorem carry {I : Type*} (Q : I → A.Query Y k p) (X : I → A.Data x y v)
    (Z : I → Data (A.transport Y k) x y v')
    (hx : ∀ i, (X i).Fits height) (hz : ∀ i, (Z i).Fits height)
    (child : B Y.scheme.m ≃ B D.scheme.m × B z)
    (new : ∀ i, (Z i).raw = (Q i).result)
    (parent : ∀ i t, (Q i).R.parent t = (child t).1)
    (pins : ∀ i, Carry.Preserved (Q i) (X i) (Z i))
    (hu : 3 ≤ u) (hm : 1 ≤ D.scheme.m) (hm' : 1 ≤ Y.scheme.m)
    (ht : 2 ^ z * ((height + 1) * (2 ^ D.scheme.m + 2 ^ Y.scheme.m)) < 2 ^ W.w)
    (hw : A.carryWidth Y k z height ≤ u) (gate : A.carryGate Y k z height ∈ L) :
    Assembly.Computes F u L ((A.carryInput Y k p).pair (payload x y height D.scheme.m))
      ((A.transport Y k).port x y height)
      (fun i : I × Val x × Val y => (((Q i.1).requests, (Q i.1).result), (X i.1).data (hx i.1) i.2.1 i.2.2))
      (fun i => ((Z i.1).raw, (Z i.1).data (hz i.1) i.2.1 i.2.2))
      (fun _ => 1) (A.carryCost Y k p z x y height W) := by
  let src (i : I × Val x × Val y) : (A.carryInput Y k p).obj := ((Q i.1).requests, (Z i.1).raw)
  let a (i : I × Val x × Val y) := (X i.1).data (hx i.1) i.2.1 i.2.2
  let b (i : I × Val x × Val y) := (Z i.1).data (hz i.1) i.2.1 i.2.2
  have prep := Carry.prepare child src hu hw gate
  have ok (i : I) := Carry.supplies child (Q i) (X i) (Z i) (hx i) (hz i) (parent i) (pins i)
  have run := W.ship (f := a) (g := b) hu hm hm' (by simpa only [max_self] using ht) prep
    (fun i out => (ok i.1).carries i.2.1 i.2.2 out)
  simp only [← new]
  exact run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Rounds Rounds.Contraction BatchDescent.Phase

variable (i : Restore.Measure)
private abbrev sites := i.m + i.l
private abbrev bits := i.h + i.snd + 1
private abbrev lanes := 5 + (1 + i.A.e)
private abbrev rank := i.h + lanes i
private abbrev label := (Restore.script i.A.scheme).width

private def gateSize := label i + i.h + 2 * 2 ^ (lanes i) * (bits i + rank i)

private def hostCost := 776 * sites i + 1224 + 8 * (100 + sites i + 8) ^ 24 + 560 * bits i

private def blockCost :=
  285 * label i + 289 + 137 * i.h + 26 * 2 ^ (lanes i) * (bits i + rank i) +
    8 * 2 ^ (lanes i) * (100 + (2 * rank i + bits i)) ^ 140 + 840 * 2 ^ (lanes i) * bits i

private theorem costs {x y : Wire} (L : Layer i.F x y) (u : ℕ)
    (ht : L.template = (Restore.result i.A i.N i.r i.s u).sweep) (hh : L.height = i.h + i.snd) :
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) = gateSize i ∧
    controlCost L + 4 * (template L.template).format.width =
      2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i := by
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have hd : L.template.scheme.d = 3 := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hL : L.template.scheme.ℓ = label i := by rw [ht]
  have hc : L.template.count = label i := by rw [ht]
  have hbits : L.height + 1 = bits i := by rw [hh]
  constructor
  · simp only [SpanProgram.size_eq, hL, hbits, he, hH, pow_zero, zero_add, gateSize, rank]; rfl
  have width : (template L.template).format.width =
      2 ^ (sites i) * (8 * (sites i + 2) + 2 + 2 ^ i.h * (label i + 24 + label i)) := by
    rw [Template.width]
    change 2 ^ L.template.scheme.m *
      (2 ^ L.template.scheme.d * (L.template.scheme.m + 2) + 2 +
        2 ^ L.template.scheme.h * ((scheme L.template.scheme).ℓ + L.template.count)) = _
    rw [label_width, hm, hd, hH, hL, hc]
    rfl
  unfold controlCost cost
  rw [width, Template.width, SpanProgram.price, SpanPlan.emit_price]
  have form : L.template.scheme.format.width =
      2 ^ L.template.scheme.m * (2 ^ L.template.scheme.d * L.template.scheme.m +
        2 ^ L.template.scheme.h * L.template.scheme.ℓ) := by
    simp [Scheme.format, Fmt.rows]
  rw [form, he, hL, hc, hbits, hm, hH, hd]
  simp only [hostCost, blockCost, rank, zero_add, add_zero, pow_add, pow_zero,
    show 2 ^ 3 = 8 by decide]
  generalize (100 + sites i + 8) ^ 24 = a, (100 + (2 * (i.h + lanes i) + bits i)) ^ 140 = b
  ring

private def outer := 1000 + i.c.W + (i.h + i.snd) + (i.h + i.snd) + bits i + rank i
private def long := outer i + sites i + sites i + i.c.w + i.c.w ^ i.c.power
private def host (j : ℕ) := 2 ^ i.l * (hostCost i + 2 * (long i) ^ j + 2 * (outer i) ^ j)
private def block (j : ℕ) := 2 ^ i.l * (blockCost i + 2 * 2 ^ (lanes i) * (outer i) ^ j)

private theorem certificate : ∃ j, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    layerCost L i.c ≤ 2 ^ i.m * host i j + 2 ^ (i.m + i.h) * block i j + (wd x + wd y) * (2 * (outer i) ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i {x y} L u ht hv hh => ?_⟩
  let w := (template L.template).format.width
  have hm : L.template.scheme.m = sites i := by rw [ht]
  have hH : L.template.scheme.h = i.h := by rw [ht]
  have he : dim L.template.scheme = lanes i := by
    rw [ht]; change 0 + (3 + 2 + (1 + i.A.e)) = _; rw [zero_add]
  have hc := (costs i L u ht hh).2
  have h := hj i.F i.c w (sites i) L.volume (i.h + i.snd) (sites i) L.volume (i.h + i.snd)
    0 (bits i) (rank i)
  simp only [add_zero, pow_zero, mul_one] at h
  unfold layerCost
  rw [he, hm, hH, hh]
  refine (Nat.add_le_add_left h _).trans_eq ?_
  rw [←add_assoc, ←add_assoc, hc]
  change 2 ^ (sites i) * hostCost i + 2 ^ (sites i + i.h) * blockCost i +
    (2 ^ (sites i) + 2 ^ (sites i)) * ((long i) ^ j + 2 ^ (rank i) * (outer i) ^ j) +
      (L.volume + L.volume) * (outer i) ^ j = _
  rw [hv]
  unfold host block sites rank Attachment.volume
  simp only [pow_add]
  ring

open Restore.Measure

private theorem sizes : Fast gateSize ∧ Slow hostCost ∧ Fast blockCost ∧ Fast (fun i => 2 ^ (lanes i)) := by
  have a : Fast bits := small_num fun i => by unfold bits Restore.Measure.outer; omega
  have b : Fast (fun i => 2 ^ (lanes i)) := by
    have hh : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
    exact Poly.exp_add (f := fun _ => 5) (constant 32) hh
  have c : Fast rank := height.add b.of_exp
  have d : Slow sites := hosts.add hardware.slow
  have C := constant
  have L j := (constant j).slow
  refine ⟨(script_size.add height).add (((C 2).mul b).mul (a.add c)), ?_, ?_, b⟩
  · have t := ((L 776).mul d).add (L 1224)
    exact (t.add ((L 8).mul ((((L 100).add d).add (L 8)).pow 24))).add ((L 560).mul a.slow)
  · have t := (((C 285).mul script_size).add (C 289)).add ((C 137).mul height)
    have y := ((C 26).mul b).mul (a.add c)
    have z := ((C 8).mul b).mul (((C 100).add (((C 2).mul c).add a)).pow 140)
    exact ((t.add y).add z).add (((C 840).mul b).mul a)

private theorem bounds (j : ℕ) :
    Slow (fun i => host i j) ∧ Fast (fun i => block i j) ∧ Poly Restore.Measure.outer (fun i => 2 * (outer i) ^ j) := by
  have s : Poly Restore.Measure.outer outer := by
    have t := (Poly.const two 5).mul (Poly.of_le two (fun _ => le_rfl))
    apply t.mono
    intro i
    unfold outer bits rank lanes Restore.Measure.outer Restore.Measure.n Restore.lineBits
    omega
  have sf : Fast outer := s.grow small
  have r : Slow long := by
    have t := (constant 8).slow.mul (Poly.of_le long_two (fun _ => le_rfl))
    apply t.mono
    intro i
    have h := i.small
    have h' := Nat.zero_le (i.c.w ^ i.c.power)
    unfold long outer bits rank lanes sites Restore.Measure.long
    unfold Restore.Measure.outer Restore.Measure.n Restore.lineBits at h
    omega
  have C := constant 2
  have h := sizes
  exact ⟨Restore.Measure.copies.slow.mul ((h.2.1.add (C.slow.mul (r.pow j))).add (C.slow.mul (sf.slow.pow j))),
    Restore.Measure.copies.mul (h.2.2.1.add ((C.mul h.2.2.2).mul (sf.pow j))), (Poly.const two 2).mul (s.pow j)⟩

theorem price : ∃ K, ∀ (i : Restore.Measure) {x y : Wire} (L : Layer i.F x y) (u : ℕ),
    L.template = (Restore.result i.A i.N i.r i.s u).sweep →
    L.volume = Attachment.volume x y (i.m + i.l) → L.height = i.h + i.snd →
    SpanProgram.size L.template.scheme 0 (L.height + 1) (dim L.template.scheme) ≤ i.short ^ K ∧
    layerCost L i.c ≤ 2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd x + wd y) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := sizes.1.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.1.bound
  obtain ⟨o, ho⟩ := (bounds j).2.2.bound
  refine ⟨f + t + s + o, fun i {x y} L u h hv hh => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  rw [(costs i L u h hh).1]
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i L u h hv hh).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (ho i).trans (Nat.pow_le_pow_right (by omega) (by omega))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
open Assembly Coloring Packing Label
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t m ℓ : ℕ} {G : Diagram F a b}
  {f : ∀ v, Device (G.table v) t} (L : Codec G f ℓ) (A : Directory (Device.neighbors G f) m)

abbrev scheme (m h : ℕ) : Scheme F := ⟨m, 3, h, 0, 4, ℓ, L.decode⟩

def guide (p : Location G f) : Device.Guide := fun j =>
  ((f p.1).line p.2 j).bind fun s =>
    (mate G f ⟨p.1, s⟩).map fun k => (A.index p (site G f k), 0, slot G f k)

def records (h : ℕ) : (L.scheme m h).format.obj := fun i =>
  (A.nav i, fun _ => Function.extend A.host
    (fun p => L.label p.1 p.2 (guide A p)) (fun _ => L.blank) i)

def atSite (p : Location G f) (z : B h) : B m × B h × B 0 := (A.host p, z, 0)

theorem pattern_at (p : Location G f) (z : B h) :
    ((L.scheme m h)).pattern (L.records A h) (atSite A p z) = (f p.1).pattern p.2 (guide A p) := by
  exact (congrArg L.decode (A.host.injective.extend_apply
    (fun x => L.label x.1 x.2 (guide A x)) (fun _ => L.blank) p)).trans (L.read ..)

theorem pattern_off {v : ((L.scheme m h)).Vtx} (hv : v.1 ∉ Set.range A.host) :
    ((L.scheme m h)).pattern (L.records A h) v = emptyPattern F := by
  exact (congrArg L.decode (Function.extend_apply'
    (fun x => L.label x.1 x.2 (guide A x)) (fun _ => L.blank) v.1 hv)).trans L.empty

def span (z : B h) (s : Stub G f) := (atSite A (site G f s) z, slot G f s)

theorem width_at (z : B h) (s : Stub G f) :
    ((L.scheme m h)).width (L.records A h) (span A z s) = Label.width G f s := by
  unfold Scheme.width span
  rw [pattern_at]
  exact (f s.1).sizeAt_slot _ s.2 rfl

theorem direction_at (z : B h) (s : Stub G f) :
    ((L.scheme m h)).direction (L.records A h) (span A z s) = side G f s := by
  unfold Scheme.direction span
  rw [pattern_at]
  change ((f s.1).line ((f s.1).site s.2) ((f s.1).slot s.2)).elim false (f s.1).side = _
  rw [((f s.1).line_eq _ _ s.2).mpr ⟨rfl, rfl⟩]; rfl

theorem peer_at (z : B h) (s : Stub G f) :
    ((L.scheme m h)).peer (L.records A h) (span A z s) = (mate G f s).map (span A z) := by
  unfold Scheme.peer
  change ((((L.scheme m h)).pattern (L.records A h) (atSite A (site G f s) z)).peer 0 (slot G f s)).map _ = _
  rw [pattern_at]
  have hg : guide A (site G f s) (slot G f s) =
      (mate G f s).map (fun k => (A.index (site G f s) (site G f k), 0, slot G f k)) := by
    unfold guide site slot
    rw [((f s.1).line_eq _ _ s.2).mpr ⟨rfl, rfl⟩]; rfl
  change (guide A (site G f s) (slot G f s)).map _ = _
  rw [hg]
  cases e : mate G f s with
  | none => rfl
  | some k =>
    have ha := A.nav_link _ _ (mate_props G f e).2.2.2
    exact congrArg (fun i => some ((i, z, (0 : B 0)), slot G f k)) ha

private theorem peer_source {p q : ((L.scheme m h)).Span} (hp : ((L.scheme m h)).peer (L.records A h) p = some q) :
    ∃ (z : B h) (s : Stub G f), span A z s = p := by
  rcases p with ⟨⟨i, z, k⟩, j⟩
  have hk : k = 0 := Fin.eq_zero k
  subst k
  by_cases hv : i ∈ Set.range A.host
  · obtain ⟨v, rfl⟩ := hv
    change ((((L.scheme m h)).pattern (L.records A h) (atSite A v z)).peer 0 j).map _ = _ at hp
    rw [pattern_at] at hp
    change (guide A v j).map _ = _ at hp
    cases e : (f v.1).line v.2 j with
    | none => simp [guide, e] at hp
    | some s =>
      obtain ⟨hv, hj⟩ := ((f v.1).line_eq ..).mp e
      refine ⟨z, ⟨v.1, s⟩, ?_⟩
      simp only [span, site, slot, hv, hj]; rfl
  · unfold Scheme.peer at hp
    rw [pattern_off L A hv] at hp
    cases hp

theorem proper : ((L.scheme m h)).Proper (L.records A h) := by
  intro p q hp
  obtain ⟨z, s, rfl⟩ := L.peer_source A hp
  rw [peer_at] at hp
  cases hm : mate G f s with
  | none => simp [hm] at hp
  | some k =>
    rw [hm] at hp
    obtain rfl := Option.some.inj hp
    obtain ⟨he, hw, hs, _⟩ := mate_props G f hm
    rw [peer_at, he, width_at, width_at, direction_at, direction_at]
    exact ⟨rfl, hw, hs⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
open Assembly Coloring Packing Label Transcript
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t m ℓ n : ℕ} {G : Diagram F a b}
  {f : ∀ v, Device (G.table v) t} (L : Codec G f ℓ) (A : Directory (Device.neighbors G f) m)
  (c : Cell h × Fin (2 ^ t) ≃ Fin n)

def vertex : ((built G f c)).V ↪ ((L.scheme m h)).Vtx where
  toFun v := atSite A (Device.place G f c v).1 (cellIndex h (Device.place G f c v).2)
  inj' _ _ e := (Device.place G f c).injective (Prod.ext (A.host.injective (congrArg Prod.fst e))
    ((cellIndex h).injective (congrArg (fun i => i.2.1) e)))

private theorem occupied (v : ((L.scheme m h)).Vtx) (e : v.1 ∈ Set.range A.host) :
    v ∈ Set.range (L.vertex A c) := by
  obtain ⟨p, hp⟩ := e
  refine ⟨(Device.place G f c).symm (p, (cellIndex h).symm v.2.1), ?_⟩
  exact Prod.ext hp (Prod.ext ((cellIndex h).apply_symm_apply v.2.1) (Fin.eq_zero _).symm)

private theorem pattern_vertex (v : ((built G f c)).V) :
    ((L.scheme m h)).pattern (L.records A h) (L.vertex A c v) =
      (f v.1.2).pattern v.2 (guide A (Device.place G f c v).1) :=
  L.pattern_at A _ _

private theorem size_vertex (v : ((built G f c)).V) (s : B 4) :
    (f v.1.2).sizeAt v.2 s = ((L.scheme m h)).width (L.records A h) (L.vertex A c v, s) := by
  unfold Scheme.width
  rw [pattern_vertex]
  rfl

def pins (v : ((built G f c)).V) : ((built G f c)).Port v ≃ ((L.scheme m h)).LocalPin (L.records A h) (L.vertex A c v) :=
  (Equiv.ofBijective _ ((f v.1.2).bijective v.2)).trans
    (Equiv.sigmaCongrRight fun s => finCongr (L.size_vertex A c v s))

private theorem value_at {T : Table F} (D : Device T t) (v : D.diagram.V) (g : Device.Guide)
    (p : Assembly.Pattern F 3 0 4) (hp : p = D.pattern v g) (x : ∀ s, Fin (p.width 0 s) → Bool)
    (w : ∀ s, D.sizeAt v s = p.width 0 s) :
    p.value 0 x = sample (D.diagram.table v) (fun i =>
      x (D.address v i).1 ((D.address v i).2.cast (w _))) := by subst p; rfl

private theorem idle (p : Assembly.Pattern F 3 0 4) (hp : p = emptyPattern F)
    (v : B 0) (x : ∀ s, Fin (p.width v s) → Bool) : p.value v x = 1 := by subst p; rfl

def seating : ((L.scheme m h)).Seating (L.records A h) (built G f c) where
  vertex := L.vertex A c
  pin := L.pins A c
  cover p := by
    apply L.occupied A c
    by_contra hv
    have hw := Nat.zero_lt_of_lt p.2.isLt
    unfold Scheme.width at hw
    rw [pattern_off L A hv] at hw
    exact Nat.not_lt_zero _ hw
  sample v x := value_at (f v.1.2) _ _ _ (L.pattern_vertex A c v)
    (fun s i => x ⟨s, i⟩) (L.size_vertex A c v)
  vacant v hv x := idle _ (L.pattern_off A (fun he => hv (L.occupied A c v he))) _ _

theorem ends_read (q : ((built G f c)).End) :
    let i := Label.read G f c q
    ((L.seating A c).ends q).1 = span A (cellIndex h i.1) i.2.1 ∧
    ((L.seating A c).ends q).2.val = i.2.2 := by
  obtain ⟨⟨⟨⟨z, v⟩, u⟩, p⟩, rfl⟩ := ((built G f c)).portEquiv.surjective q
  rw [Scheme.Seating.ends_at]
  have he := (BatchDescent.Stack.gathered G c).plugEnd_port
    (fun k => (f k.2).diagram) (z, v) ⟨u, p⟩
  have hr : (lift G f c).symm (((built G f c)).portEquiv ⟨⟨(z, v), u⟩, p⟩) =
      ⟨(z, v), (f v).diagram.portEquiv ⟨u, p⟩⟩ := (lift G f c).symm_apply_eq.mpr he.symm
  unfold Label.read
  rw [hr]
  refine ⟨?_, rfl⟩
  change (atSite A ⟨v, u⟩ (cellIndex h z), _) =
    (atSite A ⟨v, (f v).site ((f v).localBit u p).1⟩ (cellIndex h z), _)
  rw [Device.local_site]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
open Assembly Coloring Packing Label
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h t m ℓ n : ℕ} {G : Diagram F a b}
  {f : ∀ v, Device (G.table v) t} (L : Codec G f ℓ) (A : Directory (Device.neighbors G f) m)
  (c : Cell h × Fin (2 ^ t) ≃ Fin n)

private theorem joins (e : ((built G f c)).E) :
    ((L.scheme m h)).Joins (L.records A h) ((L.seating A c).ends (wireEnd (built G f c) e false)) ((L.seating A c).ends (wireEnd (built G f c) e true)) := by
  obtain ⟨hv, hi⟩ := L.ends_read A c (wireEnd (built G f c) e false)
  obtain ⟨hw, hj⟩ := L.ends_read A c (wireEnd (built G f c) e true)
  refine ⟨?_, ?_⟩
  · rw [hv, hw, peer_at]
    rcases e with ⟨k, e⟩|⟨⟨z, v⟩, e⟩
    · rw [read_edge, read_edge, mate_edge]; rfl
    · rw [read_inner, read_inner, mate_inner]; rfl
  · rw [hi, hj]
    rcases e with ⟨k, e⟩|⟨⟨z, v⟩, e⟩
    · rw [read_edge, read_edge]
    · rw [read_inner, read_inner]

private theorem exposed (i : slots (copies a n) ⊕ slots (copies b n)) :
    ((L.scheme m h)).peer (L.records A h) ((L.seating A c).ends (boundaryEnd (built G f c) i)).1 = none := by
  rw [(L.ends_read A c _).1, read_boundary, peer_at, mate_boundary]
  rfl

def presentation : ((L.scheme m h)).Presentation (L.records A h) (built G f c) where
  toSeating := L.seating A c
  proper := L.proper A
  internal := L.joins A c
  input i := L.exposed A c (.inl i)
  output i := L.exposed A c (.inr i)

theorem directed : (L.presentation A c).Directed := by
  intro e
  change ((L.scheme m h)).direction (L.records A h) ((L.seating A c).ends e).1 = _
  rw [(L.ends_read A c e).1, direction_at]
  obtain ⟨⟨⟨z, v⟩, q⟩, rfl⟩ := (lift G f c).surjective e
  unfold Label.read
  rw [Equiv.symm_apply_apply]
  exact ((f v).side_codec q).trans (by cases q <;> rfl)

abbrev template (m h : ℕ) : Template F where
  scheme := L.scheme m h
  count := 0
  load _ := 4 * (2 : ℝ) ^ t
  park _ := 0
  past _ := 0
  order := Equiv.refl _

def entry (h : ℕ) : (L.template m h).format.obj :=
  (L.records A h, fun i => ((decide (i ∈ Set.range A.host), false),
    fun j => (A.flags i j, A.flags i j), fun _ => 0))

def presents : (L.template m h).Presents (L.entry A h) (Device.board G f c) where
  pres := L.presentation A c
  host := A.host
  vertex _ := rfl
  directed := L.directed A c
  live _ := decide_eq_true_iff
  closed := A.closed
  reciprocal := A.reciprocal
  edge := A.marks
  core := A.marks
  load v i := by
    change 4 * (2 : ℝ) ^ t = push (Device.place G f c) (fun _ => 4 * (2 : ℝ) ^ t) (v, i)
    unfold push
    simp only [← (Device.place G f c).eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack.Codec
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {a b : Wire}

theorem start (G : Diagram F a b) {M u D t h : ℕ} {L : Finset (Table F)} {θ : ℝ}
    (admits : G.Admits u ↑L) (size : G.cost ≤ M) (ht : 0 < t) (hu : u ≤ 2 ^ t)
    (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    let d := 2 ^ t * 2 ^ h
    ∃ (P : Layer F (copies a d) (copies b d)) (i : P.State) (z : F),
      (fun x y => z * (P.graph i).eval x y) = power G.eval d ∧
      P.Ready D (2 ^ t) (256 * (M : ℝ) * d * (t + 1)) θ ∧ P.Loopless ∧
      P.template.scheme.m = Nat.clog 2 (16 * M * (t + 1)) ∧
      P.template.scheme.h = h ∧ P.template.scheme.d = 3 ∧
      P.template.scheme.e = 4 ∧ P.template.scheme.ℓ =
        Nat.clog 2 (1 + (L.card + 16 * Fintype.card F ^ 8) * 4 * (1 + 2 ^ t) * (t + 1) * Nat.card Device.Guide) ∧
      P.template.count = 0 ∧
      P.volume = 2 ^ P.template.scheme.m + d * (wd a + wd b) ∧ P.height = h + t + 2 := by
  let d := 2 ^ t * 2 ^ h
  let H := G.normalized.canonical
  let m := Nat.clog 2 (16 * M * (t + 1))
  obtain ⟨he, hs, ha, _, hl⟩ := G.canonical_normalized admits
  have hwidth (v : H.V) : H.arity v ≤ 2 ^ t :=
    (ha v).trans (max_le (Nat.le_self_pow ht.ne' 2) hu)
  obtain ⟨f, ⟨codec⟩⟩ := codec H ht hwidth hl
  have hcard : Fintype.card (Location H f) ≤ 16 * M * (t + 1) := by
    refine (Device.location_bound H f).trans (Nat.mul_le_mul_right _ ?_)
    change 4 * G.normalized.canonical.cost ≤ _
    omega
  obtain ⟨dir⟩ := directory (Device.neighbors H f) m (Device.sym_neighbors H f)
    (fun v => (Device.neighbors_bound H f v).trans (by decide))
    (hcard.trans (Nat.le_pow_clog (by decide) _))
  let c : Cell h × Fin (2 ^ t) ≃ Fin d := Fintype.equivOfCardEq (by simp [d, Cell, mul_comm])
  let p := codec.presents dir c
  have height (v : (built H f c).V) : (built H f c).arity v ≤ 2 ^ (t + 2) := by
    change (f v.1.2).diagram.arity v.2 ≤ _
    simpa [pow_add, mul_comm] using (f v.1.2).arity v.2
  let B := p.singleton height
  refine ⟨B, PUnit.unit, Fmt.weight (codec.template m h).scheme.scalar (codec.entry dir h).1,
    ?_, ?_, fun _ => Device.built_loopless H f c, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · funext x y
    refine (p.pres.sweep_eval x y).symm.trans ?_
    change (built H f c).eval x y = _
    rw [Device.exact_value, he]
  · refine ⟨rfl, fun _ => (built H f c).sweep_neutral, fun _ => ?_⟩
    have hseat : (Device.board H f c).seats ≤ 16 * M * (t + 1) * 2 ^ h := Nat.mul_le_mul_right _ hcard
    have budget : 16 * (2 : ℝ) ^ t * (Device.board H f c).seats ≤ 256 * (M : ℝ) * d * (t + 1) := calc
      _ ≤ 16 * (2 : ℝ) ^ t * (16 * M * (t + 1) * 2 ^ h : ℕ) := by gcongr
      _ = _ := by unfold d; push_cast; ring
    exact (Device.ready H f c hD hθ).relax le_rfl budget le_rfl
  · change 2 ^ m + wd (copies a d) + wd (copies b d) = 2 ^ m + d * (wd a + wd b)
    rw [wd_copies, wd_copies, mul_add, add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack

variable {F : Type} [Field F] {x y : Wire} {d : ℕ}

theorem start_cost (P : Layer F (copies x d) (copies y d))
    {H B : ℕ} (hosts : 2 ^ P.template.scheme.m ≤ H) (blocks : P.template.scheme.h = B)
    (degree : P.template.scheme.d = 3) (empty : P.template.count = 0)
    (volume : P.volume = 2 ^ P.template.scheme.m + d * (wd x + wd y)) :
    140 * (P.snapshot.port.width + d * (wd x + wd y)) + 1 ≤
      140 * (H * (8 * (P.template.scheme.m + 2) + 2) +
        H * 2 ^ B * (P.template.scheme.ℓ + 2 * (P.height + 1)) +
        (2 * (P.height + 1) + 1) * (d * (wd x + wd y))) + 1 := by
  let e := d * (wd x + wd y)
  have fmt : P.template.format.width ≤
      H * (8 * (P.template.scheme.m + 2) + 2) + H * 2 ^ B * P.template.scheme.ℓ := by
    rw [P.template.width, degree, blocks, empty, add_zero]
    norm_num
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hosts)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hosts))
  have bits : P.volume ≤ H * 2 ^ B + e := by
    rw [volume]
    exact Nat.add_le_add_right (hosts.trans
      (Nat.le_mul_of_pos_right _ (by positivity))) e
  have hw := P.width.trans (Nat.add_le_add fmt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 bits)))
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw e)) _ |>.trans_eq ?_
  congr 1
  ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack

private theorem sum_pow_bound {x y i j : ℕ} (hx : x ≤ 2 ^ i) (hy : y ≤ 2 ^ j) :
    x + y ≤ 2 ^ (i + j + 1) := by
  have hi : (2 : ℕ) ^ i ≤ 2 ^ (i + j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj : (2 : ℕ) ^ j ≤ 2 ^ (i + j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

private theorem mul_pow_bound {x y i j : ℕ} (hx : x ≤ 2 ^ i) (hy : y ≤ 2 ^ j) :
    x * y ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul hx hy).trans_eq (pow_add 2 i j).symm

theorem label_bits {L f g t E B : ℕ} (hL : L ≤ 2 ^ B) (hf : f ≤ 2 ^ E) :
    Nat.clog 2 (1 + (L + 16 * f ^ 8) * 4 * (1 + 2 ^ t) * (t + 1) * g) ≤
      B + 8 * E + 2 * t + Nat.clog 2 g + 10 := by
  have h8 : f ^ 8 ≤ 2 ^ (E * 8) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hf _
  have h16 : 16 * f ^ 8 ≤ 2 ^ (4 + E * 8) :=
    mul_pow_bound (by decide : 16 ≤ 2 ^ 4) h8
  have hleft := sum_pow_bound hL h16
  have hpow := sum_pow_bound (show 1 ≤ (2 : ℕ) ^ 0 by decide) (le_refl ((2 : ℕ) ^ t))
  have ht : t + 1 ≤ (2 : ℕ) ^ (t + 1) := Nat.lt_two_pow_self.le
  have hg := Nat.le_pow_clog (by decide : 1 < 2) g
  have hprod := mul_pow_bound (mul_pow_bound
    (mul_pow_bound (mul_pow_bound hleft (by decide : 4 ≤ 2 ^ 2)) hpow) ht) hg
  apply Nat.clog_le_of_le_pow
  simpa only [show 0 + (B + (4 + E * 8) + 1 + 2 + (0 + t + 1) + (t + 1) + Nat.clog 2 g) + 1 =
    B + 8 * E + 2 * t + Nat.clog 2 g + 10 by omega] using
    sum_pow_bound (show 1 ≤ (2 : ℕ) ^ 0 by decide) hprod

theorem host_bits {m n t : ℕ} (hm : m ≤ n ^ 2) :
    Nat.clog 2 (16 * m * (t + 1)) ≤ 2 * Nat.clog 2 n + t + 5 := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  have h2 : m ≤ 2 ^ (Nat.clog 2 n * 2) := by
    rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left hn _)
  have ht : t + 1 ≤ (2 : ℕ) ^ (t + 1) := Nat.lt_two_pow_self.le
  apply Nat.clog_le_of_le_pow
  rw [show 2 * Nat.clog 2 n + t + 5 = 4 + Nat.clog 2 n * 2 + (t + 1) by omega]
  exact mul_pow_bound (mul_pow_bound (by decide : 16 ≤ 2 ^ 4) h2) ht

theorem padded_hosts {m t : ℕ} (hm : 0 < m) :
    2 ^ (Nat.clog 2 (16 * m * (t + 1))) ≤ 32 * m * (t + 1) :=
  (Transcript.pow_clog_le_twice (by positivity)).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) {F : Type} [Field F] {x y : Wire}

structure Current (s : Plan) (n m i E : ℕ) (Q : Layer F x y) : Prop where
  ready : Q.Ready s.D (v.width i) (v.budget m i) s.floor
  loopless : Q.Loopless
  address : Nat.clog 2 n ≤ Q.template.scheme.m
  blocks : Q.template.scheme.h + p.steps * i * v.group = v.blocks
  seats : 2 ^ (Q.template.scheme.m + Q.template.scheme.h) ≤ p.overhead ^ i * v.allocation m
  ports : Q.template.scheme.e ≤ 5
  degree : Q.template.scheme.d = 3
  volume : Q.volume = 2 ^ Q.template.scheme.m + wd x + wd y
  height : Q.height ≤ v.span + s.d + s.p
  labels : Q.template.scheme.ℓ + Q.template.count ≤ E ^ i * v.box E

variable {v} {s : Plan} {n m i E : ℕ} {Q : Layer F x y}

theorem initial {Q : Layer F (copies x v.batch) (copies y v.batch)}
    (positive : 0 < m) (hm : n ≤ m)
    (ready : Q.Ready s.D (2 ^ v.stack) (256 * (m : ℝ) * v.batch * (v.stack + 1)) s.floor)
    (loopless : Q.Loopless) (addr : Q.template.scheme.m = Nat.clog 2 (16 * m * (v.stack + 1)))
    (blk : Q.template.scheme.h = v.blocks) (deg : Q.template.scheme.d = 3)
    (port : Q.template.scheme.e = 4) (bits : Q.template.scheme.ℓ ≤ v.box E)
    (ct : Q.template.count = 0) (vol : Q.volume = 2 ^ Q.template.scheme.m + v.batch * (wd x + wd y))
    (ht : Q.height = v.blocks + v.stack + 2) : v.Current s n m 0 E Q where
  ready := by simpa only [budget_zero, width_eq, mul_zero, add_zero] using ready
  loopless := loopless
  address := by
    rw [addr]
    exact Nat.clog_mono_right _ (hm.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
      (Nat.le_mul_of_pos_right _ (by omega))))
  blocks := by simp only [blk, mul_zero, zero_mul, add_zero]
  seats := by
    rw [addr, blk, pow_add, pow_zero, one_mul]
    exact Nat.mul_le_mul_right _ (Stack.padded_hosts positive)
  ports := by omega
  degree := deg
  volume := by rw [vol, wd_copies, wd_copies, mul_add, add_assoc]
  height := by rw [ht]; unfold span; omega
  labels := by simpa only [ct, add_zero, pow_zero, one_mul] using bits

namespace Current
variable (h : v.Current s n m i E Q)
include h

theorem left (hi : i ≤ v.j) :
    Q.template.scheme.h = v.remaining + p.steps * (v.j - i) * v.group := by
  apply Nat.add_right_cancel (m := p.steps * i * v.group)
  rw [h.blocks, Levels.blocks, add_assoc, ← add_mul, ← mul_add, Nat.sub_add_cancel hi]

theorem enough (hi : i < v.j) : p.steps * v.group ≤ Q.template.scheme.h := by
  rw [h.left hi.le]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))).trans (Nat.le_add_left ..)

theorem bits (hi : i ≤ v.j) : Q.template.scheme.ℓ + Q.template.count ≤ v.box (E + E) := by
  rw [v.box_add]
  refine h.labels.trans (Nat.mul_le_mul_right _ ?_)
  unfold box
  rw [pow_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

end Current
end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) {F : Type} [Field F] {x y : Wire}

structure Passage (Q : Layer F x y) (D : Template F) (J : ℕ) : Prop where
  height : D.scheme.h + v.group = Q.template.scheme.h
  lower : Q.template.scheme.m ≤ D.scheme.m
  upper : D.scheme.m ≤ Q.template.scheme.m + v.group + J

variable {v} {s : Plan} {n m i E J : ℕ} {Q : Layer F x y} {D : Template F}
  (cur : v.Current s n m i E Q)

include cur in
theorem Current.expand {w c : ℕ} (hc : c * 2 ^ J ≤ p.overhead)
    (hw : w ≤ Q.template.scheme.m + Q.template.scheme.h + J) :
    c * 2 ^ w ≤ p.overhead ^ (i + 1) * v.allocation m := calc
  _ ≤ c * 2 ^ (Q.template.scheme.m + Q.template.scheme.h + J) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw)
  _ = (c * 2 ^ J) * 2 ^ (Q.template.scheme.m + Q.template.scheme.h) := by rw [pow_add]; ring
  _ ≤ p.overhead * (p.overhead ^ i * v.allocation m) := Nat.mul_le_mul hc cur.seats
  _ = _ := by rw [pow_succ]; ring

include cur in
theorem Current.height_le : Q.template.scheme.h ≤ v.blocks := by have := cur.blocks; omega

include cur in
theorem Current.long {C B : ℕ} (fit : v.Fits n B C) (hi : i ≤ v.j) (hm : m ≤ n ^ 2) :
    Q.template.scheme.m + Q.template.scheme.h ≤ 4 * Nat.clog 2 n := by
  apply fit.address hm hi
  exact cur.seats.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by have := p.overhead_large; omega) (Nat.le_succ _)))

include cur in
theorem Current.slack (hi : i ≤ v.j) {k : ℕ} (hk : k ≤ p.overhead) :
    (k : ℝ) * (v.width i : ℝ) * (2 ^ (Q.template.scheme.m + Q.template.scheme.h) : ℕ) ≤ v.budget m i * (2 : ℝ) ^ v.group := by
  have h := Levels.slack hi (cur.expand (J := 0) (by simpa using hk) le_rfl)
  simpa only [Nat.cast_mul, mul_right_comm, add_zero] using h

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M n m B C E T₀ : ℕ} {v : Levels p M}
  {a b ξ : ℝ} {s : Plan} {F : Type} [Field F] [Fintype F] {x y : Wire}

private theorem dictionary_le_box (fit : v.Fits n B C) :
    Shaving.dictionary n ≤ 2 ^ (v.box 2) := by
  have hcl : Nat.clog 2 (Nat.clog 2 n) ≤ v.height := Nat.clog_le_of_le_pow fit.height
  have hx : v.height ≤ v.span := Nat.le_add_left ..
  have hy : v.span ≤ (2 : ℕ) ^ v.j :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < B + 4)).trans fit.span
  have h := Nat.pow_le_pow_left ((hcl.trans hx).trans hy) 2
  rw [← pow_mul] at h
  apply Nat.pow_le_pow_right (by decide)
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

omit [Field F] in
theorem startup_labels_of_box (fit : v.Fits n B C)
    {L : ℕ} (labels : L ≤ 2 ^ (v.box 2))
    (hF : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (allow : 15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide) ≤ E) :
    Nat.clog 2 (1 + (L + 16 * Fintype.card F ^ 8) * 4 * (1 + 2 ^ v.stack) * (v.stack + 1)*
      Nat.card Stack.Device.Guide) ≤ v.box E := by
  have hcard : Fintype.card F ≤ 2 ^ (B * v.height) := by
    rw [mul_comm, pow_mul]
    exact hF.trans (Nat.pow_le_pow_left fit.height _)
  let g := Nat.clog 2 (Nat.card Stack.Device.Guide)
  let D := 13 + 8 * B + g
  have hspan : v.span ≤ v.box 2 :=
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < B + 4)).trans fit.span).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : v.stack ≤ v.box 2 := (show v.stack ≤ v.span by unfold Levels.span; omega).trans hspan
  have hh : v.height ≤ v.box 2 := (Nat.le_add_left ..).trans hspan
  have hb : 0 < v.box 2 := Nat.two_pow_pos _
  have hbound : v.box 2 + 8 * (B * v.height) + 2 * v.stack + g + 10 ≤ D * v.box 2 := by
    have := Nat.mul_le_mul_left (8 * B) hh
    have := Nat.le_mul_of_pos_right (g + 10) hb
    unfold D
    simp only [add_mul, mul_assoc] at *
    omega
  have he : D + 2 ≤ E := by unfold D g; omega
  exact (Stack.label_bits labels hcard).trans (hbound.trans
    ((Nat.mul_le_mul_right _ (v.le_box D)).trans
      ((v.box_add D 2).symm.le.trans (v.box_mono he))))

theorem startup_labels {F : Type} [Field F] [Fintype F] (fit : v.Fits n B C)
    {L : ℕ} (labels : L ≤ Shaving.dictionary n)
    (hF : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (allow : 15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide) ≤ E) :
    Nat.clog 2 (1 + (L + 16 * Fintype.card F ^ 8) * 4 * (1 + 2 ^ v.stack) * (v.stack + 1)*
      Nat.card Stack.Device.Guide) ≤ v.box E :=
  startup_labels_of_box fit (labels.trans (dictionary_le_box fit)) hF allow

theorem starting_layer_of_box (ok : v.Suits n T₀ a b ξ) (fit : v.Fits n B C)
    (hb : 0 < b) (hm : n ≤ m) (hD : 8 ≤ s.D) (hθ : s.floor ≤ 4)
    (hF : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (allow : 15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide) ≤ E)
    (G : Diagram F x y) {u : ℕ} {L : Finset (Table F)}
    (hints : G.Admits u L) (size : G.cost ≤ m) (labels : L.card ≤ 2 ^ (v.box 2))
    (arity : (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b) :
    ∃ (P : Layer F (copies x v.batch) (copies y v.batch)) (i : P.State) (z : F),
      (fun f g => z * (P.graph i).eval f g) = power G.eval v.batch ∧
        v.Current s n m 0 E P ∧ P.template.count = 0 := by
  have hh : 1 < (Nat.clog 2 n : ℝ) := ok.2.1
  have ht' : (Nat.clog 2 n : ℝ) ^ b ≤ (2 : ℝ) ^ v.stack := ok.2.2.2.2.1
  have hpos : 0 < v.stack := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz, pow_zero] at ht'
    exact (Real.one_lt_rpow hh hb).not_ge ht'
  have hn : 0 < n := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    norm_num [hz] at hh
  have hu : u ≤ 2 ^ v.stack := by exact_mod_cast arity.trans ht'
  obtain ⟨P, i, z, exactPower, ready, loopless, addr, blk, deg, port, l, ct, vol, ht⟩ :=
    Stack.start G hints size hpos hu hD hθ
  have bits : P.template.scheme.ℓ ≤ v.box E := l.le.trans (startup_labels_of_box fit labels hF allow)
  exact ⟨P, i, z, exactPower, initial (hn.trans_le hm) hm ready loopless addr blk deg port bits ct vol ht, ct⟩

theorem starting_layer (ok : v.Suits n T₀ a b ξ) (fit : v.Fits n B C)
    (hb : 0 < b) (hm : n ≤ m) (hD : 8 ≤ s.D) (hθ : s.floor ≤ 4)
    (hF : Fintype.card F ≤ (Nat.clog 2 n) ^ B)
    (allow : 15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide) ≤ E)
    (G : Diagram F x y) {u : ℕ} {L : Finset (Table F)}
    (hints : G.Admits u L) (size : G.cost ≤ m) (labels : L.card ≤ Shaving.dictionary n)
    (arity : (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b) :
    ∃ (P : Layer F (copies x v.batch) (copies y v.batch)) (i : P.State) (z : F),
      (fun f g => z * (P.graph i).eval f g) = power G.eval v.batch ∧
        v.Current s n m 0 E P ∧ P.template.count = 0 :=
  starting_layer_of_box ok fit hb hm hD hθ hF allow G hints size (labels.trans (dictionary_le_box fit)) arity

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M n m B C E q : ℕ} {v : Levels p M}
  {s : Plan} {F : Type} [Field F] {x y : Wire}
  {P : Layer F (copies x v.batch) (copies y v.batch)}

theorem Current.init_budget (cur : v.Current s n m 0 E P)
    (fit : v.Fits n B C) (empty : P.template.count = 0)
    (upper : m ≤ n ^ 2) (reserve : 1 ≤ M)
    (hmeta : E ≤ q * p.groupRate) (hE : 1 ≤ E)
    (const : s.d + s.p + 1 ≤ 2 ^ v.j) {J : ℝ} (hJ : 0 ≤ J)
    (hh : 1 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n))
    (height : (P.height : ℝ) + 1 ≤ J * (Real.log (Nat.clog 2 n)) ^ 2) :
    let h : ℝ := Nat.clog 2 n
    ((140 * (P.snapshot.port.width + v.batch * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤
      (10000 + 280 * J + 140) * (Real.log h) ^ 2 * v.expense h m (wd x + wd y) q := by
  let h : ℝ := Nat.clog 2 n
  let W := (10000 + 280 * J + 140) * (Real.log h) ^ 2
  let addr := P.template.scheme.m
  let nb := P.template.scheme.h
  let e := wd x + wd y
  let long := 140 * (8 * (addr + 2) + 2) + 1
  let short := 140 * (P.template.scheme.ℓ + 2 * (P.height + 1))
  let ext := 140 * (2 * (P.height + 1) + 1)
  have hm₀ : 2 ^ (addr + nb) ≤ v.allocation m := by
    simpa only [pow_zero, one_mul] using cur.seats
  have hbase : 1 ≤ p.overhead := (by decide : 1 ≤ 2).trans p.overhead_large
  have hm₁ : 2 ^ addr ≤ p.overhead ^ (0 + 1) * v.allocation m :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)).trans
      (hm₀.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hm₂ : addr ≤ 4 * Nat.clog 2 n := fit.address upper (Nat.zero_le _) hm₁
  have hr : v.remaining ≤ nb := by
    dsimp only [nb]
    rw [cur.left (Nat.zero_le _)]
    exact Nat.le_add_right ..
  have seats : 2 ^ (addr + nb) ≤ p.overhead ^ v.j * v.allocation m :=
    hm₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hhi : P.volume = 2 ^ addr + v.batch * e := by
    simpa only [addr, e, wd_copies, Nat.mul_add, Nat.add_assoc] using cur.volume
  have actual := Stack.start_cost P (H:=2 ^ addr) (B:=nb) le_rfl rfl cur.degree empty hhi
  have pay : 140 * (P.snapshot.port.width + v.batch * e) + 1 ≤
      2 ^ addr * long + 2 ^ (addr + nb) * short + v.batch * e * ext := calc
    _ ≤ 140 * (2 ^ addr * (8 * (addr + 2) + 2) + 2 ^ addr * 2 ^ nb * (P.template.scheme.ℓ + 2 * (P.height + 1)) +
          (2 * (P.height + 1) + 1) * (v.batch * e)) + 1 := actual
    _ ≤ 140 * (2 ^ addr * (8 * (addr + 2) + 2) + 2 ^ addr * 2 ^ nb * (P.template.scheme.ℓ + 2 * (P.height + 1)) +
          (2 * (P.height + 1) + 1) * (v.batch * e)) + 2 ^ addr := by gcongr; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    _ = _ := by rw [pow_add]; unfold long short ext; ring
  have hlog : 0 ≤ Real.log h := zero_le_one.trans hl
  have hlog₂ : 1 ≤ (Real.log h) ^ 2 := one_le_pow₀ hl
  have wbig : 10000 ≤ W := by
    unfold W
    exact le_trans (show (10000 : ℝ) ≤ 10000 + 280 * J + 140 by linarith)
      (le_mul_of_one_le_right (by positivity) hlog₂)
  have hl₁ : (long : ℝ) ≤ W * h ^ M := calc
    _ ≤ 10000 * h := by
      have hraddr : (addr : ℝ) ≤ 4 * h := by unfold h; exact_mod_cast hm₂
      unfold long; push_cast
      linarith only [hraddr, hh]
    _ ≤ W * h ^ M := mul_le_mul wbig
      (by simpa only [pow_one] using (pow_le_pow_right₀ hh reserve)) (by positivity) (by positivity)
  have hspan : v.span ≤ 2 ^ v.j := (Nat.le_mul_of_pos_left _ (by omega : 0 < B + 4)).trans fit.span
  have hbox₁ : 2 ^ v.j ≤ v.box 1 := by
    unfold Levels.box
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbox : 2 ^ v.j ≤ v.box E := hbox₁.trans (v.box_mono hE)
  have ht : P.height + 1 ≤ 2 * v.box E := by
    have h₁ := cur.height
    have h₂ := hspan.trans hbox
    have h₃ := const.trans hbox
    omega
  have hlen : P.template.scheme.ℓ ≤ v.box E := by
    simpa only [empty, add_zero, pow_zero, one_mul] using cur.labels
  have hs₁ : short ≤ 700 * 2 ^ (q * v.group) := calc
    _ ≤ 700 * v.box E := by
      unfold short
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (v.box_le_group_power hmeta)
  have hs₂ : (short : ℝ) ≤ W * (2 : ℝ) ^ (q * v.group) := calc
    _ ≤ 700 * (2 : ℝ) ^ (q * v.group) := by exact_mod_cast hs₁
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (by norm_num) wbig) (by positivity)
  have he₁ : (ext : ℝ) ≤ W := by
    unfold ext W
    push_cast
    nlinarith only [height, hlog₂]
  exact v.phase_expense (by linarith) (by linarith : 0 ≤ W) hr seats pay hl₁ hs₂ he₁

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig

open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] {m h : ℕ} (T : Routes F m) (s : Rig T.params)
    (σ : Equiv.Perm (B h))

abbrev arena :=
  letI := T.action h σ
  T.params.balls (Site h)

abbrev Path :=
  letI := T.action h σ
  s.clock.path (Site h)

abbrev requests (u : Path T s σ) : (arena T σ).Edge → ℕ :=
  letI := T.action h σ
  s.widthAt u

abbrev choose (u : Path T s σ) : Site h → B s.clock.bits :=
  letI := T.action h σ
  s.clock.selector u

abbrev place (u : Path T s σ) : Protocol.End (requests T s σ u) ↪ Port h s.p :=
  letI := T.action h σ
  s.endpoints u

abbrev src (e : (arena T σ).Edge) := (arena T σ).name e.1 e.2.val.1
abbrev dst (e : (arena T σ).Edge) := (arena T σ).name e.1 e.2.val.2

abbrev initial := Protocol.Demand F σ s.clock.width
abbrev result (u : Path T s σ) := Protocol.Links F (src T σ) (dst T σ) (requests T s σ u)

theorem target_at (i : Site h) :
    (arena T σ).name i ((arena T σ).shape i).dst = inflate h σ i := by
  let _ := T.action h σ
  change (market _ _ _ _ _).name i ((market _ _ _ _ _).shape i).dst = _
  rw [market_dst, inv_inv]
  exact T.target_action h σ i

def execute {G J I : Type} [Group G] {U : J → Subgroup G} {g : G}
    {a : Parameters F U g} (s : Rig a) [Fintype I] [Nonempty I] [MulAction G I] :
    let b := a.balls I
    (Protocol.Board.orders (Protocol.request b a.table)
      (Stock.copies (b.payload a.table) s.clock.width)).Expansion
      (fun u : s.clock.path I => Protocol.Board.orders (Protocol.edge F b) (s.widthAt u)) :=
  Protocol.program (a.balls I) a.offers
    (marketPorts (I := I) a.core a.radius a.unit g a.reach s.w s.hw)
    s.clock.height a.nz s.clock.room s.clock.μ a.path s.clock.width
    (a.ready I) a.local_supply (s.clock.runs I)

private def transfer {G J : Type} [Group G] {U : J → Subgroup G} {g : G}
    {a : Parameters F U g} (s : Rig a) [MulAction G (Site h)]
    (hc : ∀ i : Site h, (a.balls (Site h)).name i ((a.balls (Site h)).shape i).dst = inflate h σ i) :
    (Protocol.Demand F σ s.clock.width).Expansion
      (fun u : s.clock.path (Site h) =>
        Protocol.Board.orders (Protocol.edge F (a.balls (Site h))) (s.widthAt u)) :=
  (s.execute (I := Site h)).rename
    (Protocol.demandRename (a.balls (Site h)) a.table σ s.clock.width hc) (fun _ => .refl _)

def operator : (initial T s σ).Expansion (result T s σ) := by
  let _ := T.action h σ
  exact transfer σ s (target_at T σ)

def side (i : Site h) (x : (initial T s σ).localPort i) : Fin s.clock.width ⊕ Fin s.clock.width :=
  if (x.val.2 : Bool) = true then .inr x.val.1.2 else .inl x.val.1.2

def channel (u : Path T s σ) (i : Site h) (x : (result T s σ u).localPort i) : B s.p :=
  (place T s σ u x.val).2

structure Example where
  h : ℕ
  σ : Equiv.Perm (B h)
  u : Path T s σ
  i : Site h

def sample (t : Example T s) : Profile F s.p s.clock.width :=
  ((operator T s t.σ).kernel t.u t.i).pull (side T s t.σ t.i) (channel T s t.σ t.u t.i)

def observed (t : Example T s) : s.clock.Input :=
  ⟨@Root.mk _ _ _ (T.action t.h t.σ) t.i, choose T s t.σ t.u⟩

def Compatible : Prop :=
  ∃ E : Finset (controllers F T.embed), ∀ x y : Example T s,
    let u := observed T s x
    let v := observed T s y
    Root.Agree E u.toRoot v.toRoot →
    (∀ i ∈ E, u.mark (u.label i) = v.mark (v.label i)) → sample T s x = sample T s y

end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig

open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m) (s : Rig T.params)

abbrev active (x : s.clock.Input) (j : B s.p) :=
  (s.bank.program T.params.unit _ T.params.reach s.count x j).1

def masked (v : Example T s) : Profile F s.p s.clock.width :=
  (sample T s v).mask (s.clock.guard s.w (observed T s v)) (active T s (observed T s v))

structure Palette where
  l : ℕ
  key : s.clock.Input → B l
  local_key : Decor.Local key
  table : B l → Profile F s.p s.clock.width
  fast : ∀ i, Protocol.Frame.Fast (table i)
  agrees : ∀ v, table (key (observed T s v)) = masked T s v
  valid : ∀ x z a c, table (key x) z a c ≠ 0 →
    s.clock.guard s.w x = true ∧ ∀ j, active T s x j ≠ true → ∀ i, c j i = false

private abbrev Pattern (E : Finset (controllers F T.embed)) :=
  ((↥E → ↥E → Bool) × (↥E → B s.clock.bits)) × Bool × (B s.p → Bool)

private def pattern (E : Finset (controllers F T.embed)) (x : s.clock.Input) : Pattern T s E :=
  ((fun i j => x.see i j, fun i => x.mark (x.label i)), s.clock.guard s.w x, active T s x)

private theorem pattern_local (E : Finset (controllers F T.embed)) :
    Decor.Local (pattern T s E) := by
  have ho : Decor.Local (fun x : s.clock.Input => (pattern T s E x).1) :=
    ⟨E, fun _ _ hh hm => Prod.ext (funext fun i => funext fun j => hh _ i.property _ j.property)
      (funext fun i => hm _ i.property)⟩
  have he := s.bank.program_local T.params.unit _ T.params.reach s.count
    (s.clock.count_local s.w s.j₀)
  exact ho.pair ((s.clock.guard_local s.w).pair (he.map (fun v j => (v j).1)))

theorem palette (he : Compatible T s) : Nonempty (Palette T s) := by
  obtain ⟨E, hE⟩ := he
  let code := Coloring.encode (Pattern T s E)
  let k := code ∘ pattern T s E
  have same (x y : Example T s) (eq : k (observed T s x) = k (observed T s y)) :
      masked T s x = masked T s y := by
    have e := code.injective eq
    have hs := hE x y
      (fun i hi j hj => congrArg (fun z => z.1.1 ⟨i, hi⟩ ⟨j, hj⟩) e)
      (fun i hi => congrArg (fun z => z.1.2 ⟨i, hi⟩) e)
    exact congrArg₂ (fun (f : Profile F s.p s.clock.width) v => f.mask v.1 v.2)
      hs (congrArg Prod.snd e)
  let off : Profile F s.p s.clock.width := Protocol.Frame.diagonal (fun _ _ => 0)
  let f i := if h : ∃ v, k (observed T s v) = i then masked T s h.choose else off
  refine ⟨⟨_, k, (pattern_local T s E).map code, f, ?_, ?_, ?_⟩⟩
  · intro i
    dsimp only [f]
    split
    · rename_i hh
      apply Profile.mask_fast
      exact ((operator T s hh.choose.σ).fast _ _).pull _ _
    · exact Protocol.Frame.fast_diagonal _
  · intro v
    have hv : ∃ u, k (observed T s u) = k (observed T s v) := ⟨v, rfl⟩
    simp only [f, dite_eq_left hv]
    exact same _ _ hv.choose_spec
  · intro x z a c hn
    dsimp only [f] at hn
    split at hn
    · rename_i hv
      have eq := congrArg Prod.snd (code.injective hv.choose_spec)
      obtain ⟨hg, ha⟩ := Prod.mk.inj eq
      unfold masked Profile.mask at hn
      rw [hg, ha] at hn
      by_contra hh
      exact hn (ite_eq_right hh)
    · simp [off, Protocol.Frame.diagonal] at hn

end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig
open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] {m h : ℕ} (T : Routes F m) (s : Rig T.params)
    (P : Palette T s)

abbrev Selectors (h : ℕ) := Format.vec (h + 1) (.addr s.clock.bits)
abbrev Commands (h : ℕ) := Controls h s.p (.addr P.l)

def atSite (σ : Equiv.Perm (B h)) (z : (Selectors T s h).obj) (i : Site h) : s.clock.Input :=
  ⟨@Root.mk _ _ _ (T.action h σ) i, z⟩

structure Engine (h : ℕ) where
  f : ((Perm h).pair (Selectors T s h)).obj → (Commands T s P h).obj
  group : Port h s.p → ℕ
  resolves : ∀ σ : Equiv.Perm (B h), ∀ z i, f (σ, z) i =
    Decor.resolve (s.program P.key (atSite T s σ z i))
      (fun j => (T.action h σ).smul (s.bank.hop j) i)
  groups : ∀ σ x y i j, s.bank.generator T.params.unit i = s.bank.generator T.params.unit j →
    (T.action h σ).smul (s.bank.generator T.params.unit i).val x = y →
    group (x, i) = group (y, j)

namespace Engine

variable {T s P} (H : Engine T s P h) (σ : Equiv.Perm (B h))

abbrev system (z : ℕ) : NetworkModel F h s.p s.clock.width (2 ^ z) where
  selector := Selectors T s h
  config := .addr P.l
  group := H.group
  dispatch := H.f
  kernel i := (P.table i).apply z

theorem key (z : (Selectors T s h).obj) (i : Site h) :
    (H.f (σ, z) i).1 = P.key (atSite T s σ z i) := by rw [H.resolves]; rfl

theorem orders (z : (Selectors T s h).obj) :
    letI := T.action h σ
    commands (H.f (σ, z)) = s.bank.orders T.params.unit _ T.params.reach s.count z := by
  funext ⟨i, j⟩
  unfold commands
  rw [H.resolves]
  rfl

theorem enabled (z : (Selectors T s h).obj) (i : Site h) (j : B s.p) :
    (i, j) ∈ Enabled (commands (H.f (σ, z))) ↔ active T s (atSite T s σ z i) j = true := by
  simp only [Enabled, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [H.orders]
  rfl

def placement (u : Path T s σ) :
    Protocol.Placement (src T σ) (dst T σ) (requests T s σ u) H.group
      (commands (H.f (σ, choose T s σ u))) := by
  let _ := T.action h σ
  exact s.bank.placement T.params.unit _ T.params.reach s.count (s.clock.selector u) (s.widthAt u)
    (s.bounded u) (s.clock.count_branch s.w s.j₀ s.hw s.h₀ u)
    H.group (H.groups σ) _ (H.orders σ _)

end Engine
end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig
open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] {m h z : ℕ} (T : Routes F m) (s : Rig T.params)
    (σ : Equiv.Perm (B h)) (u : Path T s σ) (i : Site h)

theorem sample_apply {group : Port h s.p → ℕ} {a : Orders h s.p}
    (P : Protocol.Placement (src T σ) (dst T σ) (requests T s σ u) group a)
    (hP : P.embed = place T s σ u) (x y : Site h → Data s.clock.width (2 ^ z))
    (c : Site h → Channels s.p (2 ^ z)) :
    (sample T s ⟨h, σ, u, i⟩).apply z (x i) (y i) (c i) =
      (operator T s σ).kernel u i z ((initial T s σ).view i (Protocol.outside σ _ x y))
        ((result T s σ u).view i (P.inside c)) := by
  unfold sample Profile.apply Protocol.Frame.pull
  refine congrArg₂ ((operator T s σ).kernel u i z) ?_ ?_
  · funext ⟨⟨⟨j, k⟩, b⟩, e⟩ t
    let v := Sum.elim (Function.curry (x i)) (Function.curry (y i))
    cases b
    · have hs : side T s σ i ⟨⟨⟨j, k⟩, false⟩, e⟩ = .inl k := ite_eq_right Bool.false_ne_true
      change v (side T s σ i ⟨⟨⟨j, k⟩, false⟩, e⟩) t = x j (k, t)
      rw [hs]
      exact congrArg (fun l => x l (k, t)) (show j = i from e).symm
    · have hs : side T s σ i ⟨⟨⟨j, k⟩, true⟩, e⟩ = .inr k := ite_eq_left rfl
      change v (side T s σ i ⟨⟨⟨j, k⟩, true⟩, e⟩) t = y (inflate h σ j) (k, t)
      rw [hs]
      exact congrArg (fun l => y l (k, t)) (show inflate h σ j = i from e).symm
  · funext k t
    have he : (P.embed k.val).1 = i := (P.owner _).trans k.property
    change c i ((place T s σ u k.val).2, t) = c (P.embed k.val).1 ((P.embed k.val).2, t)
    rw [he, hP]

end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig
open Coloring Transport
open scoped Classical

variable {F : Type} [Field F] {m h z : ℕ}

private theorem injective_selector {G J I : Type} [Group G] {U : J → Subgroup G} {g : G}
    {a : Parameters F U g} (s : Rig a) [Fintype I] [MulAction G I] :
    Function.Injective (s.clock.selector (I := I)) :=
  (a.balls I).selector_injective a.offers s.clock.batch s.clock.bound s.clock.μ a.path s.clock.width

namespace Engine
variable {T : Routes F m} {s : Rig T.params} {P : Palette T s} (H : Engine T s P h)
    (σ : Equiv.Perm (B h))

private def codes : Path T s σ ↪ (Selectors T s h).obj := by
  let _ := T.action h σ
  exact ⟨choose T s σ, s.injective_selector⟩

private theorem eligible (t : (Selectors T s h).obj) :
    (∀ i, s.clock.guard s.w (atSite T s σ t i) = true) ↔ ∃ u, choose T s σ u = t := by
  let _ := T.action h σ
  have ht := s.clock.guard_iff s.w s.hw t
  refine ⟨fun h => (ht.mp h).exists, fun ⟨u, hu⟩ => ht.mpr ⟨u, hu, ?_⟩⟩
  exact fun v hv => s.injective_selector (hv.trans hu.symm)

private theorem agrees (u : Path T s σ) (x y : Site h → Data s.clock.width (2 ^ z))
    (c : Site h → Channels s.p (2 ^ z)) (hc : Protocol.Padded (commands (H.f (σ, choose T s σ u))) c)
    (i : Site h) :
    (P.table (H.f (σ, choose T s σ u) i).1).apply z (x i) (y i) (c i) =
      (operator T s σ).kernel u i z ((initial T s σ).view i (Protocol.outside σ _ x y))
        ((result T s σ u).view i ((H.placement σ u).inside c)) := by
  let e : Example T s := ⟨h, σ, u, i⟩
  rw [H.key]
  change (P.table (P.key (observed T s e))).apply _ _ _ _ = _
  rw [P.agrees]
  have hg : s.clock.guard s.w (observed T s e) = true :=
    (eligible σ (choose T s σ u)).mpr ⟨u, rfl⟩ i
  have hy : ∀ j, active T s (observed T s e) j ≠ true → ∀ k, c i (j, k) = false := by
    intro j hj
    exact hc (i, j) (mt (H.enabled σ _ i j).mp hj)
  trans (sample T s e).apply z (x i) (y i) (c i)
  · exact ite_eq_left ⟨hg, hy⟩
  · exact sample_apply T s σ u i _ rfl x y c

private theorem surviving (t : (Selectors T s h).obj) (x y : Site h → Data s.clock.width (2 ^ z))
    (c : Site h → Channels s.p (2 ^ z)) (hne : (H.system z).value (H.f (σ, t)) x y c ≠ 0) :
    (∃ u, choose T s σ u = t) ∧ Protocol.Padded (commands (H.f (σ, t))) c := by
  have hi (i : Site h) : s.clock.guard s.w (atSite T s σ t i) = true ∧
      ∀ j, active T s (atSite T s σ t i) j ≠ true → ∀ k, c i (j, k) = false := by
    have hw := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)
    change (P.table (H.f (σ, t) i).1).apply z (x i) (y i) (c i) ≠ 0 at hw
    rw [H.key] at hw
    exact P.valid _ _ _ _ hw
  refine ⟨(eligible σ t).mp (fun i => (hi i).1), ?_⟩
  rintro ⟨i, j⟩ hij k
  exact (hi i).2 _ (mt (H.enabled σ t i j).mpr hij) k

private theorem width (u : Path T s σ) :
    2 * (∑ e, requests T s σ u e) ≤ 4812 * s.clock.width * 2 ^ h := by
  let _ := T.action h σ
  have he := s.clock.width_total s.w s.hw u
  change (∑ e, requests T s σ u e) ≤ 1203 * Fintype.card (Site h) * s.clock.width at he
  rw [show Fintype.card (Site h) = 2 ^ h * 2 by simp [pow_succ]] at he
  exact (Nat.mul_le_mul_left 2 he).trans_eq (by ring)

theorem correct (z : ℕ) : (H.system z).Correct 4812 := by
  apply Protocol.system_correct
  intro σ
  exact ⟨{
    E := (arena T σ).Edge
    I := Path T s σ
    src := src T σ
    dst := dst T σ
    m := requests T s σ
    proc := operator T s σ
    choose := codes σ
    place := H.placement σ
    cost := width σ
    agrees := H.agrees σ
    invalid := H.surviving σ
  }⟩

end Engine
end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Coloring Transport
open scoped Classical

private theorem heights (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, 0 < m ∧ ∀ K : ℕ, ∀ᶠ h : ℕ in Filter.atTop,
      h / m + K ≤ h ∧ (↑(h / m + K) : ℝ) ≤ τ * h := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (2 / τ))
  have hm' : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have ht : 2 ≤ (m : ℝ) * τ := ((div_lt_iff₀ hτ).mp ((le_max_right _ _).trans_lt hm)).le
  refine ⟨m, by omega, fun K => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (K * m)] with h hh
  have he : (h / m + K) * m ≤ 2 * h := by
    rw [add_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self h m) hh
  constructor
  · have := (Nat.mul_le_mul_left (h / m + K) hm'.le).trans he
    omega
  · apply le_of_mul_le_mul_right _ (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < m)
    have hh' : (↑(h / m + K) : ℝ) * m ≤ 2 * h := by exact_mod_cast he
    exact hh'.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg h)])

variable {F : Type} [Field F]

theorem local_of_routes
    (routes : ∀ m : ℕ, 0 < m → ∃ (T : Routes F m) (s : Rig T.params), Rig.Compatible T s) :
    LocalProtocol F := by
  refine ⟨4812, fun τ hτ => ?_⟩
  obtain ⟨m, hm, hcut⟩ := heights τ hτ
  obtain ⟨T, s, hr⟩ := routes m hm
  obtain ⟨P⟩ := Rig.palette T s hr
  obtain ⟨d, k, hd⟩ := (s.program_local P.local_key).dispatch (T := T) s.bank.hop
  obtain ⟨c, hc⟩ := profile_weight P.table P.fast
  refine ⟨s.p, s.clock.width, max d c, s.clock.wide, ?_⟩
  filter_upwards [hcut (T.overhead + s.p + 22), Filter.eventually_ge_atTop k] with h hb hk
  obtain ⟨f, hf, he⟩ := hd h hk
  let b := h / m + T.overhead
  obtain ⟨g, hg, hm⟩ := T.portGroup h b s.p le_rfl (by dsimp [b]; omega)
    (s.bank.generator T.params.unit)
  let engine : Rig.Engine T s P h := ⟨f, g, he, hm⟩
  refine ⟨b + s.p + 22, Nat.add_le_add_right (Nat.le_add_left ..) 22, by dsimp [b]; omega, ?_, fun j _ => ?_⟩
  · simpa [b, Nat.add_assoc] using hb.2
  · refine ⟨engine.system j, engine.correct j, ?_, hf.mono (le_max_left ..), ?_⟩
    · exact fun i => (hg i).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (hc j).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end
