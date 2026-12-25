module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section getDNone
variable (F : TensorValuation P) (y : V → P) (q p : P)

theorem polynomialBound_9 : F.val (labelledTensor T y) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 (y u) y)) := by
  have hy : elimInProof_20 (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.valueNonnegNeIffLe (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [sMul]) y

theorem starIdentityIdentity : F.val (labelledTensor (starIdentity T u c) (elimInProof_27 q p y)) ≤ F.val (labelledTensor (starIdentity T u c) (elimInProof_27 p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : elimInProof_27 p q y = elimInProof_27 q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.valueNonnegNeIffLe (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem polynomialBound_23 :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 (y u) p y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have hy : elimInProof_27 (y u) p y = elimInProof_20 p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.finrankBound (IsRationalTensorRestriction.intermediateFieldGt (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
  simp only [push, starIdentity, sMul, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem polynomialBound_28 :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 p p y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have hy : elimInProof_27 p p y = elimInProof_20 p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.finrankBound (IsRationalTensorRestriction.intermediateFieldGt (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
  simp only [push, starIdentity, sMul, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end getDNone

variable (F : Flat)

theorem convexOnGtPolynomial {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlane) : ConvexOn ℝ Set.univ fun q => F.val (labelledTensor S (elimInProof_20 q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : elimInProof_20 (a • q + b • q') y = a • elimInProof_20 q y + b • elimInProof_20 q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.polynomialGt S).2 trivial trivial ha hb hab

theorem logHeightLeLog {y : V → EuclideanPlane} {a b : EuclideanPlane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 a b y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) :=
  ((convexOnGtPolynomial F (starIdentity T u c) (elimInProof_20 b y)).le_on_segment trivial trivial ha).trans
    (max_le (polynomialBound_23 T u c F.toTensorValuation y b) (polynomialBound_28 T u c F.toTensorValuation y b))

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
