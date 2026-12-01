import Lib.GroupScheme.Raynaud.Cotangent
import Mathlib.RingTheory.Coalgebra.Convolution

/-! # The characteristic kills the cotangent of a finite vector scheme

On the cotangent module, convolution of augmented endomorphisms induces
addition. Multiplication by the residue characteristic is zero on a scheme
in finite-field vector spaces, so the same integer annihilates each cyclic
factor of its cotangent.
-/

noncomputable section

namespace New.Raynaud

open Coalgebra TensorProduct WithConv
open scoped TensorProduct Classical

variable {F R A : Type*} [Field F] [CommRing R] [CommRing A] [Bialgebra R A]
  (V : _root_.Raynaud.VectorSpaceAction F R A)

private abbrev actionConv (a : F) : WithConv (A →ₗ[R] A) := toConv (V.act a : A →ₗ[R] A)

private theorem actionConv_add (a b : F) : actionConv V (a + b) = actionConv V a * actionConv V b :=
  congrArg toConv (V.act_add a b).symm

private theorem sub_one_mem (a : F) (x : A) :
    (actionConv V a - 1) x ∈ _root_.Raynaud.augmentationIdeal R A := by
  change counit (V.act a x - algebraMap R A (counit x)) = 0
  rw [map_sub, V.counit_act, Bialgebra.counit_algebraMap, sub_self]

private theorem action_add_mod_square (a b : F) {x : A}
    (hx : x ∈ _root_.Raynaud.augmentationIdeal R A) :
    V.act (a + b) x - V.act a x - V.act b x ∈ _root_.Raynaud.augmentationIdeal R A ^ 2 := by
  let f := actionConv V a
  let g := actionConv V b
  have hε : counit (R := R) x = 0 := hx
  have hmul : ((f - 1) * (g - 1)) x ∈ _root_.Raynaud.augmentationIdeal R A ^ 2 := by
    rw [(ℛ R x).convMul_apply, pow_two]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (sub_one_mem V a _) (sub_one_mem V b _)
  have hconv : (f - 1) * (g - 1) = actionConv V (a + b) - f - g + 1 := by
    rw [actionConv_add V]
    change (f - 1) * (g - 1) = f * g - f - g + 1
    noncomm_ring
  rw [hconv] at hmul
  change V.act (a + b) x - V.act a x - V.act b x + algebraMap R A (counit x) ∈ _ at hmul
  simpa only [hε, map_zero, add_zero] using hmul

include V in
/-- For a scheme in F-vector spaces of characteristic p, p annihilates the
actual augmentation cotangent over any coefficient ring. -/
theorem characteristic_smul_mem_square (p : ℕ) [CharP F p] {x : A}
    (hx : x ∈ _root_.Raynaud.augmentationIdeal R A) :
    p • x ∈ _root_.Raynaud.augmentationIdeal R A ^ 2 := by
  let J := _root_.Raynaud.augmentationIdeal R A
  have hε : counit (R := R) x = 0 := hx
  have z : V.act 0 x = 0 := by
    have eq := LinearMap.congr_fun V.act_zero x
    simpa [hε] using eq
  have h (n : ℕ) : V.act (n : F) x - n • x ∈ J ^ 2 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have plus := (J ^ 2).add_mem (action_add_mod_square V (n : F) 1 hx) ih
      rw [V.act_one] at plus
      change V.act ((n : F) + 1) x - V.act (n : F) x - x + (V.act (n : F) x - n • x) ∈ J ^ 2 at plus
      rw [Nat.cast_succ, succ_nsmul]
      convert plus using 1
      abel
  have hp := (J ^ 2).neg_mem (h p)
  simpa only [CharP.cast_eq_zero F p, z, zero_sub, neg_neg] using hp

include V in
/-- Each coefficient in the Raynaud equations on a finite vector scheme
divides the residue characteristic. This follows from its cotangent
presentation, without using the constants for its Cartier dual. -/
theorem relation_dvd_characteristic {p : ℕ} [Fact p.Prime] [CharP F p] {r : ℕ+}
    {x : Fin r → A} {δ : Fin r → R}
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x))
    (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (li : LinearIndependent R (fun a : Fin r → Fin p ↦ ∏ i, x i ^ (a i : ℕ)))
    (sp : Submodule.span R (Set.range fun a : Fin r → Fin p ↦ ∏ i, x i ^ (a i : ℕ)) = ⊤)
    (i : Fin r) : δ i ∣ (p : R) := by
  let j := i + 1
  have hj : x j ∈ _root_.Raynaud.augmentationIdeal R A := gen ▸ Ideal.subset_span ⟨j, rfl⟩
  have killed := characteristic_smul_mem_square V p hj
  rw [gen] at killed
  let c : Fin r → R := Pi.single j (p : R)
  have hc : ∑ k, c k • x k ∈ Ideal.span (Set.range x) ^ 2 := by
    simpa [c, Pi.single_apply, ite_smul, Finset.sum_ite_eq', Nat.cast_smul_eq_nsmul] using killed
  have ann := (_root_.Raynaud.sum_smul_mem_span_sq_iff x (Fact.out : p.Prime).two_le rel li sp c).mp hc j
  simpa [c, j, Ideal.mem_span_singleton] using ann

end New.Raynaud
