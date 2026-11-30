import Lib.CM.Integrality.RaynaudSubgroupClosure
import Mathlib.RingTheory.Coalgebra.GroupLike

/-! # Integral characters on the split generic fibre of a finite flat group

A character on the geometric points spans a line in the function algebra.
A primitive integral vector on the line has an integral coordinate equal
to one. Applying that coordinate twice to its integral coproduct gives
the missing scalar of the character. This is the finite-level integral
extension used in the Tate character of H.1.
-/

noncomputable section

namespace New.Raynaud

open Module TensorProduct Coalgebra WithConv
open scoped TensorProduct Classical

variable {K : Type*} [Field K] (O : ValuationSubring K)
  {A : Type*} [CommRing A] [Bialgebra O A] {G : Type*} [Monoid G]
  (pt : G →* WithConv (A →ₐ[O] K))

omit [Monoid G] in
private theorem coordinate_pair_mul (D : (G → K) →ₗ[K] K) (x y : G → K) :
    D (fun g ↦ D (fun h ↦ x g * y h)) = D x * D y := by
  have inner (g : G) : D (fun h ↦ x g * y h) = x g * D y := D.map_smul (x g) y
  simp_rw [inner]
  simp_rw [mul_comm _ (D y)]
  exact D.map_smul (D y) x

private abbrev pairReading (g h : G) : A ⊗[O] A →ₐ[O] K :=
  Algebra.TensorProduct.lift (pt g).ofConv (pt h).ofConv (fun _ _ ↦ .all ..)

private theorem coordinate_pair_integral (l : A →ₗ[O] O) (D : (G → K) →ₗ[K] K)
    (compatible : ∀ x : A, D (fun g ↦ pt g x) = (l x : K)) (t : A ⊗[O] A) :
    D (fun g ↦ D (fun h ↦ pairReading O pt g h t)) =
      ((LinearMap.mul' O O (TensorProduct.map l l t) : O) : K) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, ← Pi.add_def, map_add, hx, hy]
    rfl
  | tmul x y =>
    simp only [pairReading, Algebra.TensorProduct.lift_tmul, map_tmul, LinearMap.mul'_apply]
    rw [coordinate_pair_mul, compatible, compatible]
    rfl

/-- A multiplicative character on a full set of split generic points has a
unique integral regular representative. Neither a Cartier-dual model nor a
bound on the ramification of the coefficient valuation ring is needed. -/
theorem existsUnique_integral_character [Fintype G] [Module.Flat O A] [Module.Finite O A]
    (points : Function.Injective pt) (rank : finrank O A = Fintype.card G)
    (χ : G →* K) : ∃! y : A, ∀ g, pt g y = χ g := by
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := A)
  let b := Module.Free.chooseBasis O A
  let j : A →ₗ[O] (G → K) := LinearMap.pi fun g ↦ (pt g).ofConv.toLinearMap
  let e : G ↪ (A →ₐ[O] K) := ⟨fun g ↦ (pt g).ofConv, WithConv.ofConv_injective.comp points⟩
  have base : IsBaseChange K j := isBaseChange_eval_points O e rank
  have inj : Function.Injective j := by
    intro x y eq
    apply b.equivFun.injective
    ext i
    exact (base.basis_repr_comp_apply b x i).symm.trans
      ((congrArg (fun z ↦ (base.basis b).repr z i) eq).trans (base.basis_repr_comp_apply b y i))
  have nz : (χ : G → K) ≠ 0 := fun eq ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun eq 1)
  obtain ⟨v,i,unit,span⟩ := exists_primitive_genericLine O b j base nz
  let D := (base.basis b).coord i
  have compat (x : A) : D (fun g ↦ pt g x) = (b.coord i x : K) := base.basis_repr_comp_apply b x i
  have dv : D (j v) = 1 := by rw [show D (j v) = _ from compat v, unit]; rfl
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp ((span v).mpr (by rw [unit,one_smul]))
  have reading (g : G) : pt g v = k * χ g := (congrFun hk g).symm
  have kn : k ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at hk
    rw [← hk,map_zero] at dv
    exact zero_ne_one dv
  let c := LinearMap.mul' O O (TensorProduct.map (b.coord i) (b.coord i) (comul v))
  have pair := coordinate_pair_integral O pt (b.coord i) D compat (comul v)
  have pairAt (g h : G) : pairReading O pt g h (comul v) = k⁻¹ * (pt g v * pt h v) := by
    rw [show pairReading O pt g h (comul v) = pt (g*h) v by rw [map_mul, AlgHom.convMul_apply],
      reading, χ.map_mul, reading, reading]
    field_simp
  have scalar : (c : K) = k⁻¹ := by
    rw [← pair]
    simp_rw [pairAt]
    have inner (g : G) : D (fun h ↦ k⁻¹ * (pt g v * pt h v)) =
        k⁻¹ * D (fun h ↦ pt g v * pt h v) := D.map_smul _ _
    simp_rw [inner]
    rw [show D (fun g ↦ k⁻¹ * D (fun h ↦ pt g v * pt h v)) =
      k⁻¹ * D (fun g ↦ D (fun h ↦ pt g v * pt h v)) from D.map_smul _ _,
      coordinate_pair_mul, show D (fun g ↦ pt g v) = _ from dv, mul_one, mul_one]
  refine ⟨c • v, fun g ↦ ?_, fun y h ↦ inj ?_⟩
  · change (pt g).ofConv (c • v) = _
    rw [map_smul, Algebra.smul_def]
    change (c : K) * pt g v = _
    rw [scalar,reading,inv_mul_cancel_left₀ kn]
  · ext g
    change pt g y = (pt g).ofConv (c • v)
    rw [h, map_smul, Algebra.smul_def]
    change χ g = (c : K) * pt g v
    rw [scalar,reading,inv_mul_cancel_left₀ kn]

/-- The integral representative is a Cartier character: its augmentation is
one and its coproduct is its tensor square. Both identities are tested on
the generic points of the same finite flat group. -/
theorem existsUnique_integral_groupLike [Fintype G] [Module.Flat O A] [Module.Finite O A]
    (points : Function.Injective pt) (rank : finrank O A = Fintype.card G)
    (χ : G →* K) : ∃! y : A, IsGroupLikeElem O y ∧ ∀ g, pt g y = χ g := by
  obtain ⟨y,read,unique⟩ := existsUnique_integral_character O pt points rank χ
  refine ⟨y,⟨⟨?_,?_⟩,read⟩,fun z hz ↦ unique z hz.2⟩
  · apply (FaithfulSMul.algebraMap_injective O K)
    simpa only [map_one,AlgHom.convOne_apply] using read 1
  · apply sub_eq_zero.mp
    let e : G ↪ (A →ₐ[O] K) := ⟨_, WithConv.ofConv_injective.comp points⟩
    apply tensor_readings_separate O e rank
    intro g h
    rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul]
    change Algebra.TensorProduct.productMap (pt g).ofConv (pt h).ofConv (comul y) - pt g y * pt h y = 0
    rw [Algebra.TensorProduct.productMap_eq_comp_map]
    change (pt g * pt h) y - pt g y * pt h y = 0
    rw [← map_mul, read, read, read, map_mul, sub_self]

end New.Raynaud
