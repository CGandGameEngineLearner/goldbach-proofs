import Lib.CM.Integrality.RaynaudPointClosure
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Hopf ideal of the closure of a finite subgroup of the generic fibre

The ideal of integral functions vanishing on the subgroup is a Hopf ideal.
To descend the coproduct integrally, the products of the chosen points
separate the tensor square of the finite flat closure algebra.
-/

noncomputable section

namespace New.Raynaud

open Module TensorProduct Algebra.TensorProduct WithConv

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- Products of the geometric point readings detect every element of the
integral tensor square. This uses flatness and the generic rank of the one
factor, without assumptions on the special fibre. -/
theorem tensor_readings_separate {C : Type*} [CommRing C] [Algebra O C] [Module.Finite O C]
    [Module.Flat O C] {I : Type*} [Fintype I] [Nonempty I] (p : I ↪ (C →ₐ[O] K))
    (rank : finrank O C = Fintype.card I) {t : C ⊗[O] C}
    (zero : ∀ i j, productMap (p i) (p j) t = 0) : t = 0 := by
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := C)
  let points : I × I ↪ (C ⊗[O] C →ₐ[O] K) :=
    ⟨fun ij ↦ productMap (p ij.1) (p ij.2), fun ij kl eq ↦ by
      apply Prod.ext <;> apply p.injective <;> ext a
      · simpa only [productMap_left_apply] using AlgHom.congr_fun eq (a ⊗ₜ[O] 1)
      · simpa only [productMap_right_apply] using AlgHom.congr_fun eq (1 ⊗ₜ[O] a)⟩
  have ht := isBaseChange_eval_points O points (by rw [finrank_tensorProduct, rank, Fintype.card_prod])
  let b := Module.Free.chooseBasis O (C ⊗[O] C)
  have eq : (LinearMap.pi fun x ↦ (points x).toLinearMap) t = 0 := funext fun ij ↦ zero ij.1 ij.2
  apply b.repr.injective
  ext i
  have h := ht.basis_repr_comp_apply b t i
  rw [eq] at h
  simpa using h.symm

section Subgroup

variable {A : Type*} [CommRing A] [HopfAlgebra O A] [Module.Finite O A]
  {G : Type*} [Group G] [Fintype G]
  (p : G →* WithConv (A →ₐ[O] K)) (hi : Function.Injective p)

include hi in
/-- The schematic closure of any finite subgroup of generic points is a
closed finite flat subgroup. This is the Hopf-ideal assertion on its full
vanishing ideal; it includes the subgroup of a nonprincipal prime level. -/
theorem pointSubgroup_isHopfIdeal :
    (RingHom.ker (AlgHom.pi fun g ↦ (p g).ofConv)).IsHopfIdeal O := by
  let pts : G ↪ (A →ₐ[O] K) := ⟨fun g ↦ (p g).ofConv, fun _ _ eq ↦ hi (congrArg toConv eq)⟩
  let j := AlgHom.pi (pts : G → A →ₐ[O] K)
  let I := RingHom.ker j
  let Q := A ⧸ I
  let q := Ideal.Quotient.mkₐ O I
  let e : Q ≃ₐ[O] pointClosure O pts := Ideal.quotientKerEquivRange j
  have := Module.Flat.of_linearEquiv e.toLinearEquiv
  let ptQ : G ↪ (Q →ₐ[O] K) :=
    ⟨fun g ↦ (closurePoint O pts g).comp e.toAlgHom, fun a b h ↦
      (closurePoint O pts).injective <| AlgHom.ext fun z ↦ by
        simpa using AlgHom.congr_fun h (e.symm z)⟩
  have read (g : G) (a : A) : ptQ g (q a) = p g a := rfl
  have rank : finrank O Q = Fintype.card G :=
    e.toLinearEquiv.finrank_eq.trans (pointClosure_generic O pts).1
  have van {a : A} (h : a ∈ I) (g : G) : p g a = 0 := congrFun h g
  change I.IsHopfIdeal O
  refine { counit_eq_zero := ?_, map_mkQ_comul_eq_zero := ?_, antipode_mem := ?_ }
  · intro a ha
    apply FaithfulSMul.algebraMap_injective O K
    rw [map_zero]
    simpa only [map_one, AlgHom.convOne_apply] using van ha 1
  · intro a ha
    apply tensor_readings_separate O ptQ rank
    intro g h
    have comp : (productMap (ptQ g) (ptQ h)).comp (Algebra.TensorProduct.map q q) =
          productMap (p g).ofConv (p h).ofConv := by
        ext x <;> simp [read]
    have eq := AlgHom.congr_fun comp (Coalgebra.comul (R := O) a)
    change productMap (ptQ g) (ptQ h) (Algebra.TensorProduct.map q q (Coalgebra.comul a)) = 0
    simp only [AlgHom.comp_apply] at eq
    rw [eq, productMap_eq_comp_map]
    have hz := van ha (g * h)
    rw [map_mul] at hz
    exact hz
  · intro a ha
    apply funext
    intro g
    change p g (HopfAlgebra.antipode O a) = 0
    let inv := toConv ((p g).ofConv.comp (HopfAlgebra.antipodeAlgHom O A))
    have hl : inv * p g = 1 := by
      apply WithConv.ofConv_injective
      have h := AlgHom.comp_convMul_distrib (p g).ofConv
        (toConv (HopfAlgebra.antipodeAlgHom O A)) (toConv (AlgHom.id O A))
      rw [AlgHom.antipode_id_cancel] at h
      refine h.symm.trans ?_
      ext z
      simp only [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.commutes]
    have hr : p g * p g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact (congrArg (fun f : WithConv (A →ₐ[O] K) ↦ f a)
      (left_inv_eq_right_inv hl hr)).trans (van ha g⁻¹)

end Subgroup

end New.Raynaud
