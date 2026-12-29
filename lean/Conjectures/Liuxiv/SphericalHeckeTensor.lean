module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Field.Rat

/-!
# Restricted tensor products of spherical Hecke algebras

Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv 2612.0205v1,
Theorem 3.1, pp. 9, 11–12. We adjoin units outside finite supports. Testing a
character on one factor at a time reduces the global comparison to the local ones.
-/

@[expose] public section

noncomputable section

namespace Liuxiv.SphericalHeckeTensor

open scoped TensorProduct

universe uR uI uA uB

variable (k : Type uR) [CommRing k] {U : Type uI}
  (H : U → Type uA) [∀ v, CommRing (H v)] [∀ v, Algebra k (H v)]

/-- Tensor product of the local algebras at the places in a finite support. -/
abbrev FinsetTensor (S : Finset U) : Type (max uR uI uA) :=
  ⨂[k] v : S, H v.1

section FiniteLifts

variable {B : Type uB} [CommRing B] [Algebra k B]
  (S : Finset U) (φ : ∀ v : S, H v.1 →ₐ[k] B)

/-- Multiply the images of the factors in a commutative target algebra. -/
def finiteLift : FinsetTensor k H S →ₐ[k] B :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k S B).compLinearMap (fun v => (φ v).toLinearMap))
    (by simp [MultilinearMap.mkPiAlgebra_apply])
    (by
      intro x y
      simp [MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

private theorem finiteLift_tprod (x : ∀ v : S, H v.1) :
    finiteLift k H S φ (PiTensorProduct.tprod k x) = ∏ v : S, φ v (x v) :=
  PiTensorProduct.lift.tprod x

private theorem finiteLift_single [DecidableEq U] (v : S) (a : H v.1) :
    finiteLift k H S φ (PiTensorProduct.singleAlgHom (R := k) (A := fun w : S => H w.1) v a) =
      φ v a := by
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, finiteLift_tprod,
    Finset.prod_eq_single_of_mem v (Finset.mem_univ v), Pi.mulSingle_eq_same]
  intro w _ hw
  rw [Pi.mulSingle_eq_of_ne hw, map_one]

end FiniteLifts

section Transitions

variable {S T W : Finset U}

/-- Extend the support from S to T by putting the unit at each new place. -/
def transitionAlgHom (hST : S ⊆ T) : FinsetTensor k H S →ₐ[k] FinsetTensor k H T :=
  letI := Classical.typeDecidableEq U
  finiteLift k H S (fun v => PiTensorProduct.singleAlgHom
    (R := k) (A := fun w : T => H w.1) (⟨v.1, hST v.2⟩ : T))

theorem transitionAlgHom_tprod (hST : S ⊆ T) (x : ∀ v : S, H v.1) :
    letI : DecidablePred (· ∈ S) := Classical.decPred _
    transitionAlgHom k H hST (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun w : T => if hw : w.1 ∈ S then x ⟨w.1, hw⟩ else 1 := by
  classical
  dsimp only [transitionAlgHom]
  rw [finiteLift_tprod]
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [← PiTensorProduct.tprod_prod]
  apply congrArg (PiTensorProduct.tprod k)
  funext w
  rw [Finset.prod_apply]
  by_cases hw : w.1 ∈ S
  · rw [dite_eq_left hw, Finset.prod_eq_single_of_mem (⟨w.1, hw⟩ : S) (Finset.mem_univ _)]
    · exact Pi.mulSingle_eq_same _ _
    · intro v _ hv
      apply Pi.mulSingle_eq_of_ne
      intro h
      exact hv (Subtype.ext (congrArg (fun t : T => t.1) h.symm))
  · rw [dite_eq_right hw]
    apply Finset.prod_eq_one
    intro v _
    apply Pi.mulSingle_eq_of_ne
    intro h
    exact hw ((congrArg Subtype.val h).symm ▸ v.2)

theorem transitionAlgHom_single (hST : S ⊆ T) [d : DecidableEq U] (v : S) (a : H v.1) :
    transitionAlgHom k H hST (PiTensorProduct.singleAlgHom (R := k) (A := fun w : S => H w.1) v a) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun w : T => H w.1) (⟨v.1, hST v.2⟩ : T) a := by
  have hd : d = Classical.typeDecidableEq U := Subsingleton.elim _ _
  subst d
  classical
  unfold transitionAlgHom
  exact finiteLift_single k H S _ v a

theorem transitionAlgHom_comp (hST : S ⊆ T) (hTW : T ⊆ W) :
    (transitionAlgHom k H hTW).comp (transitionAlgHom k H hST) =
      transitionAlgHom k H (hST.trans hTW) := by
  classical
  apply PiTensorProduct.algHom_ext
  intro v
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, transitionAlgHom_single]

theorem transitionAlgHom_refl (S : Finset U) :
    transitionAlgHom k H (Finset.Subset.refl S) = AlgHom.id k (FinsetTensor k H S) := by
  classical
  apply PiTensorProduct.algHom_ext
  intro v
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply, transitionAlgHom_single]
  rfl

end Transitions

/-- Underlying functions of the directed system for Ring.DirectLimit. -/
def transitionFn (S T : Finset U) (hST : S ≤ T) :
    FinsetTensor k H S → FinsetTensor k H T :=
  transitionAlgHom k H hST

/-- The restricted tensor product, with the unit as the distinguished element at each place. -/
def RestrictedTensor : Type (max uR uI uA) :=
  Ring.DirectLimit (FinsetTensor k H) (transitionFn k H)

instance : CommRing (RestrictedTensor k H) := by
  unfold RestrictedTensor
  infer_instance

/-- Canonical ring map before equipping the direct limit with its scalar structure. -/
def stageInclusion (S : Finset U) : FinsetTensor k H S →+* RestrictedTensor k H :=
  Ring.DirectLimit.of (FinsetTensor k H) (transitionFn k H) S

private theorem stageInclusion_transition {S T : Finset U} (hST : S ⊆ T)
    (x : FinsetTensor k H S) :
    stageInclusion k H T (transitionAlgHom k H hST x) = stageInclusion k H S x :=
  Ring.DirectLimit.of_f (G := FinsetTensor k H) (f := transitionFn k H) (i := S) (j := T) hST x

-- Taking scalars from the empty stage also works when the set of places is empty.
instance : Algebra k (RestrictedTensor k H) :=
  ((stageInclusion k H ∅).comp (algebraMap k (FinsetTensor k H ∅))).toAlgebra

/-- The canonical algebra homomorphism for a finite set of places. -/
def ofFinset (S : Finset U) : FinsetTensor k H S →ₐ[k] RestrictedTensor k H where
  toRingHom := stageInclusion k H S
  commutes' r := by
    change stageInclusion k H S (algebraMap k (FinsetTensor k H S) r) =
      stageInclusion k H ∅ (algebraMap k (FinsetTensor k H ∅) r)
    rw [← (transitionAlgHom k H (Finset.empty_subset S)).commutes r]
    exact stageInclusion_transition k H (Finset.empty_subset S) _

theorem ofFinset_transition {S T : Finset U} (hST : S ⊆ T) (x : FinsetTensor k H S) :
    ofFinset k H T (transitionAlgHom k H hST x) = ofFinset k H S x :=
  stageInclusion_transition k H hST x

/-- The map from one local algebra through its singleton stage. -/
def single (v : U) : H v →ₐ[k] RestrictedTensor k H :=
  letI : DecidableEq U := Classical.typeDecidableEq U
  (ofFinset k H {v}).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun w : ({v} : Finset U) => H w.1)
      ⟨v, Finset.mem_singleton_self v⟩)

theorem ofFinset_single [d : DecidableEq U] {S : Finset U} (v : S) (a : H v.1) :
    ofFinset k H S (PiTensorProduct.singleAlgHom (R := k) (A := fun w : S => H w.1) v a) =
      single k H v.1 a := by
  have hd : d = Classical.typeDecidableEq U := Subsingleton.elim _ _
  subst d
  classical
  let u : ({v.1} : Finset U) := ⟨v.1, Finset.mem_singleton_self v.1⟩
  have h : ({v.1} : Finset U) ⊆ S := Finset.singleton_subset_iff.mpr v.2
  have heq := ofFinset_transition k H h
    (PiTensorProduct.singleAlgHom (R := k) (A := fun w : ({v.1} : Finset U) => H w.1) u a)
  rw [transitionAlgHom_single] at heq
  exact heq

section UniversalProperty

variable {B : Type uB} [CommRing B] [Algebra k B]

/-- Agreement on all local factors determines a map from the restricted tensor product. -/
theorem algHom_ext {f g : RestrictedTensor k H →ₐ[k] B}
    (h : ∀ v : U, f.comp (single k H v) = g.comp (single k H v)) : f = g := by
  classical
  have hstage (S : Finset U) : f.comp (ofFinset k H S) = g.comp (ofFinset k H S) := by
    apply PiTensorProduct.algHom_ext
    intro v
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, ofFinset_single]
    exact DFunLike.congr_fun (h v.1) a
  apply AlgHom.ext
  intro z
  obtain ⟨S, x, rfl⟩ :=
    Ring.DirectLimit.exists_of (G := FinsetTensor k H) (f := transitionFn k H) z
  exact DFunLike.congr_fun (hstage S) x

variable (φ : ∀ v : U, H v →ₐ[k] B)

private theorem finiteLift_transition (S T : Finset U) (hST : S ≤ T) (x : FinsetTensor k H S) :
    finiteLift k H T (fun w => φ w.1) (transitionFn k H S T hST x) =
      finiteLift k H S (fun w => φ w.1) x := by
  classical
  have heq : (finiteLift k H T (fun w => φ w.1)).comp (transitionAlgHom k H hST) =
      finiteLift k H S (fun w => φ w.1) := by
    apply PiTensorProduct.algHom_ext
    intro v
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, transitionAlgHom_single, finiteLift_single]
  exact DFunLike.congr_fun heq x

/-- The ring homomorphism obtained from compatible finite products. -/
def liftRing : RestrictedTensor k H →+* B :=
  Ring.DirectLimit.lift (FinsetTensor k H) (transitionFn k H) B
    (fun S => (finiteLift k H S (fun w => φ w.1)).toRingHom)
    (by exact finiteLift_transition k H φ)

private theorem liftRing_stage (S : Finset U) (x : FinsetTensor k H S) :
    liftRing k H φ (stageInclusion k H S x) = finiteLift k H S (fun w => φ w.1) x :=
  Ring.DirectLimit.lift_of (G := FinsetTensor k H) (f := transitionFn k H) B
    (fun T => (finiteLift k H T (fun w => φ w.1)).toRingHom)
    (finiteLift_transition k H φ) S x

/-- Extend a family of algebra homomorphisms by multiplying their values on each finite stage. -/
def lift : RestrictedTensor k H →ₐ[k] B where
  toRingHom := liftRing k H φ
  commutes' r := by
    change liftRing k H φ (stageInclusion k H ∅ (algebraMap k (FinsetTensor k H ∅) r)) = _
    rw [liftRing_stage]
    exact (finiteLift k H ∅ (fun w => φ w.1)).commutes r

theorem lift_comp_single (v : U) : (lift k H φ).comp (single k H v) = φ v := by
  classical
  apply AlgHom.ext
  intro a
  let u : ({v} : Finset U) := ⟨v, Finset.mem_singleton_self v⟩
  change liftRing k H φ (stageInclusion k H {v}
    (PiTensorProduct.singleAlgHom (R := k) (A := fun w : ({v} : Finset U) => H w.1) u a)) = φ v a
  rw [liftRing_stage, finiteLift_single]

theorem lift_unique (F : RestrictedTensor k H →ₐ[k] B)
    (hF : ∀ v : U, F.comp (single k H v) = φ v) : F = lift k H φ := by
  apply algHom_ext k H
  intro v
  rw [hF, lift_comp_single]

end UniversalProperty

section TensorMaps

variable {H₁ H₂ H₃ : U → Type uA}
  [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
  [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)]
  [∀ v, CommRing (H₃ v)] [∀ v, Algebra k (H₃ v)]

/-- Assemble the local Hecke algebra maps into a single map on the restricted tensor product. -/
def mapTensor (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) :
    RestrictedTensor k H₁ →ₐ[k] RestrictedTensor k H₂ :=
  lift k H₁ (fun v => (single k H₂ v).comp (b v))

theorem mapTensor_comp_single (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) (v : U) :
    (mapTensor k b).comp (single k H₁ v) = (single k H₂ v).comp (b v) :=
  lift_comp_single k H₁ (fun w => (single k H₂ w).comp (b w)) v

theorem mapTensor_id :
    mapTensor k (fun v : U => AlgHom.id k (H v)) = AlgHom.id k (RestrictedTensor k H) := by
  apply algHom_ext k H
  intro v
  rw [mapTensor_comp_single, AlgHom.comp_id, AlgHom.id_comp]

theorem mapTensor_comp (b₁ : ∀ v : U, H₁ v →ₐ[k] H₂ v) (b₂ : ∀ v : U, H₂ v →ₐ[k] H₃ v) :
    (mapTensor k b₂).comp (mapTensor k b₁) =
      mapTensor k (fun v => (b₂ v).comp (b₁ v)) := by
  apply algHom_ext k H₁
  intro v
  rw [AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc,
    mapTensor_comp_single, AlgHom.comp_assoc, mapTensor_comp_single]

/-- The character on the restricted tensor product determined by the local characters. -/
def globalChar (χ : ∀ v : U, H v →ₐ[k] k) : RestrictedTensor k H →ₐ[k] k :=
  lift k H χ

theorem globalChar_comp_single (χ : ∀ v : U, H v →ₐ[k] k) (v : U) :
    (globalChar k H χ).comp (single k H v) = χ v :=
  lift_comp_single k H χ v

theorem globalChar_eq_iff (χ₁ χ₂ : ∀ v : U, H v →ₐ[k] k) :
    globalChar k H χ₁ = globalChar k H χ₂ ↔ ∀ v : U, χ₁ v = χ₂ v := by
  constructor
  · intro h v
    rw [← globalChar_comp_single k H χ₁ v, ← globalChar_comp_single k H χ₂ v, h]
  · intro h
    exact congrArg (globalChar k H) (funext h)

theorem globalChar_comp_mapTensor (b : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (χ : ∀ v : U, H₂ v →ₐ[k] k) :
    (globalChar k H₂ χ).comp (mapTensor k b) =
      globalChar k H₁ (fun v => (χ v).comp (b v)) := by
  apply algHom_ext k H₁
  intro v
  rw [AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc,
    globalChar_comp_single, globalChar_comp_single]

/-- Local compatibility identifies the pullback character. Separation then recovers
the Satake parameter at every place from equality of global characters. -/
theorem satake_matching_iff {C : U → Type*} (b : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (χG : ∀ v : U, H₂ v →ₐ[k] k)
    (satakeChar : ∀ v : U, C v → (H₁ v →ₐ[k] k))
    (hsep : ∀ v : U, Function.Injective (satakeChar v))
    (sTarget rsSource : ∀ v : U, C v)
    (hlocal : ∀ v : U, (χG v).comp (b v) = satakeChar v (rsSource v)) :
    globalChar k H₁ (fun v => satakeChar v (sTarget v)) =
      (globalChar k H₂ χG).comp (mapTensor k b) ↔
      ∀ v : U, sTarget v = rsSource v := by
  rw [globalChar_comp_mapTensor, globalChar_eq_iff]
  constructor
  · intro h v
    exact hsep v ((h v).trans (hlocal v))
  · intro h v
    rw [h v, hlocal v]

end TensorMaps

section Restriction

variable {V : Type*} (e : V → U)

/-- Reindexing can repeat places. Each occurrence maps into the same commutative factor. -/
def restrictTensor :
    RestrictedTensor k (fun w => H (e w)) →ₐ[k] RestrictedTensor k H :=
  lift k (fun w => H (e w)) (fun w => single k H (e w))

theorem restrictTensor_comp_single (w : V) :
    (restrictTensor k H e).comp (single k (fun w => H (e w)) w) = single k H (e w) :=
  lift_comp_single k (fun w => H (e w)) (fun w => single k H (e w)) w

theorem globalChar_comp_restrictTensor (χ : ∀ v : U, H v →ₐ[k] k) :
    (globalChar k H χ).comp (restrictTensor k H e) =
      globalChar k (fun w => H (e w)) (fun w => χ (e w)) := by
  apply algHom_ext k (fun w => H (e w))
  intro w
  rw [AlgHom.comp_assoc, restrictTensor_comp_single,
    globalChar_comp_single, globalChar_comp_single]

variable {H₁ H₂ : U → Type uA}
  [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
  [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)]

theorem mapTensor_comp_restrictTensor (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) :
    (mapTensor k b).comp (restrictTensor k H₁ e) =
      (restrictTensor k H₂ e).comp (mapTensor k (fun w : V => b (e w))) := by
  apply algHom_ext k (fun w => H₁ (e w))
  intro w
  rw [AlgHom.comp_assoc, restrictTensor_comp_single, mapTensor_comp_single,
    AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc, restrictTensor_comp_single]

/-- Pull global character matching back along any map of index sets. -/
theorem satake_matching_subset (b : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (χH : ∀ v : U, H₁ v →ₐ[k] k) (χG : ∀ v : U, H₂ v →ₐ[k] k)
    (h : globalChar k H₁ χH = (globalChar k H₂ χG).comp (mapTensor k b)) :
    globalChar k (fun w => H₁ (e w)) (fun w => χH (e w)) =
      (globalChar k (fun w => H₂ (e w)) (fun w => χG (e w))).comp
        (mapTensor k (fun w => b (e w))) := by
  rw [globalChar_comp_mapTensor, globalChar_eq_iff] at h ⊢
  exact fun w => h (e w)

end Restriction

/-- Evaluating the variable at the index separates the first two polynomial factors. -/
theorem example_poly_single_ne :
    single ℚ (fun _ : ℕ => Polynomial ℚ) 0 Polynomial.X ≠
      single ℚ (fun _ : ℕ => Polynomial ℚ) 1 Polynomial.X := by
  let χ : ℕ → (Polynomial ℚ →ₐ[ℚ] ℚ) := fun n => Polynomial.aeval (n : ℚ)
  have hx (n : ℕ) : globalChar ℚ (fun _ : ℕ => Polynomial ℚ) χ
      (single ℚ (fun _ : ℕ => Polynomial ℚ) n Polynomial.X) = (n : ℚ) := by
    change ((globalChar ℚ (fun _ : ℕ => Polynomial ℚ) χ).comp
      (single ℚ (fun _ : ℕ => Polynomial ℚ) n)) Polynomial.X = _
    rw [globalChar_comp_single]
    exact Polynomial.aeval_X (n : ℚ)
  intro h
  have h' := congrArg (globalChar ℚ (fun _ : ℕ => Polynomial ℚ) χ) h
  rw [hx, hx, Nat.cast_zero, Nat.cast_one] at h'
  exact zero_ne_one h'

end Liuxiv.SphericalHeckeTensor

end

end
