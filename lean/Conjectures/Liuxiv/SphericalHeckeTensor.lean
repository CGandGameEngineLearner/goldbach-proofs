import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section

namespace Liuxiv.SphericalHeckeTensor

open scoped TensorProduct
open PiTensorProduct

universe uR uI uA uB

variable (k : Type uR) [CommRing k] {U : Type uI} (H : U → Type uA)
  [∀ v, CommRing (H v)] [∀ v, Algebra k (H v)]

/-! # Restricted tensor products of spherical Hecke algebras

Liu, v2, Set-up 2.1(4), p. 8 and (25.11), p. 391. Only the stages
use finite products. Satake separation and the local pullback relation
are explicit hypotheses. No finiteness assumption on the good locus is used.
-/

abbrev FinsetTensor (S : Finset U) : Type (max uR uI uA) := ⨂[k] v : S, H v.1

/-- A finite family of local characters evaluates a pure tensor by multiplication. -/
private def evalStage {S : Finset U} {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ i : S, H i.val →ₐ[k] B) : FinsetTensor k H S →ₐ[k] B :=
  PiTensorProduct.liftAlgHom (A := fun v : S => H v.val)
    ((MultilinearMap.mkPiAlgebra k S B).compLinearMap (fun v => (φ v).toLinearMap))
    (by simp) (by intros; simp [Finset.prod_mul_distrib])

private theorem evalStage_tprod {S : Finset U} {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ i : S, H i.val →ₐ[k] B) (x : ∀ i : S, H i.val) :
    evalStage k H φ (tprod k x) = ∏ i, φ i (x i) := by
  simp [evalStage, PiTensorProduct.liftAlgHom]

private theorem evalStage_single {S : Finset U} {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ i : S, H i.val →ₐ[k] B) [DecidableEq ↥S] (i : S) (a : H i.val) :
    evalStage k H φ (singleAlgHom (R := k) (A := fun j : S => H j.val) i a) = φ i a := by
  change evalStage k H φ (tprod k (Pi.mulSingle i a)) = _
  rw [evalStage_tprod, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ h
    rw [Pi.mulSingle_eq_of_ne h, map_one]
  · simp

/-- Include each old factor in the new stage. The other coordinates are units. -/
noncomputable def transitionAlgHom {S T : Finset U} (hST : S ⊆ T) :
    FinsetTensor k H S →ₐ[k] FinsetTensor k H T := by
  classical
  exact evalStage k H fun v =>
    singleAlgHom (R := k) (A := fun w : T => H w.val) ⟨v.val, hST v.property⟩

theorem transitionAlgHom_single {S T : Finset U} (hST : S ⊆ T) [DecidableEq U] (v : S)
    (a : H v.1) :
    transitionAlgHom k H hST (PiTensorProduct.singleAlgHom (R := k) (A := fun w : S => H w.1) v a) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun w : T => H w.1) (⟨v.1, hST v.2⟩ : T) a := by
  unfold transitionAlgHom
  rw [evalStage_single]
  congr 2
  exact Subsingleton.elim _ _

theorem transitionAlgHom_comp {S T W : Finset U} (hST : S ⊆ T) (hTW : T ⊆ W) :
    (transitionAlgHom k H hTW).comp (transitionAlgHom k H hST) = transitionAlgHom k H (hST.trans hTW) := by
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
  simp only [AlgHom.comp_apply, transitionAlgHom_single, AlgHom.id_apply]

theorem transitionAlgHom_tprod {S T : Finset U} (hST : S ⊆ T) (x : ∀ v : S, H v.1) :
    letI : DecidablePred (· ∈ S) := Classical.decPred _
    transitionAlgHom k H hST (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun w : T => if hw : w.1 ∈ S then x ⟨w.1, hw⟩ else 1 := by
  classical
  unfold transitionAlgHom
  rw [evalStage_tprod]
  let j : S → T := fun i => ⟨i.val, hST i.property⟩
  let y : S → (∀ w : T, H w.val) := fun i => Pi.mulSingle (j i) (x i)
  change (∏ i, tprodMonoidHom k (y i)) = tprodMonoidHom k _
  rw [← map_prod]
  apply congrArg (tprodMonoidHom k)
  funext w
  rw [Finset.prod_apply]
  by_cases hw : w.val ∈ S
  · rw [dite_eq_left hw, Finset.prod_eq_single (⟨w.val, hw⟩ : S)]
    · exact Pi.mulSingle_eq_same (M := fun i : T => H i.val) (j ⟨w.val, hw⟩) (x ⟨w.val, hw⟩)
    · intro i _ hi
      exact Pi.mulSingle_eq_of_ne (show w ≠ j i from
        fun h => hi (Subtype.ext (congrArg Subtype.val h).symm)) _
    · simp
  · rw [dite_eq_right hw]
    apply Finset.prod_eq_one
    intro i _
    exact Pi.mulSingle_eq_of_ne (show w ≠ j i from fun h =>
      hw ((congrArg Subtype.val h).symm ▸ i.property)) _

/-- The directed system is indexed by all finite subsets, including the empty set. -/
private def tr (S T : Finset U) (h : S ≤ T) : FinsetTensor k H S → FinsetTensor k H T :=
  transitionAlgHom k H h

/-- The ring colimit of the finite tensor products along unit extension. -/
noncomputable def RestrictedTensor : Type (max uR uI uA) :=
  Ring.DirectLimit (FinsetTensor k H) (tr k H)

instance : CommRing (RestrictedTensor k H) :=
  inferInstanceAs (CommRing (Ring.DirectLimit (FinsetTensor k H) (tr k H)))

private def fromStage (S : Finset U) : FinsetTensor k H S →+* RestrictedTensor k H :=
  Ring.DirectLimit.of (FinsetTensor k H) (tr k H) S

-- Scalars enter via the empty stage, including when there are no places at all.
instance : Algebra k (RestrictedTensor k H) :=
  ((fromStage k H ∅).comp (algebraMap k (FinsetTensor k H ∅))).toAlgebra

noncomputable def ofFinset (S : Finset U) : FinsetTensor k H S →ₐ[k] RestrictedTensor k H where
  toRingHom := fromStage k H S
  commutes' a := by
    have h : (∅ : Finset U) ⊆ S := Finset.empty_subset S
    change fromStage k H S (algebraMap k (FinsetTensor k H S) a) =
      fromStage k H ∅ (algebraMap k (FinsetTensor k H ∅) a)
    rw [← (transitionAlgHom k H h).commutes]
    exact Ring.DirectLimit.of_f (G := FinsetTensor k H) (f := tr k H) h _

theorem ofFinset_transition {S T : Finset U} (hST : S ⊆ T) (x : FinsetTensor k H S) :
    ofFinset k H T (transitionAlgHom k H hST x) = ofFinset k H S x :=
  Ring.DirectLimit.of_f (G := FinsetTensor k H) (f := tr k H) hST x

noncomputable def single (v : U) : H v →ₐ[k] RestrictedTensor k H := by
  classical
  exact (ofFinset k H {v}).comp
    (singleAlgHom (R := k) (A := fun w : ({v} : Finset U) => H w.val)
      ⟨v, Finset.mem_singleton_self _⟩)

theorem ofFinset_single [DecidableEq U] {S : Finset U} (v : S) (a : H v.1) :
    ofFinset k H S (PiTensorProduct.singleAlgHom (R := k) (A := fun w : S => H w.1) v a) = single k H v.1 a := by
  let h : ({v.val} : Finset U) ⊆ S := Finset.singleton_subset_iff.mpr v.property
  let i : ({v.val} : Finset U) := ⟨v.val, Finset.mem_singleton_self _⟩
  have eq := ofFinset_transition k H h
    (singleAlgHom (R := k) (A := fun w : ({v.val} : Finset U) => H w.val) i a)
  rw [transitionAlgHom_single] at eq
  refine eq.trans ?_
  unfold single
  rw [AlgHom.comp_apply]
  congr 3
  exact Subsingleton.elim _ _

theorem algHom_ext {B : Type uB} [CommRing B] [Algebra k B]
    {f g : RestrictedTensor k H →ₐ[k] B}
    (h : ∀ v : U, f.comp (single k H v) = g.comp (single k H v)) :
    f = g := by
  classical
  have eq (S : Finset U) : f.comp (ofFinset k H S) = g.comp (ofFinset k H S) := by
    apply PiTensorProduct.algHom_ext
    intro v
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, ofFinset_single]
    exact DFunLike.congr_fun (h v.val) a
  have hfg : f.toRingHom = g.toRingHom := by
    apply Ring.DirectLimit.hom_ext
    intro S
    exact congrArg AlgHom.toRingHom (eq S)
  exact AlgHom.ext fun x => DFunLike.congr_fun hfg x

private theorem evalStage_compatible {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ v : U, H v →ₐ[k] B) (S T : Finset U) (hST : S ≤ T) :
    (evalStage k H (fun i : T => φ i.val)).comp (transitionAlgHom k H hST) =
      evalStage k H (fun i : S => φ i.val) := by
  classical
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, transitionAlgHom_single, evalStage_single]

private def evalLimit {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ v : U, H v →ₐ[k] B) : RestrictedTensor k H →+* B :=
  Ring.DirectLimit.lift (FinsetTensor k H) (tr k H) B
    (fun S => (evalStage k H (fun i : S => φ i.val)).toRingHom)
    (fun S T h x => DFunLike.congr_fun (evalStage_compatible k H φ S T h) x)

private theorem evalLimit_of {B : Type uB} [CommRing B] [Algebra k B]
    (φ : ∀ v : U, H v →ₐ[k] B) (S : Finset U) (x : FinsetTensor k H S) :
    evalLimit k H φ (ofFinset k H S x) = evalStage k H (fun i : S => φ i.val) x :=
  Ring.DirectLimit.lift_of (G := FinsetTensor k H) (f := tr k H) B
    (fun T => (evalStage k H (fun i : T => φ i.val)).toRingHom)
    (fun T V h a => DFunLike.congr_fun (evalStage_compatible k H φ T V h) a) S x

/-- Universal algebra map induced by a family of local algebra maps. -/
noncomputable def lift {B : Type uB} [CommRing B] [Algebra k B] (φ : ∀ v : U, H v →ₐ[k] B) :
    RestrictedTensor k H →ₐ[k] B where
  toRingHom := evalLimit k H φ
  commutes' a := by
    change evalLimit k H φ (ofFinset k H ∅ (algebraMap k (FinsetTensor k H ∅) a)) = _
    rw [evalLimit_of, AlgHom.commutes]

theorem lift_comp_single {B : Type uB} [CommRing B] [Algebra k B] (φ : ∀ v : U, H v →ₐ[k] B)
    (v : U) :
    (lift k H φ).comp (single k H v) = φ v := by
  classical
  apply AlgHom.ext
  intro a
  let i : ({v} : Finset U) := ⟨v, Finset.mem_singleton_self _⟩
  change evalLimit k H φ (ofFinset k H {v}
    (singleAlgHom (R := k) (A := fun j : ({v} : Finset U) => H j.val) i a)) = _
  rw [evalLimit_of, evalStage_single]

theorem lift_unique {B : Type uB} [CommRing B] [Algebra k B] (φ : ∀ v : U, H v →ₐ[k] B)
    (F : RestrictedTensor k H →ₐ[k] B) (hF : ∀ v : U, F.comp (single k H v) = φ v) :
    F = lift k H φ :=
  algHom_ext k H fun v => (hF v).trans (lift_comp_single k H φ v).symm

/-! # Character comparison on the whole good locus -/

noncomputable def mapTensor {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) :
    RestrictedTensor k H₁ →ₐ[k] RestrictedTensor k H₂ :=
  lift k H₁ fun v => (single k H₂ v).comp (b v)

theorem mapTensor_comp_single {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) (v : U) :
    (mapTensor k b).comp (single k H₁ v) = (single k H₂ v).comp (b v) :=
  lift_comp_single k H₁ (fun w => (single k H₂ w).comp (b w)) v

theorem mapTensor_id :
    mapTensor k (fun v : U => AlgHom.id k (H v)) = AlgHom.id k (RestrictedTensor k H) := by
  apply algHom_ext
  intro v
  rw [mapTensor_comp_single, AlgHom.comp_id, AlgHom.id_comp]

theorem mapTensor_comp {H₁ H₂ H₃ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)]
    [∀ v, CommRing (H₃ v)] [∀ v, Algebra k (H₃ v)] (b₁ : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (b₂ : ∀ v : U, H₂ v →ₐ[k] H₃ v) :
    (mapTensor k b₂).comp (mapTensor k b₁) = mapTensor k (fun v => (b₂ v).comp (b₁ v)) := by
  apply algHom_ext
  intro v
  rw [AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc, mapTensor_comp_single,
    mapTensor_comp_single, AlgHom.comp_assoc]

noncomputable def globalChar (χ : ∀ v : U, H v →ₐ[k] k) : RestrictedTensor k H →ₐ[k] k :=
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
    rw [funext h]

theorem globalChar_comp_mapTensor {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] (b : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (χ : ∀ v : U, H₂ v →ₐ[k] k) :
    (globalChar k H₂ χ).comp (mapTensor k b) = globalChar k H₁ (fun v => (χ v).comp (b v)) := by
  apply algHom_ext
  intro v
  rw [AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc,
    globalChar_comp_single, globalChar_comp_single]

/-- A single global character equation detects the matching of Satake classes at
every input place. The family of classes may vary with the place. -/
theorem satake_matching_iff {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] {C : U → Type*}
    (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) (χG : ∀ v : U, H₂ v →ₐ[k] k)
    (satakeChar : ∀ v : U, C v → (H₁ v →ₐ[k] k))
    (hsep : ∀ v : U, Function.Injective (satakeChar v)) (sTarget rsSource : ∀ v : U, C v)
    (hlocal : ∀ v : U, (χG v).comp (b v) = satakeChar v (rsSource v)) :
    globalChar k H₁ (fun v => satakeChar v (sTarget v)) =
      (globalChar k H₂ χG).comp (mapTensor k b) ↔
        ∀ v : U, sTarget v = rsSource v := by
  rw [globalChar_comp_mapTensor, globalChar_eq_iff]
  exact forall_congr' fun v => by rw [hlocal v, (hsep v).eq_iff]

/-- Reindexing need not be injective. The target is commutative, so repeated
places simply feed their local characters through the same factor. -/
noncomputable def restrictTensor {V : Type*} (e : V → U) :
    RestrictedTensor k (fun w => H (e w)) →ₐ[k] RestrictedTensor k H :=
  lift k (fun w => H (e w)) (fun w => single k H (e w))

theorem restrictTensor_comp_single {V : Type*} (e : V → U) (w : V) :
    (restrictTensor k H e).comp (single k (fun w => H (e w)) w) = single k H (e w) :=
  lift_comp_single k (fun w => H (e w)) (fun w => single k H (e w)) w

theorem globalChar_comp_restrictTensor {V : Type*} (e : V → U) (χ : ∀ v : U, H v →ₐ[k] k) :
    (globalChar k H χ).comp (restrictTensor k H e) =
      globalChar k (fun w => H (e w)) (fun w => χ (e w)) := by
  apply algHom_ext
  intro w
  rw [AlgHom.comp_assoc, restrictTensor_comp_single, globalChar_comp_single,
    globalChar_comp_single]

theorem mapTensor_comp_restrictTensor {V : Type*} (e : V → U) {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] (b : ∀ v : U, H₁ v →ₐ[k] H₂ v) :
    (mapTensor k b).comp (restrictTensor k H₁ e) =
      (restrictTensor k H₂ e).comp (mapTensor k (fun w : V => b (e w))) := by
  apply algHom_ext
  intro w
  rw [AlgHom.comp_assoc, restrictTensor_comp_single, mapTensor_comp_single,
    AlgHom.comp_assoc, mapTensor_comp_single, ← AlgHom.comp_assoc, restrictTensor_comp_single]

theorem satake_matching_subset {V : Type*} (e : V → U) {H₁ H₂ : U → Type uA}
    [∀ v, CommRing (H₁ v)] [∀ v, Algebra k (H₁ v)]
    [∀ v, CommRing (H₂ v)] [∀ v, Algebra k (H₂ v)] (b : ∀ v : U, H₁ v →ₐ[k] H₂ v)
    (χH : ∀ v : U, H₁ v →ₐ[k] k) (χG : ∀ v : U, H₂ v →ₐ[k] k)
    (h : globalChar k H₁ χH = (globalChar k H₂ χG).comp (mapTensor k b)) :
    globalChar k (fun w => H₁ (e w)) (fun w => χH (e w)) =
      (globalChar k (fun w => H₂ (e w)) (fun w => χG (e w))).comp (mapTensor k (fun w => b (e w))) := by
  rw [← globalChar_comp_restrictTensor, h, AlgHom.comp_assoc, mapTensor_comp_restrictTensor,
    ← AlgHom.comp_assoc, globalChar_comp_restrictTensor]

/-- Evaluating the v-th polynomial at v separates the first two generators. -/
theorem example_poly_single_ne :
    single ℚ (fun _ : ℕ => Polynomial ℚ) 0 Polynomial.X ≠ single ℚ (fun _ : ℕ => Polynomial ℚ) 1 Polynomial.X := by
  let χ (v : ℕ) : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (v : ℚ)
  let F := globalChar ℚ (fun _ : ℕ => Polynomial ℚ) χ
  have hv (v : ℕ) : F (single ℚ (fun _ : ℕ => Polynomial ℚ) v Polynomial.X) = (v : ℚ) :=
    (DFunLike.congr_fun (globalChar_comp_single ℚ _ χ v) Polynomial.X).trans
      (Polynomial.aeval_X (v : ℚ))
  intro h
  have e := congrArg F h
  rw [hv, hv, Nat.cast_zero, Nat.cast_one] at e
  exact zero_ne_one e

end Liuxiv.SphericalHeckeTensor
