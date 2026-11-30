import Lib.Tate.IdeleGroups.GaloisOnAdeles.Places
import New.Congruences.FirstOrder.RitterWeissRayCone

/-!
# Conjugate local factors in the Ritter–Weiss comparison

We use the Galois action on the full idèle class group from global class
field theory. Its diagonal quotient agrees definitionally with the class
group used in the comparison cone.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

/-- The class field theory representation on integral idèle class coefficients. -/
abbrev galoisClassRep (F K : Type) [Field F] [Field K] [NumberField K] [Algebra F K] :
    Representation ℤ (K ≃ₐ[F] K) (Additive (IdeleClassGroup (𝓞 K) K)) :=
  Representation.ofMulDistribMulAction (K ≃ₐ[F] K) (GroundTheory.Global.IdeleClassGroup K)

/-- Finite and infinite places indexing the individual arithmetic local complexes. -/
abbrev RWPlace (K : Type) [Field K] [NumberField K] := FinPlace K ⊕ InfinitePlace K

/-- The multiplicative group of the completion at a place. -/
def localFactor : RWPlace K → CommGrpCat
  | .inl w => CommGrpCat.of (LocField w)ˣ
  | .inr w => CommGrpCat.of w.Completionˣ

/-- The idèle supported at one place. -/
def placeIdele : (w : RWPlace K) → localFactor w →* IdeleGroup (𝓞 K) K
  | .inl w => (Units.map (MonoidHom.inr (InfiniteAdeleRing K) (𝔸f K))).comp (locIdele w)
  | .inr w => IdeleGroup.ofCompletion (𝓞 K) K w

/-- Read a single local component of a full idèle. -/
def placeAt : (w : RWPlace K) → IdeleGroup (𝓞 K) K →* localFactor w
  | .inl w => (ideleAt w).comp (finitePart K)
  | .inr w => infiniteAt w

theorem placeAt_self (w : RWPlace K) (x : localFactor w) : placeAt w (placeIdele w x) = x := by
  cases w with
  | inl v => exact ideleAt_locIdele _ _
  | inr v =>
    classical
    exact Units.ext (Pi.mulSingle_eq_same (M := InfinitePlace.Completion) v x.val)

theorem placeAt_other {u w : RWPlace K} (h : u ≠ w) (x : localFactor w) :
    placeAt u (placeIdele w x) = 1 := by
  cases u with
  | inl u =>
    cases w with
    | inl w => exact ideleAt_locIdele_of_ne (fun e ↦ h (congrArg Sum.inl e)) _
    | inr w => rfl
  | inr u =>
    cases w with
    | inl w => rfl
    | inr w =>
      classical
      exact Units.ext (Pi.mulSingle_eq_of_ne (M := InfinitePlace.Completion)
        (fun e ↦ h (congrArg Sum.inr e)) x.val)

theorem fullIdele_ext {x y : IdeleGroup (𝓞 K) K} (h : ∀ w, placeAt w x = placeAt w y) : x = y := by
  apply Units.ext
  apply Prod.ext
  · exact funext fun w ↦ congrArg Units.val (h (.inr w))
  · exact Subtype.ext (funext fun w ↦ congrArg Units.val (h (.inl w)))

/-- The transported local component is one wherever the old component at
the inverse conjugate place was one. -/
theorem placeAt_smul_eq_one (g : K ≃ₐ[F] K) (w : RWPlace K) (x : IdeleGroup (𝓞 K) K)
    (h : placeAt (g⁻¹ • w) x = 1) : placeAt w (g • x) = 1 := by
  cases w with
  | inl w =>
    apply Units.ext
    change (g • x.val).2 w = 1
    rw [smul_snd]
    have hv : x.val.2 (comapPrime g.toRingEquiv w) = 1 := by
      rw [comapPrime_eq_inv_smul]
      exact congrArg Units.val h
    rw [hv, map_one]
  | inr w =>
    apply Units.ext
    change (g • x.val).1 w = 1
    rw [smul_fst]
    have hv := (congrArg (fun t : InfinitePlace K ↦ x.val.1 t = 1) (comap_eq_inv_smul g w)).mpr
      (congrArg Units.val h)
    exact (congrArg (infiniteCompletionMap g.toRingEquiv w) hv).trans (map_one _)

/-- Transport a completion unit to the conjugate place by Galois action. -/
def conjugateUnit (g : K ≃ₐ[F] K) (w v : RWPlace K) : localFactor w →* localFactor v :=
  (placeAt v).comp ((MulDistribMulAction.toMonoidHom (IdeleGroup (𝓞 K) K) g).comp (placeIdele w))

/-- In the inverse-place coordinates of class field theory, conjugation
on finite local units is the induced homomorphism of adic completions. -/
theorem conjugateUnit_finite (g : K ≃ₐ[F] K) (w : FinPlace K)
    (a : (LocField (comapPrime g.toRingEquiv w))ˣ) :
    ((conjugateUnit g (.inl (comapPrime g.toRingEquiv w)) (.inl w) a : (LocField w)ˣ)).val =
      finiteCompletionMap g.toRingEquiv w a.val := by
  let u := comapPrime g.toRingEquiv w
  change (g • (placeIdele (.inl u) a).val).2 w = _
  rw [smul_snd]
  exact congrArg (finiteCompletionMap g.toRingEquiv w) (locIdele_apply_self u a)

/-- At an infinite place the same transport is the archimedean completion
map used by the fundamental-class action. -/
theorem conjugateUnit_infinite (g : K ≃ₐ[F] K) (w : InfinitePlace K)
    (a : (w.comap (g.toRingEquiv : K →+* K)).Completionˣ) :
    ((conjugateUnit g (.inr (w.comap (g.toRingEquiv : K →+* K))) (.inr w) a : w.Completionˣ)).val =
      infiniteCompletionMap g.toRingEquiv w a.val := by
  let u := w.comap (g.toRingEquiv : K →+* K)
  change (g • (placeIdele (.inr u) a).val).1 w = _
  rw [smul_fst]
  exact congrArg (infiniteCompletionMap g.toRingEquiv w) (congrArg Units.val (placeAt_self (.inr u) a))

/-- The full idèle class field action transports each single-place embedding. -/
theorem placeIdele_conjugateUnit (g : K ≃ₐ[F] K) {w v : RWPlace K} (e : g • w = v)
    (a : localFactor w) : placeIdele v (conjugateUnit g w v a) = g • placeIdele w a := by
  subst v
  apply fullIdele_ext
  intro u
  by_cases h : u = g • w
  · subst u
    exact placeAt_self _ _
  · rw [placeAt_other h, placeAt_smul_eq_one]
    exact placeAt_other (fun he ↦ h ((inv_smul_eq_iff.mp he))) _


theorem placeIdele_injective (w : RWPlace K) : Function.Injective (placeIdele w) :=
  Function.LeftInverse.injective (placeAt_self w)

theorem conjugateUnit_surjective (g : K ≃ₐ[F] K) {w v : RWPlace K} (h : g • w = v) :
    Function.Surjective (conjugateUnit g w v) := by
  intro x
  refine ⟨conjugateUnit g⁻¹ v w x, placeIdele_injective v ?_⟩
  rw [placeIdele_conjugateUnit g h, placeIdele_conjugateUnit g⁻¹ (inv_smul_eq_iff.mpr h.symm),
    smul_inv_smul]

/-- Galois conjugation on the units of an individual completion. -/
def localRep (w : RWPlace K) : Representation ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)
    (Additive (localFactor w)) where
  toFun g := (conjugateUnit g.val w w).toAdditive.toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ congrArg Additive.ofMul (placeIdele_injective w (by
    change placeIdele w (conjugateUnit (1 : K ≃ₐ[F] K) w w x.toMul) = _
    rw [placeIdele_conjugateUnit _ (one_smul _ w), one_smul]
    rfl))
  map_mul' g h := LinearMap.ext fun x ↦ congrArg Additive.ofMul (placeIdele_injective w (by
    change placeIdele w (conjugateUnit (g * h).val w w x.toMul) =
      placeIdele w (conjugateUnit g.val w w (conjugateUnit h.val w w x.toMul))
    rw [placeIdele_conjugateUnit _ (g * h).property, placeIdele_conjugateUnit _ g.property,
      placeIdele_conjugateUnit _ h.property]
    exact mul_smul g.val h.val _))

/-- The arithmetic homomorphism from the local units to global idèle classes. -/
def placeClass (w : RWPlace K) : localFactor w →* IdeleClassGroup (𝓞 K) K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp (placeIdele w)

theorem placeClass_conjugateUnit (g : K ≃ₐ[F] K) {w v : RWPlace K} (h : g • w = v)
    (x : localFactor w) : placeClass v (conjugateUnit g w v x) = GroundTheory.Global.ideleClassAut F K g (placeClass w x) := by
  exact (congrArg (GroundTheory.Global.IdeleClassGroup.mk K) (placeIdele_conjugateUnit g h x)).trans
    (GroundTheory.Global.smul_mk g _).symm

/-- Local-to-global map of integral representations over the decomposition group. -/
def placeIntertwiner (w : RWPlace K) : (localRep (F := F) w).IntertwiningMap
    ((galoisClassRep F K).comp (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype) :=
  ⟨(placeClass w).toAdditive.toIntLinearMap, fun g ↦ LinearMap.ext fun x ↦
    congrArg Additive.ofMul (placeClass_conjugateUnit g.val g.property x.toMul)⟩

/-- The range required in the idèlic cone at every conjugate of a chosen place. -/
theorem galois_local_range (g : K ≃ₐ[F] K) {w v : RWPlace K} (h : g • w = v) :
    let ρ := galoisClassRep F K
    LinearMap.range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (placeIntertwiner (F := F) w).toLinearMap) =
      classSubmodule ρ (placeClass v).range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨conjugateUnit g w v x.toMul, placeClass_conjugateUnit g h x.toMul⟩
  · rintro y ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := conjugateUnit_surjective g h x
    exact ⟨Additive.ofMul a, (placeClass_conjugateUnit g h a).symm.trans hx⟩


section Orbits

variable (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K))

/-- Underlying place of an exceptional-place index. -/
def indexedPlace : B ⊕ A → RWPlace K := Sum.map Subtype.val Subtype.val

theorem indexedPlace_injective : Function.Injective (indexedPlace B A) :=
  Subtype.val_injective.sumMap Subtype.val_injective

theorem range_placeClass_indexed (i : B ⊕ A) :
    (placeClass (indexedPlace B A i)).range = exceptionalImage B A i := by cases i <;> rfl

/-- Galois orbits that meet the set of exceptional places. -/
abbrev exceptionalOrbits := Set.range (fun i : B ⊕ A ↦
  (Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) _) (indexedPlace B A i)))

/-- The orbit containing a designated exceptional place. -/
def orbitOf (i : B ⊕ A) : exceptionalOrbits (F := F) B A := ⟨_, i, rfl⟩

variable (i₀ : B ⊕ A)

/-- Choose the designated place in its own orbit, so that its decomposition
group contains the given complex conjugation. -/
def chosenPlace (j : exceptionalOrbits (F := F) B A) : B ⊕ A := by
  classical
  exact if j = orbitOf B A i₀ then i₀ else j.property.choose

@[simp] theorem chosenPlace_orbitOf : chosenPlace B A i₀ (orbitOf (F := F) B A i₀) = i₀ := by
  classical
  simp [chosenPlace]

theorem chosenPlace_spec (j : exceptionalOrbits (F := F) B A) :
    Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) _) (indexedPlace B A (chosenPlace B A i₀ j)) = j.val := by
  classical
  by_cases h : j = orbitOf B A i₀
  · subst j
    rw [chosenPlace_orbitOf]
    rfl
  · simpa [chosenPlace, h] using j.property.choose_spec

variable (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)

/-- Conjugates of chosen places with their exceptional-set membership. -/
def translatedPlace (j : exceptionalOrbits (F := F) B A) (g : K ≃ₐ[F] K) : B ⊕ A :=
  Sum.map (fun v : B ↦ (⟨g • v.val, hB g v.val v.property⟩ : B))
    (fun w : A ↦ (⟨g • w.val, hA g w.val w.property⟩ : A)) (chosenPlace B A i₀ j)

theorem indexedPlace_translated (j : exceptionalOrbits (F := F) B A) (g : K ≃ₐ[F] K) :
    g • indexedPlace B A (chosenPlace B A i₀ j) = indexedPlace B A (translatedPlace B A i₀ hB hA j g) := by
  unfold translatedPlace
  cases chosenPlace B A i₀ j <;> rfl

theorem translatedPlace_cover (i : B ⊕ A) :
    ∃ j g, translatedPlace B A i₀ hB hA j g = i := by
  let j : exceptionalOrbits (F := F) B A := ⟨_, i, rfl⟩
  have he : Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) _) (indexedPlace B A i) =
      Quotient.mk _ (indexedPlace B A (chosenPlace B A i₀ j)) := (chosenPlace_spec B A i₀ j).symm
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  exact ⟨j, g, indexedPlace_injective B A ((indexedPlace_translated B A i₀ hB hA j g).symm.trans hg)⟩

abbrev orbitPlace (j : exceptionalOrbits (F := F) B A) := indexedPlace B A (chosenPlace B A i₀ j)

abbrev orbitDecomposition (j : exceptionalOrbits (F := F) B A) :=
  MulAction.stabilizer (K ≃ₐ[F] K) (orbitPlace B A i₀ j)

/-- Send a coset of the decomposition group to the corresponding exceptional place. -/
def cosetPlace (j : exceptionalOrbits (F := F) B A)
    (x : (K ≃ₐ[F] K) ⧸ orbitDecomposition B A i₀ j) : B ⊕ A :=
  Quotient.liftOn x (translatedPlace B A i₀ hB hA j) fun g k e ↦ by
    apply indexedPlace_injective B A
    rw [← indexedPlace_translated, ← indexedPlace_translated]
    let f := (MulAction.orbitEquivQuotientStabilizer (K ≃ₐ[F] K) (orbitPlace B A i₀ j)).symm
    exact congrArg (fun t ↦ (f t).val) (Quotient.sound e)

private theorem orbitOf_cosetPlace (j : exceptionalOrbits (F := F) B A)
    (x : (K ≃ₐ[F] K) ⧸ orbitDecomposition B A i₀ j) :
    orbitOf B A (cosetPlace B A i₀ hB hA j x) = j := by
  induction x using Quotient.inductionOn with
  | _ g =>
    apply Subtype.ext
    refine Eq.trans ?_ (chosenPlace_spec B A i₀ j)
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, indexedPlace_translated B A i₀ hB hA j g⟩)

private theorem cosetPlace_injective (j : exceptionalOrbits (F := F) B A) :
    Function.Injective (cosetPlace B A i₀ hB hA j) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ g =>
    induction y using Quotient.inductionOn with
    | _ k =>
      intro h
      apply (MulAction.orbitEquivQuotientStabilizer (K ≃ₐ[F] K) (orbitPlace B A i₀ j)).symm.injective
      apply Subtype.ext
      exact (indexedPlace_translated B A i₀ hB hA j g).trans
        ((congrArg (indexedPlace B A) h).trans (indexedPlace_translated B A i₀ hB hA j k).symm)

/-- Each exceptional place occurs exactly once in the disjoint union of
the coset spaces used by the Ritter–Weiss permutation lattice. -/
def exceptionalCosetEquiv :
    (Σ j, (K ≃ₐ[F] K) ⧸ orbitDecomposition B A i₀ j) ≃ B ⊕ A :=
  Equiv.ofBijective (fun x ↦ cosetPlace B A i₀ hB hA x.1 x.2) <| by
    constructor
    · rintro ⟨j, x⟩ ⟨k, y⟩ h
      have ejk : j = k := (orbitOf_cosetPlace B A i₀ hB hA j x).symm.trans
        ((congrArg (orbitOf B A) h).trans (orbitOf_cosetPlace B A i₀ hB hA k y))
      subst k
      exact congrArg (Sigma.mk j) (cosetPlace_injective B A i₀ hB hA j h)
    · intro i
      obtain ⟨j, g, rfl⟩ := translatedPlace_cover B A i₀ hB hA i
      exact ⟨⟨j, g⟩, rfl⟩

@[simp] theorem exceptionalCosetEquiv_mk (j : exceptionalOrbits (F := F) B A) (g : K ≃ₐ[F] K) :
    exceptionalCosetEquiv B A i₀ hB hA ⟨j, g⟩ = translatedPlace B A i₀ hB hA j g := rfl

theorem exceptionalCosetEquiv_smul (g : K ≃ₐ[F] K) (j : exceptionalOrbits (F := F) B A)
    (x : (K ≃ₐ[F] K) ⧸ orbitDecomposition B A i₀ j) :
    indexedPlace B A (exceptionalCosetEquiv B A i₀ hB hA ⟨j, g • x⟩) =
      g • indexedPlace B A (exceptionalCosetEquiv B A i₀ hB hA ⟨j, x⟩) := by
  induction x using Quotient.inductionOn with
  | _ k =>
    exact (indexedPlace_translated B A i₀ hB hA j (g*k)).symm.trans
      ((mul_smul g k _).trans (congrArg (g • ·) (indexedPlace_translated B A i₀ hB hA j k)))

/-- The complete local range calculation for the exceptional-place caller. -/
theorem exceptional_local_range (j : exceptionalOrbits (F := F) B A) (g : K ≃ₐ[F] K) :
    let ρ := galoisClassRep F K
    let w := indexedPlace B A (chosenPlace B A i₀ j)
    LinearMap.range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (placeIntertwiner (F := F) w).toLinearMap) =
      classSubmodule ρ (exceptionalImage B A (translatedPlace B A i₀ hB hA j g)) := by
  exact (galois_local_range g (indexedPlace_translated B A i₀ hB hA j g)).trans
    (congrArg (classSubmodule (galoisClassRep F K)) (range_placeClass_indexed B A _))

end Orbits
end New.OddPart.RitterWeiss.Tate
