import New.Congruences.FirstOrder.RitterWeissAuxiliaryRead

/-! # The residual idèles as the product of their Galois-orbit modules

All infinite places are marked. Every remaining finite coordinate is an
integral unit, so one can assemble an arbitrary family, one idèle per orbit.
In particular the decomposition is a product even for an infinite set of
unmarked primes. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing MonoidAlgebra Classical

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K)) (T : Set (FinPlace K))
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)

private theorem residual_valuation (a : W) (w : FinPlace K) : Valued.v (a.val.val w) = 1 := by
  by_cases h : w ∈ B
  · have e : ideleAt w a.val = 1 := Subgroup.mem_iInf.mp a.property.2 ⟨w, h⟩
    rw [show a.val.val w = 1 from congrArg Units.val e, map_one]
  by_cases h' : w ∈ T
  · exact valued_eq_one_of_sub_one_lt_one (a.property.1.1 w h')
  exact a.property.1.2 w (fun hv ↦ hv.elim h h')

/-- Each coordinate may be selected from a different residual idèle. All
coordinates are integral units and the ray congruences are placewise. -/
private theorem exists_residual_coordinates (a : FinPlace K → W) :
    ∃ x : W, ∀ w, ideleAt w x.val = ideleAt w (a w).val := by
  let val : 𝔸f K := ⟨fun w ↦ (a w).val.val w,
    Filter.Eventually.of_forall fun w ↦ (residual_valuation B T (a w) w).le⟩
  let inv : 𝔸f K := ⟨fun w ↦ ((a w).val⁻¹).val w,
    Filter.Eventually.of_forall fun w ↦ (residual_valuation B T (a w)⁻¹ w).le⟩
  let u : (𝔸f K)ˣ :=
    ⟨val, inv, Subtype.ext (funext fun w ↦ (show (a w).val.val w * (a w).val.inv w = 1 from (ideleAt w (a w).val).val_inv)),
      Subtype.ext (funext fun w ↦ (show (a w).val.inv w * (a w).val.val w = 1 from (ideleAt w (a w).val).inv_val))⟩
  have he (w : FinPlace K) : ideleAt w u = ideleAt w (a w).val := Units.ext rfl
  refine ⟨⟨u, ⟨⟨fun w hw ↦ (a w).property.1.1 w hw, fun w hw ↦ (a w).property.1.2 w hw⟩,
    Subgroup.mem_iInf.mpr fun v ↦ ?_⟩⟩, he⟩
  exact (he v.val).trans (Subgroup.mem_iInf.mp (a v.val).property.2 v)

variable {F : Type} [Field F] [NumberField F] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
variable (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
local notation "hW" => nativeResidual_stable B T hB hT
local notation "A" => (Finset.univ : Finset (InfinitePlace K))
omit [NumberField F] in
private theorem markedArch_stable (g : G) (v : InfinitePlace K) (_ : v ∈ A) : g • v ∈ A :=
  Finset.mem_univ _
local notation "hA" => markedArch_stable (F := F) (K := K)
local notation "res" => residualRep (F := F) W A hW hA
local notation "Orb" => Quotient (MulAction.orbitRel G (FinPlace K))
private abbrev orbitNumber (v : FinPlace K) : Orb := Quotient.mk _ v
private abbrev orbitTerm (i : Orb) :=
  (Rep.ind (MulAction.stabilizer G (Sum.inl i.out : RWPlace K)).subtype
    (Rep.of (auxiliaryUnitRep (F := F) i.out W hW))).ρ.asModule
private local instance : ∀ i : Orb, AddCommGroup (orbitTerm B T hB hT i) := fun _ ↦ inferInstance
private local instance : ∀ i : Orb, Module ℤ[G] (orbitTerm B T hB hT i) := fun _ ↦ inferInstance
local notation "read(" w ")" => residualOrbitRead B T A hB hT hA w

private theorem read_eq_iff (w : FinPlace K) (x y : (res).asModule) :
    read(w) x = read(w) y ↔ ∀ g : G, ideleAt (g • w) x.toMul.1.val = ideleAt (g • w) y.toMul.1.val := by
  rw [← sub_eq_zero, ← map_sub, residualOrbitRead_eq_zero]
  apply forall_congr'
  intro g
  change ideleAt (g • w) (x.toMul.1.val / y.toMul.1.val) = 1 ↔ _
  rw [map_div, div_eq_one]

/-- Decompose the actual residual module into integral induced modules, one
for each finite-place orbit. Smoothing and marked coordinates are included. -/
def residualOrbitEquiv : (res).asModule ≃ₗ[ℤ[G]] (∀ i : Orb, orbitTerm B T hB hT i) := by
  let f : (res).asModule →ₗ[ℤ[G]] (∀ i : Orb, orbitTerm B T hB hT i) := LinearMap.pi fun i : Orb ↦ read(i.out)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Additive.toMul.injective
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      apply Subtype.ext
      funext v
      let i : Orb := orbitNumber (F := F) v
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq i).symm)
      have he := (read_eq_iff B T hB hT i.out x y).mp (congrFun h i) g
      change g • i.out = v at hg
      rw [hg] at he
      exact congrArg Units.val he
    · exact funext fun v ↦ (v.property (Finset.mem_univ _)).elim
  · intro u
    let a (i : Orb) : (res).asModule := inducedUnitResidual (F := F) i.out W A hW hA (u i)
    obtain ⟨x, hx⟩ := exists_residual_coordinates B T (fun v ↦ (a (orbitNumber (F := F) v)).toMul.1)
    let z : (res).asModule := Additive.ofMul (x, 1)
    refine ⟨z, funext fun i ↦ ?_⟩
    have he : read(i.out) z = read(i.out) (a i) := by
      apply (read_eq_iff B T hB hT i.out z (a i)).mpr
      intro g
      have hv : orbitNumber (F := F) (g • i.out) = i :=
        (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)).trans (Quotient.out_eq i)
      exact (hx (g • i.out)).trans (congrArg (fun j : Orb ↦ ideleAt (g • i.out) (a j).toMul.1.val) hv)
    exact he.trans (LinearMap.congr_fun (residualOrbitRead_insert B T A hB hT hA i.out) (u i))

end New.OddPart.RitterWeiss.Tate
