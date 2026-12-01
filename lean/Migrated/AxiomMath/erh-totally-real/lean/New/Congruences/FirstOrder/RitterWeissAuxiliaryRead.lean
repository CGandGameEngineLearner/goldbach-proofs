import New.Congruences.FirstOrder.RitterWeissAuxiliaryUnits
import New.Congruences.FirstOrder.RitterWeissOrbitIdeles

/-! # The idèle coordinates at the auxiliary places

Evaluation on every translate of a residual idèle recovers the induced
integral units at an auxiliary place. On distinct decomposition orbits
these evaluations split the attaching map of the enlarged upper term.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap CategoryTheory
open scoped NumberField.AdeleRing MonoidAlgebra Classical

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
local notation "full" => IdeleGroup (𝓞 K) K

private abbrev finiteIncl : (𝔸f K)ˣ →* full :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing K) (𝔸f K))

private theorem placeAt_smul_eq_of_eq (g : G) (w : RWPlace K) {x y : full}
    (h : placeAt (g⁻¹ • w) x = placeAt (g⁻¹ • w) y) :
    placeAt w (g • x) = placeAt w (g • y) := by
  have he := placeAt_smul_eq_one g w (x / y) (by rw [map_div, h, div_self'])
  simpa only [smul_div', map_div, div_eq_one] using he

private theorem at_finiteTransport (g : G) (w : FinPlace K) (x : (𝔸f K)ˣ) :
    ideleAt w (finiteTransport g x) = placeAt (.inl w) (g • finiteIncl x) :=
  (congrArg (ideleAt w) (finitePart_smul g (finiteIncl x))).symm

variable (B : Finset (FinPlace K)) (T : Set (FinPlace K))
    (A : Finset (InfinitePlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)
local notation "hW" => nativeResidual_stable B T hB hT
local notation "res" => residualRep (F := F) W A hW hA
local notation "D(" w ")" => MulAction.stabilizer G (Sum.inl w : RWPlace K)
local notation "U(" w ")" => auxiliaryUnitRep (F := F) w W hW

private def readUnit (w : FinPlace K) : residualSource W A →* auxiliaryUnitsAt w W :=
  (((ideleAt w).comp (W).subtype).comp (MonoidHom.fst _ _)).codRestrict _ fun x ↦ by
    change locIdele w (ideleAt w x.1.val) ∈ W
    refine ⟨⟨?_, ?_⟩, Subgroup.mem_iInf.mpr ?_⟩
    · intro v hv
      by_cases e : v = w
      · subst v
        rw [locIdele_apply_self]
        exact x.1.property.1.1 w hv
      · simp [locIdele_apply_of_ne e]
    · intro v hv
      by_cases e : v = w
      · subst v
        rw [locIdele_apply_self]
        exact x.1.property.1.2 w hv
      · simp [locIdele_apply_of_ne e]
    · intro v
      apply Units.ext
      by_cases e : v.val = w
      · subst w
        exact (locIdele_apply_self _ _).trans
          (congrArg Units.val (Subgroup.mem_iInf.mp x.1.property.2 v))
      · exact locIdele_apply_of_ne e _

private def readUnitHom (w : FinPlace K) :
    Rep.res (D(w)).subtype (Rep.of (res)) ⟶ Rep.of U(w) :=
  Rep.ofHom ⟨(readUnit B T A w).toAdditive.toIntLinearMap, fun s ↦ LinearMap.ext fun x ↦ by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    change ideleAt w (finiteTransport s.val x.toMul.1.val) =
      placeAt (.inl w) (s.val • placeIdele (.inl w) (ideleAt w x.toMul.1.val))
    rw [at_finiteTransport]
    apply placeAt_smul_eq_of_eq
    rw [show s.val⁻¹ • (Sum.inl w : RWPlace K) = Sum.inl w from (D(w)).inv_mem s.property]
    exact (placeAt_self _ _).symm⟩

/-- Evaluation at a single omitted place, equivariant for its decomposition group. -/
def residualUnitAt (w : FinPlace K) (_hw : w ∉ (B : Set (FinPlace K)) ∪ T) :
    Representation.IntertwiningMap ((res).comp (D(w)).subtype) U(w) :=
  (readUnitHom B T A hB hT hA w).hom

theorem residualUnitAt_insert (w : FinPlace K) (hw : w ∉ (B : Set (FinPlace K)) ∪ T)
    (x : Additive (auxiliaryUnitsAt w W)) :
    residualUnitAt B T A hB hT hA w hw (auxiliaryUnitResidual (F := F) w W A hW hA x) = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact locIdele_apply_self w x.toMul.val

variable [NumberField F]

private abbrev readCoind (w : FinPlace K) :=
  Rep.resCoindToHom (D(w)).subtype (Rep.of (res)) (Rep.of U(w)) (readUnitHom B T A hB hT hA w)

/-- Evaluate a residual idèle at the entire decomposition orbit of a place. -/
def residualOrbitRead (w : FinPlace K) :=
  groupLinear (readCoind B T A hB hT hA w ≫ (Rep.indCoindIso (Rep.of U(w))).inv)

omit [NumberField F] in
private theorem readCoind_mk (w v : FinPlace K)
    (k t : G) (a : Additive (auxiliaryUnitsAt v W)) :
    (((readCoind B T A hB hT hA w).hom
      (inducedUnitResidual (F := F) v W A hW hA
        (Representation.IndV.mk (D(v)).subtype U(v) k a))).val t).toMul.val =
      placeAt (.inl w) ((t * k⁻¹) • placeIdele (.inl v) a.toMul.val) := by
  let m := Rep.ofHom (auxiliaryUnitResidual (F := F) v W A hW hA)
  change ideleAt w (finiteTransport t
    (((((Rep.indResAdjunction ℤ (D(v)).subtype).homEquiv (Rep.of U(v)) (Rep.of (res))).symm m).hom
      (Representation.IndV.mk (D(v)).subtype U(v) k a)).toMul.1.val)) = _
  rw [inductionLift_mk]
  change ideleAt w (finiteTransport t (finiteTransport k⁻¹ (locIdele v a.toMul.val))) = _
  rw [← finiteTransport_mul, at_finiteTransport]
  rfl

/-- Reading the orbit of the attached local units is a left inverse. -/
theorem residualOrbitRead_insert (w : FinPlace K) :
    (residualOrbitRead B T A hB hT hA w).comp (inducedUnitResidual (F := F) w W A hW hA) = LinearMap.id := by
  let inc := inducedUnitResidual (F := F) w W A hW hA
  let iso := Rep.indCoindIso (Rep.of U(w))
  let r := readCoind B T A hB hT hA w
  have he : (groupLinear r).comp inc = groupLinear iso.hom := by
    suffices h : (((groupLinear r).comp inc).restrictScalars ℤ) =
        (groupLinear iso.hom).restrictScalars ℤ by
      exact LinearMap.ext fun x ↦ LinearMap.congr_fun h x
    apply Representation.IndV.hom_ext (D(w)).subtype
    intro k
    apply LinearMap.ext
    intro (a : Additive (auxiliaryUnitsAt w W))
    apply Subtype.ext
    funext t
    apply congrArg Additive.ofMul
    apply Subtype.ext
    change ((r.hom (inc (Representation.IndV.mk (D(w)).subtype U(w) k a))).val t).toMul.val = _
    rw [show ((r.hom (inc (Representation.IndV.mk (D(w)).subtype U(w) k a))).val t).toMul.val = _ from
      readCoind_mk B T A hB hT hA w w k t a]
    change placeAt (.inl w) ((t * k⁻¹) • placeIdele (.inl w) a.toMul.val) = ((Rep.indToCoind (Rep.of U(w)) (Representation.IndV.mk (D(w)).subtype U(w) k a)).val t).toMul.val
    by_cases h : (QuotientGroup.rightRel (D(w))).r t k
    · simp [Rep.indToCoind, Representation.IndV.mk, Rep.indToCoindAux, h]
      rfl
    · have hn : (t * k⁻¹)⁻¹ • (Sum.inl w : RWPlace K) ≠ Sum.inl w := fun e ↦ h <|
        QuotientGroup.rightRel_apply.mpr (by simpa only [mul_inv_rev, inv_inv] using (show (t*k⁻¹)⁻¹ ∈ D(w) from e))
      refine (placeAt_smul_eq_one (t*k⁻¹) (.inl w) (placeIdele (.inl w) a.toMul.val) (placeAt_other hn a.toMul.val)).trans ?_
      simp [Rep.indToCoind, Representation.IndV.mk, Rep.indToCoindAux, h]
      rfl
  apply LinearMap.ext
  intro x
  exact (congrArg iso.inv.hom (LinearMap.congr_fun he x)).trans
    (congrArg (fun m : Rep.ind (D(w)).subtype (Rep.of U(w)) ⟶ Rep.ind (D(w)).subtype (Rep.of U(w)) ↦ m.hom x) iso.hom_inv_id)

/-- Evaluation on an auxiliary orbit. -/
abbrev auxiliaryRead (w : FinPlace K) (_hw : w ∉ (B : Set (FinPlace K)) ∪ T) :=
  residualOrbitRead B T A hB hT hA w

theorem auxiliaryRead_self (w : FinPlace K) (hw : w ∉ (B : Set (FinPlace K)) ∪ T) :
    (auxiliaryRead B T A hB hT hA w hw).comp (inducedUnitResidual (F := F) w W A hW hA) = LinearMap.id :=
  residualOrbitRead_insert B T A hB hT hA w

/-- Different Galois orbits have disjoint idèle support. -/
theorem auxiliaryRead_other (w v : FinPlace K) (hw : w ∉ (B : Set (FinPlace K)) ∪ T)
    (hd : ∀ g : G, g • v ≠ w) :
    (auxiliaryRead B T A hB hT hA w hw).comp (inducedUnitResidual (F := F) v W A hW hA) = 0 := by
  let inc := inducedUnitResidual (F := F) v W A hW hA
  let r := readCoind B T A hB hT hA w
  have he : ((groupLinear r).comp inc).restrictScalars ℤ = 0 := by
    apply Representation.IndV.hom_ext (D(v)).subtype
    intro k
    apply LinearMap.ext
    intro (a : Additive (auxiliaryUnitsAt v W))
    apply Subtype.ext
    funext t
    apply congrArg Additive.ofMul
    apply Subtype.ext
    have hn : (t*k⁻¹)⁻¹ • (Sum.inl w : RWPlace K) ≠ Sum.inl v :=
      fun e ↦ hd _ (Sum.inl.inj (inv_smul_eq_iff.mp e).symm)
    exact (readCoind_mk B T A hB hT hA w v k t a).trans
      (placeAt_smul_eq_one (t*k⁻¹) (.inl w) (placeIdele (.inl v) a.toMul.val) (placeAt_other hn a.toMul.val))
  apply LinearMap.ext
  intro x
  let inv := (Rep.indCoindIso (Rep.of U(w))).inv.hom
  exact (congrArg inv (LinearMap.congr_fun he x)).trans (map_zero inv)

/-- A complete orbit reading is zero precisely when every idèle coordinate on that orbit is one. -/
theorem residualOrbitRead_eq_zero (w : FinPlace K) (x : (res).asModule) :
    residualOrbitRead B T A hB hT hA w x = 0 ↔ ∀ g : G, ideleAt (g • w) x.toMul.1.val = 1 := by
  have hc : residualOrbitRead B T A hB hT hA w x = 0 ↔
      ∀ t : G, ideleAt w (finiteTransport t x.toMul.1.val) = 1 := by
    let r := readCoind B T A hB hT hA w
    let iso := Rep.indCoindIso (Rep.of U(w))
    have hi := (Rep.mono_iff_injective iso.inv).mp inferInstance
    constructor
    · intro h t
      have he : r.hom x = 0 := hi (a₁ := r.hom x) (a₂ := 0) (h.trans (map_zero iso.inv.hom).symm)
      exact congrArg (fun z ↦ (z.val t).toMul.val) he
    · intro h
      have he : r.hom x = 0 := Subtype.ext (funext fun t ↦ congrArg Additive.ofMul (Subtype.ext (h t)))
      exact (congrArg iso.inv.hom he).trans (map_zero iso.inv.hom)
  constructor
  · intro hx g
    have h := hc.mp hx g⁻¹
    rw [at_finiteTransport] at h
    have hw' : placeAt (g⁻¹ • (Sum.inl (g • w) : RWPlace K)) (g⁻¹ • finiteIncl x.toMul.1.val) = 1 := by
      rw [show g⁻¹ • (Sum.inl (g • w) : RWPlace K) = Sum.inl w from
        (congrArg Sum.inl (inv_smul_smul g w) : Sum.inl (g⁻¹ • g • w) = (Sum.inl w : RWPlace K))]
      exact h
    have hy := placeAt_smul_eq_one g (Sum.inl (g • w) : RWPlace K) _ hw'
    rw [smul_inv_smul] at hy
    exact hy
  · intro h
    apply hc.mpr
    intro t
    rw [at_finiteTransport]
    apply placeAt_smul_eq_one
    rw [Sum.smul_inl]
    exact h t⁻¹

section Roster

variable {I : Type} [Fintype I] (w : I → FinPlace K)
    (hw : ∀ i, w i ∉ (B : Set (FinPlace K)) ∪ T)
    (hi : Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) (FinPlace K)) (w i)))

private abbrev units (i : I) := rosterUnit (F := F) w W hW i
local instance : ∀ i, AddCommGroup (units B T hB hT w i) := fun _ ↦ inferInstance
local instance : ∀ i, Module ℤ[G] (units B T hB hT w i) := fun _ ↦ inferInstance

/-- Read the product of induced unit modules on the selected finite roster. -/
def rosterRead : (res).asModule →ₗ[ℤ[G]] (∀ i, units B T hB hT w i) :=
  LinearMap.pi fun i ↦ auxiliaryRead B T A hB hT hA (w i) (hw i)

include hi in
/-- Joint evaluation splits the actual residual attaching map. -/
theorem rosterRead_leftInverse : Function.LeftInverse (rosterRead B T A hB hT hA w hw)
    (rosterUnitResidual (F := F) w W hW A hA) := by
  intro x
  funext i
  change auxiliaryRead B T A hB hT hA (w i) (hw i) (sumLocal _ x) = x i
  rw [sumLocal_apply, map_sum, Finset.sum_eq_single i]
  · exact LinearMap.congr_fun (auxiliaryRead_self B T A hB hT hA (w i) (hw i)) (x i)
  · intro j _ hj
    apply LinearMap.congr_fun (auxiliaryRead_other B T A hB hT hA (w i) (w j) (hw i) _) (x j)
    exact fun g hg ↦ hj (hi (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,hg⟩)).symm)
  · simp

omit [Fintype I] in
/-- The complementary residual idèles have trivial finite coordinates at
every conjugate of each auxiliary representative. -/
theorem mem_ker_rosterRead_iff (x : (res).asModule) :
    x ∈ ker (rosterRead B T A hB hT hA w hw) ↔
      ∀ i (g : G), ideleAt (g • w i) x.toMul.1.val = 1 := by
  constructor
  · intro hx i
    exact (residualOrbitRead_eq_zero B T A hB hT hA (w i) x).mp (congrFun hx i)
  · intro hx
    exact funext fun i ↦ (residualOrbitRead_eq_zero B T A hB hT hA (w i) x).mpr (hx i)

end Roster
end New.OddPart.RitterWeiss.Tate
