import New.Congruences.FirstOrder.RitterWeissAuxiliaryUnits

/-!
# The valuation of the auxiliary local Tate extension

At a finite place off the exceptional and smoothing sets, reduction by the
local units applies the normalized valuation to the coefficient of the
local Tate extension. Induction to the global group preserves this quotient.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap NumberField CategoryTheory GroundTheory.Global.AdeleBaseChange
open scoped MonoidAlgebra DiscreteCoefficients NumberField.AdeleRing

private def quotientInducedMap {G : Type} [Group G] (D : Subgroup G) [D.FiniteIndex]
    {U V T : Rep ℤ D} (j : U ⟶ V) (q : V ⟶ T) (hex : Function.Exact j.hom q.hom)
    (hs : Function.Surjective q.hom) :
    ((Rep.ind D.subtype V).ρ.asModule ⧸ range (inducedMap D j)) ≃ₗ[ℤ[G]] (Rep.ind D.subtype T).ρ.asModule := by
  have hq : Epi q := (Rep.epi_iff_surjective q).2 hs
  have hs' : Function.Surjective (inducedMap D q) :=
    (Rep.epi_iff_surjective ((Rep.indFunctor ℤ D.subtype).map q)).1 inferInstance
  have hex' : Function.Exact (inducedMap D j) (inducedMap D q) := exact_induced D j q hex
  exact hex'.linearEquivOfSurjective hs'

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
variable (w : FinPlace K)
local notation "D" => MulAction.stabilizer G (Sum.inl w : RWPlace K)

/-- The additive order on the multiplicative group of the completion,
taking the value one on a uniformizer. -/
def localOrder : Additive (LocField w)ˣ →+ ℤ where
  toFun x := -WithZero.log (Valued.v x.toMul.val)
  map_zero' := by simp
  map_add' x y := by
    change -WithZero.log (Valued.v (x.toMul.val * y.toMul.val)) = _
    rw [map_mul, WithZero.log_mul (by simp) (by simp), neg_add]

theorem localOrder_uniformizer : localOrder w (Additive.ofMul (uniformizer w)) = 1 := by
  change -WithZero.log (Valued.v (uniformizer w).val) = 1
  rw [v_uniformizer, WithZero.log_exp, neg_neg]

theorem localOrder_surjective : Function.Surjective (localOrder w) := fun n ↦
  ⟨n • Additive.ofMul (uniformizer w), by simp [map_zsmul, localOrder_uniformizer]⟩

/-- The normalized local order vanishes precisely on integral units. -/
theorem localOrder_eq_zero (x : (LocField w)ˣ) :
    localOrder w (Additive.ofMul x) = 0 ↔ Valued.v x.val = 1 := by
  change -WithZero.log (Valued.v x.val) = 0 ↔ _
  constructor
  · intro h
    rw [← WithZero.exp_log (show Valued.v x.val ≠ 0 by simp), neg_eq_zero.mp h, WithZero.exp_zero]
  · intro h
    simp [h]

/-- Equivariance of the normalized valuation for the decomposition subgroup. -/
def localOrderMap : (localRep (K := K) (F := F) (.inl w)).IntertwiningMap
    (Representation.trivial ℤ D ℤ) :=
  ⟨(localOrder w).toIntLinearMap, fun s ↦ LinearMap.ext fun x ↦ by
    change -WithZero.log (Valued.v (conjugateUnit s.val (.inl w) (.inl w) x.toMul).val) =
      -WithZero.log (Valued.v x.toMul.val)
    have hfix : s.val⁻¹ • w = w := Sum.inl.inj s⁻¹.property
    have hp : w.comap s.val.toRingHom = w := (comapPrime_eq_inv_smul s.val w).trans hfix
    have h := congrArg (finitePart K)
      (placeIdele_conjugateUnit (K := K) s.val (w := .inl w) (v := .inl w) s.property x.toMul)
    have h' := congrArg (fun a : (𝔸f K)ˣ ↦ a.val w)
      (h.trans (finitePart_smul s.val (placeIdele (.inl w) x.toMul)))
    change (locIdele w (conjugateUnit s.val (.inl w) (.inl w) x.toMul)).val w =
      (finiteTransport s.val (locIdele w x.toMul)).val w at h'
    let y : (LocField w)ˣ := conjugateUnit s.val (.inl w) (.inl w) x.toMul
    have he : y.val = locMap s.val.toRingHom hp ((locIdele w x.toMul).val w) :=
      (locIdele_apply_self w y).symm.trans (h'.trans (adeleMap_apply _ hp _))
    have hv := v_locMap_eq_of_surjective s.val.toRingHom hp s.val.surjective ((locIdele w x.toMul).val w)
    exact congrArg (fun v ↦ -WithZero.log v) ((congrArg Valued.v he).trans
      (hv.trans (congrArg Valued.v (locIdele_apply_self w x.toMul))))⟩

variable [NumberField F]
local instance : Fintype (D) := Fintype.ofFinite _
variable (t : New.Z2 (localRep (K := K) (F := F) (.inl w)))

/-- The integral 2-cocycle given by applying the local valuation. -/
def valuationCocycle : New.Z2 (Representation.trivial ℤ D ℤ) :=
  ⟨fun a ↦ localOrderMap (F := F) w (t.val a), (continuous_of_discreteTopology.comp t.property.1),
    fun g h k ↦ by dsimp only; rw [t.property.2 g h k, map_add, map_sub, (localOrderMap (F := F) w).isIntertwining]⟩

/-- Valuation on the coefficient and the identity on the augmentation ideal. -/
def valuationTateMap : (action t).IntertwiningMap (action (valuationCocycle (F := F) w t)) :=
  ⟨(localOrderMap (F := F) w).toLinearMap.prodMap LinearMap.id, fun s ↦ LinearMap.ext fun x ↦ by
    refine Prod.ext ?_ rfl
    change localOrderMap (F := F) w ((localRep (K := K) (F := F) (.inl w)) s x.1 +
      ∑ i, x.2.val i • t.val (s, i)) = (Representation.trivial ℤ (D) ℤ) s (localOrderMap (F := F) w x.1) +
        ∑ i, x.2.val i • localOrderMap (F := F) w (t.val (s, i))
    rw [map_add, map_sum, (localOrderMap (F := F) w).isIntertwining]
    simp only [map_zsmul]⟩

theorem valuationTateMap_surjective : Function.Surjective (valuationTateMap (F := F) w t) := by
  rintro ⟨n, a⟩
  obtain ⟨y, hy⟩ := localOrder_surjective w n
  exact ⟨(y, a), Prod.ext hy rfl⟩

variable (W : Subgroup (𝔸f K)ˣ)
variable (hW : ∀ (g : K ≃ₐ[F] K) (x : (𝔸f K)ˣ), x ∈ W → finiteTransport g x ∈ W)

/-- The kernel of the map of local extensions is exactly the original local units. -/
theorem exact_unit_valuationTate (hker : ∀ a, a ∈ auxiliaryUnitsAt w W ↔ Valued.v a.val = 1) :
    Function.Exact (fun u : Additive (auxiliaryUnitsAt w W) ↦
      (Additive.ofMul u.toMul.val, (0 : Delta (D))))
      (fun a : Additive (LocField w)ˣ × Delta (D) ↦ (localOrder w a.1, a.2)) := by
  rintro ⟨a, x⟩
  refine Iff.intro ?_ ?_
  · intro h
    have ha : localOrder w a = 0 := congrArg Prod.fst h
    have hx : x = 0 := congrArg Prod.snd h
    exact ⟨Additive.ofMul ⟨a.toMul, (hker a.toMul).2
      ((localOrder_eq_zero w a.toMul).1 ha)⟩, Prod.ext rfl hx.symm⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact Prod.ext ((localOrder_eq_zero w u.toMul.val).2
      ((hker _).1 u.toMul.property)) rfl

/-- Over the global integral group ring, each extra lower coordinate is
the induced Tate extension for the valuation of the local class. -/
def inducedUnitQuotientEquiv (hker : ∀ a, a ∈ auxiliaryUnitsAt w W ↔ Valued.v a.val = 1) :
    ((Rep.ind (D).subtype (Rep.of (action t))).ρ.asModule ⧸
      range (inducedUnitInclusion (F := F) w W hW t)) ≃ₗ[ℤ[G]]
      (Rep.ind (D).subtype (Rep.of (action (valuationCocycle (F := F) w t)))).ρ.asModule :=
  quotientInducedMap (D) (auxiliaryUnitTateHom (F := F) w W hW t) (Rep.ofHom (valuationTateMap (F := F) w t))
    (exact_unit_valuationTate (F := F) w W hker) (valuationTateMap_surjective (F := F) w t)

end New.OddPart.RitterWeiss.Tate
