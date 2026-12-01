import New.Congruences.FirstOrder.RibetLayerEuler
import New.Congruences.FirstOrder.LayerFieldCM

/-! # Finite and archimedean orbits of the marked cyclotomic layer -/

noncomputable section
namespace New.OddPart.SelmerLayer

open IsDedekindDomain New NumberField New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped Pointwise
open GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal
variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
attribute [local instance] ribetLayerCommGroup layerBaseAlgebra isGalois_layer_over_real
local notation "F" => maximalRealSubfield E
local notation "H" => layerField p E b
local notation "G" => RibetLayerGroup p E b
local notation "c" => layerConjugation p E b
local notation "res" => (AlgEquiv.restrictNormalHom H : Gal(Ω/F) →* G)
local notation "A" => (Finset.univ : Finset (InfinitePlace H))
local instance : @IsScalarTower (maximalRealSubfield E) (layerField p E b) Ω
    Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) («A» := Ω) fun _ ↦ rfl

/-- The prime of the layer cut out by the chosen absolute prolongation. -/
def aboveMarked (v : FinPlace F) : FinPlace H :=
  (v.isPlaceOver_placeOver.exists_above (L := H)).choose

omit [IsCMField E] in
theorem aboveMarked_spec (v : FinPlace F) :
    IsPlaceOver (placeOver v) (aboveMarked (p := p) (b := b) v) ∧ (aboveMarked (p := p) (b := b) v).below F = v :=
  (v.isPlaceOver_placeOver.exists_above (L := H)).choose_spec

variable (V : Finset (FinPlace (maximalRealSubfield E)))
local notation "B" => layerFinitePlaces p E b V
local notation "J" => exceptionalOrbits («F» := F) B A
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := p) (E := E) b) (Finset.mem_univ _) : A) : B ⊕ A)
local notation "w" => (aboveMarked (p := p) (b := b) (E := E))
local notation "S" => layerOrbitDecomposition p E b V

/-- The exceptional orbit selected by the absolute prolongation of a marked prime. -/
def markedOrbit (v : V) : J := orbitOf B A (Sum.inl ⟨w v.val, by
  apply (Set.Finite.mem_toFinset _).mpr
  change (w v.val).below F ∈ V
  rw [(aboveMarked_spec (p := p) (b := b) v.val).2]
  exact v.property⟩)

omit [IsCMField E] in
private theorem below_smul (g : G) (y : FinPlace H) : (g • y).below F = y.below F :=
  (below_eq_iff _ _).mpr (finiteSmoothing_stable (y.below F) g y ((below_eq_iff _ _).mp rfl))

omit [IsCMField E] in
theorem markedOrbit_injective : Function.Injective (markedOrbit (p := p) (b := b) V) := by
  intro v u h
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val h))
  have he : g • w u.val = w v.val := Sum.inl.inj hg
  exact Subtype.ext ((aboveMarked_spec (p := p) (b := b) v.val).2.symm.trans
    ((congrArg (FinPlace.below F) he.symm).trans ((below_smul g _).trans (aboveMarked_spec (p := p) (b := b) u.val).2)))

omit [IsCMField E] in
private theorem chosenOrbit (j : J) :
    Quotient.mk (MulAction.orbitRel G _) (orbitPlace B A i₀ j) = j.val := by
  classical
  by_cases h : j = orbitOf B A i₀
  · subst j
    rw [orbitPlace,chosenPlace_orbitOf]
    rfl
  · simpa only [orbitPlace,chosenPlace,ite_eq_right h] using j.property.choose_spec

/-- Change the origin of the finite orbit from the absolute prolongation
to the representative chosen for induction in the Tate square. -/
def markedTransport (v : V) : G :=
  (MulAction.orbitRel_apply.mp (Quotient.exact (chosenOrbit V (markedOrbit (p := p) (b := b) V v)))).choose

omit [IsCMField E] in
theorem markedTransport_spec (v : V) :
    markedTransport (p := p) (b := b) V v • (Sum.inl (w v.val) : RWPlace H) =
      orbitPlace B A i₀ (markedOrbit (p := p) (b := b) V v) :=
  (MulAction.orbitRel_apply.mp (Quotient.exact (chosenOrbit V (markedOrbit (p := p) (b := b) V v)))).choose_spec

/-- The stabilizer of the prime cut out by the chosen prolongation is the
restriction of its absolute decomposition group. -/
theorem stabilizer_aboveMarked (v : FinPlace F) :
    MulAction.stabilizer G (w v) = (decompGroup Gal(Ω/F) (placeOver v)).map res := by
  have hw := (aboveMarked_spec (p := p) (b := b) v).1
  refine le_antisymm (stabilizer_le_layer_decomp p E b hw) ?_
  rintro _ ⟨s,hs,rfl⟩
  change res s • w v = w v
  apply (smul_left_cancel_iff (g := (res s)⁻¹)).mp
  rw [inv_smul_smul,← comapPrime_eq_inv_smul]
  apply HeightOneSpectrum.ext
  ext y
  change y ∈ (w v).asIdeal ↔ RingOfIntegers.mapRingHom (res s).toRingHom y ∈ (w v).asIdeal
  rw [← hw,← hw]
  change _ ↔ (placeOver v).valuation (algebraMap H Ω ((res s) (y : H))) < 1
  rw [show algebraMap H Ω ((res s) (y : H)) = s (algebraMap H Ω (y : H)) from s.restrictNormal_commutes H (y : H)]
  have h := smul_apply_smul_lt_one_iff («A» := placeOver v) s (x := algebraMap H Ω (y : H))
  rw [MulAction.mem_stabilizer_iff.mp hs] at h
  exact h.symm

/-- The finite layer stabilizer is the image of the absolute decomposition group
at the same prolongation used by the ordinary local condition. -/
theorem markedOrbit_stabilizer (v : V) :
    S (markedOrbit (p := p) (b := b) V v) = (decompGroup Gal(Ω/F) (placeOver v.val)).map res := by
  let j := markedOrbit (p := p) (b := b) V v
  let g := markedTransport (p := p) (b := b) V v
  have hg := markedTransport_spec (p := p) (b := b) V v
  have eq : S j = MulAction.stabilizer G (w v.val) := by
    change MulAction.stabilizer G (orbitPlace B A i₀ j) = _
    have he : g • (Sum.inl (w v.val) : RWPlace H) = orbitPlace B A i₀ j := hg
    rw [← he,MulAction.stabilizer_smul_eq_right]
    ext t
    exact ⟨fun ht ↦ Sum.inl.inj (MulAction.mem_stabilizer_iff.mp ht),
      fun ht ↦ congrArg Sum.inl (MulAction.mem_stabilizer_iff.mp ht)⟩
  change S j = _
  rw [eq]
  exact stabilizer_aboveMarked (b := b) v.val

/-- Every orbit outside the marked finite orbits is fixed by conjugation. -/
theorem conj_mem_of_not_markedOrbit (j : J) (hj : j ∉ Set.range (markedOrbit (p := p) (b := b) V)) : c ∈ S j := by
  cases he : chosenPlace B A i₀ j with
  | inr u =>
    change c • orbitPlace B A i₀ j = orbitPlace B A i₀ j
    rw [orbitPlace,he]
    apply congrArg Sum.inr
    have eq : c = cmConjugation F H := AlgEquiv.ext fun x ↦ twistAutLayerField_star b x
    rw [eq]
    exact cmConjugation_fixes _
  | inl y =>
    exfalso
    apply hj
    have mem : y.val ∈ B ↔ y.val.below F ∈ V := Set.Finite.mem_toFinset _
    have hy := mem.mp y.property
    let v : V := ⟨y.val.below F,hy⟩
    refine ⟨v,Subtype.ext ?_⟩
    rw [← chosenOrbit V j,orbitPlace,he]
    obtain ⟨g,hg⟩ := FinPlace.exists_gal_comap_eq (K := F) (L := H) (show (w v.val).below F = y.val.below F from
      (aboveMarked_spec (p := p) (b := b) v.val).2)
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine ⟨g,?_⟩
    change Sum.inl (g • y.val) = Sum.inl (w v.val)
    change comapPrime g.toRingEquiv (w v.val) = y.val at hg
    rw [← hg,comapPrime_eq_inv_smul]
    simp

end New.OddPart.SelmerLayer
