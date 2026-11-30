import Lib.Shimura.ArcExtension
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.Shimura.CongruenceRelation.KernelReduction
import New.Derivatives.Vacuum.PrincipalThetaMarking
import New.Derivatives.Vacuum.SignedVacuumReadings

/-! # Descent of a theta section along a complex isogeny -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Variety New.PointFn
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent

variable {Y X : Over (Spec (CommRingCat.of ℂ))} {ι : Type} (L : LineBundle X.left ι)

/-- A regular section of the pulled-back line with equal readings on the fibres
of an fpqc cover descends, with its exact readings on every affine test point. -/
private theorem descendSection {R : Type} [CommRing R] {Y X : Over (Spec (.of R))}
    (L : LineBundle X.left ι) (π : Y ⟶ X) [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (s : (L.pull π.left).H0 R)
    (constant : ∀ i (B : CommRingCat) (y z : Spec B ⟶ Y.left), y ≫ π.left = z ≫ π.left →
      LandsIn (y ≫ π.left) (L.opens i) → s.val i B y = s.val i B z) :
    ∃ v : L.H0 R, ∀ i (B : CommRingCat) (y : Spec B ⟶ Y.left), v.val i B (y ≫ π.left) = s.val i B y := by
  let O := (LineBundle.one : LineBundle X.left Unit)
  have hu : ((L.mul O.inv).pull π.left).IsSection (fun a ↦ s.val a.1) := by
    refine ⟨fun a ↦ (s.property.1.1 a.1).mono ?_, ?_⟩
    · simp [O]
    · intro a b B y ha hb
      simpa [O] using s.property.1.2 a.1 b.1 B y (by simpa [O] using ha) (by simpa [O] using hb)
  have hone : O.IsSection 1 := by simp [O, LineBundle.IsSection, IsRegularOn]
  obtain ⟨r, hr, hzero, heq⟩ := LineBundle.exists_isSection_eq_mul π.left hu hone
    (fun a B y z h hi ↦ constant a.1 B y z h (landsIn_inf.mp hi).1)
  refine ⟨⟨r, hr, hzero⟩, fun i B y ↦ ?_⟩
  by_cases hi : LandsIn (y ≫ π.left) (L.opens i)
  · simpa using heq i () B y hi landsIn_top
  · exact (hzero i B _ hi).trans (s.property.2 i B y hi).symm

section TameCover

open MonoidalCategory CartesianMonoidalCategory

/-- Sections of a pulled-back line on a finite étale cover over a valuative
arc descend if their values agree over the integral points of each fibre.
The kernel pair is smooth and proper, so these points detect equality on it. -/
theorem exists_section_of_arc_fibres {O : Type} [CommRing O] [ValuativeArc O]
    {Y X : Over (Spec (.of O))} [Smooth Y.hom] [IsProper Y.hom]
    {ι : Type} (L : LineBundle X.left ι) (π : Y ⟶ X)
    [IsFinite π.left] [Etale π.left] [Surjective π.left] (w : (L.pull π.left).H0 O)
    (invariant : ∀ i (a b : 𝟙_ _ ⟶ Y), a ≫ π = b ≫ π →
      LandsIn (atGeneric id a ≫ π.left) (L.opens i) →
      w.val i (.of ℂ) (atGeneric id a) = w.val i (.of ℂ) (atGeneric id b)) :
    ∃ v : L.H0 O, ∀ i (B : CommRingCat) (y : Spec B ⟶ Y.left),
      v.val i B (y ≫ π.left) = w.val i B y := by
  let F := pullback.fst π.left π.left
  let G := pullback.snd π.left π.left
  let Z := Over.mk (F ≫ Y.hom)
  have : Smooth Z.hom := inferInstanceAs (Smooth (F ≫ Y.hom))
  have : IsProper Z.hom := inferInstanceAs (IsProper (F ≫ Y.hom))
  let f : Z ⟶ Y := Over.homMk F
  let g : Z ⟶ Y := Over.homMk G (by
    change G ≫ Y.hom = F ≫ Y.hom
    rw [← Over.w π, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ X.hom) pullback.condition.symm)
  have fg : f ≫ π = g ≫ π := Over.OverMorphism.ext pullback.condition
  have sep := isSeparatingFamily_atGeneric_of_surjective (A := Z) (Function.surjective_id (α := 𝟙_ _ ⟶ Z))
  apply descendSection L π w
  intro i B a b eqn hit
  let z := pullback.lift a b eqn
  let U := F ⁻¹ᵁ (L.pull π.left).opens i ⊓ G ⁻¹ᵁ (L.pull π.left).opens i
  have leftReg : ((w.val i).pull F).IsRegularOn U := ((w.property.1.1 i).pull F).mono inf_le_left
  have rightReg : ((w.val i).pull G).IsRegularOn U := ((w.property.1.1 i).pull G).mono inf_le_right
  have agree (x : 𝟙_ _ ⟶ Z) (hx : LandsIn (atGeneric id x) U) :
      (w.val i).pull F _ (atGeneric id x) = (w.val i).pull G _ (atGeneric id x) := by
    have h := invariant i (x ≫ f) (x ≫ g) (by rw [Category.assoc, Category.assoc, fg])
    simpa only [atGeneric, id_eq, Over.comp_left, Category.assoc, PointFn.pull, f, g, Over.homMk_left] using
      h (by simpa only [atGeneric, id_eq, Over.comp_left, Category.assoc, f, Over.homMk_left] using
        landsIn_preimage.mp (landsIn_preimage.mp (landsIn_inf.mp hx).1))
  have hz : LandsIn z U := by
    apply landsIn_inf.mpr
    constructor <;> apply landsIn_preimage.mpr <;> apply landsIn_preimage.mpr
    · simpa [z, F] using hit
    · simpa [z, G] using (eqn ▸ hit : LandsIn (b ≫ π.left) (L.opens i))
  simpa only [PointFn.pull, z, F, G, pullback.lift_fst, pullback.lift_snd] using
    sep.pointFn_ext leftReg rightReg agree B z hz

/-- Translation by a division point preserves its multiplication fibre. -/
theorem translation_comp_nsmul_of_killed {S : Scheme.{0}} {A : Over S} [AddObj A]
    {m : ℕ} {z : 𝟙_ _ ⟶ A} (killed : m • z = 0) : translation z ≫ (m • 𝟙 A) = m • 𝟙 A := by
  have vanish : m • (toUnit A ≫ z) = 0 := by
    rw [← AddMonObj.comp_nsmul, killed, AddMonObj.comp_zero]
  rw [comp_nsmul, Category.comp_id, translation, smul_add, vanish, add_zero]

open scoped BigOperators in
/-- Summing the upstairs section over the integral torsion gives a section of
the original line. Its evaluation formula holds on every affine test algebra. -/
theorem exists_tameTraceSection {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec (.of O))} [IsAbelianScheme A] {g m : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom) (hm : IsUnit (m : O))
    {ι : Type} (L : LineBundle A.left ι) (w : (L.pull (m • 𝟙 A).left).H0 O)
    [Fintype {a : 𝟙_ _ ⟶ A // m • a = 0}] :
    ∃ v : L.H0 O, ∀ i (B : CommRingCat) (y : Spec B ⟶ A.left),
      v.val i B (y ≫ (m • 𝟙 A).left) =
        ∑ a : {a : 𝟙_ _ ⟶ A // m • a = 0}, w.val i B (y ≫ (translation a.val).left) := by
  let T := {a : 𝟙_ _ ⟶ A // m • a = 0}
  let f := m • 𝟙 A
  let N := L.pull f.left
  have fixed (a : T) : translation a.val ≫ f = f := translation_comp_nsmul_of_killed a.property
  have hN (a : T) : N = N.pull (translation a.val).left := by
    rw [show N.pull (translation a.val).left = L.pull (translation a.val ≫ f).left from rfl, fixed]
  let trace : N.H0 O := ∑ a : T, pullSections (X := A) (X' := A) (RingHom.id O) (by simp) (hN a) w
  have evalTrace (i) (B : CommRingCat) (y : Spec B ⟶ A.left) :
      trace.val i B y = ∑ a : T, w.val i B (y ≫ (translation a.val).left) := by
    simp [trace, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, pullSections_apply_coe]
  obtain ⟨isog, et⟩ := finiteEtale_nsmul_of_unit dim hm
  obtain ⟨v, hv⟩ := exists_section_of_arc_fibres L f trace (by
    intro i a b hab _
    have hk : m • (b - a) = 0 := by simpa [f, comp_nsmul, smul_sub, sub_eq_zero] using hab.symm
    let shift : T ≃ T := (Equiv.addLeft (b - a)).subtypeEquiv (by simp [smul_add, hk])
    rw [evalTrace, evalTrace]
    symm
    apply Fintype.sum_equiv shift
    intro t
    have add : b + t.val = a + (shift t).val := by
      change b + t.val = a + ((b - a) + t.val)
      abel
    exact congrArg (w.val i (.of ℂ)) (by
      change (toUnit (Over.mk ValuativeArc.genericPt) ≫ b).left ≫ _ =
        (toUnit (Over.mk ValuativeArc.genericPt) ≫ a).left ≫ _
      rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc]
      simp [translation, comp_add, add]))
  exact ⟨v, fun i B y ↦ (hv i B y).trans (evalTrace i B y)⟩

end TameCover

/-- All complex points separate a reduced scheme locally of finite type over ℂ. -/
private theorem separatingComplexPoints (Z : Over (Spec (CommRingCat.of ℂ))) [IsReduced Z.left]
    [LocallyOfFiniteType Z.hom] :
    IsSeparatingFamily (fun x : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Z ↦ x.left) := by
  refine ⟨inferInstance, dense_iff_inter_open.mpr fun U hU hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_point_mem Z hU.isLocallyClosed hn
  exact ⟨_, hx, x, congrArg x.left (Subsingleton.elim (α := Spec (CommRingCat.of ℂ)) _ _)⟩

/-- On a proper complex scheme, finiteness of the fibres on complex points
detects quasi-finiteness. Each such fibre is a finite union of closed points,
and any failure of quasi-finiteness would meet a complex point. -/
private theorem quasiFiniteOfComplexFibres (π : Y ⟶ X) [IsProper π.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom]
    (finite : ∀ x : ComplexPoint Y, Finite {y : ComplexPoint Y // y ≫ π = x ≫ π}) :
    LocallyQuasiFinite π.left := by
  let c := IsLocalRing.closedPoint ℂ
  have closed {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom] (x : ComplexPoint A) :
      IsClosed ({x.left c} : Set A.left) :=
    ((pointEquivClosedPoint A.hom) ⟨x.left, Over.w x⟩).property
  apply π.left.quasiFiniteLocus_eq_top_iff.mp
  apply top_le_iff.mp
  intro y _
  by_contra hy
  obtain ⟨x, hx⟩ := exists_point_mem Y π.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
    (show ((π.left.quasiFiniteLocus : Set Y.left)ᶜ).Nonempty from ⟨y, hy⟩)
  have hxc : x.left c ∉ π.left.quasiFiniteLocus := by
    change x.left (default : Spec (CommRingCat.of ℂ)) ∉ π.left.quasiFiniteLocus at hx
    simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hx
  apply hxc
  let F := {z : ComplexPoint Y // z ≫ π = x ≫ π}
  let points : F → Y.left := fun a ↦ a.val.left c
  have hclosed : IsClosed (Set.range points) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun a ↦ closed a.val
  let W : Set Y.left := π.left ⁻¹' {(x ≫ π).left c}
  have hw : IsClosed W := (closed (x ≫ π)).preimage π.left.continuous
  have sub : W ⊆ Set.range points := by
    intro y hy
    by_contra hn
    obtain ⟨z, hz⟩ := exists_point_mem Y (hw.isLocallyClosed.inter hclosed.isOpen_compl.isLocallyClosed)
      (show (W ∩ (Set.range points)ᶜ).Nonempty from ⟨y, hy, hn⟩)
    have hz' : z.left c ∈ W ∩ (Set.range points)ᶜ := by
      simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hz
    have eq : z ≫ π = x ≫ π := Over.OverMorphism.ext
      (ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w _) hz'.1)
    exact hz'.2 ⟨⟨z, eq⟩, rfl⟩
  have hfin : (π.left ⁻¹' {π.left (x.left c)}).Finite := (Set.finite_range points).subset sub
  have : Finite (π.left.fiber (π.left (x.left c))) := (π.left.fiberHomeo _).finite_iff.mpr hfin.to_subtype
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- The scheme kernel of a complex isogeny has reduced coordinate ring. -/
private theorem exists_reduced_kernel [AddObj Y] [AddObj X] (π : Y ⟶ X) [IsIsogeny π]
    [IsSeparated X.hom] : ∃ (S : CommAlgCat ℂ) (j : specOver ℂ S ⟶ Y),
      IsFiniteKernelRing π S j ∧ _root_.IsReduced S := by
  obtain ⟨S, j, finite, flat, closed, zero, ker⟩ := exists_finite_kernel_ring (f := π) inferInstance
  refine ⟨S, j, ⟨finite, flat, closed, zero, ker⟩, ⟨fun {a} hn ↦ ?_⟩⟩
  by_contra ha
  obtain ⟨o, ho⟩ := cartier ℂ (Over.mono_of_mono_left j) (fun x y z ↦
    ker _ (by simp [add_comp, AddGrpObj.sub_comp, zero])) ha
  exact ho (isNilpotent_iff_eq_zero.mp (hn.map o))

/-- A surjective homomorphism on complex points with finite kernel is
scheme-theoretically finite, flat and surjective. -/
theorem isIsogeny_of_finite_complexKernel [IsAbelianScheme Y] [IsAbelianScheme X] (π : Y ⟶ X) [IsAdditive π]
    (onto : Function.Surjective (fun y : ComplexPoint Y ↦ y ≫ π))
    [Finite {y : ComplexPoint Y // y ≫ π = 0}] : IsIsogeny π := by
  have : IsProper π.left := by
    have : IsProper (π.left ≫ X.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp π.left X.hom
  have finite (x : ComplexPoint Y) : Finite {y : ComplexPoint Y // y ≫ π = x ≫ π} := by
    let d (a : {y : ComplexPoint Y // y ≫ π = x ≫ π}) : {y : ComplexPoint Y // y ≫ π = 0} :=
      ⟨a.val - x, by rw [AddGrpObj.sub_comp, a.property, sub_self]⟩
    exact Finite.of_injective d (fun a b h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
  exact isIsogeny_of_locallyQuasiFinite π (quasiFiniteOfComplexFibres π finite)
    ((separatingComplexPoints X).2.surjective π.left (fun x ↦ (onto x).choose.left)
      (fun x ↦ congrArg CommaMorphism.left (onto x).choose_spec))

/-- A homomorphism of complex abelian varieties bijective on complex points
is an isomorphism. Properness detects finite fibres. Cartier's theorem then
detects the whole finite kernel on its complex points. -/
theorem isIso_of_bijective_complexPoints [IsAbelianScheme Y] [IsAbelianScheme X]
    (π : Y ⟶ X) [IsAdditive π]
    (bij : Function.Bijective (fun y : ComplexPoint Y ↦ y ≫ π)) : IsIso π := by
  have : Subsingleton {y : ComplexPoint Y // y ≫ π = 0} :=
    ⟨fun a b ↦ Subtype.ext (bij.1 (a.property.trans b.property.symm))⟩
  have := isIsogeny_of_finite_complexKernel π bij.2
  obtain ⟨S, j, ⟨hfinite, _, hj, zero, ker⟩, red⟩ := exists_reduced_kernel π
  let H := specOver ℂ S
  have : IsReduced H.left := inferInstanceAs (IsReduced (Spec (.of S)))
  have : IsFinite H.hom := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfinite)
  have trivial : j = 0 := (separatingComplexPoints H).hom_ext (fun x ↦
    bij.1 (by simp [Category.assoc, zero]))
  have : Mono π := ⟨fun g h eqn ↦ by
    obtain ⟨d, hd⟩ := ker (g - h) (by rw [AddGrpObj.sub_comp, eqn, sub_self])
    exact sub_eq_zero.mp (hd.symm.trans (by simp [trivial]))⟩
  have : Mono π.left := Over.mono_left_of_mono π
  have : IsIso ((Over.forget _).map π) := Flat.isIso_of_surjective_of_mono π.left
  exact isIso_of_reflects_iso π (Over.forget _)

/-- On a uniformised complex abelian variety every nonzero multiplication
map is an isogeny. The lattice count proves finiteness without an embedding
or a choice of theta coordinates. -/
theorem isIsogeny_multiple_of_uniformisation {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {V : Type} [FinComplexSpace V] (u : Uniformisation A V) {m : ℕ} (hm : m ≠ 0) :
    IsIsogeny (m • 𝟙 A) := by
  let π := m • 𝟙 A
  let K := {y : ComplexPoint A // m • y = 0}
  have : Finite K := Nat.finite_of_card_ne_zero ((u.card_torsion hm).trans_ne (pow_ne_zero _ hm))
  have : IsProper π.left := by
    have : IsProper (π.left ≫ A.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp π.left A.hom
  have : IsAdditive π := isAdditive_of_universal (by simp [π, comp_nsmul])
  refine isIsogeny_of_locallyQuasiFinite π (quasiFiniteOfComplexFibres π fun x ↦ ?_)
    (IsAbelianScheme.nsmul_surjective m hm)
  let d (a : {y : ComplexPoint A // y ≫ π = x ≫ π}) : K :=
    ⟨a.val - x, by simpa [π, comp_nsmul, nsmul_sub] using sub_eq_zero.mpr a.property⟩
  exact Finite.of_injective d (fun a b h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))

open CartesianMonoidalCategory in
/-- A section of the pullback of a line along a complex isogeny descends as
soon as its readings agree on complex points in each fibre. Cartier's theorem
makes the finite kernel reduced, so testing at complex points also controls
the readings at points over nonreduced algebras. -/
theorem exists_section_of_isogeny (π : Y ⟶ X) [AddObj Y] [AddObj X] [IsIsogeny π]
    [Smooth Y.hom] [IsSeparated X.hom] (s : (L.pull π.left).H0 ℂ)
    (constant : ∀ i (y z : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y), y ≫ π = z ≫ π →
      LandsIn (y ≫ π).left (L.opens i) → s.val i _ y.left = s.val i _ z.left) :
    ∃ v : L.H0 ℂ, ∀ i (B : CommRingCat) (y : Spec B ⟶ Y.left), v.val i B (y ≫ π.left) = s.val i B y := by
  obtain ⟨S, j, ⟨hfinite, _, _, hzero, hker⟩, red⟩ := exists_reduced_kernel π
  let H := specOver ℂ S
  let Z := Y ⊗ H
  let p : Z ⟶ Y := fst Y H
  let q : Z ⟶ Y := p + snd Y H ≫ j
  have eq : p ≫ π = q ≫ π := by simp [q, add_comp, hzero]
  have : IsReduced H.left := inferInstanceAs (IsReduced (Spec (.of S)))
  have : Smooth (snd Y H).left := inferInstanceAs (Smooth (pullback.snd Y.hom H.hom))
  have : IsFinite H.hom := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfinite)
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : LocallyOfFiniteType Z.hom := by
    rw [← Over.w (snd Y H)]
    infer_instance
  have : IsReduced Z.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (snd Y H).left
  have sep := separatingComplexPoints Z
  apply descendSection L π s
  intro i B y z hyz hi
  let T := Over.mk (y ≫ Y.hom)
  let a : T ⟶ Y := Over.homMk y
  let b : T ⟶ Y := Over.homMk z (by
    change z ≫ Y.hom = y ≫ Y.hom
    rw [← Over.w π, ← Category.assoc, ← Category.assoc, hyz])
  have hab : a ≫ π = b ≫ π := Over.OverMorphism.ext hyz
  obtain ⟨d, hd⟩ := hker (b - a) (by simp [AddGrpObj.sub_comp, hab])
  let t : T ⟶ Z := lift a d
  have hp : t ≫ p = a := lift_fst _ _
  have hq : t ≫ q = b := by simp [q, comp_add, hp, t, hd]
  let U := p.left ⁻¹ᵁ (L.pull π.left).opens i ⊓ q.left ⁻¹ᵁ (L.pull π.left).opens i
  have reg₁ : ((s.val i).pull p.left).IsRegularOn U := ((s.property.1.1 i).pull _).mono inf_le_left
  have reg₂ : ((s.val i).pull q.left).IsRegularOn U := ((s.property.1.1 i).pull _).mono inf_le_right
  have agree (w : 𝟙_ _ ⟶ Z) (hw : LandsIn w.left U) :
      (s.val i).pull p.left _ w.left = (s.val i).pull q.left _ w.left :=
    constant i (w ≫ p) (w ≫ q) (by simp [eq]) (landsIn_preimage.mp (landsIn_inf.mp hw).1)
  have ht : LandsIn t.left U := by
    refine landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_, landsIn_preimage.mpr ?_⟩
    · rw [← Over.comp_left, hp]
      exact hi
    · rw [← Over.comp_left, hq]
      exact landsIn_preimage.mpr (hyz ▸ hi)
  simpa only [PointFn.pull, ← Over.comp_left, hp, hq, a, b, Over.homMk_left] using sep.pointFn_ext reg₁ reg₂ agree B t.left ht

namespace CubicalFibreModel

open NumberField New.Space ThetaPushforward

variable {K : IntermediateField ℚ ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]

private abbrev complexFibre (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) :=
  (Over.pullback (complexBase K.val.toRingHom)).obj M.group

/-- Descend the algebraic upstairs section representing the vacuum at `m • z`.
The downstairs section has the prescribed signed coefficient at every point
of every marked chart, including the zero divisor. -/
theorem exists_geometric_section_of_multiple
    (u : Uniformisation (complexFibre M) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (C : SignedCharts K.val.toRingHom M E)
    (marked : C.expMap = markedExpMap u) {m : ℕ} (hm : m ≠ 0)
    (s : ((lineOver (S := ℂ) M.group M.line).pull (m • 𝟙 (complexFibre M)).left).H0 ℂ)
    {c : ℂ} (hc : c ≠ 0) (reading : ∀ z i, LandsIn (C.point (m • z)) (M.line.opens i) →
      s.val i _ (u.expMap z).left = c * C.vacuumReading i (m • z)) :
    ∃ v : (lineOver (S := ℂ) M.group M.line).H0 ℂ, v ≠ 0 ∧ ∀ z i, LandsIn (C.point z) (M.line.opens i) →
      v.val i _ (u.expMap z).left = c * C.vacuumReading i z := by
  let L : LineBundle (complexFibre M).left M.chart := lineOver (S := ℂ) M.group M.line
  let π := m • 𝟙 (complexFibre M)
  have : IsIsogeny π := isIsogeny_multiple_of_uniformisation u hm
  have same (z) : (u.expMap z).left ≫ projection M.group = C.point z := by
    rw [SignedCharts.point, marked]
    exact (complexPointEquiv_left (M := M) (Variety.isGroupBaseChange_counit
      (complexBase K.val.toRingHom) (A := M.group)) (u.expMap z)).symm
  have mult (z) : u.expMap z ≫ π = u.expMap (m • z) := by simp only [π, comp_nsmul, Category.comp_id, map_nsmul]
  have periodic {z w} (eq : u.expMap z = u.expMap w) (i : M.chart)
      (hi : LandsIn (C.point w) (M.line.opens i)) : C.vacuumReading i z = C.vacuumReading i w := by
    have hk : C.expMap (z - w) = 0 := by
      rw [marked, map_sub, sub_eq_zero]
      exact congrArg (complexPointEquiv (M := M) (Variety.isGroupBaseChange_counit
        (complexBase K.val.toRingHom) (A := M.group))) eq
    simpa only [add_sub_cancel] using C.vacuumReading_add_of_period u lat marked hk w i hi
  obtain ⟨v, hv⟩ := exists_section_of_isogeny (Y := complexFibre M) (X := complexFibre M) L π s (by
    intro i y z eq hi
    obtain ⟨a, rfl⟩ := u.surjective y
    obtain ⟨b, rfl⟩ := u.surjective z
    have hmul := (mult a).symm.trans (eq.trans (mult b))
    have hai : LandsIn (C.point (m • a)) (M.line.opens i) := by
      rw [← same, ← mult]
      exact hi
    have hbi : LandsIn (C.point (m • b)) (M.line.opens i) := by
      rwa [← same, ← hmul, same]
    rw [reading a i hai, reading b i hbi, periodic hmul i hbi])
  have value (z i) (hi : LandsIn (C.point z) (M.line.opens i)) :
      v.val i _ (u.expMap z).left = c * C.vacuumReading i z := by
    let w := (m : ℂ)⁻¹ • z
    have hw : m • w = z := by
      change m • ((m : ℂ)⁻¹ • z) = z
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]
    have h := hv i (CommRingCat.of ℂ) (u.expMap w).left
    rw [← Over.comp_left, mult, hw, reading w i (hw ▸ hi), hw] at h
    exact h
  refine ⟨v, ?_, value⟩
  obtain ⟨z, i, hi, hn⟩ := C.exists_nonzero_vacuumReading
  intro hzv
  exact mul_ne_zero hc hn ((value z i hi).symm.trans (hzv ▸ rfl))

/-- A signed algebraic section after multiplication supplies the primitive
generator on the original marked arithmetic model and all its good fibres. -/
theorem exists_marked_principalModel_of_multiple [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation (complexFibre M) (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) (C : SignedCharts K.val.toRingHom M (P.E n))
    (marked : C.expMap = markedExpMap u) {m : ℕ} (hm : m ≠ 0)
    (s : ((lineOver (S := ℂ) M.group M.line).pull (m • 𝟙 (complexFibre M)).left).H0 ℂ)
    {c : ℂ} (hc : c ≠ 0) (reading : ∀ z i, LandsIn (C.point (m • z)) (M.line.opens i) →
      s.val i _ (u.expMap z).left = c * C.vacuumReading i (m • z)) (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) :
    HasMarkedPrincipalization (P := P) (n := n) u symm := by
  obtain ⟨v, hv, _⟩ := exists_geometric_section_of_multiple u lat C marked hm s hc reading
  exact exists_marked_principalModel_of_geometric_section u lat C marked v hv par symm

end CubicalFibreModel

end ERH.VacuumDescent
