import New.Derivatives.Vacuum.PhysicalCMPlaceSections
import New.Derivatives.Vacuum.PhysicalCMArithmeticModel
import Lib.Shimura.AbelianScheme.GlobalGoodModel
import New.Derivatives.Vacuum.PhysicalSignedGraphBaseChange
import New.Derivatives.Vacuum.PhysicalCMProjectiveDescent
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.SignedClassSpecialization

/-! # Number-field descent of the signed line on the marked CM variety -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Space NumberField
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- A finite number field carries the signed class on the given arithmetic
group. The comparison is with its chosen physical line and the original
marking, including the characteristic of the normalized section. -/
theorem exists_cmVariety_numberField_signedClass {K : IntermediateField ℚ ℂ} [NumberField K]
    (P : Parameters k) (s : ℕ) (X : Over (Spec (.of K)))
    [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (mark : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (inc : K ≤ T),
      letI := (IntermediateField.inclusion inc).toRingHom.toAlgebra
      ∃ (c : Pic (ThetaPushforward.schemeOver (S := T) X).left)
        (j : (P.cmVariety s).left ⟶ (ThetaPushforward.schemeOver (S := T) X).left),
        j ≫ pullback.fst _ _ = p.left ∧ j ≫ pullback.snd _ _ = (P.cmVariety s).hom ≫ specMap T.val.toRingHom ∧
        Pic.pull j c = (physicalSignedLine P s).line.picClass := by
  let A := P.cmVariety s
  let L := (physicalSignedLine P s).line.picClass
  have sq : IsPullback p.left A.hom X.hom (specMap (algebraMap K ℂ)) := mark.isPullback
  let e := sq.isoPullback
  let b := Pic.pull e.inv L
  have canc : Pic.pull e.hom b = L := by
    change Pic.pull e.hom (Pic.pull e.inv L) = L
    rw [← Pic.pull_comp, e.hom_inv_id, Pic.pull_id]
  obtain ⟨D, fg, c, j, fj, sj, orig⟩ := exists_cmVariety_signedClass_spread P s X mark
  have mapD : e.inv ≫ j = ModelDescent.bcMap X.hom D.val := by
    apply pullback.hom_ext
    · rw [Category.assoc, fj, sq.isoPullback_inv_fst, ModelDescent.bcMap_fst]
    · rw [Category.assoc, sj, ← Category.assoc, sq.isoPullback_inv_snd, ModelDescent.bcMap_snd]
  have lifted : Pic.pull (ModelDescent.bcMap X.hom D.val) c = b := by
    rw [← mapD, Pic.pull_comp, orig]
  have fixed (σ : ℂ →ₐ[algebraicClosure K ℂ] ℂ) : Pic.pull (ModelDescent.bcMap X.hom (σ.restrictScalars K)) b = b := by
    obtain ⟨d, hd, tie, cls⟩ := exists_cmVariety_baseChange_signedClass P s X mark σ.toRingHom
      (fun z hz ↦ σ.commutes (⟨z, (hz.tower_top K).isIntegral⟩ : algebraicClosure K ℂ))
    have commuting : ModelDescent.bcMap X.hom (σ.restrictScalars K) ≫ e.inv = e.inv ≫ d.left := by
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, tie, sq.isoPullback_inv_fst, ModelDescent.bcMap_fst]
      · have wd : d.left ≫ A.hom = A.hom ≫ specMap σ.toRingHom := Over.w d
        calc
          (ModelDescent.bcMap X.hom (σ.restrictScalars K) ≫ e.inv) ≫ A.hom = pullback.snd _ _ ≫ specMap σ.toRingHom := by
            rw [Category.assoc, sq.isoPullback_inv_snd, ModelDescent.bcMap_snd,
              show (σ.restrictScalars K).toRingHom = σ.toRingHom from RingHom.ext fun _ ↦ rfl]
          _ = (e.inv ≫ d.left) ≫ A.hom := by
            rw [Category.assoc, wd, ← Category.assoc, sq.isoPullback_inv_snd]
    change Pic.pull _ (Pic.pull e.inv L) = _
    rw [← Pic.pull_comp, commuting, Pic.pull_comp]
    exact congrArg (Pic.pull e.inv) cls
  have : GeometricallyIntegral X.hom := IsAbelianScheme.geometricallyIntegral X
  obtain ⟨T, nf, inc, cT, eq⟩ := exists_numberField_of_fixed_class X D fg c b lifted fixed
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let v : T →ₐ[K] ℂ := ⟨T.val.toRingHom, fun _ ↦ rfl⟩
  refine ⟨T, nf, inc, cT, e.hom ≫ ModelDescent.bcMap X.hom v, ?_, ?_, ?_⟩
  · rw [Category.assoc, ModelDescent.bcMap_fst, sq.isoPullback_hom_fst]
  · rw [Category.assoc, ModelDescent.bcMap_snd, ← Category.assoc, sq.isoPullback_hom_snd]
  · rw [Pic.pull_comp, eq, canc]

/-- Over the field of definition of the marked signed line, all sufficiently high
tensor powers embed the given group. The coefficient field is unchanged. -/
theorem numberField_eventually_projectivePower_of_signedClass {K : IntermediateField ℚ ℂ} [NumberField K]
    (P : Parameters k) (s : ℕ) (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    {I : Type} (N : LineBundle X.left I) (signed : Pic.pull p.left N.picClass = (physicalSignedLine P s).line.picClass) :
    ∀ᶠ d : ℕ in Filter.atTop, ∃ (T : Type) (_ : Finite T) (M : LineBundle X.left T),
      M.picClass = d • N.picClass ∧ M.IsProjEmbedding X.hom := by
  let Y := ThetaPushforward.schemeOver (S := ℂ) X
  let e : P.cmVariety s ≅ Y := Over.isoMk hp.isPullback.isoPullback hp.isPullback.isoPullback_hom_snd
  filter_upwards [physicalSignedLine_eventually_projectivePower P s] with d system
  obtain ⟨J, _, H, hc, he⟩ := system
  have onFibre : (ThetaPushforward.lineOver (S := ℂ) X (N.pow d)).picClass = (H.pull e.inv.left).picClass := by
    have back : e.inv.left ≫ p.left = ThetaPushforward.projection (S := ℂ) X := hp.isPullback.isoPullback_inv_fst
    change Pic.pull (ThetaPushforward.projection (S := ℂ) X) (N.pow d).picClass = Pic.pull e.inv.left H.picClass
    rw [hc, ← signed, map_nsmul, ← Pic.pull_comp, back, LineBundle.picClass_pow, map_nsmul]
  have : IsIntegral X.left := isIntegral_left_of_isAbelianScheme X
  have geom : (H.pull e.inv.left).IsProjEmbedding Y.hom := Over.w e.inv ▸ he.comp e.inv.left
  obtain ⟨T, _, M, cls, emb⟩ := ThetaPushforward.exists_embedding_of_geometric_class X (N.pow d)
    (H.pull e.inv.left) onFibre geom
  exact ⟨T, inferInstance, M, cls.trans (LineBundle.picClass_pow ..), emb⟩

/-- Over the field of definition of the marked signed line, a positive
tensor power embeds the given group. The coefficient field is unchanged. -/
theorem numberField_projectivePower_of_signedClass {K : IntermediateField ℚ ℂ} [NumberField K]
    (P : Parameters k) (s : ℕ) (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    {I : Type} (N : LineBundle X.left I) (signed : Pic.pull p.left N.picClass = (physicalSignedLine P s).line.picClass) :
    ∃ (d : ℕ) (_ : 0 < d) (T : Type) (_ : Finite T) (M : LineBundle X.left T),
      M.picClass = d • N.picClass ∧ M.IsProjEmbedding X.hom := by
  obtain ⟨d, high⟩ := Filter.eventually_atTop.mp (numberField_eventually_projectivePower_of_signedClass P s X hp N signed)
  exact ⟨d + 1, Nat.succ_pos _, high _ (Nat.le_succ _)⟩

/-- The named half-ideal variety, its order action, and its signed class
are simultaneously defined over one number field. -/
theorem exists_cmVariety_signed_numberField_fibre (P : Parameters k) (s : ℕ) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (X : Over (Spec (.of T)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap T.val.toRingHom)).obj (P.cmVariety s) ⟶ X)
      (_ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (c : Pic X.left),
      Pic.pull p.left c = (physicalSignedLine P s).line.picClass ∧ Variety.HasProjEmbedding X.hom := by
  obtain ⟨K, nf, X, ab, act, p, hp, _⟩ := exists_cmVariety_numberField_fibre P s
  obtain ⟨T, nfT, inc, c, j, fj, sj, cls⟩ := exists_cmVariety_numberField_signedClass P s X hp
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let Y := (Over.pullback (specMap (algebraMap K T))).obj X
  obtain ⟨v, hv, fv⟩ := ModelDescent.factor_linear_base_change (specMap T.val.toRingHom) (specMap (algebraMap K T))
    (ModelDescent.spMap_comp_eq (h := K.val.toRingHom) rfl) hp
  have eq : v.left = j := by
    apply pullback.hom_ext
    · exact fv.trans fj.symm
    · exact (Over.w v).trans sj.symm
  have signed : Pic.pull v.left c = (physicalSignedLine P s).line.picClass := eq ▸ cls
  obtain ⟨I, N, rfl⟩ := c.exists_picClass_eq
  obtain ⟨_, _, _, _, _, _, emb⟩ := numberField_projectivePower_of_signedClass P s Y hv N signed
  exact ⟨T, nfT, Y, inferInstance, inferInstance, v, hv, N.picClass, signed, ⟨emb⟩⟩

open scoped TensorProduct in
/-- The actual marked half-ideal variety, its signed line, and a basis of the
theta sections descend to one number field. The unique normalized algebraic
comparison over ℂ takes this basis to the physical Weil section. -/
theorem exists_cmVariety_numberField_thetaSection (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X)
      (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (J : Type) (N : LineBundle X.left J),
      Pic.pull p.left N.picClass = (physicalSignedLine P s).line.picClass ∧
      Variety.HasProjEmbedding X.hom ∧
      ∃ b : Module.Basis Unit K (N.H0 K),
        let L := ThetaPushforward.lineOver (S := ℂ) X N
        let S := physicalSignedLine P s
        (∃! Φ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ,
          Variety.IsSectionLift S.line L hp.isPullback.isoPullback.hom Φ ∧
          Φ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] b ())) = S.basis ()) ∧
        ∀ z j, let x := ((P.cmVarietyUniformisation s).expMap z).left ≫ p.left
          LandsIn x (N.opens j) → ((b ()).val j (.of ℂ) x = 0 ↔
            entireTheta (stdSpace (P.E s) Unit).vacElem z = 0) := by
  obtain ⟨K, nf, X, ab, act, p, hp, c, cls, emb⟩ := exists_cmVariety_signed_numberField_fibre P s
  obtain ⟨J, N, rfl⟩ := c.exists_picClass_eq
  obtain ⟨b, frame⟩ := exists_numberField_normalizedSection P s X hp N cls
  refine ⟨K, nf, X, ab, act, p, hp, J, N, cls, emb, b, frame, fun z j hj ↦ ?_⟩
  obtain ⟨Φ, ⟨lift, norm⟩, _⟩ := frame
  obtain ⟨w, hw, read⟩ := normalizedSection_chartReadings P s X hp N (b ()) Φ lift norm
  let S := physicalSignedLine P s
  let x := ((P.cmVarietyUniformisation s).expMap z).left
  obtain ⟨i, hi⟩ := S.line.exists_landsIn x
  have hit : LandsIn (x ≫ hp.isPullback.isoPullback.hom)
      ((ThetaPushforward.lineOver (S := ℂ) X N).opens j) := by
    let e : (P.cmVariety s).left ⟶ (ThetaPushforward.schemeOver (S := ℂ) X).left := hp.isPullback.isoPullback.hom
    have point : (x ≫ e) ≫ ThetaPushforward.projection (S := ℂ) X = x ≫ p.left :=
      (Category.assoc x e _).trans (congrArg (x ≫ ·) hp.isPullback.isoPullback_hom_fst)
    exact landsIn_preimage.mpr (point.symm ▸ hj)
  have unit := hw.1.2 (i,j) (.of ℂ) x (landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr hit⟩)
  rw [← read z i j hi hj]
  exact (mul_eq_zero.trans (or_iff_right (mul_ne_zero (S.frame.nonzero z i hi) unit.ne_zero))).symm


open scoped TensorProduct in
/-- The arithmetic group, the signed polarization, and the section with its
normalized complex comparison on the named half-ideal torus. -/
structure PhysicalCMFibre (P : Parameters k) (s : ℕ) where
  K : IntermediateField ℚ ℂ
  [numberField : NumberField K]
  group : Over (Spec (.of K))
  [abelian : IsAbelianScheme group]
  [action : ModuleObj (𝓞 (P.E s)) group]
  projection : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ group
  cartesian : IsGroupBaseChange (R := 𝓞 (P.E s)) _ projection
  projective : Variety.HasProjEmbedding group.hom
  chart : Type
  line : LineBundle group.left chart
  signed : Pic.pull projection.left line.picClass = (physicalSignedLine P s).line.picClass
  basis : Module.Basis Unit K (line.H0 K)
  comparison : (ThetaPushforward.lineOver (S := ℂ) group line).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P s).line.H0 ℂ
  lifts : Variety.IsSectionLift (physicalSignedLine P s).line (ThetaPushforward.lineOver (S := ℂ) group line)
    cartesian.isPullback.isoPullback.hom comparison
  normalized : comparison (ThetaPushforward.extend ℂ group line (1 ⊗ₜ[K] basis ())) = (physicalSignedLine P s).basis ()

attribute [instance] PhysicalCMFibre.numberField PhysicalCMFibre.abelian PhysicalCMFibre.action

/-- Select one number-field realization and one basis once per physical stage. -/
def physicalCMFibre (P : Parameters k) (s : ℕ) : PhysicalCMFibre P s :=
  Classical.choice (by
    obtain ⟨K, nf, X, ab, act, p, hp, J, N, cls, emb, b, ⟨Φ, ⟨lift, norm⟩, _⟩, _⟩ :=
      exists_cmVariety_numberField_thetaSection P s
    exact ⟨{ K := K, numberField := nf, group := X, abelian := ab, action := act,
             projection := p, cartesian := hp, projective := emb, chart := J, line := N, signed := cls,
             basis := b, comparison := Φ, lifts := lift, normalized := norm }⟩)

/-- On each chart the comparison for the chosen arithmetic basis gives
the values of the signed Weil theta function, including at its zeros. -/
theorem PhysicalCMFibre.chartReadings {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    let S := physicalSignedLine P s
    let L := ThetaPushforward.lineOver (S := ℂ) D.group D.line
    ∃ w, Variety.IsPullbackVia S.line L D.cartesian.isPullback.isoPullback.hom D.comparison w ∧
      ∀ z i j, let x := ((P.cmVarietyUniformisation s).expMap z).left
        LandsIn x (S.line.opens i) → LandsIn (x ≫ D.projection.left) (D.line.opens j) →
          S.frame.value z i * w (i,j) (.of ℂ) x * (D.basis ()).val j (.of ℂ) (x ≫ D.projection.left) =
            entireTheta (stdSpace (P.E s) Unit).vacElem z :=
  normalizedSection_chartReadings P s D.group D.cartesian D.line (D.basis ()) D.comparison D.lifts D.normalized

/-- Fix a frame over the field of definition of the selected theta line at
its zero section. -/
def PhysicalCMFibre.rigidification {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    D.chart → PointFn (Spec (.of D.K)) :=
  ((D.line.pull (0 : 𝟙_ _ ⟶ D.group).left).exists_isFrame_of_picClass_eq_zero (Pic.eq_zero_of_isLocalRing _)).choose

theorem PhysicalCMFibre.rigidified {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    (D.line.pull (0 : 𝟙_ _ ⟶ D.group).left).IsFrame D.rigidification :=
  ((D.line.pull (0 : 𝟙_ _ ⟶ D.group).left).exists_isFrame_of_picClass_eq_zero (Pic.eq_zero_of_isLocalRing _)).choose_spec

open scoped TensorProduct in
/-- In a lift preserving the rational and physical zero-fibre frames, the
chosen field generator reads as this multiple of the Weil section. -/
def PhysicalCMFibre.IsVacuumCoefficient {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) (c : ℂˣ) : Prop :=
  let S := physicalSignedLine P s
  let L := ThetaPushforward.lineOver (S := ℂ) D.group D.line
  let o := (0 : ComplexPoint (P.cmVariety s)).left
  let e := D.cartesian.isPullback.isoPullback.hom
  ∃ (Ψ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ) (w : S.chart × D.chart → PointFn (P.cmVariety s).left),
    Variety.IsPullbackVia S.line L e Ψ w ∧
    Ψ (ThetaPushforward.extend ℂ D.group D.line (1 ⊗ₜ[D.K] D.basis ())) = (c : ℂ) • S.basis () ∧
    ∀ i j, LandsIn o (S.line.opens i) → LandsIn (o ≫ e) (L.opens j) →
      w (i,j) (.of ℂ) o * D.rigidification j (.of ℂ) (specMap D.K.val.toRingHom) = S.rigidification i (.of ℂ) (𝟙 _)

/-- The scalar is intrinsic to the marked field model, its basis and the
chosen rational rigidification, including when the Weil section vanishes at zero. -/
theorem PhysicalCMFibre.existsUnique_vacuumCoefficient {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃! c : ℂˣ, D.IsVacuumCoefficient c :=
  existsUnique_rigidified_numberField_coefficient P s D.group D.cartesian D.line D.rigidification D.rigidified
    (D.basis ()) D.comparison D.lifts D.normalized

/-- Perfect algebraic commutator duality on the geometric fibre of the named
arithmetic line for every positive division level. -/
theorem PhysicalCMFibre.markedDivisionPairing {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s)
    {m : ℕ} (hm : m ≠ 0) : HasPhysicalDivisionPairing P s (D.line.pull D.projection.left) m :=
  physicalDivisionPairing_of_signedClass P s _ D.signed hm

/-- The polarization on the selected arithmetic fibre admits a projectively
embedding positive power on its original number field. -/
theorem PhysicalCMFibre.projectiveSignedPower {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ (d : ℕ) (_ : 0 < d) (T : Type) (_ : Finite T) (M : LineBundle D.group.left T),
      M.picClass = d • D.line.picClass ∧ M.IsProjEmbedding D.group.hom :=
  numberField_projectivePower_of_signedClass P s D.group D.cartesian D.line D.signed

/-- The arithmetic line has the cube law over its own coefficient field. -/
theorem PhysicalCMFibre.cube {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    D.line.picClass.CubeLaw := by
  let b := specMap D.K.val.toRingHom
  let A := (Over.pullback b).obj D.group
  let v := (Over.mapPullbackAdj b).counit.app D.group
  obtain ⟨e, he, eq⟩ := ModelDescent.exists_linearIso_over_model D.cartesian
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) b)
  have f : e.hom.left ≫ v.left = D.projection.left := congrArg (fun m ↦ m.left) eq
  have fibre : Pic.pull v.left D.line.picClass =
      Pic.pull e.inv.left (physicalSignedLine P s).line.picClass := by
    rw [← D.signed, ← f, ← Pic.pull_comp, ← Category.assoc, ← Over.comp_left,
      e.inv_hom_id, Over.id_left, Category.id_comp]
  apply Pic.CubeLaw.of_pull_fibre D.K.val.toRingHom D.K.val.injective
  change (Pic.pull v.left D.line.picClass).CubeLaw (A := A)
  rw [fibre]
  exact (physicalSignedLine P s).cube.pull_of_additive e.inv

private theorem neg_baseChange {S T : Scheme.{0}} {b : T ⟶ S} {O : Type} [Ring O]
    {X : Over S} {Y : Over T} [IsAbelianScheme X] [IsAbelianScheme Y]
    [ModuleObj O X] [ModuleObj O Y] {p : (Over.map b).obj Y ⟶ X}
    (h : IsGroupBaseChange (R := O) b p) :
    (-𝟙 Y).left ≫ p.left = p.left ≫ (-𝟙 X).left := by
  have neg := h.pointEquiv.map_neg (𝟙 Y)
  have comp : -h.pointEquiv (𝟙 Y) = h.pointEquiv (𝟙 Y) ≫ (-𝟙 X) := by
    rw [AddGrpObj.comp_neg, Category.comp_id]
  have left := congrArg CommaMorphism.left (neg.trans comp)
  change (-𝟙 Y).left ≫ p.left = (𝟙 Y.left ≫ p.left) ≫ (-𝟙 X).left at left
  simpa only [Category.id_comp] using left

/-- Inversion on the number-field group preserves the chosen signed line. -/
theorem PhysicalCMFibre.symmetric {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    (D.line.pull (-𝟙 D.group).left).IsIsomorphic D.line := by
  have comm := neg_baseChange D.cartesian
  have : GeometricallyIntegral D.group.hom := IsAbelianScheme.geometricallyIntegral D.group
  apply LineBundle.picClass_eq_iff.mp
  apply sub_eq_zero.mp
  apply Pic.eq_zero_of_pull_field_eq_zero D.K.val.toRingHom D.group.hom D.cartesian.isPullback
  rw [map_sub, ← Pic.pull_picClass, ← Pic.pull_comp, ← comm, Pic.pull_comp, D.signed]
  exact sub_eq_zero.mpr (LineBundle.picClass_eq_iff.mpr (physicalSignedLine P s).symmetric)

/-- Both arithmetic identities refer to the actual line whose basis is normalized. -/
theorem PhysicalCMFibre.parallelogram {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    D.line.picClass.ParallelogramLaw :=
  Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric D.cube (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr D.symmetric))

open scoped TensorProduct in
/-- On the chosen number-field fibre, the rational section with its
zero-fibre rigidification has the exact complex coefficient `c`. Each
rational division reading in this normalization is algebraic. -/
theorem PhysicalCMFibre.isAlgebraic_vacuumReading {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s)
    {c : ℂˣ} (hc : D.IsVacuumCoefficient c) (γ : Unit → P.E s) :
    IsAlgebraic ℚ (ratShift γ ((c : ℂ) • entireTheta (stdSpace (P.E s) Unit).vacElem) 0) := by
  classical
  let b := specMap D.K.val.toRingHom
  let M := ofParallelogram D.group D.line D.rigidification D.rigidified D.parallelogram
  let S := physicalSignedLine P s
  let u := P.cmVarietyUniformisation s
  let e : (P.cmVariety s).left ⟶ (ThetaPushforward.schemeOver (S := ℂ) D.group).left :=
    D.cartesian.isPullback.isoPullback.hom
  let π := ThetaPushforward.projection (S := ℂ) D.group
  have fac : e ≫ π = D.projection.left := D.cartesian.isPullback.isoPullback_hom_fst
  have factor (x : Spec (.of ℂ) ⟶ (P.cmVariety s).left) : (x ≫ e) ≫ π = x ≫ D.projection.left :=
    (Category.assoc x e π).trans (congrArg (x ≫ ·) fac)
  obtain ⟨Ψ, w, hw, norm, origin⟩ := hc
  have frame : (S.line.mul (D.line.pull D.projection.left).inv).IsFrame w := by
    rw [← fac]
    exact hw.1
  let periods := idealLattice (P.E s) Unit
  have per (l : periods) (z) : atGeneric (O := ℂ) u.expMap (z + realImage l.val) = atGeneric (O := ℂ) u.expMap z :=
    u.atGeneric_add_of_mem _ ((P.lattice_cmVarietyUniformisation s) ▸ mem_realLattice.mpr ⟨_, l.property, rfl⟩) z
  obtain ⟨F, shift, read⟩ := S.frame.exists_of_comparison frame u.holomorphicAt
    (fun l : periods ↦ realImage l.val) (fun l ↦ ahMultiplier l.val) per (fun l z i _ ↦ S.automorphy _ l.property z i)
  let originIso : Over.mk b ≅ (Over.map b).obj (𝟙_ (Over (Spec (.of ℂ)))) := Over.isoMk (Iso.refl _) (by simp)
  let q : (P.Φ s × Unit → ℂ) →+ (Over.mk b ⟶ D.group) := {
    toFun z := originIso.hom ≫ D.cartesian.pointEquiv (u.expMap z)
    map_zero' := by rw [u.expMap.map_zero, D.cartesian.pointEquiv.map_zero, AddMonObj.comp_zero]
    map_add' := fun z v ↦ by rw [u.expMap.map_add, D.cartesian.pointEquiv.map_add, comp_add] }
  have proj (z) : (q z).left = (u.expMap z).left ≫ D.projection.left := by
    change 𝟙 _ ≫ ((u.expMap z).left ≫ D.projection.left) = _
    exact Category.id_comp _
  let G := F.ofProjection D.projection.left (fun z ↦ (proj z).symm)
  have atZero (j) (hj : LandsIn b ((D.line.pull (0 : 𝟙_ _ ⟶ D.group).left).opens j)) :
      G.value 0 j * D.rigidification j (.of ℂ) b = 1 := by
    let o := (0 : ComplexPoint (P.cmVariety s)).left
    obtain ⟨i, hi⟩ := S.line.exists_landsIn o
    have orig : o ≫ D.projection.left = b ≫ (0 : 𝟙_ _ ⟶ D.group).left := by
      simpa only [map_zero] using D.cartesian.pullSection_comp (0 : 𝟙_ _ ⟶ D.group)
    have hit : LandsIn (o ≫ D.projection.left) (D.line.opens j) := orig ▸ landsIn_preimage.mp hj
    have hit' : LandsIn (o ≫ e) ((ThetaPushforward.lineOver (S := ℂ) D.group D.line).opens j) := by
      exact landsIn_preimage.mpr ((factor o).symm ▸ hit)
    have zero : atGeneric (O := ℂ) u.expMap 0 = o := by simp [atGeneric_eq, o]
    change F.value 0 j * D.rigidification j (.of ℂ) b = 1
    rw [read 0 i j (zero ▸ hi) (landsIn_preimage.mpr (zero ▸ hit)), zero,
      mul_assoc, origin i j hi hit', S.atOrigin i hi]
  let C : SignedChartsAt b M (P.E s) := {
    expMap := q
    holomorphic := fun z ↦ by
      change HolomorphicAt (fun w ↦ (q w).left) z
      simp_rw [proj]
      exact New.HasGermAt.comp_hom (u.holomorphicAt z) D.projection.left
    period := fun l hl ↦ by
      have hz : u.expMap (realImage l) = 0 := (u.eq_zero_iff _).mp
        ((P.lattice_cmVarietyUniformisation s) ▸ mem_realLattice.mpr ⟨_, hl, rfl⟩)
      change originIso.hom ≫ D.cartesian.pointEquiv (u.expMap (realImage l)) = 0
      rw [hz, D.cartesian.pointEquiv.map_zero, AddMonObj.comp_zero]
    basis := G.value
    nonzero := G.nonzero
    analytic := G.analytic
    transition := G.transition
    automorphy := fun l hl z j hj ↦ shift ⟨l, hl⟩ z j (landsIn_preimage.mpr ((proj z) ▸ hj))
    rigidified := atZero }
  let V := ThetaPushforward.extend ℂ D.group D.line (1 ⊗ₜ[D.K] D.basis ())
  have entire : C.sectionFunction (D.basis ()).val = (c : ℂ) • entireTheta (stdSpace (P.E s) Unit).vacElem := by
    funext z
    let x := (u.expMap z).left
    obtain ⟨i, hi⟩ := S.line.exists_landsIn x
    obtain ⟨j, hj⟩ := D.line.exists_landsIn (x ≫ D.projection.left)
    have target : LandsIn (x ≫ e) ((ThetaPushforward.lineOver (S := ℂ) D.group D.line).opens j) :=
      landsIn_preimage.mpr ((factor x).symm ▸ hj)
    have val : V.val j (.of ℂ) (x ≫ e) = (D.basis ()).val j (.of ℂ) (x ≫ D.projection.left) := by
      change (Spec.preimage ((x ≫ e) ≫ (ThetaPushforward.schemeOver (S := ℂ) D.group).hom)).hom 1 *
        (D.basis ()).val j (.of ℂ) ((x ≫ e) ≫ π) = _
      rw [map_one, one_mul, factor]
    have v := hw.2 V i j (.of ℂ) x hi target
    rw [show Ψ V = (c : ℂ) • S.basis () from norm, val] at v
    change (Spec.preimage (x ≫ (P.cmVariety s).hom)).hom (c : ℂ) * (S.basis ()).val i (.of ℂ) x = _ at v
    have base : x ≫ (P.cmVariety s).hom = 𝟙 _ := Over.w (u.expMap z)
    rw [base] at v
    change (Spec.preimage (𝟙 (Spec (.of ℂ)))).hom (c : ℂ) * (S.basis ()).val i (.of ℂ) x = _ at v
    simp at v
    have hit : LandsIn (C.point z) (M.line.opens j) := by
      change LandsIn (q z).left (D.line.opens j)
      rw [proj]
      exact hj
    rw [C.sectionFunction_eq (D.basis ()).property.1 hit]
    change F.value z j * (D.basis ()).val j (.of ℂ) (q z).left = (c : ℂ) * _
    rw [proj, read z i j hi (landsIn_preimage.mpr hj), mul_assoc]
    change S.frame.value z i * (w (i,j) (.of ℂ) x * (D.basis ()).val j (.of ℂ) (x ≫ D.projection.left)) = _
    have sectionRead : S.frame.value z i * (S.basis ()).val i (.of ℂ) x =
        entireTheta (stdSpace (P.E s) Unit).vacElem z := S.reading z i hi
    rw [← v, ← sectionRead]
    ring
  obtain ⟨N, hN, hγ⟩ := exists_nat_pos_smul_mem_idealLattice γ
  obtain ⟨T, nf, _, grid⟩ := exists_cmVariety_rational_divisionGrid P s D.group D.cartesian hN
  obtain ⟨y, hy⟩ := grid _ hγ
  have z : (N : ℝ)⁻¹ • realImage ((N : P.E s) • γ) = realImage γ := by
    rw [← cmDiag_realImage]
    have eq : cmDiag (N : P.E s) (realImage γ) = (N : ℝ) • realImage γ := by
      ext a
      simp [realImage_apply]
    rw [eq, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN)]
  rw [z] at hy
  rw [← entire]
  exact (C.torsionCharts (D.basis ()).property.1).isAlgebraic_ratShift (D.basis ()).property.1 γ y
    (hy.trans (proj (realImage γ)).symm)

/-- A pair of consecutive levels suffices for all residue characteristics.
Both multiplication pullbacks embed over the original coefficient field. -/
theorem PhysicalCMFibre.consecutiveProjectivePullbacks {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ q : ℕ, 0 < q ∧ ∀ r ∈ ({q, q + 1} : Set ℕ),
      ∃ (I : Type) (_ : Finite I) (M : LineBundle D.group.left I),
        M.IsProjEmbedding D.group.hom ∧ M.picClass = (D.line.pull (r • 𝟙 D.group).left).picClass := by
  obtain ⟨d, high⟩ := Filter.eventually_atTop.mp
    (numberField_eventually_projectivePower_of_signedClass P s D.group D.cartesian D.line D.signed)
  refine ⟨d + 1, Nat.succ_pos d, fun r hr ↦ ?_⟩
  have lower : d + 1 ≤ r := by rcases hr with h | h <;> simp_all
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.succ_pos d) lower
  obtain ⟨I, _, M, cls, emb⟩ := high (r ^ 2) ((Nat.le_succ d).trans
    (lower.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right r hrpos)))
  exact ⟨I, inferInstance, M, emb, cls.trans (Variety.pull_nsmul_eq_sq_smul D.parallelogram r).symm⟩

/-- The exact signed line on the selected arithmetic fibre extends with a
rigidification, symmetry and cube law on any good model of its base change. -/
theorem PhysicalCMFibre.exists_integralLine {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s)
    {T : IntermediateField ℚ ℂ} [NumberField T] (inc : D.K ≤ T)
    (B : Over (Spec (.of (𝓞 T)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    {v : (Over.map (specMap (IntermediateField.inclusion inc).toRingHom)).obj
      ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ D.group}
    (hv : IsGroupBaseChange (R := 𝓞 (P.E s)) _ v) :
    ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of (𝓞 T)))),
      (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r ∧ (L.pull (-𝟙 B).left).IsIsomorphic L ∧
      L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧
      Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 T) T))) L.picClass = Pic.pull v.left D.line.picClass := by
  let Y := (Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B
  let N := D.line.pull v.left
  have comm := neg_baseChange hv
  have symm : (N.pull (-𝟙 Y).left).IsIsomorphic N := by
    apply LineBundle.picClass_eq_iff.mp
    change ((D.line.pull v.left).pull (-𝟙 Y).left).picClass = _
    rw [← LineBundle.pull_comp, comm, LineBundle.pull_comp]
    exact congrArg (Pic.pull v.left) (LineBundle.picClass_eq_iff.mpr D.symmetric)
  obtain ⟨I, L, r, frame, symmL, cube, par, generic, _⟩ :=
    exists_rigidified_symmetric_cubical_lineBundle_of_genericFibre B N symm (hv.cubeLaw_pull _ D.cube)
  exact ⟨I, L, r, frame, symmL, cube, par, generic⟩

/-- Two classes on an abelian scheme over a Dedekind domain with the same
generic class differ by the pullback of their difference at zero. -/
private theorem verticalPicardClass {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) (B : Over (Spec (.of R))) [IsAbelianScheme B]
    {X : Over (Spec (.of K))} {p : X.left ⟶ B.left} (sq : IsPullback p X.hom B.hom (specMap f))
    (c : Pic B.left) (generic : Pic.pull p c = 0) :
    c = Pic.pull B.hom (Pic.pull (0 : 𝟙_ _ ⟶ B).left c) := by
  let z : Spec (.of R) ⟶ B.left := (0 : 𝟙_ _ ⟶ B).left
  have hz : z ≫ B.hom = 𝟙 (Spec (.of R)) := Over.w (0 : 𝟙_ _ ⟶ B)
  apply sub_eq_zero.mp
  apply Pic.eq_zero_of_pull_abelian_fibre_eq_zero f hf B sq
  · change Pic.pull z (c - Pic.pull B.hom (Pic.pull z c)) = 0
    rw [map_sub, ← Pic.pull_comp, hz, Pic.pull_id, sub_self]
  · rw [map_sub, generic, ← Pic.pull_comp, sq.w, Pic.pull_comp, Pic.eq_zero_of_isLocalRing
      (Pic.pull (specMap f) _), map_zero, sub_self]

/-- Factor the base change of one scheme through a specified Cartesian model.
The two projections to the original scheme agree. -/
private theorem factor_model_square {S T U : Scheme.{0}} {f : T ⟶ S} {g : U ⟶ T} {h : U ⟶ S}
    {A : Over S} {B : Over T} {X : Over U} {b : B.left ⟶ A.left} {x : X.left ⟶ A.left}
    (hb : IsPullback b B.hom A.hom f) (hx : IsPullback x X.hom A.hom h) (comp : g ≫ f = h) :
    ∃ t : X.left ⟶ B.left, IsPullback t X.hom B.hom g ∧ t ≫ b = x := by
  subst h
  have w : x ≫ A.hom = (X.hom ≫ g) ≫ f := hx.w.trans (Category.assoc ..).symm
  let t := hb.lift x (X.hom ≫ g) w
  have proj : t ≫ b = x := hb.lift_fst ..
  exact ⟨t, IsPullback.of_right (proj.symm ▸ hx) (hb.lift_snd ..) hb, proj⟩

/-- A projective power of the generic fibre of a fixed integral group gives
a projective power on its own valuation-ring fibres outside finitely many
rational primes, simultaneously for all embeddings of the coefficient field. -/
theorem cofinite_projectivePower_on_model {K O I J : Type} [Field K] [NumberField K] [CommRing O] [Finite J]
    (A : Over (Spec (.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj O A]
    (L : LineBundle A.left I) (d : ℕ)
    (H : LineBundle ((Over.pullback (specMap (algebraMap (𝓞 K) K))).obj A).left J)
    (emb : H.IsProjEmbedding ((Over.pullback (specMap (algebraMap (𝓞 K) K))).obj A).hom)
    (cls : H.picClass = d • Pic.pull (pullback.fst A.hom (specMap (algebraMap (𝓞 K) K))) L.picClass) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      let f := integralBase σ p
      let X := (Over.pullback f).obj A
      ∃ D : LineBundle X.left J, D.IsProjEmbedding X.hom ∧
        D.picClass = d • Pic.pull (pullback.fst A.hom f) L.picClass := by
  let η := specMap (algebraMap (𝓞 K) K)
  let X := (Over.pullback η).obj A
  let π := pullback.fst A.hom η
  have hX := Variety.isGroupBaseChange_counit (O := O) (A := A) η
  obtain ⟨S, fg, Y, ab, act, πS, qS, HS, hπ, hq, fac, eS, recS⟩ :=
    ModelDescent.exists_marked_projective_order_spread (O := O) A X hX H emb
  have : Algebra.FiniteType ℤ S := Algebra.FiniteType.trans (S := 𝓞 K) inferInstance fg
  have : Algebra.FiniteType ℤ S.toSubring := this
  obtain ⟨a, ha, U, loc, frac, incl⟩ := CMReduction.exists_principal_localization_containing (𝓞 K) K S.toSubring
  have : IsDedekindDomain U := IsLocalization.isDedekindDomain (𝓞 K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha) U
  let g := specMap (Subring.inclusion incl)
  let B := (Over.pullback g).obj Y
  let b := pullback.fst Y.hom g
  have sq : IsPullback b B.hom Y.hom g := IsPullback.of_hasPullback ..
  let u := specMap (algebraMap (𝓞 K) U)
  have comp : g ≫ specMap (algebraMap (𝓞 K) S) = u := ModelDescent.spMap_comp_eq rfl
  have bA : IsPullback (b ≫ qS.left) B.hom A.hom u := comp ▸ sq.paste_horiz hq.isPullback
  obtain ⟨v, hv, vfac⟩ := ModelDescent.factor_linear_base_change (specMap U.val.toRingHom) g
    (ModelDescent.spMap_comp_eq rfl) hπ
  have base : v.left ≫ b ≫ qS.left = π := by
    rw [← Category.assoc, vfac, fac]
    rfl
  let c := (HS.pull b).picClass - d • Pic.pull (b ≫ qS.left) L.picClass
  have gen : Pic.pull v.left c = 0 := by
    change Pic.pull v.left ((HS.pull b).picClass - d • Pic.pull (b ≫ qS.left) L.picClass) = 0
    rw [map_sub, map_nsmul, ← Pic.pull_comp, base, Pic.pull_picClass, ← LineBundle.pull_comp,
      vfac, recS, cls, sub_self]
  have vertical := verticalPicardClass U.val.toRingHom Subtype.val_injective B hv.isPullback c gen
  obtain ⟨N, hN, maps⟩ := signedPlaceLocalization ha U 1
  refine ⟨N, hN, fun σ p hp place good ↦ ?_⟩
  obtain ⟨j, comm, _⟩ := maps σ p good
  let f := integralBase σ p
  let Aᵥ := (Over.pullback f).obj A
  let t := pullback.fst A.hom f
  have route : specMap j ≫ u = f := by
    apply ModelDescent.spMap_comp_eq
    apply RingHom.ext
    intro n
    exact Subtype.ext (RingHom.congr_fun comm (algebraMap (𝓞 K) U n))
  have xt : IsPullback t Aᵥ.hom A.hom f := IsPullback.of_hasPullback ..
  obtain ⟨w, hw, proj⟩ := factor_model_square (A := A) (B := B) (X := Aᵥ) bA xt route
  have zero : Pic.pull w c = 0 := by
    rw [vertical, ← Pic.pull_comp, hw.w, Pic.pull_comp, Pic.eq_zero_of_isLocalRing
      (Pic.pull (specMap j) _), map_zero]
  change Pic.pull w ((HS.pull b).picClass - d • Pic.pull (b ≫ qS.left) L.picClass) = 0 at zero
  rw [map_sub, map_nsmul, ← Pic.pull_comp, proj, Pic.pull_picClass, sub_eq_zero] at zero
  exact ⟨(HS.pull b).pull w, (eS.of_isPullback sq).of_isPullback hw, zero⟩

/-- Equality of the generic classes gives equality of the prescribed classes
after every local base change of this integral abelian scheme. -/
private theorem localProjectivePullback {U K : Type} [CommRing U] [IsDedekindDomain U] [Field K]
    (f : U →+* K) (hf : Function.Injective f) (B : Over (Spec (.of U))) [IsAbelianScheme B]
    {X : Over (Spec (.of K))} {p : X.left ⟶ B.left} (sq : IsPullback p X.hom B.hom (specMap f))
    {I J : Type} [Finite J] (L : LineBundle B.left I) (N : LineBundle B.left J)
    (emb : N.IsProjEmbedding B.hom) (par : L.picClass.ParallelogramLaw) (r : ℕ)
    (eq : Pic.pull p N.picClass = r ^ 2 • Pic.pull p L.picClass)
    {R : Type} [CommRing R] [IsLocalRing R] (g : U →+* R) :
    let A := (Over.pullback (specMap g)).obj B
    let v := pullback.fst B.hom (specMap g)
    (N.pull v).IsProjEmbedding A.hom ∧ (N.pull v).picClass = ((L.pull v).pull (r • 𝟙 A).left).picClass := by
  let v := pullback.fst B.hom (specMap g)
  let A := (Over.pullback (specMap g)).obj B
  have sv : IsPullback v A.hom B.hom (specMap g) := IsPullback.of_hasPullback ..
  let c := N.picClass - r ^ 2 • L.picClass
  have generic : Pic.pull p c = 0 := by
    change Pic.pull p (N.picClass - r ^ 2 • L.picClass) = 0
    rw [map_sub, map_nsmul, eq, sub_self]
  have vert := verticalPicardClass f hf B sq c generic
  have zero : Pic.pull v c = 0 := by
    rw [vert, ← Pic.pull_comp, sv.w, Pic.pull_comp, Pic.eq_zero_of_isLocalRing (Pic.pull (specMap g) _), map_zero]
  change Pic.pull v (N.picClass - r ^ 2 • L.picClass) = 0 at zero
  rw [map_sub, map_nsmul, sub_eq_zero] at zero
  refine ⟨emb.of_isPullback sv, ?_⟩
  exact zero.trans (Variety.pull_nsmul_eq_sq_smul (parallelogram_baseChange (specMap g) L par) r).symm

open scoped TensorProduct nonZeroDivisors in
/-- Over a principal open of its own integers the selected fibre has a
projective order-linear model with a rigidified, symmetric cubical extension
of the signed line. Every local base change has a tame projective system
for any prescribed prime. A single nonzero denominator clears its prescribed
number-field section on this model. -/
theorem PhysicalCMFibre.exists_tameSignedPrincipalOpen {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ (a : 𝓞 D.K) (_ : a ≠ 0) (U : Subalgebra (𝓞 D.K) D.K)
      (_ : IsLocalization.Away a U) (_ : IsFractionRing U D.K)
      (B : Over (Spec (.of U))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (p : (Over.map (specMap U.val.toRingHom)).obj D.group ⟶ B),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧ Variety.HasProjEmbedding B.hom ∧
      ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of U))),
        (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r ∧ (L.pull (-𝟙 B).left).IsIsomorphic L ∧
        L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧ Pic.pull p.left L.picClass = D.line.picClass ∧
        (∀ (R : Type) [CommRing R] [IsLocalRing R] (g : U →+* R) (ℓ : ℕ) [Fact ℓ.Prime],
          let A := (Over.pullback (specMap g)).obj B
          let v := pullback.fst B.hom (specMap g)
          ∃ (m : ℕ) (_ : 0 < m) (_ : ℓ.Coprime m) (J : Type) (_ : Finite J) (N : LineBundle A.left J),
            N.IsProjEmbedding A.hom ∧ N.picClass = ((L.pull v).pull (m • 𝟙 A).left).picClass) ∧
        ∃ (e : ThetaPushforward.schemeOver (S := D.K) B ≅ D.group)
          (Φ : D.line.H0 D.K →ₗ[D.K] (ThetaPushforward.lineOver (S := D.K) B L).H0 D.K)
          (d : U⁰) (w : L.H0 U),
          IsLinear (R := 𝓞 (P.E s)) e.hom ∧
          e.hom.left ≫ p.left = ThetaPushforward.projection (S := D.K) B ∧
          Variety.IsSectionLift (ThetaPushforward.lineOver (S := D.K) B L) D.line e.hom.left Φ ∧
          ThetaPushforward.extend D.K B L ((algebraMap U D.K d)⁻¹ ⊗ₜ[U] w) = Φ (D.basis ()) := by
  classical
  obtain ⟨m, hm, levels⟩ := D.consecutiveProjectivePullbacks
  obtain ⟨J, _, M, embM, clsM⟩ := levels m (by simp)
  obtain ⟨J', _, M', embM', clsM'⟩ := levels (m + 1) (by simp)
  obtain ⟨S, fg, A, ab, act, f, N, N', hf, hn, coords, hn', coords'⟩ :=
    ModelDescent.exists_two_projective_order_spread (RingOfIntegers.basis (P.E s)) D.group M embM M' embM'
  obtain ⟨a, ha, U, loc, frac, hSU⟩ := CMReduction.exists_principal_localization_containing (𝓞 D.K) D.K S
  let q := specMap (Subring.inclusion hSU)
  let B := (Over.pullback q).obj A
  obtain ⟨p, hp, comp⟩ := ModelDescent.factor_linear_base_change (specMap U.val.toRingHom) q
    (ModelDescent.spMap_comp_eq rfl) hf
  have : IsDedekindDomain U := IsLocalization.isDedekindDomain (𝓞 D.K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha) U
  let b := specMap (algebraMap U D.K)
  let π := (Over.mapPullbackAdj b).counit.app B
  obtain ⟨e, lin, fac⟩ := ModelDescent.exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) b) hp
  have tie : e.hom.left ≫ p.left = π.left := congrArg CommaMorphism.left fac
  let V := D.line.pull e.hom.left
  have neg : (-𝟙 ((Over.pullback b).obj B)).left ≫ e.hom.left = e.hom.left ≫ (-𝟙 D.group).left := by
    change ((-𝟙 _) ≫ e.hom).left = (e.hom ≫ (-𝟙 _)).left
    rw [AddGrpObj.neg_comp, AddGrpObj.comp_neg, Category.id_comp, Category.comp_id]
  have symm : (V.pull (-𝟙 ((Over.pullback b).obj B)).left).IsIsomorphic V := by
    apply LineBundle.picClass_eq_iff.mp
    change ((D.line.pull e.hom.left).pull (-𝟙 ((Over.pullback b).obj B)).left).picClass = _
    rw [← LineBundle.pull_comp, neg, LineBundle.pull_comp]
    exact congrArg (Pic.pull e.hom.left) (LineBundle.picClass_eq_iff.mpr D.symmetric)
  obtain ⟨I, L, r, frame, symmL, cube, par, eq, _⟩ :=
    exists_rigidified_symmetric_cubical_lineBundle_of_genericFibre B V symm (D.cube.pull_of_additive e.hom)
  have generic : (ThetaPushforward.lineOver (S := D.K) B L).picClass = D.line.picClass.pull e.hom.left := eq
  obtain ⟨Φ, lift⟩ := Variety.exists_isSectionLift (N := ThetaPushforward.lineOver (S := D.K) B L) (L := D.line) e.hom generic
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  obtain ⟨d, w, hw⟩ := ThetaPushforward.exists_integral_fraction B L (Φ (D.basis ()))
  have signed : Pic.pull p.left L.picClass = D.line.picClass := by
    have pulled : Pic.pull e.hom.left (Pic.pull p.left L.picClass) = Pic.pull e.hom.left D.line.picClass := by
      rw [← Pic.pull_comp, tie]
      exact generic
    have cancel (v : Pic D.group.left) : Pic.pull e.inv.left (Pic.pull e.hom.left v) = v := by
      rw [← Pic.pull_comp, ← Over.comp_left, e.inv_hom_id, Over.id_left, Pic.pull_id]
    exact (cancel _).symm.trans ((congrArg (Pic.pull e.inv.left) pulled).trans (cancel _))
  let fst := pullback.fst A.hom q
  have sq : IsPullback fst B.hom A.hom q := IsPullback.of_hasPullback ..
  have power {J₀ : Type} (H : LineBundle A.left J₀) (r : ℕ)
      (recover : (H.pull f.left).picClass = (D.line.pull (r • 𝟙 D.group).left).picClass) :
      Pic.pull p.left (H.pull fst).picClass = r ^ 2 • Pic.pull p.left L.picClass := by
    rw [signed, Pic.pull_picClass, ← LineBundle.pull_comp, comp, recover, ← Pic.pull_picClass,
      Variety.pull_nsmul_eq_sq_smul D.parallelogram]
  have eqM := power N m (by rw [coords, clsM])
  have eqM' := power N' (m + 1) (by rw [coords', clsM'])
  refine ⟨a, ha, U, loc, frac, B, inferInstance, inferInstance, p, hp,
    ⟨hn.of_isPullback sq⟩, I, L, r, frame, symmL, cube, par, signed, ?_, e, Φ, d, w, lin, tie, lift, hw⟩
  intro R _ _ g ℓ hℓ
  by_cases div : ℓ ∣ m
  · have cop : ℓ.Coprime (m + 1) := hℓ.out.coprime_iff_not_dvd.mpr fun h ↦
      hℓ.out.not_dvd_one ((Nat.dvd_add_iff_right div).mpr h)
    exact ⟨m + 1, Nat.succ_pos _, cop, J', inferInstance, _,
      localProjectivePullback U.val.toRingHom Subtype.val_injective B hp.isPullback _ _ (hn'.of_isPullback sq) par _ eqM' g⟩
  · exact ⟨m, hm, hℓ.out.coprime_iff_not_dvd.mpr div, J, inferInstance, _,
      localProjectivePullback U.val.toRingHom Subtype.val_injective B hp.isPullback _ _ (hn.of_isPullback sq) par _ eqM g⟩

open scoped TensorProduct nonZeroDivisors in
/-- Every complex embedding and every finite reading outside one rational integer
sees the same signed principal-open model. On that valuation ring the arithmetic
generator's denominator is invertible and multiplication at a level prime to the
residue characteristic is given by a projective embedding in the prescribed class. -/
theorem PhysicalCMFibre.exists_tameSignedPlaceModels {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ (a : 𝓞 D.K) (_ : a ≠ 0) (U : Subalgebra (𝓞 D.K) D.K)
      (_ : IsLocalization.Away a U) (_ : IsFractionRing U D.K)
      (B : Over (Spec (.of U))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (q : (Over.map (specMap U.val.toRingHom)).obj D.group ⟶ B),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ q ∧
      ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of U))),
        (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r ∧ L.picClass.ParallelogramLaw ∧
        Pic.pull q.left L.picClass = D.line.picClass ∧
        ∃ (e : ThetaPushforward.schemeOver (S := D.K) B ≅ D.group)
          (Φ : D.line.H0 D.K →ₗ[D.K] (ThetaPushforward.lineOver (S := D.K) B L).H0 D.K)
          (d : U⁰) (w : L.H0 U), IsLinear (R := 𝓞 (P.E s)) e.hom ∧
          e.hom.left ≫ q.left = ThetaPushforward.projection (S := D.K) B ∧
          Variety.IsSectionLift (ThetaPushforward.lineOver (S := D.K) B L) D.line e.hom.left Φ ∧
          ThetaPushforward.extend D.K B L ((algebraMap U D.K d)⁻¹ ⊗ₜ[U] w) = Φ (D.basis ()) ∧
          ∃ N : ℕ, N ≠ 0 ∧ ∀ (σ : D.K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
            ∃ g : U →+* embValRing (p := p), embValRing.subtype.comp g = σ.comp U.val.toRingHom ∧
              IsUnit (g d) ∧
              let A := (Over.pullback (specMap g)).obj B
              let v : A.left ⟶ B.left := pullback.fst B.hom (specMap g)
              (∃ t : (L.pull v).H0 (embValRing (p := p)), ∀ y : Over.mk (specMap σ) ⟶ ThetaPushforward.schemeOver (S := D.K) B,
                ∃ x : Over.mk (specMap embValRing.subtype) ⟶ A,
                  x.left ≫ v = y.left ≫ ThetaPushforward.projection (S := D.K) B ∧
                  ∀ i, t.val i (.of ℂ) x.left = (Φ (D.basis ())).val i (.of ℂ) y.left) ∧
              ∃ (m : ℕ) (_ : 0 < m) (_ : p.Coprime m) (J : Type) (_ : Finite J) (M : LineBundle A.left J),
                M.IsProjEmbedding A.hom ∧ M.picClass = ((L.pull v).pull (m • 𝟙 A).left).picClass := by
  obtain ⟨a, ha, U, loc, frac, B, ab, act, q, cq, _, I, L, r, hr, _, _, par, cls,
    levels, e, Φ, d, w, lin, mark, lift, reading⟩ := D.exists_tameSignedPrincipalOpen
  obtain ⟨N, hN, maps⟩ := signedPlaceLocalization ha U d
  refine ⟨a, ha, U, loc, frac, B, ab, act, q, cq, I, L, r, hr, par, cls, e, Φ, d, w,
    lin, mark, lift, reading, N, hN, ?_⟩
  intro σ p hp place good
  obtain ⟨g, comp, unit⟩ := maps σ p good
  refine ⟨g, comp, unit, ?_, levels _ g p⟩
  rw [← reading]
  exact ThetaPushforward.exists_localSection_of_fraction B L g embValRing.subtype σ comp d unit w

open scoped TensorProduct nonZeroDivisors in
/-- Over a principal open of its own integers the selected fibre has a
projective order-linear model with a rigidified, symmetric cubical extension
of the signed line. A single nonzero denominator clears its prescribed
number-field section on this model. -/
theorem PhysicalCMFibre.exists_signedPrincipalOpen {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ (a : 𝓞 D.K) (_ : a ≠ 0) (U : Subalgebra (𝓞 D.K) D.K)
      (_ : IsLocalization.Away a U) (_ : IsFractionRing U D.K)
      (B : Over (Spec (.of U))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (p : (Over.map (specMap U.val.toRingHom)).obj D.group ⟶ B),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧ Variety.HasProjEmbedding B.hom ∧
      ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of U))),
        (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r ∧ (L.pull (-𝟙 B).left).IsIsomorphic L ∧
        L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧ Pic.pull p.left L.picClass = D.line.picClass ∧
        ∃ (e : ThetaPushforward.schemeOver (S := D.K) B ≅ D.group)
          (Φ : D.line.H0 D.K →ₗ[D.K] (ThetaPushforward.lineOver (S := D.K) B L).H0 D.K)
          (d : U⁰) (w : L.H0 U),
          IsLinear (R := 𝓞 (P.E s)) e.hom ∧
          e.hom.left ≫ p.left = ThetaPushforward.projection (S := D.K) B ∧
          Variety.IsSectionLift (ThetaPushforward.lineOver (S := D.K) B L) D.line e.hom.left Φ ∧
          ThetaPushforward.extend D.K B L ((algebraMap U D.K d)⁻¹ ⊗ₜ[U] w) = Φ (D.basis ()) := by
  obtain ⟨a, ha, U, loc, frac, B, ab, act, p, hp, emb, I, L, r, frame, symm, cube, par, signed, _, sec⟩ :=
    D.exists_tameSignedPrincipalOpen
  exact ⟨a, ha, U, loc, frac, B, ab, act, p, hp, emb, I, L, r, frame, symm, cube, par, signed, sec⟩

open New.Variety New.ThetaTori ERH.VacuumDescent.AppellHumbertLine in
/-- Principalize the pushforward of the specified rigidified integral line.
The new section is a basis on its pullback and is primitive on every finite
fibre. The marking at every larger field lies above the original exponential. -/
theorem markedPrincipalization_of_signedClass (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (M : CubicalFibreModel (Spec (.of (𝓞 K))))
    (e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj M.group)
    [additive : IsAdditive e.hom] (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (signed : Pic.pull (e.hom.left ≫ pullback.fst M.group.hom (complexBase K.val.toRingHom))
      M.line.picClass = (physicalSignedLine P s).line.picClass) :
    let u := (P.cmVarietyUniformisation s).ofIso e (fun x y ↦ add_comp x y e.hom)
    HasMarkedPrincipalization (P := P) (n := s) (M := M) u symm := by
  let u := P.cmVarietyUniformisation s
  let v := u.ofIso e (fun x y ↦ add_comp x y e.hom)
  let S := physicalSignedLine P s
  let π := pullback.fst M.group.hom (complexBase K.val.toRingHom)
  let f := e.hom.left ≫ π
  let l := idealLattice (P.E s) Unit
  have period (a : l) (z) : atGeneric (O := ℂ) u.expMap (z + realImage a.val) = atGeneric (O := ℂ) u.expMap z :=
    u.atGeneric_add_of_mem _ ((P.lattice_cmVarietyUniformisation s) ▸ mem_realLattice.mpr ⟨_, a.property, rfl⟩) z
  have classEq : S.line.IsIsomorphic (M.line.pull f) := LineBundle.picClass_eq_iff.mp signed.symm
  obtain ⟨F, auto⟩ := S.frame.exists_of_isomorphic classEq u.holomorphicAt
    (fun a : l ↦ realImage a.val) (fun a ↦ ahMultiplier a.val) period (fun a z i _ ↦ S.automorphy _ a.property z i)
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (complexBase K.val.toRingHom)
  let q := markedExpMap (M := M) v
  have proj (z) : atGeneric (O := ℂ) u.expMap z ≫ f = (q z).left :=
    (Category.assoc (u.expMap z).left e.hom.left π).symm.trans (complexPointEquiv_left (M := M) base (v.expMap z)).symm
  have spec := markedExpMapOfBaseChange_spec (M := M) base v
  let C := CoverFrame.rigidify q spec.1
    (fun a ha ↦ (spec.2.1 _).mpr ((P.lattice_cmVarietyUniformisation s) ▸ mem_realLattice.mpr ⟨_,ha,rfl⟩))
    (F.ofProjection f proj) (fun γ hγ z i hi ↦ auto ⟨γ,hγ⟩ z i (landsIn_preimage.mpr ((proj z).symm ▸ hi)))
  have back : (M.line.pull π).picClass = Pic.pull e.inv.left S.line.picClass := by
    rw [← signed, ← Pic.pull_comp, ← Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.id_comp]
    rfl
  obtain ⟨T, lift⟩ := exists_isSectionLift e.inv back
  exact exists_marked_principalModel_of_geometric_section v (P.lattice_cmVarietyUniformisation s) C rfl
    (T (S.basis ())) (fun h ↦ S.basis.ne_zero () (lift.injective (h.trans T.map_zero.symm))) par symm

end ERH.VacuumDescent.CubicalFibreModel
