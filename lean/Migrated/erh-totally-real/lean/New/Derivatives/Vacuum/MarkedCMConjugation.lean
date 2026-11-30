import New.Derivatives.Vacuum.CubicalConjugateHeight
import New.Derivatives.Vacuum.MarkedCMTorsion

/-!
# The Galois action on marked CM torsion and cubical readings

We compare two marked uniformisations of the same integral CM group over
conjugate complex embeddings. In their *normalized* finite coordinates one
integral idele carries all torsion points across the field automorphism.
Forgetting the two period-ideal normalizations would change this scalar.
This is the homothety in the proof of Milne 3.10 before its Artin identification.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem torsionCharts_frame_lands_of_period
    {L : Type} [Field L] {ι : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} {S : M.chart → PointFn M.X}
    (D : M.TorsionCharts ι F S) (N : ℕ) (γ : Unit → E) (hp : (N : E) • γ ∈ idealLattice E Unit)
    {i j : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i))
    (hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens j)) :
    LandsIn (D.point γ) (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) := by
  refine landsIn_inf.mpr ⟨(landsIn_iInf _).mpr fun _ ↦ hi, landsIn_preimage.mpr ?_⟩
  rw [D.multiple_point, D.period_point _ hp]
  exact landsIn_preimage.mp hj

private theorem torsionCharts_map_signed_ratShift_pow
    {L : Type} [Field L] {ι : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} {F' : (InfinitePlace E' × Unit → ℂ) → ℂ}
    {S : M.chart → PointFn M.X}
    (D : M.TorsionCharts ι F S) (τ : ℂ →+* ℂ)
    {η : L →+* ℂ} (he : τ.comp ι = η) (D' : M.TorsionCharts η F' S) (hS : M.line.IsSection S)
    (γ : Unit → E) (γ' : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • γ' ∈ idealLattice E' Unit)
    (hx : specMap τ ≫ D.point γ = D'.point γ') :
    τ (stdLattice.semichar (finiteImage ((N : E) • γ)) * (ratShift γ F 0) ^ (N ^ 2)) =
      stdLattice.semichar (finiteImage ((N : E') • γ')) * (ratShift γ' F' 0) ^ (N ^ 2) := by
  subst η
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (D.point γ)
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase ι)
  have hbase : specMap τ ≫ complexBase ι = complexBase (τ.comp ι) := (Spec.map_comp _ _).symm
  have hzero : specMap τ ≫ (complexBase ι ≫ M.origin) = complexBase (τ.comp ι) ≫ M.origin := by
    rw [← Category.assoc, hbase]
  have hfi := torsionCharts_frame_lands_of_period D N γ hp hi hj
  have ho : D.point 0 = complexBase ι ≫ M.origin := D.period_point 0 (by simp)
  have hfj := torsionCharts_frame_lands_of_period D N 0 (by simp)
    (ho ▸ landsIn_preimage.mp hj) hj
  rw [ho] at hfj
  have hs := hS.1 i (CommRingCat.ofHom τ) (D.point γ) hi
  have hr := M.rigidified.1.1 j (CommRingCat.ofHom τ) (complexBase ι) hj
  have hft := (M.cubical N).1.1 (fun _ ↦ i, j) (CommRingCat.ofHom τ) (D.point γ) hfi
  have hfo := (M.cubical N).1.1 (fun _ ↦ j, j) (CommRingCat.ofHom τ) (complexBase ι ≫ M.origin) hfj
  change S i _ (specMap τ ≫ D.point γ) = τ _ at hs
  change M.rigidification j _ (specMap τ ≫ complexBase ι) = τ _ at hr
  change M.frame N _ _ (specMap τ ≫ D.point γ) = τ _ at hft
  change M.frame N _ _ (specMap τ ≫ (complexBase ι ≫ M.origin)) = τ _ at hfo
  rw [hx] at hs hft
  rw [hbase] at hr
  rw [hzero] at hfo
  have hfne : τ (M.frame N (fun _ ↦ i, j) _ (D.point γ)) ≠ 0 :=
    (map_ne_zero τ).mpr (((M.cubical N).2 (fun _ ↦ i, j) _ _ hfi).ne_zero)
  have hrne := (map_ne_zero τ).mpr ((M.rigidified.2 j _ _ hj).ne_zero)
  have fromSource := congrArg τ (D.ratShift_pow_mul_frame γ N hp hi hj)
  have fromTarget := D'.ratShift_pow_mul_frame γ' N hp' (hx ▸ hi.comp _) (hbase ▸ hj.comp _)
  rw [hs, hr, hft, hfo] at fromTarget
  simp only [map_mul, map_pow, map_inv₀] at fromSource ⊢
  have hχ := (map_ne_zero τ).2 (semichar_ne_zero (finiteImage ((N : E) • γ)))
  have hχ' := semichar_ne_zero (finiteImage ((N : E') • γ'))
  apply mul_right_cancel₀ (pow_ne_zero (N ^ 2) hrne)
  apply mul_right_cancel₀ hfne
  field_simp [hχ, hχ'] at fromSource fromTarget
  linear_combination fromSource - fromTarget

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  [ModuleObj (𝓞 E) M.group]

/-- The differential of the integral action in a marked chart, in the
convention of the point map of the common CM model. -/
abbrev GeometricFibreChart.IsCMMarked (C : GeometricFibreChart σ M E) : Prop :=
  ∀ (b : 𝓞 E) z, markedExpMap (M := M) (σ := σ) C.uniformization
    (fun i ↦ Φ i.1 (b : E) * z i) = b • markedExpMap C.uniformization z

/-- A full CM-linear labelling of the conjugate fibre gives a single unit
on all division levels. Only the underlying points enter this comparison. -/
theorem existsUnique_unit_of_conjugateTorsionLabelling (τ : ℂ ≃+* ℂ)
    (C : GeometricFibreChart σ M E) (hC : C.IsCMMarked)
    (q : AdelicTorsion E Unit →ₗ[𝓞 E] (Over.mk (complexBase (τ.toRingHom.comp σ)) ⟶ M.group))
    (hq : Function.Injective q)
    (range_q : ∀ y, y ∈ q.range ↔ ∃ n : ℕ, n ≠ 0 ∧ n • y = 0) :
    ∃! a : (Ô E)ˣ, ∀ x : Unit → 𝔸f E,
      specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass x)).left =
        (q (torsionClass (a.val.val • x))).left := by
  let p := markedTorsionLinear C.uniformization C.lattice_eq hC
  have hp := markedTorsionPoint_injective C.uniformization C.lattice_eq
  let g := conjugatePointEquiv (M := M) (E := E) (σ := σ) τ
  have hmap : p.range.map g.toLinearMap = q.range := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨n, hn, h⟩ := (mem_range_markedTorsionLinear_iff C.uniformization C.lattice_eq hC _).1 hz
      exact (range_q _).2 ⟨n, hn, by rw [← map_nsmul, h, map_zero]⟩
    · intro hy
      obtain ⟨n, hn, h⟩ := (range_q _).1 hy
      refine ⟨g.symm y, (mem_range_markedTorsionLinear_iff C.uniformization C.lattice_eq hC _).2 ⟨n, hn, ?_⟩,
        g.apply_symm_apply _⟩
      rw [← map_nsmul, h, map_zero]
  let e : AdelicTorsion E Unit ≃ₗ[𝓞 E] AdelicTorsion E Unit :=
    ((LinearEquiv.ofInjective p hp).trans (g.ofSubmodules _ _ hmap)).trans
      (LinearEquiv.ofInjective q hq).symm
  have diag (x) : q (e x) = g (p x) :=
    LinearEquiv.ofInjective_symm_apply q (h := hq) ((g.ofSubmodules _ _ hmap) (LinearEquiv.ofInjective p hp x))
  have eq_iff (x y : AdelicTorsion E Unit) : e x = y ↔
      specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq x).left =
        (q y).left := by
    rw [← (show Function.Injective q from hq).eq_iff, diag]
    exact ⟨fun h ↦ congrArg Over.Hom.left h, fun h ↦ Over.OverMorphism.ext h⟩
  obtain ⟨a, ha, unique⟩ := ERH.CMReciprocity.existsUnique_unitAdelicScalar e
  exact ⟨a, fun x ↦ (eq_iff _ _).1 (ha x), fun b hb ↦ unique b fun x ↦ (eq_iff _ _).2 (hb x)⟩

variable (τ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E} [WeilData (WithPlaceEmbedding E pe)]
  (C : GeometricFibreChart σ M E)
  (D : GeometricFibreChart (τ.toRingHom.comp σ) M (WithPlaceEmbedding E pe))
  (hC : C.IsCMMarked) (hD : D.IsCMMarked)

include hC hD

/-- The scalar exists and is unique on all division points simultaneously,
including when the two charts use different CM types and Weil scale ideles. -/
theorem existsUnique_conjugateTorsionUnit :
    ∃! a : (Ô E)ˣ, ∀ x : Unit → 𝔸f E,
      specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass x)).left =
        (markedTorsionPoint D.uniformization D.lattice_eq (torsionClass (a.val.val • x))).left := by
  let : ModuleObj (𝓞 (WithPlaceEmbedding E pe)) M.group := ‹ModuleObj (𝓞 E) M.group›
  exact existsUnique_unit_of_conjugateTorsionLabelling τ C hC
    (markedTorsionLinear (E := WithPlaceEmbedding E pe) D.uniformization D.lattice_eq hD)
    (markedTorsionPoint_injective D.uniformization D.lattice_eq)
    (mem_range_markedTorsionLinear_iff D.uniformization D.lattice_eq hD)

/-- In the original ideal coordinates the unique conjugating idele is
the target Weil frame times the normalized unit times the inverse source
frame. Its action is characterized on all finite adelic representatives. -/
theorem existsUnique_conjugateFrameIdele :
    ∃! f : (𝔸f E)ˣ, ∀ y : Unit → 𝔸f E,
      specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from (WeilData.α (E := WithPlaceEmbedding E pe)).inv) • (f.val • y)))).left := by
  obtain ⟨a, ha, _⟩ := existsUnique_conjugateTorsionUnit τ C D hC hD
  let α := WeilData.α (E := E)
  let β : (𝔸f E)ˣ := WeilData.α (E := WithPlaceEmbedding E pe)
  let f := β * Units.map (Ô E).subtype.toMonoidHom a * α⁻¹
  have factor : β.inv * f.val = a.val.val * α.inv := by
    change β.inv * (β.val * a.val.val * α.inv) = _
    rw [← mul_assoc, ← mul_assoc, β.inv_val, one_mul]
  have diag (y : Unit → 𝔸f E) : specMap τ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (α.inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq (torsionClass (β.inv • (f.val • y)))).left := by
    rw [← mul_smul, factor, mul_smul]
    exact ha _
  refine ⟨f, diag, fun b hb ↦ Units.ext ?_⟩
  apply β⁻¹.isUnit.mul_left_cancel
  apply ERH.CMReciprocity.adelicScalar_ext
  intro y
  rw [mul_smul, mul_smul]
  apply markedTorsionPoint_injective D.uniformization D.lattice_eq
  exact Over.OverMorphism.ext ((hb y).symm.trans (diag y))

/-- The same normalized scalar labels every conjugate of a rational division
point and gives the exact signed power of its translated theta reading. -/
theorem exists_conjugateUnit_signedReadings :
    ∃ a : (Ô E)ˣ, ∀ (γ : Unit → E) (δ : Unit → WithPlaceEmbedding E pe),
      torsionClass (E := E) (finiteImage (E := WithPlaceEmbedding E pe) δ) =
        torsionClass (E := E) (a.val.val • finiteImage (E := E) γ) →
      specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) = D.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) ∧
      ∀ (N : ℕ), (N : E) • γ ∈ idealLattice E Unit →
        (N : WithPlaceEmbedding E pe) • δ ∈ idealLattice (WithPlaceEmbedding E pe) Unit ∧
        ∀ {S : M.chart → PointFn M.X}, M.line.IsSection S →
        τ (stdLattice.semichar (finiteImage (E := E) ((N : E) • γ)) *
          (ratShift (E := E) γ (C.chart.sectionFunction S) 0) ^ (N ^ 2)) =
          stdLattice.semichar (finiteImage (E := WithPlaceEmbedding E pe) ((N : WithPlaceEmbedding E pe) • δ)) *
            (ratShift (E := WithPlaceEmbedding E pe) δ (D.chart.sectionFunction S) 0) ^ (N ^ 2) := by
  obtain ⟨a, ha, _⟩ := existsUnique_conjugateTorsionUnit τ C D hC hD
  refine ⟨a, fun γ δ hd ↦ ?_⟩
  have hx := ha (finiteImage (E := E) γ)
  have eqTarget := congrArg (fun t : AdelicTorsion E Unit ↦
    (markedTorsionPoint D.uniformization D.lattice_eq t).left) hd.symm
  have he := (hx.trans eqTarget).trans (congrArg Over.Hom.left
    (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe) D.uniformization D.lattice_eq δ))
  rw [markedTorsionPoint_apply C.uniformization C.lattice_eq γ] at he
  have pt : specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) = D.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) := by
    simpa only [SignedCharts.point, C.exp_eq, D.exp_eq, markedExpMap, markedExpMapOfBaseChange] using he
  refine ⟨pt, fun N hp ↦ ?_⟩
  have hn := (ERH.CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff N γ).2 hp
  have hn' := ERH.CMReciprocity.nsmul_torsionClass_smul_eq_zero a.val _ hn
  have hnD := (congrArg (fun t : AdelicTorsion E Unit ↦ N • t) hd).trans hn'
  have hp' := (ERH.CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff
    (F := WithPlaceEmbedding E pe) N δ).1 hnD
  exact ⟨hp', fun {_} hS ↦ torsionCharts_map_signed_ratShift_pow (C.chart.torsionCharts hS) τ.toRingHom rfl
    (D.chart.torsionCharts hS) hS γ δ N hp hp' pt⟩

/-- On every fixed nonzero level a single rational multiplier compares the
physical half-ideals, conjugates every division point on that level and
transports the signed readings of the common integral section. The choice
of multiplier can vary with the level. -/
theorem exists_rational_conjugate_on_division {N : ℕ} (hN : N ≠ 0) :
    ∃ q : Eˣ,
      (∀ γ ∈ idealLattice E Unit, q.val • γ ∈ idealLattice (WithPlaceEmbedding E pe) Unit) ∧
      ∀ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit →
        let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
        specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) =
          D.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) ∧
        (N : WithPlaceEmbedding E pe) • δ ∈ idealLattice (WithPlaceEmbedding E pe) Unit ∧
        ∀ {S : M.chart → PointFn M.X}, M.line.IsSection S →
        τ (stdLattice.semichar (finiteImage (E := E) ((N : E) • γ)) *
          (ratShift (E := E) γ (C.chart.sectionFunction S) 0) ^ (N ^ 2)) =
          stdLattice.semichar (finiteImage (E := WithPlaceEmbedding E pe)
            ((N : WithPlaceEmbedding E pe) • δ)) *
            (ratShift (E := WithPlaceEmbedding E pe) δ (D.chart.sectionFunction S) 0) ^ (N ^ 2) := by
  obtain ⟨a, ha⟩ := exists_conjugateUnit_signedReadings τ C D hC hD
  obtain ⟨q, hlat, hq⟩ := ERH.CMReciprocity.exists_rational_on_marked_level (pe := pe) a hN
  refine ⟨q, hlat, fun γ hγ ↦ ?_⟩
  have h := ha γ (q.val • γ) (hq γ hγ)
  exact ⟨h.1, h.2 N hγ⟩

end ERH.VacuumDescent.CubicalFibreModel
