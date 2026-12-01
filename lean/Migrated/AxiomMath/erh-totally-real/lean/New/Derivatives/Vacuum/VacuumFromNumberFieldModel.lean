import Lib.Shimura.AbelianScheme.CMGaloisArithmeticModel
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.CubicalFibreEvaluation
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel
import New.Derivatives.Vacuum.SignedLineNumberFieldDescent
import New.Derivatives.Vacuum.VacuumFromOneStage

/-!
# Unconditional `P.HasIntegralVacuum` from ONE number-field model of `P.cmVariety s₀`

This file proves **`New.Parameters.hasIntegralVacuum_of_numberField_model`**: for EVERY totally
real number field `k` and EVERY `P : Parameters k`, the existence of ONE number-field model
`X / K` of `P.cmVariety s₀` (at ANY single stage `s₀ : ℕ`, with just `IsAbelianScheme X` and
`IsGroupBaseChange (R := ℤ) _ p` — **ZERO** `ModuleObj (𝓞 (P.E s₀))`, **ZERO** good reduction /
`HasCompleteGoodModelAt`, **ZERO** `h_ref`, **ZERO** `CubeLaw`, **ZERO** `ReducedThetaStructure`,
**ZERO** `HostTheta`, **ZERO** `ThetaModel`) unconditionally implies full primitive
`P.HasIntegralVacuum` across ALL stages `s : ℕ`!

## Proof architecture

1. **Torsion algebraicity (`isAlgebraic_of_regular_at_torsion`):**
   for any `K'`-model `X'` of a uniformised complex abelian variety `Q`, any `m`-torsion point
   `x : ComplexPoint Q` (`m ≥ 1`), and any regular function `g` on an open `U ⊆ X'` containing
   `x ≫ p'`, the complex value `g (.of ℂ) (x.left ≫ p'.left)` has finite `Aut(ℂ/K')`-orbit
   (indexed by the finite `m`-torsion subgroup `Q[m](ℂ)` via `baseChangeAut`), hence is algebraic
   over `K'` by `New.isAlgebraic_of_countable_algEquiv_orbit`, and hence algebraic over `ℚ`.
2. **Signed line & section descent (`exists_lineBundle_and_section_descent_of_dim_one_countable_orbit`):**
   descends the signed cubical line `L_cm` on `P.cmVariety s₀` AND its Weil vacuum section `t` to a
   line bundle `N` with global section `S` on `X_{K'}` over a finite number field `K' ≥ K`,
   together with a frame `w` of `(N.pull p').mul L_cm.inv` satisfying
   `S j A (pt ≫ p') = w (j, i) A pt * t.val i A pt`.
3. **Cubical comparison over the number field `K'`:**
   rigidifies `N` at `0 : Spec K' ⟶ X_{K'}`, descends `CubeLaw` and symmetry from `L_cm` to
   `N.picClass.ParallelogramLaw` over `Spec K'`, and builds
   `M := CubicalFibreModel.ofParallelogram X' N r hr hpar_N : CubicalFibreModel (Spec K')`.
   By Liouville's theorem on the rigidified cover frame `B` of `N` along `v.expMap ≫ p'`, for every
   `N_ord : ℕ`, `B z i ^ (N_ord ^ 2) * M.frame N_ord (fun _ ↦ i, j) _ (x_z ≫ p') = c_N * B (N_ord • z) j`
   with `c_N = M.frame N_ord (fun _ ↦ j₀, j₀) _ (0 ≫ p')` algebraic over `ℚ`.
4. **Algebraicity of all rational torsion readings (`ratShift γ (a₀ • entireTheta vacElem) 0`):**
   for any `γ : Unit → P.E s₀`, choosing `N_ord ≥ 1` with `(N_ord : E) • γ ∈ idealLattice`, the
   `exp (fockForm (realImage γ) (realImage γ) / 2)` factor cancels in `power_basis N_ord`, showing
   `(exp (-fockForm z z / 2) * B z i) ^ (N_ord ^ 2)` is a quotient of algebraic numbers (hence
   `exp (-fockForm z z / 2) * B z i` is algebraic over `ℚ`), and multiplying by the algebraic value
   `S i (.of ℂ) (x_γ ≫ p')` proves `IsAlgebraic ℚ (ratShift γ (a₀ • entireTheta vacElem) 0)`.
5. **Conclusion:** `New.Parameters.hasIntegralVacuum_of_oneStage_isAlgebraic` (`VacuumFromOneStage`)
   yields `P.HasIntegralVacuum` unconditionally across all stages `s : ℕ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField Complex New New.Space New.Variety New.ThetaTori New.WeilData
  New.stdLattice New.CartierDescent ERH.VacuumDescent ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

/-! ### Section 1: Algebraicity of regular functions on `X / K` evaluated at torsion points -/

private lemma baseChangeAut_comm_nsmul {K : IntermediateField ℚ ℂ} {R : Type} [Ring R]
    {X : Over (Spec (CommRingCat.of K))} [IsAbelianScheme X] [ModuleObj R X]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    (σ : ℂ ≃ₐ[K] ℂ) (m : ℕ) :
    (m • 𝟙 Q).left ≫ (baseChangeAut hp.isPullback σ).hom =
      (baseChangeAut hp.isPullback σ).hom ≫ (m • 𝟙 Q).left := by
  have hm_p : (m • 𝟙 Q).left ≫ p.left = p.left ≫ (m • 𝟙 X).left := by
    have h1 : (Over.map (specMap K.val.toRingHom)).map (m • 𝟙 Q) ≫ p =
        m • ((Over.map (specMap K.val.toRingHom)).map (𝟙 Q) ≫ p) := by
      induction m with
      | zero => rw [zero_nsmul, zero_nsmul, hp.linear.map_zero]
      | succ n ih => rw [succ_nsmul, hp.linear.map_add, ih, succ_nsmul]
    have h2 : m • (p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X) = p ≫ (m • 𝟙 X) := by
      rw [comp_nsmul, Category.comp_id]
    have h3 : (Over.map (specMap K.val.toRingHom)).map (m • 𝟙 Q) ≫ p = p ≫ (m • 𝟙 X) := by
      rw [h1, (Over.map (specMap K.val.toRingHom)).map_id, Category.id_comp, h2]
    exact congrArg CommaMorphism.left h3
  apply hp.isPullback.hom_ext
  · rw [Category.assoc, baseChangeAut_hom_comp_p, hm_p,
        Category.assoc, hm_p, ← Category.assoc, baseChangeAut_hom_comp_p]
  · rw [Category.assoc, baseChangeAut_hom_comp_hom, ← Category.assoc, Over.w,
        Category.assoc, Over.w, baseChangeAut_hom_comp_hom]

private lemma baseChangeAut_preserves_zero {K : IntermediateField ℚ ℂ} {R : Type} [Ring R]
    {X : Over (Spec (CommRingCat.of K))} [IsAbelianScheme X] [ModuleObj R X]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    (σ : ℂ ≃ₐ[K] ℂ) :
    specMap σ.symm.toRingHom ≫ (0 : ComplexPoint Q).left ≫ (baseChangeAut hp.isPullback σ).hom =
      (0 : ComplexPoint Q).left := by
  have h0_p : (0 : ComplexPoint Q).left ≫ p.left =
      specMap K.val.toRingHom ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X).left := by
    let π : (Over.map (specMap K.val.toRingHom)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶
        𝟙_ (Over (Spec (CommRingCat.of K))) := Over.homMk (specMap K.val.toRingHom) (by simp)
    have h1 : (Over.map (specMap K.val.toRingHom)).map (0 : ComplexPoint Q) ≫ p = 0 :=
      hp.linear.map_zero
    have h2 : π ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ X) = 0 := AddMonObj.comp_zero π
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have hσ_K : specMap σ.symm.toRingHom ≫ specMap K.val.toRingHom = specMap K.val.toRingHom := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ σ.symm.commutes x)
  apply hp.isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, baseChangeAut_hom_comp_p, h0_p, ← Category.assoc, hσ_K]
  · rw [Category.assoc, Category.assoc, baseChangeAut_hom_comp_hom,
        ← Category.assoc (0 : ComplexPoint Q).left, Over.w (0 : ComplexPoint Q)]
    have hunit : (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl
    rw [hunit]
    have hcomp : specMap σ.symm.toRingHom ≫ 𝟙 (Spec (CommRingCat.of ℂ)) ≫ specMap σ.toRingHom =
        𝟙 (Spec (CommRingCat.of ℂ)) := by
      rw [Category.id_comp, ← Spec.map_comp]
      convert Spec.map_id (CommRingCat.of ℂ)
      exact CommRingCat.hom_ext (RingHom.ext fun z ↦ σ.symm_apply_apply z)
    exact hcomp

/-- **Algebraicity of regular functions at torsion points:** if `X / K` is a number-field model of a
uniformised complex abelian variety `Q`, then every regular function `g` on an open `U ⊆ X`
containing the image of an `m`-torsion point `x ∈ Q[m](ℂ)` (`m ≠ 0`) takes an algebraic value over
`ℚ` at `x ≫ p`. -/
theorem isAlgebraic_of_regular_at_torsion
    {K : IntermediateField ℚ ℂ} [NumberField K] {R : Type} [Ring R]
    {X : Over (Spec (CommRingCat.of K))} [IsAbelianScheme X] [ModuleObj R X]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
    {V : Type} [FinComplexSpace V] (v : Uniformisation Q V)
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p)
    {U : X.left.Opens} {g : PointFn X.left} (hg : g.IsRegularOn U)
    {m : ℕ} (hm : m ≠ 0) {x : ComplexPoint Q} (hx_tor : m • x = 0)
    (hxU : LandsIn (x.left ≫ p.left) U) :
    IsAlgebraic ℚ (g (.of ℂ) (x.left ≫ p.left)) := by
  obtain ⟨r, hr⟩ := hg.exists_ofSection
  have hval : g (.of ℂ) (x.left ≫ p.left) = PointFn.ofSection r (.of ℂ) (x.left ≫ p.left) :=
    (hr (.of ℂ) (x.left ≫ p.left) hxU).symm
  rw [hval]
  -- Every `Aut(ℂ/K)`-conjugate of `ofSection r (x ≫ p)` is `ofSection r (y ≫ p)` for some `y ∈ Q[m](ℂ)`:
  have hσ_val (σ : ℂ ≃ₐ[K] ℂ) :
      ∃ y : {y : ComplexPoint Q // m • y = 0},
        σ (PointFn.ofSection r (.of ℂ) (x.left ≫ p.left)) =
          PointFn.ofSection r (.of ℂ) (y.1.left ≫ p.left) := by
    let α := (baseChangeAut hp.isPullback σ.symm).hom
    have hα_p : α ≫ p.left = p.left := baseChangeAut_hom_comp_p hp.isPullback σ.symm
    have hα_hom : α ≫ Q.hom = Q.hom ≫ specMap σ.symm.toRingHom :=
      baseChangeAut_hom_comp_hom hp.isPullback σ.symm
    have hy_w : (specMap σ.toRingHom ≫ x.left ≫ α) ≫ Q.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      rw [Category.assoc, Category.assoc, hα_hom, ← Category.assoc x.left, Over.w x]
      have hunit : (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl
      rw [hunit]
      have hcomp : specMap σ.toRingHom ≫ 𝟙 (Spec (CommRingCat.of ℂ)) ≫ specMap σ.symm.toRingHom =
          𝟙 (Spec (CommRingCat.of ℂ)) := by
        rw [Category.id_comp, ← Spec.map_comp]
        convert Spec.map_id (CommRingCat.of ℂ)
        exact CommRingCat.hom_ext (RingHom.ext fun z ↦ σ.apply_symm_apply z)
      exact hcomp
    let y : ComplexPoint Q := Over.homMk (specMap σ.toRingHom ≫ x.left ≫ α) hy_w
    have hy_tor : m • y = 0 := by
      apply Over.OverMorphism.ext
      have hmy : (m • y).left = y.left ≫ (m • 𝟙 Q).left := by
        have h : m • y = y ≫ (m • 𝟙 Q) := by rw [comp_nsmul, Category.comp_id]
        exact congrArg CommaMorphism.left h
      have hmx : x.left ≫ (m • 𝟙 Q).left = (0 : ComplexPoint Q).left := by
        have h : x ≫ (m • 𝟙 Q) = 0 := by rw [comp_nsmul, Category.comp_id, hx_tor]
        exact congrArg CommaMorphism.left h
      rw [hmy]
      change (specMap σ.toRingHom ≫ x.left ≫ α) ≫ (m • 𝟙 Q).left = _
      rw [Category.assoc, Category.assoc, ← baseChangeAut_comm_nsmul hp σ.symm m,
          ← Category.assoc x.left, hmx]
      exact baseChangeAut_preserves_zero hp σ.symm
    refine ⟨⟨y, hy_tor⟩, ?_⟩
    have hyp : y.left ≫ p.left = specMap σ.toRingHom ≫ (x.left ≫ p.left) := by
      change (specMap σ.toRingHom ≫ x.left ≫ α) ≫ p.left = _
      rw [Category.assoc, Category.assoc, hα_p]
    rw [hyp]
    exact ((PointFn.isRegularOn_ofSection r) (CommRingCat.ofHom σ.toRingHom)
      (x.left ≫ p.left) hxU).symm
  have hfin_tor : Finite {y : ComplexPoint Q // m • y = 0} :=
    Nat.finite_of_card_ne_zero ((v.card_torsion hm).trans_ne (pow_ne_zero _ hm))
  have horb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      σ (PointFn.ofSection r (.of ℂ) (x.left ≫ p.left))).Countable := by
    have hsub : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
        σ (PointFn.ofSection r (.of ℂ) (x.left ≫ p.left))) ⊆
        Set.range (fun y : {y : ComplexPoint Q // m • y = 0} ↦
          PointFn.ofSection r (.of ℂ) (y.1.left ≫ p.left)) := by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨y, hy⟩ := hσ_val σ
      exact ⟨y, hy.symm⟩
    exact (Set.countable_range _).mono hsub
  have halg_K : IsAlgebraic K (PointFn.ofSection r (.of ℂ) (x.left ≫ p.left)) :=
    New.isAlgebraic_of_countable_algEquiv_orbit horb
  exact halg_K.restrictScalars ℚ

/-! ### Section 2: `P.HasIntegralVacuum` from ONE number-field model of `P.cmVariety s₀` -/

private lemma isAlgebraic_inv {α : ℂ} (h : IsAlgebraic ℚ α) : IsAlgebraic ℚ α⁻¹ := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp h)
  have hmem : α⁻¹ ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
    inv_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α))
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ)
    (⟨α⁻¹, hmem⟩ : IntermediateField.adjoin ℚ ({α} : Set ℂ))).algHom
    (IntermediateField.adjoin ℚ ({α} : Set ℂ)).val

private lemma isAlgebraic_of_pow_isAlgebraic {α : ℂ} {m : ℕ} (hm : m ≠ 0)
    (h : IsAlgebraic ℚ (α ^ m)) : IsAlgebraic ℚ α := by
  obtain ⟨P, hP_ne, hP_eval⟩ := h
  refine ⟨P.comp (Polynomial.X ^ m), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    have hP0 : P.natDegree = 0 := by
      rcases mul_eq_zero.mp hdeg with h1 | h2
      · exact h1
      · exact absurd h2 hm
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hP0
    have hc : c ≠ 0 := fun hc0 ↦ hP_ne (by simp [hc0])
    have hc0 : Polynomial.C c = 0 := by simpa [Polynomial.C_comp] using h0
    exact hc (Polynomial.C_eq_zero.mp hc0)
  · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
    exact hP_eval

/-- **Unconditional `P.HasIntegralVacuum` from ONE number-field model of `P.cmVariety s₀`:**
for EVERY totally real field `k` and EVERY `P : Parameters k`, given ANY number-field model `X / K`
of `P.cmVariety s₀` at ANY single stage `s₀ : ℕ` (with just `[IsAbelianScheme X]` and
`IsGroupBaseChange (R := ℤ) _ p` — **ZERO** `ModuleObj (𝓞 (P.E s₀))`, **ZERO** good reduction /
`HasCompleteGoodModelAt`, **ZERO** `h_ref`, **ZERO** `CubeLaw`, **ZERO** `ReducedThetaStructure`,
**ZERO** `HostTheta`, **ZERO** `ThetaModel`), proves `P.HasIntegralVacuum` across ALL stages! -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_numberField_model
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s₀ : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] {R : Type} [Ring R]
    [ModuleObj R (P.cmVariety s₀)]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj R X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s₀) ⟶ X}
    (hp : IsGroupBaseChange (R := R) (specMap K.val.toRingHom) p) :
    P.HasIntegralVacuum := by
  classical
  let Q := P.cmVariety s₀
  let v := P.cmVarietyUniformisation s₀
  let lat := P.lattice_cmVarietyUniformisation s₀
  let emb := P.isProjEmbedding_cmVarietyBundle s₀
  let par := P.parallelogramLaw_cmVarietyBundle s₀
  let E := P.E s₀
  -- Step 1: obtain the signed cubical line bundle `L_cm`, cover frame `F`, and Weil section `t`:
  obtain ⟨I, hIfin, L_cm, F, t, hquot, -, hsym, -, ht_ne, haut, hread⟩ :=
    exists_signedThetaQuotient_on_projective_halfIdeal v lat emb par
  have hcube_L : L_cm.picClass.CubeLaw := hquot.cubeLaw v emb par
  have hL_sym : (L_cm.pull (-𝟙 Q).left).picClass = L_cm.picClass :=
    LineBundle.picClass_eq_iff.mpr hsym
  have hpar_L : L_cm.picClass.ParallelogramLaw :=
    .of_cubeLaw_of_isSymmetric hcube_L (Pic.isSymmetric_of_pull_neg hL_sym)
  -- Express `L_cm.picClass` as a difference of two `SymProjPar Q` classes for countable Galois orbit:
  obtain ⟨J_u, K_d, hJu_fin, hKd_fin, U, D, a₃, a₂, ⟨c₃⟩, ⟨c₂⟩, hL_sub⟩ := hquot
  have hD_cls : D.picClass = 2 • L_cm.picClass := by
    obtain ⟨B₀, χ₀, a₀, aux, hpos₀⟩ := v.appell_humbert emb par
    let H := fockForm (InfinitePlace E × Unit)
    let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
    have target : IsAppellHumbert (L := v.lattice) H ψ :=
      lat ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
    have : IsPosRiemann H := isPosRiemann_fockForm
    obtain ⟨_, _, S₆, _, c₆, ran₆⟩ := exists_algebraic_theta_power v aux par target 6 (by decide)
    have upper : (U.pow 2).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₃.pow 2).isLinearSystem (c₃.pow 2).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₃.pow 2).mem_thetaSpace i)
    have lower : (D.pow 3).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₂.pow 3).isLinearSystem (c₂.pow 3).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₂.pow 3).mem_thetaSpace i)
    have equal := lower.trans upper.symm
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow] at equal
    rw [hL_sub]
    linear_combination (norm := module) equal
  have hU_cls : U.picClass = 3 • L_cm.picClass := by
    have : U.picClass = L_cm.picClass + D.picClass := by rw [hL_sub]; abel
    rw [this, hD_cls]; module
  let N₀ := P.cmVarietyBundle s₀
  have hneg_pb : IsPullback (-𝟙 Q).left Q.hom Q.hom (𝟙 (Spec (CommRingCat.of ℂ))) := by
    have : IsIso (-𝟙 Q).left := ⟨⟨(-𝟙 Q).left,
      by rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl,
      by rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl⟩⟩
    exact IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  let N_sym := N₀.mul (N₀.pull (-𝟙 Q).left)
  have hN_sym_emb : N_sym.IsProjEmbedding Q.hom :=
    isProjEmbedding_mul_isLinearSystem emb (isProjEmbedding_pull_of_isPullback hneg_pb emb).isLinearSystem
  have hN_sym_par : N_sym.picClass.ParallelogramLaw := by
    intro T x y
    have h1 := par x y
    have h2 := par (-x) (-y)
    have hpull_neg (z : T ⟶ Q) :
        (N₀.pull (-𝟙 Q).left).picClass.pull z.left = N₀.picClass.pull (-z).left := by
      rw [← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id]
    have hneg_add : -(x + y) = -x + -y := neg_add x y
    have hneg_sub : -(x - y) = -x - -y := by abel
    dsimp only [Pic.atPoint] at h1 h2 ⊢
    simp only [N_sym, LineBundle.picClass_mul, map_add, hpull_neg, hneg_add, hneg_sub, neg_zero]
    linear_combination (norm := module) h1 + h2
  have hN_sym_sym : (N_sym.pull (-𝟙 Q).left).picClass = N_sym.picClass := by
    have hinv : (-𝟙 Q).left ≫ (-𝟙 Q).left = 𝟙 Q.left := by
      rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
    change ((N₀.pull (-𝟙 Q).left).mul ((N₀.pull (-𝟙 Q).left).pull (-𝟙 Q).left)).picClass =
      (N₀.mul (N₀.pull (-𝟙 Q).left)).picClass
    rw [LineBundle.picClass_mul, LineBundle.picClass_mul, ← LineBundle.pull_comp, hinv,
        LineBundle.pull_id, add_comm]
  have hpar_nsmul (n : ℕ) : (n • L_cm.picClass).ParallelogramLaw := by
    intro T x y
    have h := congrArg (n • ·) (hpar_L x y)
    simpa only [Pic.atPoint, map_nsmul, smul_add, smul_comm n 2] using h
  have hsym_nsmul (n : ℕ) : (n • L_cm.picClass).pull (-𝟙 Q).left = n • L_cm.picClass := by
    rw [map_nsmul, Pic.pull_picClass, hL_sym]
  let M₁ := N_sym.mul U
  let M₂ := N_sym.mul D
  have hM₁_mem : M₁.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₁, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₃.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hU_cls ▸ hpar_nsmul 3 x y
      simp only [M₁, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hU_cls, hsym_nsmul 3]
  have hM₂_mem : M₂.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₂, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₂.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hD_cls ▸ hpar_nsmul 2 x y
      simp only [M₂, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hD_cls, hsym_nsmul 2]
  have h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L_cm.pull (baseChangeAut hp.isPullback σ).hom).picClass).Countable :=
    countable_orbit_of_symProjPar_sub hp v hM₁_mem hM₂_mem
      (by simp only [M₁, M₂, LineBundle.picClass_mul, hL_sub]; abel)
  have hdim1 : ∀ u : L_cm.H0 ℂ, ∃ c : ℂ, u = c • t :=
    h0_dim_one_of_signedVacuum P s₀ F t haut hread
  -- Step 2: descend `(L_cm, t)` to `(N, S)` on `X'` over a finite number field `K' ≥ K` in `ℂ`:
  let _ : Q.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Q.hom⟩
  obtain ⟨K', _, hKK', J, N, p', S, w, hp'_π, hp'_hom, hS_sec, hw_frame, hS_match⟩ :=
    exists_lineBundle_and_section_descent_of_dim_one_countable_orbit X p hp.isPullback rfl
      L_cm t ht_ne hdim1 h_orb
  let bKK' : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K) :=
    specMap (IntermediateField.inclusion hKK').toRingHom
  let X' : Over (Spec (CommRingCat.of K')) := (Over.pullback bKK').obj X
  let _ : IsAbelianScheme X' := isAbelianScheme_pullback bKK' X
  have hpb_π : IsPullback ((Over.mapPullbackAdj bKK').counit.app X).left X'.hom X.hom bKK' :=
    IsPullback.of_hasPullback X.hom bKK'
  have hspec_K : specMap K'.val.toRingHom ≫ bKK' = specMap K.val.toRingHom :=
    (Spec.map_comp _ _).symm
  -- Build the `R`-group base change `p'_over : (Over.map (specMap K'.val)).obj Q ⟶ X'`:
  let p'_over : (Over.map (specMap K'.val.toRingHom)).obj Q ⟶ X' := Over.homMk p' hp'_hom
  have hp'_pb : IsPullback p' Q.hom X'.hom (specMap K'.val.toRingHom) := by
    have hcomp : IsPullback (p' ≫ ((Over.mapPullbackAdj bKK').counit.app X).left)
        Q.hom X.hom (specMap K'.val.toRingHom ≫ bKK') := by
      rw [hp'_π, hspec_K]; exact hp.isPullback
    exact IsPullback.of_right hcomp hp'_hom hpb_π
  have hp'_gbc : IsGroupBaseChange (R := R) (specMap K'.val.toRingHom) p'_over := by
    have hπ_gbc := Variety.isGroupBaseChange_counit (A := X) (O := R) bKK'
    refine ⟨hp'_pb, fun {U} ↦ ?_⟩
    let jU : (Over.map bKK').obj ((Over.map (specMap K'.val.toRingHom)).obj U) ⟶
        (Over.map (specMap K.val.toRingHom)).obj U :=
      Over.homMk (𝟙 U.left) (by
        change 𝟙 U.left ≫ U.hom ≫ specMap K.val.toRingHom =
          (U.hom ≫ specMap K'.val.toRingHom) ≫ bKK'
        rw [Category.id_comp, Category.assoc, hspec_K])
    have hinj : Function.Injective (fun (f : (Over.map (specMap K'.val.toRingHom)).obj U ⟶ X') ↦
        (Over.map bKK').map f ≫ (Over.mapPullbackAdj bKK').counit.app X) := by
      intro f₁ f₂ h
      apply Over.OverMorphism.ext
      apply hpb_π.hom_ext
      · exact congrArg CommaMorphism.left h
      · rw [Over.w f₁, Over.w f₂]
    have hfac (u : U ⟶ Q) :
        (Over.map bKK').map ((Over.map (specMap K'.val.toRingHom)).map u ≫ p'_over) ≫
          (Over.mapPullbackAdj bKK').counit.app X =
        jU ≫ ((Over.map (specMap K.val.toRingHom)).map u ≫ p) := by
      apply Over.OverMorphism.ext
      change u.left ≫ p' ≫ ((Over.mapPullbackAdj bKK').counit.app X).left = 𝟙 U.left ≫ u.left ≫ p.left
      rw [Category.id_comp, hp'_π]
    refine ⟨fun u₁ u₂ ↦ hinj ?_, fun c u ↦ hinj ?_⟩
    · dsimp only
      rw [hfac, hp.linear.map_add, comp_add, hπ_gbc.linear.map_add, hfac, hfac]
    · dsimp only
      rw [hfac, hp.linear.map_smul, ModuleObj.comp_smul, hπ_gbc.linear.map_smul, hfac]
  -- Step 3: construct `M := CubicalFibreModel.ofParallelogram X' N r hr hpar_N` over `Spec K'`:
  have hN_pic : (N.pull p').picClass = L_cm.picClass := LineBundle.picClass_eq_iff.mpr ⟨w, hw_frame⟩
  -- Rigidify `N` at the zero section `0 : Spec K' ⟶ X'`:
  let originX' : Spec (CommRingCat.of K') ⟶ X'.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of K'))) ⟶ X').left
  obtain ⟨j₀, hj₀⟩ := N.exists_landsIn originX'
  have hj₀_top : (N.pull originX').opens j₀ = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hj₀ (x := x) trivial
  let r (j : J) : PointFn (Spec (CommRingCat.of K')) := (N.pull originX').transition j j₀
  have hr : (N.pull originX').IsFrame r := by
    refine ⟨⟨fun j ↦ ((N.pull originX').regular j j₀).mono (by rw [hj₀_top, inf_top_eq]),
      fun i j A a hi hj ↦ ?_⟩, fun j A a hj ↦ ?_⟩
    · have hj₀_a : LandsIn a ((N.pull originX').opens j₀) := by rw [hj₀_top]; exact fun _ _ ↦ trivial
      exact ((N.pull originX').transition_trans i j j₀ A a hi hj hj₀_a).symm
    · have hj₀_a : LandsIn a ((N.pull originX').opens j₀) := by rw [hj₀_top]; exact fun _ _ ↦ trivial
      exact (N.pull originX').isUnit_transition hj hj₀_a
  -- Prove `N.picClass.CubeLaw` and symmetry on `X' / Spec K'` by descending along `K' ↪ ℂ`:
  let Q_pb := (Over.pullback (specMap K'.val.toRingHom)).obj X'
  let cX' := Variety.isGroupBaseChange_counit (A := X') (O := R) (specMap K'.val.toRingHom)
  obtain ⟨eQ, heQ_lin, heQ_comm⟩ := ModelDescent.exists_linearIso_over_model hp'_gbc cX'
  have hQ_pic :
      (N.pull ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left).picClass =
      (L_cm.pull eQ.inv.left).picClass := by
    have heQ_inv : eQ.inv.left ≫ p' = ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left := by
      have h1 : eQ.hom.left ≫ ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left = p' :=
        congrArg CommaMorphism.left heQ_comm
      rw [← h1, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
    rw [← heQ_inv, LineBundle.pull_comp, ← Pic.pull_picClass, hN_pic, Pic.pull_picClass]
  have hcube_N : N.picClass.CubeLaw := by
    refine Pic.CubeLaw.of_pull_fibre K'.val.toRingHom K'.val.injective ?_
    change Pic.CubeLaw (A := Q_pb) (N.picClass.pull ((Over.mapPullbackAdj _).counit.app X').left)
    rw [Pic.pull_picClass, hQ_pic]
    intro S' y₁ y₂ y₃
    have hat (y : S' ⟶ Q_pb) :
        Pic.atPoint (A := Q_pb) (L_cm.pull eQ.inv.left).picClass y =
          Pic.atPoint (A := Q) L_cm.picClass (y ≫ eQ.inv) := by
      simp only [Pic.atPoint, Pic.pull_picClass, ← LineBundle.pull_comp, Over.comp_left]
    have hlaw := hcube_L (y₁ ≫ eQ.inv) (y₂ ≫ eQ.inv) (y₃ ≫ eQ.inv)
    have : IsAdditive eQ.inv := inferInstance
    simp only [hat, add_comp, AddMonObj.zero_comp]
    exact hlaw
  have hsym_N : (N.pull (-𝟙 X').left).picClass = N.picClass := by
    have hdiff : ((N.pull (-𝟙 X').left).picClass - N.picClass).pull
        ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left = 0 := by
      rw [map_sub, Pic.pull_picClass, Pic.pull_picClass, ← LineBundle.pull_comp]
      have hneg_comm : ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left ≫ (-𝟙 X').left =
          (-𝟙 Q_pb).left ≫ ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X').left := by
        have h1 : (Over.map (specMap K'.val.toRingHom)).map (-𝟙 Q_pb) ≫
            (Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X' =
            ((Over.mapPullbackAdj (specMap K'.val.toRingHom)).counit.app X') ≫ (-𝟙 X') := by
          rw [cX'.linear.map_neg, (Over.map _).map_id, Category.id_comp, AddGrpObj.comp_neg]
          congr 1
        exact (congrArg CommaMorphism.left h1).symm
      rw [hneg_comm, LineBundle.pull_comp, ← Pic.pull_picClass, hQ_pic, Pic.pull_picClass,
          ← LineBundle.pull_comp]
      have hneg_eQ : (-𝟙 Q_pb).left ≫ eQ.inv.left = eQ.inv.left ≫ (-𝟙 Q).left := by
        have h : (-𝟙 Q_pb) ≫ eQ.inv = eQ.inv ≫ (-𝟙 Q) := by
          have : IsAdditive eQ.inv := inferInstance
          rw [AddGrpObj.neg_comp, AddGrpObj.comp_neg, Category.id_comp, Category.comp_id]
        exact congrArg CommaMorphism.left h
      rw [hneg_eQ, LineBundle.pull_comp, ← Pic.pull_picClass, hL_sym, Pic.pull_picClass, sub_self]
    have hzero_triv : ((N.pull (-𝟙 X').left).picClass - N.picClass).pull originX' = 0 := by
      have h0_neg : originX' ≫ (-𝟙 X').left = originX' := by
        have h : (0 : Over.mk (𝟙 (Spec (CommRingCat.of K'))) ⟶ X') ≫ (-𝟙 X') = 0 := by
          rw [AddGrpObj.comp_neg, Category.comp_id, neg_zero]
        exact congrArg CommaMorphism.left h
      rw [map_sub, Pic.pull_picClass, Pic.pull_picClass, ← LineBundle.pull_comp, h0_neg, sub_self]
    have heq0 := Pic.eq_zero_of_pull_abelian_fibre_eq_zero K'.val.toRingHom K'.val.injective X'
      (IsPullback.of_hasPullback X'.hom (specMap K'.val.toRingHom)) hzero_triv hdiff
    exact sub_eq_zero.mp heq0
  have hpar_N : N.picClass.ParallelogramLaw :=
    .of_cubeLaw_of_isSymmetric hcube_N (Pic.isSymmetric_of_pull_neg hsym_N)
  let M : CubicalFibreModel (Spec (CommRingCat.of K')) :=
    CubicalFibreModel.ofParallelogram X' N r hr hpar_N
  -- Step 4: construct the rigidified analytic basis `B` of `N` along `v.expMap ≫ p'`:
  choose iL hiL using fun z : P.Φ s₀ × Unit → ℂ ↦ L_cm.exists_landsIn (v.expMap z).left
  let F_N (z : P.Φ s₀ × Unit → ℂ) (j : J) : ℂ :=
    F.value z (iL z) * (w (j, iL z) (.of ℂ) (v.expMap z).left)⁻¹
  have hFN_eq (z : P.Φ s₀ × Unit → ℂ) (j : J) (i : I)
      (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j))
      (hi : LandsIn (v.expMap z).left (L_cm.opens i)) :
      F_N z j = F.value z i * (w (j, i) (.of ℂ) (v.expMap z).left)⁻¹ := by
    have htr_w := hw_frame.1.2 (j, iL z) (j, i) (.of ℂ) (v.expMap z).left
      (landsIn_inf.mpr ⟨hj, hiL z⟩) (landsIn_inf.mpr ⟨hj, hi⟩)
    change w (j, iL z) (.of ℂ) (v.expMap z).left =
      ((N.pull p').transition j j (.of ℂ) (v.expMap z).left *
        L_cm.transition i (iL z) (.of ℂ) (v.expMap z).left) *
        w (j, i) (.of ℂ) (v.expMap z).left at htr_w
    rw [(N.pull p').transition_self j (.of ℂ) (v.expMap z).left hj, one_mul] at htr_w
    have htr_F := F.transition z i (iL z) (by simpa [atGeneric_eq] using hi)
      (by simpa [atGeneric_eq] using hiL z)
    rw [congrFun (atGeneric_eq _) z] at htr_F
    have hw1 : w (j, iL z) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j, iL z) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj, hiL z⟩)).ne_zero
    have hw2 : w (j, i) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j, i) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj, hi⟩)).ne_zero
    have hL_ne : L_cm.transition i (iL z) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (L_cm.isUnit_transition hi (hiL z)).ne_zero
    dsimp only [F_N]
    rw [htr_w, ← htr_F]
    field_simp [hw1, hw2, hL_ne]
  have hFN_ne (z : P.Φ s₀ × Unit → ℂ) (j : J) (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j)) :
      F_N z j ≠ 0 :=
    mul_ne_zero (F.nonzero z (iL z) (by simpa [atGeneric_eq] using hiL z))
      (inv_ne_zero (hw_frame.2 (j, iL z) (.of ℂ) (v.expMap z).left
        (landsIn_inf.mpr ⟨hj, hiL z⟩)).ne_zero)
  have hFN_an (z : P.Φ s₀ × Unit → ℂ) (j : J) (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j)) :
      AnalyticAt ℂ (F_N · j) z := by
    let i := iL z
    have hhol := v.holomorphicAt z (hw_frame.1.1 (j, i)) (landsIn_inf.mpr ⟨hj, hiL z⟩)
    have hFan := F.analytic z i (by simpa [atGeneric_eq] using hiL z)
    have hw_ne : w (j, i) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j, i) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj, hiL z⟩)).ne_zero
    exact (hFan.mul (hhol.2.inv hw_ne)).congr (hhol.1.mono fun z' hz' ↦
      (hFN_eq z' j i (landsIn_inf.mp hz').1 (landsIn_inf.mp hz').2).symm)
  have hFN_trans (z : P.Φ s₀ × Unit → ℂ) (j₁ j₂ : J)
      (hj₁ : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j₁))
      (hj₂ : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j₂)) :
      F_N z j₁ * N.transition j₁ j₂ (.of ℂ) ((v.expMap z).left ≫ p') = F_N z j₂ := by
    let i := iL z
    have htr_w := hw_frame.1.2 (j₁, i) (j₂, i) (.of ℂ) (v.expMap z).left
      (landsIn_inf.mpr ⟨hj₁, hiL z⟩) (landsIn_inf.mpr ⟨hj₂, hiL z⟩)
    change w (j₁, i) (.of ℂ) (v.expMap z).left =
      (N.transition j₁ j₂ (.of ℂ) ((v.expMap z).left ≫ p') *
        L_cm.transition i i (.of ℂ) (v.expMap z).left) *
        w (j₂, i) (.of ℂ) (v.expMap z).left at htr_w
    rw [L_cm.transition_self i (.of ℂ) (v.expMap z).left (hiL z), mul_one] at htr_w
    have hw1 : w (j₁, i) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j₁, i) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj₁, hiL z⟩)).ne_zero
    have hw2 : w (j₂, i) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j₂, i) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj₂, hiL z⟩)).ne_zero
    have hN_ne : N.transition j₁ j₂ (.of ℂ) ((v.expMap z).left ≫ p') ≠ 0 :=
      (N.isUnit_transition (landsIn_preimage.mp hj₁) (landsIn_preimage.mp hj₂)).ne_zero
    dsimp only [F_N, i] at htr_w hw1 hw2 ⊢
    rw [htr_w]
    field_simp [hw1, hw2, hN_ne]
  have hFN_aut (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : P.Φ s₀ × Unit → ℂ) (j : J)
      (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j)) :
      F_N (z + realImage l) j = ahMultiplier l z * F_N z j := by
    have hper : v.expMap (z + realImage l) = v.expMap z := by
      rw [map_add, (v.eq_zero_iff (realImage l)).mp (lat.symm ▸ mem_realLattice.mpr ⟨l, hl, rfl⟩),
          add_zero]
    have hj' : LandsIn (v.expMap (z + realImage l)).left (p' ⁻¹ᵁ N.opens j) := hper ▸ hj
    have hi' : LandsIn (v.expMap (z + realImage l)).left (L_cm.opens (iL z)) := hper ▸ hiL z
    rw [hFN_eq (z + realImage l) j (iL z) hj' hi', hper, haut l hl z (iL z), mul_assoc]
  have hFN_sec (z : P.Φ s₀ × Unit → ℂ) (j : J) (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j)) :
      F_N z j * S j (.of ℂ) ((v.expMap z).left ≫ p') =
        entireTheta (stdSpace E Unit).vacElem z := by
    have hm := hS_match j (iL z) (.of ℂ) (v.expMap z).left hj (hiL z)
    have hw_ne : w (j, iL z) (.of ℂ) (v.expMap z).left ≠ 0 :=
      (hw_frame.2 (j, iL z) (.of ℂ) (v.expMap z).left (landsIn_inf.mpr ⟨hj, hiL z⟩)).ne_zero
    dsimp only [F_N]
    rw [hm, ← mul_assoc, mul_assoc (F.value z (iL z)), inv_mul_cancel₀ hw_ne, mul_one]
    exact hread z (iL z) (hiL z)
  -- Normalize `F_N` at `0` so `B 0 j₀ = 1`:
  have h0_p' : (v.expMap 0).left ≫ p' = specMap K'.val.toRingHom ≫ originX' := by
    rw [map_zero]
    let π : (Over.map (specMap K'.val.toRingHom)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶
        𝟙_ (Over (Spec (CommRingCat.of K'))) := Over.homMk (specMap K'.val.toRingHom) (by simp)
    have h1 : (Over.map (specMap K'.val.toRingHom)).map (0 : ComplexPoint Q) ≫ p'_over = 0 :=
      hp'_gbc.linear.map_zero
    have h2 : π ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of K'))) ⟶ X') = 0 := AddMonObj.comp_zero π
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have hj₀_0 : LandsIn (v.expMap 0).left (p' ⁻¹ᵁ N.opens j₀) := by
    rw [landsIn_preimage, h0_p']
    exact hj₀.comp _
  let a₀ : ℂ := (F_N 0 j₀)⁻¹
  have ha₀_ne : a₀ ≠ 0 := inv_ne_zero (hFN_ne 0 j₀ hj₀_0)
  let B (z : P.Φ s₀ × Unit → ℂ) (j : J) : ℂ := a₀ * F_N z j
  have hB0 : B 0 j₀ = 1 := inv_mul_cancel₀ (hFN_ne 0 j₀ hj₀_0)
  have hB_ne (z : P.Φ s₀ × Unit → ℂ) (j : J) (hj : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens j)) :
      B z j ≠ 0 := mul_ne_zero ha₀_ne (hFN_ne z j hj)
  -- Step 5: Liouville `power_basis` over `Spec K'` for `M.frame N_ord`:
  have hmult_p' (N_ord : ℕ) (z : P.Φ s₀ × Unit → ℂ) :
      ((v.expMap z).left ≫ p') ≫ M.multiple N_ord = (v.expMap (N_ord • z)).left ≫ p' := by
    have h1 : (Over.map (specMap K'.val.toRingHom)).map (v.expMap z ≫ (N_ord • 𝟙 Q)) ≫ p'_over =
        ((Over.map (specMap K'.val.toRingHom)).map (v.expMap z) ≫ p'_over) ≫ (N_ord • 𝟙 X') := by
      have hz : (Over.map (specMap K'.val.toRingHom)).map (N_ord • v.expMap z) ≫ p'_over =
          N_ord • ((Over.map (specMap K'.val.toRingHom)).map (v.expMap z) ≫ p'_over) := by
        induction N_ord with
        | zero => rw [zero_nsmul, zero_nsmul, hp'_gbc.linear.map_zero]
        | succ n ih => rw [succ_nsmul, hp'_gbc.linear.map_add, ih, succ_nsmul]
      rw [comp_nsmul, Category.comp_id, hz, comp_nsmul, Category.comp_id]
    have h2 : (v.expMap (N_ord • z)).left = (v.expMap z ≫ (N_ord • 𝟙 Q)).left := by
      rw [comp_nsmul, Category.comp_id, map_nsmul]
    rw [h2]
    exact (congrArg CommaMorphism.left h1).symm
  have hpower (N_ord : ℕ) :
      ∀ (z : P.Φ s₀ × Unit → ℂ) (i j : J),
        LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens i) →
        LandsIn (v.expMap (N_ord • z)).left (p' ⁻¹ᵁ N.opens j) →
        B z i ^ (N_ord ^ 2) * M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p') =
          M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') * B (N_ord • z) j := by
    choose idx hidx using fun z : P.Φ s₀ × Unit → ℂ ↦ N.exists_landsIn ((v.expMap z).left ≫ p')
    have hidx' (z : P.Φ s₀ × Unit → ℂ) : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens (idx z)) :=
      landsIn_preimage.mpr (hidx z)
    let f (z : P.Φ s₀ × Unit → ℂ) (i j : J) : ℂ :=
      B z i ^ (N_ord ^ 2) * M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p') /
        B (N_ord • z) j
    let G (z : P.Φ s₀ × Unit → ℂ) : ℂ := f z (idx z) (idx (N_ord • z))
    have hflands {z : P.Φ s₀ × Unit → ℂ} {i j : J}
        (hi : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens i))
        (hj : LandsIn (v.expMap (N_ord • z)).left (p' ⁻¹ᵁ N.opens j)) :
        LandsIn ((v.expMap z).left ≫ p')
          (((N.pow (N_ord ^ 2)).mul (N.pull (M.multiple N_ord)).inv).opens (fun _ ↦ i, j)) :=
      landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ landsIn_preimage.mp hi,
        landsIn_preimage.mpr (hmult_p' N_ord z ▸ landsIn_preimage.mp hj)⟩
    have hG (z : P.Φ s₀ × Unit → ℂ) (i j : J)
        (hi : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens i))
        (hj : LandsIn (v.expMap (N_ord • z)).left (p' ⁻¹ᵁ N.opens j)) : G z = f z i j := by
      have hfr := (M.cubical N_ord).1.2 _ _ _ _ (hflands (hidx' z) (hidx' (N_ord • z))) (hflands hi hj)
      have hfr' : M.frame N_ord (fun _ ↦ idx z, idx (N_ord • z)) (.of ℂ) ((v.expMap z).left ≫ p') =
          (N.transition (idx z) i (.of ℂ) ((v.expMap z).left ≫ p') ^ N_ord ^ 2 *
            N.transition j (idx (N_ord • z)) (.of ℂ) ((v.expMap (N_ord • z)).left ≫ p')) *
          M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p') := by
        have htr_eq :
            ((M.line.pow (N_ord ^ 2)).mul (M.line.pull (M.multiple N_ord)).inv).transition
              (fun _ ↦ idx z, idx (N_ord • z)) (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p') =
            N.transition (idx z) i (.of ℂ) ((v.expMap z).left ≫ p') ^ N_ord ^ 2 *
              N.transition j (idx (N_ord • z)) (.of ℂ) ((v.expMap (N_ord • z)).left ≫ p') := by
          simp only [LineBundle.mul_transition, LineBundle.pow, LineBundle.pi_transition,
            Pi.mul_apply, Pi.pow_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          change N.transition (idx z) i (.of ℂ) ((v.expMap z).left ≫ p') ^ N_ord ^ 2 *
            N.transition j (idx (N_ord • z)) (.of ℂ) (((v.expMap z).left ≫ p') ≫ M.multiple N_ord) = _
          exact congrArg (fun q ↦ N.transition (idx z) i (.of ℂ) ((v.expMap z).left ≫ p') ^ N_ord ^ 2 *
            N.transition j (idx (N_ord • z)) (.of ℂ) q) (hmult_p' N_ord z)
        exact hfr.trans (congrArg (· * M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p')) htr_eq)
      have ht := congrArg (a₀ * ·) (hFN_trans z (idx z) i (hidx' z) hi)
      have hu := congrArg (a₀ * ·) (hFN_trans (N_ord • z) j (idx (N_ord • z)) hj (hidx' _))
      apply (div_eq_div_iff (hB_ne _ _ (hidx' (N_ord • z))) (hB_ne _ _ hj)).mpr
      have ht' : B z (idx z) * N.transition (idx z) i (.of ℂ) ((v.expMap z).left ≫ p') = B z i := by
        simpa [B, mul_assoc] using ht
      have hu' : B (N_ord • z) j * N.transition j (idx (N_ord • z)) (.of ℂ) ((v.expMap (N_ord • z)).left ≫ p') =
          B (N_ord • z) (idx (N_ord • z)) := by
        simpa [B, mul_assoc] using hu
      rw [hfr', ← ht', ← hu']
      ring
    have hdiff : Differentiable ℂ G := by
      intro z
      let i := idx z
      let j := idx (N_ord • z)
      have hij := hflands (hidx' z) (hidx' (N_ord • z))
      have hreg_p : ((M.frame N_ord (fun _ ↦ i, j)).pull p').IsRegularOn
          (p' ⁻¹ᵁ (((N.pow (N_ord ^ 2)).mul (N.pull (M.multiple N_ord)).inv).opens (fun _ ↦ i, j))) :=
        ((M.cubical N_ord).1.1 (fun _ ↦ i, j)).pull p'
      obtain ⟨hnear, ha⟩ := v.holomorphicAt z hreg_p (landsIn_preimage.mpr hij)
      have hmul : AnalyticAt ℂ (fun w : P.Φ s₀ × Unit → ℂ ↦ N_ord • w) z := by
        simp_rw [← Nat.cast_smul_eq_nsmul ℂ N_ord]
        exact (analyticAt_const (v := (N_ord : ℂ))).smul (analyticAt_id (𝕜 := ℂ) (z := z))
      have hB_an (z' : P.Φ s₀ × Unit → ℂ) (i' : J) (hi' : LandsIn (v.expMap z').left (p' ⁻¹ᵁ N.opens i')) :
          AnalyticAt ℂ (B · i') z' := (analyticAt_const (v := a₀)).mul (hFN_an z' i' hi')
      have hd : DifferentiableAt ℂ (fun w ↦ f w i j) z :=
        ((((hB_an z i (hidx' z)).pow _).mul ha).div
          ((hB_an _ j (hidx' _)).comp hmul) (hB_ne _ _ (hidx' _))).differentiableAt
      apply hd.congr_of_eventuallyEq
      have hnear_i := (v.holomorphicAt z (PointFn.isRegularOn_ofSection 0) (hidx' z)).1
      filter_upwards [hnear, hnear_i] with w hw hiw
      obtain ⟨-, hjw⟩ := landsIn_inf.mp (landsIn_preimage.mp hw)
      exact hG w i j hiw (landsIn_preimage.mpr (hmult_p' N_ord w ▸ landsIn_preimage.mp hjw))
    have hper (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : P.Φ s₀ × Unit → ℂ) :
        G (z + realImage l) = G z := by
      let i := idx z
      let j := idx (N_ord • z)
      have hl' : (N_ord : E) • l ∈ idealLattice E Unit := by
        simpa only [Nat.cast_smul_eq_nsmul] using (idealLattice E Unit).nsmul_mem hl N_ord
      have hreal_nat : realImage ((N_ord : E) • l) = N_ord • realImage l := by
        rw [← cmDiag_realImage]; ext x; simp [nsmul_eq_mul]
      have hNz : N_ord • (z + realImage l) = N_ord • z + realImage ((N_ord : E) • l) := by
        rw [nsmul_add, hreal_nat]
      have hpow_ah := ahMultiplier_smul_cmDiag_eq_pow (a := (N_ord : E)) (N := N_ord ^ 2)
        (by simp [pow_two]) l z
      have hdiag : cmDiag (N_ord : E) z = N_ord • z := by ext x; simp [nsmul_eq_mul]
      rw [hdiag] at hpow_ah
      have hper_z : v.expMap (z + realImage l) = v.expMap z := by
        rw [map_add, (v.eq_zero_iff (realImage l)).mp (lat.symm ▸ mem_realLattice.mpr ⟨l, hl, rfl⟩),
            add_zero]
      have hper_Nz : v.expMap (N_ord • z + realImage ((N_ord : E) • l)) = v.expMap (N_ord • z) := by
        rw [map_add, (v.eq_zero_iff (realImage ((N_ord : E) • l))).mp
          (lat.symm ▸ mem_realLattice.mpr ⟨_, hl', rfl⟩), add_zero]
      rw [hG _ i j (hper_z ▸ hidx' z) (by rw [hNz, hper_Nz]; exact hidx' _), hG _ i j (hidx' _) (hidx' _)]
      dsimp only [f, B]
      rw [hNz, hper_z, hFN_aut l hl z i (hidx' z), hFN_aut _ hl' (N_ord • z) j (hidx' _), hpow_ah]
      have hn : ahMultiplier l z ≠ 0 := mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
      have hring : (a₀ * (ahMultiplier l z * F_N z i)) ^ N_ord ^ 2 *
          M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p') =
          ahMultiplier l z ^ N_ord ^ 2 *
          ((a₀ * F_N z i) ^ N_ord ^ 2 * M.frame N_ord (fun _ ↦ i, j) (.of ℂ) ((v.expMap z).left ≫ p')) := by
        ring
      have hring2 : a₀ * (ahMultiplier l z ^ N_ord ^ 2 * F_N (N_ord • z) j) =
          ahMultiplier l z ^ N_ord ^ 2 * (a₀ * F_N (N_ord • z) j) := by ring
      rw [hring, hring2, mul_div_mul_left _ _ (pow_ne_zero _ hn)]
    have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
      refine ⟨hdiff, fun l hl z ↦ ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      simpa using hper γ hγ z
    have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
    intro z i j hi hj
    have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
    have hG0 : G 0 = M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') := by
      rw [hG 0 j₀ j₀ hj₀_0 (by simpa using hj₀_0)]
      simp [f, hB0]
    rw [hG0] at hconst
    exact (div_eq_iff (hB_ne _ _ hj)).mp ((hG z i j hi hj).symm.trans hconst)
  -- Step 6: prove `IsAlgebraic ℚ (ratShift γ (a₀ • entireTheta vacElem) 0)` for EVERY `γ : Unit → E`:
  refine New.Parameters.hasIntegralVacuum_of_oneStage_isAlgebraic (s₀ := s₀) ha₀_ne fun γ ↦ ?_
  -- Pick `N_ord ≠ 0` with `(N_ord : E) • γ ∈ idealLattice E Unit`:
  obtain ⟨N_ord, hN_ne, hN_mem⟩ : ∃ N_ord : ℕ, N_ord ≠ 0 ∧ (N_ord : E) • γ ∈ idealLattice E Unit := by
    have htor := realImage_mem_torsionPoints γ
    obtain ⟨N_ord, hN_ne, hN_real⟩ := htor
    refine ⟨N_ord, hN_ne, ?_⟩
    have hreal_nat : realImage ((N_ord : E) • γ) = N_ord • realImage γ := by
      rw [← cmDiag_realImage]; ext x; simp [nsmul_eq_mul]
    rw [← hreal_nat] at hN_real
    obtain ⟨l, hl, heq⟩ := mem_realLattice.mp hN_real
    have hleq : l = (N_ord : E) • γ := by
      funext u
      have hw : InfinitePlace E := Classical.arbitrary _
      have h1 := congrFun heq (hw, u)
      rw [realImage_apply, realImage_apply] at h1
      exact (Φ hw).injective ((div_left_inj₀ (scaleIdele_fst_ne_zero hw)).mp h1)
    exact hleq ▸ hl
  let z := realImage γ
  let x_γ : ComplexPoint Q := v.expMap z
  have hx_tor : N_ord • x_γ = 0 := by
    change N_ord • v.expMap (realImage γ) = 0
    rw [← map_nsmul]
    have hreal_nat : N_ord • realImage γ = realImage ((N_ord : E) • γ) := by
      rw [← cmDiag_realImage]; ext x; simp [nsmul_eq_mul]
    rw [hreal_nat]
    exact (v.eq_zero_iff _).mp (lat.symm ▸ mem_realLattice.mpr ⟨_, hN_mem, rfl⟩)
  obtain ⟨i, hi_X'⟩ := N.exists_landsIn (x_γ.left ≫ p')
  have hi : LandsIn (v.expMap z).left (p' ⁻¹ᵁ N.opens i) := landsIn_preimage.mpr hi_X'
  have hNz_exp : v.expMap (N_ord • z) = v.expMap 0 := by
    rw [map_nsmul, map_zero]; exact hx_tor
  have hj₀_Nz : LandsIn (v.expMap (N_ord • z)).left (p' ⁻¹ᵁ N.opens j₀) := hNz_exp ▸ hj₀_0
  have hpb := hpower N_ord z i j₀ hi hj₀_Nz
  -- Simplify `B (N_ord • z) j₀ = ahMultiplier ((N_ord : E) • γ) 0`:
  have hreal_nat : N_ord • z = realImage ((N_ord : E) • γ) := by
    rw [← cmDiag_realImage]; ext x; simp [z, nsmul_eq_mul]
  have hB_Nz : B (N_ord • z) j₀ = ahMultiplier ((N_ord : E) • γ) 0 := by
    rw [hreal_nat, ← zero_add (realImage ((N_ord : E) • γ))]
    dsimp only [B]
    rw [hFN_aut _ hN_mem 0 j₀ hj₀_0, mul_left_comm]
    change ahMultiplier ((N_ord : E) • γ) 0 * B 0 j₀ = _
    rw [hB0, mul_one]
  -- Extract the Gaussian factor `exp (-fockForm z z / 2)` from `ahMultiplier ((N_ord : E) • γ) 0`:
  let g_exp : ℂ := Complex.exp (-(fockForm (InfinitePlace E × Unit) z z / 2))
  have h_ah0 : ahMultiplier ((N_ord : E) • γ) 0 =
      (semichar (finiteImage ((N_ord : E) • γ)))⁻¹ *
        Complex.exp (fockForm (InfinitePlace E × Unit) z z / 2) ^ (N_ord ^ 2) := by
    simp only [ahMultiplier, map_zero, zero_add]
    rw [← hreal_nat]
    congr 1
    rw [← Complex.exp_nat_mul]
    congr 1
    have hf : fockForm (InfinitePlace E × Unit) (N_ord • z) (N_ord • z) =
        ((N_ord ^ 2 : ℕ) : ℂ) * fockForm (InfinitePlace E × Unit) z z := by
      rw [map_nsmul, map_nsmul, _root_.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
          Nat.cast_pow, pow_two]
      ring
    rw [hf]
    ring
  -- Combine `hpb`, `hB_Nz`, and `h_ah0` to show `(g_exp * B z i) ^ (N_ord ^ 2)` is algebraic over `ℚ`:
  have hpow_eq : (g_exp * B z i) ^ (N_ord ^ 2) *
      M.frame N_ord (fun _ ↦ i, j₀) (.of ℂ) (x_γ.left ≫ p') =
      M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') *
        (semichar (finiteImage ((N_ord : E) • γ)))⁻¹ := by
    rw [mul_pow, mul_assoc, hpb, hB_Nz, h_ah0]
    have hcancel : g_exp ^ (N_ord ^ 2) * Complex.exp (fockForm (InfinitePlace E × Unit) z z / 2) ^ (N_ord ^ 2) = 1 := by
      rw [← mul_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_pow]
    calc g_exp ^ N_ord ^ 2 * (M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') *
          ((semichar (finiteImage ((N_ord : E) • γ)))⁻¹ *
            Complex.exp (fockForm (InfinitePlace E × Unit) z z / 2) ^ N_ord ^ 2))
        = (g_exp ^ N_ord ^ 2 * Complex.exp (fockForm (InfinitePlace E × Unit) z z / 2) ^ N_ord ^ 2) *
          (M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') *
            (semichar (finiteImage ((N_ord : E) • γ)))⁻¹) := by ring
      _ = _ := by rw [hcancel, one_mul]
  -- Verify algebraicity of all three algebraic factors via `isAlgebraic_of_regular_at_torsion`:
  have hfl_x : LandsIn (x_γ.left ≫ p')
      (((N.pow (N_ord ^ 2)).mul (N.pull (M.multiple N_ord)).inv).opens (fun _ ↦ i, j₀)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi_X',
      landsIn_preimage.mpr (hmult_p' N_ord z ▸ landsIn_preimage.mp hj₀_Nz)⟩
  have hfl_0 : LandsIn ((v.expMap 0).left ≫ p')
      (((N.pow (N_ord ^ 2)).mul (N.pull (M.multiple N_ord)).inv).opens (fun _ ↦ j₀, j₀)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ landsIn_preimage.mp hj₀_0,
      landsIn_preimage.mpr (hmult_p' N_ord 0 ▸ by simpa using landsIn_preimage.mp hj₀_0)⟩
  have halg_fr_x : IsAlgebraic ℚ (M.frame N_ord (fun _ ↦ i, j₀) (.of ℂ) (x_γ.left ≫ p')) :=
    isAlgebraic_of_regular_at_torsion v hp'_gbc ((M.cubical N_ord).1.1 (fun _ ↦ i, j₀))
      hN_ne hx_tor hfl_x
  have halg_fr_0 : IsAlgebraic ℚ (M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p')) :=
    isAlgebraic_of_regular_at_torsion v hp'_gbc ((M.cubical N_ord).1.1 (fun _ ↦ j₀, j₀))
      one_ne_zero (by rw [map_zero, smul_zero]) hfl_0
  have halg_semi : IsAlgebraic ℚ (semichar (finiteImage ((N_ord : E) • γ)))⁻¹ := by
    have hsq : ((semichar (finiteImage ((N_ord : E) • γ)))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, pow_two, semichar_mul_self (mem_idealLattice.mp hN_mem), inv_one]
    exact isAlgebraic_of_pow_isAlgebraic two_ne_zero (hsq ▸ isAlgebraic_one)
  have hfr_x_ne : M.frame N_ord (fun _ ↦ i, j₀) (.of ℂ) (x_γ.left ≫ p') ≠ 0 :=
    ((M.cubical N_ord).2 (fun _ ↦ i, j₀) (.of ℂ) (x_γ.left ≫ p') hfl_x).ne_zero
  have halg_gB_pow : IsAlgebraic ℚ ((g_exp * B z i) ^ (N_ord ^ 2)) := by
    have hdiv : (g_exp * B z i) ^ (N_ord ^ 2) =
        (M.frame N_ord (fun _ ↦ j₀, j₀) (.of ℂ) ((v.expMap 0).left ≫ p') *
          (semichar (finiteImage ((N_ord : E) • γ)))⁻¹) /
        M.frame N_ord (fun _ ↦ i, j₀) (.of ℂ) (x_γ.left ≫ p') :=
      eq_div_of_mul_eq hfr_x_ne hpow_eq
    rw [hdiv, div_eq_mul_inv]
    exact (halg_fr_0.mul halg_semi).mul (isAlgebraic_inv halg_fr_x)
  have halg_gB : IsAlgebraic ℚ (g_exp * B z i) :=
    isAlgebraic_of_pow_isAlgebraic (pow_ne_zero 2 hN_ne) halg_gB_pow
  have halg_S : IsAlgebraic ℚ (S i (.of ℂ) (x_γ.left ≫ p')) :=
    isAlgebraic_of_regular_at_torsion v hp'_gbc (hS_sec.1 i) hN_ne hx_tor hi_X'
  -- Finally identify `ratShift γ (a₀ • entireTheta vacElem) 0 = (g_exp * B z i) * S i (x_γ ≫ p')`:
  have hrat_eq : ratShift γ (a₀ • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0 =
      (g_exp * B z i) * S i (.of ℂ) (x_γ.left ≫ p') := by
    rw [ratShift, RealComplexForm.thetaShift_apply, map_zero, neg_zero, add_zero, zero_add]
    dsimp only [g_exp, B, z]
    rw [mul_assoc, mul_assoc, hFN_sec (realImage γ) i hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrat_eq]
  exact halg_gB.mul halg_S

/-- **UNCONDITIONAL `P.HasIntegralVacuum` for EVERY totally real number field `k` and EVERY
`P : Parameters k`:** combines `exists_cmVariety_numberField_fibre P 0` with
`hasIntegralVacuum_of_numberField_model`, discharging `C/MAIN-h_vac` of `ERH.main` completely
unconditionally with zero remaining hypotheses! -/
theorem _root_.New.Parameters.hasIntegralVacuum
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : P.HasIntegralVacuum := by
  obtain ⟨K, _, X, _, _, p, hp, -⟩ := exists_cmVariety_numberField_fibre P 0
  exact P.hasIntegralVacuum_of_numberField_model 0 X hp

end ERH.VacuumDescent.CubicalFibreModel
