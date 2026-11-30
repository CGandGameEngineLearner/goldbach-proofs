import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedPolarizedGenericTwist
import New.Derivatives.Vacuum.MarkedWithinRowConstancy
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.TateReciprocityWeilData

/-!
# Host-Variety-Free (`bottomCMVariety`) & `h_cyc`-Free `HasOneSidedConjugateDatum` Endpoints

Sits above both `BottomCMModelConstruction` and `TateReciprocityWeilData` (avoiding the
`BottomCMModelConstruction → CMReciprocityTransport → TateReciprocityWeilData` cycle), combining
`ERH.BottomCMModel.bottomCMVariety_spec P`, `IntegralCMStage.h_idx_lieLattice`,
`TateReciprocityWeilData` Batches 5–10, and `MarkedPolarizedGenericTwist`:

1. `faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety`:
   unconditional `faltingsHeight S.principal.group = [P.E s : P.F] * M_bot.height Φ_vac` from ONE
   stage-independent additive isomorphism `e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ`.
2. `eventually_hasOneSidedConjugateDatum_of_bottomCMVariety_dualChart_and_perm`:
   dual-chart eventual-stage `ERH.HasOneSidedConjugateDatum` caller with ZERO `law`/`cube_fib`,
   ZERO `A_F`/`N_F`/`u₀`/`e_prod`/`faltingsHeight`, ZERO `h_cyc`/`HasSeparatingRowsAt`/`hL1`/`integ`/
   `stageDiscrCorrection`, and ZERO `|Nm(a)|^2 = q^[L:ℚ]`.
3. `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_cyclicLie_and_perm`:
   host-variety-free, dual-chart-free `MarkedScaledReciprocity` eventual-stage
   `ERH.HasOneSidedConjugateDatum` caller.
-/

noncomputable section

namespace ERH.ConjugateHostEndpoint

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.TateReciprocity
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Host-variety-free stage Faltings-height discharge (`faltingsHeight = [E_s : F] * M_bot.height Φ_vac`):**
instantiates `faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety` with
`ERH.BottomCMModel.bottomCMVariety P`, requiring ONLY ONE stage-independent additive isomorphism
`e_F : bottomCMVariety P ≅ (M_bot.A P.vacuumBottomCMType)_ℂ`! -/
theorem faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
    {P : Parameters k} (M_bot : ERH.BottomCMModelFamily P)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    New.Arakelov.faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
  obtain ⟨hN_F, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  let : ModuleObj ℤ (M_bot.A P.vacuumBottomCMType) := New.instModuleObjInt
  let hp_0 := (IsGroupBaseChange.toInt
    (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := M_bot.A P.vacuumBottomCMType)
      (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType)))).precomp_iso e_F
  exact faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
    M_bot hN_F hN_par (ERH.BottomCMModel.bottomCMUniformisation P) hu₀_smul hu₀_L
    (M_bot.embK P.vacuumBottomCMType) hp_0 S powers

/-- **Ultimate `h_cyc`-free, `HasSeparatingRowsAt`-free, host-variety-free, `law`-free,
norm-identity-free dual-chart eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
consumes ONLY `(TM, D₀, u, lat, powers, hvac)`, `(M_bot, hAvg)`, ONE stage-independent additive
isomorphism `e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ`, and at each stage `s ≥ s₁`:
`(action, cm)`, dual primitive chart `(w, hw, dual, h_eig)`, and transitive `π`-orbit-constant
polarized comparisons! -/
theorem eventually_hasOneSidedConjugateDatum_of_bottomCMVariety_dualChart_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj M.group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj M.group,
                  IsAdditive f ∧
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app M.group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app M.group).left).picClass ∧
                  (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨hN_F, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  let : ModuleObj ℤ (M_bot.A P.vacuumBottomCMType) := New.instModuleObjInt
  let hp_0 := (IsGroupBaseChange.toInt
    (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := M_bot.A P.vacuumBottomCMType)
      (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType)))).precomp_iso e_F
  exact eventually_hasOneSidedConjugateDatum_of_hostVariety_dualChart_and_perm
    P TM D₀ u lat powers hvac M_bot hAvg hN_F hN_par (ERH.BottomCMModel.bottomCMUniformisation P)
    hu₀_smul hu₀_L (M_bot.embK P.vacuumBottomCMType) hp_0 h_geom

/-- **Host-variety-free, dual-chart-free `MarkedScaledReciprocity` eventual-stage
`ERH.HasOneSidedConjugateDatum` caller:**
replaces the 8 host-variety arguments of
`eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_hostVariety_cyclicLie_and_perm` with ONE
stage-independent additive isomorphism `e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_cyclicLie_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ P_K : Ideal (𝓞 T.K), P_K.IsMaximal →
            ∃ v ∈ New.Arakelov.lieLattice M.group w,
              New.Arakelov.lieLattice M.group w ≤
                Submodule.span (𝓞 T.K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
                  P_K • New.Arakelov.lieLattice M.group w) ∧
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let ρ := emb.comp (IntermediateField.inclusion le)
                let ρ' := (r emb).comp (IntermediateField.inclusion le)
                let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (D₀ s).group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj (D₀ s).group,
                  ∃ hadd : IsAdditive f,
                    letI := hadd
                    Pic.pull f.left ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                      q • ((D₀ s).line.pull
                        ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                    (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                      Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨hN_F, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  let : ModuleObj ℤ (M_bot.A P.vacuumBottomCMType) := New.instModuleObjInt
  let hp_0 := (IsGroupBaseChange.toInt
    (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := M_bot.A P.vacuumBottomCMType)
      (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType)))).precomp_iso e_F
  exact eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_hostVariety_cyclicLie_and_perm
    P TM D₀ u lat powers hvac M_bot hAvg hN_F hN_par (ERH.BottomCMModel.bottomCMUniformisation P)
    hu₀_smul hu₀_L (M_bot.embK P.vacuumBottomCMType) hp_0 h_geom

/-! ## Unconditional `h_cyc`-Free Discharge of `erh-23`'s Arbitrary-Chart Finite-Correction Equation -/

/-- **Unconditional local `𝓞 (P.E s) ⊗ 𝓞 R.field`-cyclicity of `markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w)`**
for EVERY `MarkedPrincipalCMStage P s TM.K` with `HasMarkedThetaPowers` and EVERY algebraic Lie chart `w`
over `TM.K` (**ZERO `dual`, ZERO `diagonal`, ZERO `h_cyc`, ZERO `HasSeparatingRowsAt`!**):
upgrades `S` to `IntegralCMStage` via `integralCubeLaw_of_markedThetaPowers`, pulls Raynaud's
`separating_rows_at_primes` back along `intBase TM.K R.field`, applies `exists_fibre_comparison`
on `A_F := (Over.pullback (intBase TM.K R.field)).obj S.principal.group`, conjugates by `R.matrix`,
and invokes `ERH.MarkedCotangent.h_cyc_of_separating_rows`. -/
theorem scaledReciprocity_markedAxisLattice_cyclic
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (Q_F : Ideal (𝓞 R.field)) [hQ_F : Q_F.IsMaximal] :
    ∃ u ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w),
      markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w) ≤
        Submodule.span (𝓞 R.field)
          (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ scaledReciprocity_cmEmbedding hw R τ a * u τ) ⊔
          Q_F • markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w) := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : NumberField R.field := R.numberField
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let M_int : IntegralCMStage P s TM.K :=
    ⟨S, S.principal.integralCubeLaw_of_markedThetaPowers P s S.uniformisation S.lattice powers⟩
  let bKF : Spec (of (𝓞 R.field)) ⟶ Spec (of (𝓞 TM.K)) := New.Arakelov.intBase TM.K R.field
  let A_F : Over (Spec (of (𝓞 R.field))) := (Over.pullback bKF).obj S.principal.group
  let p_ext : (Over.map bKF).obj A_F ⟶ S.principal.group :=
    (Over.mapPullbackAdj bKF).counit.app S.principal.group
  have hp_ext : IsGroupBaseChange (R := 𝓞 (P.E s)) bKF p_ext :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bKF (A := S.principal.group)
  have hsm_F : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_F.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hp_ext.isPullback
      powers.relativeDimension
  have hw_F : IsLieChart A_F (New.Arakelov.genericBase R.field) (p_ext.left ⁻¹ᵁ U)
      (New.pullChart p_ext w) (fun a ↦ (m a).map (ofHom (algebraMap TM.K R.field))) :=
    New.Arakelov.isLieChart_pullChart hp_ext hw
  have hlat_F : New.Arakelov.lieLattice A_F (New.pullChart p_ext w) =
      New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice S.principal.group w) :=
    New.Arakelov.lieLattice_baseChange hp_ext powers.relativeDimension hw
  -- Extract residue characteristic `p` of `Q_F` and a `p`-adic place of `ℂ` inducing `Q_F` on `R.field`.
  have hQ0 : Q_F ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ_F (RingOfIntegers.not_isField R.field)
  obtain ⟨p, hp, hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem hQ_F.isPrime
    (Ideal.absNorm Q_F) (mt Ideal.absNorm_eq_zero_iff.1 hQ0) (Ideal.absNorm_mem Q_F)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨pl, hpl⟩ := IntegralCMStage.exists_padicPlace_of_prime p Q_F hpQ
  let : PadicPlace p := pl
  let := geometricChartAlgebra p
  let g_F : 𝓞 R.field →+* embValRing (p := p) :=
    (R.field.val.toRingHom.comp (algebraMap (𝓞 R.field) R.field)).codRestrict embValRing.toSubring
      (norm_ringOfIntegers_le (ιₚ.comp R.field.val.toRingHom))
  let g_K : 𝓞 TM.K →+* embValRing (p := p) :=
    (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)).codRestrict embValRing.toSubring
      (norm_ringOfIntegers_le (ιₚ.comp TM.K.val.toRingHom))
  let f : embValRing (p := p) →+* IsLocalRing.ResidueField (valRingCp p) :=
    (IsLocalRing.residue (valRingCp p)).comp (algebraMap (embValRing (p := p)) (valRingCp p))
  have hker : RingHom.ker (f.comp g_F) = Q_F := by
    ext x
    rw [RingHom.mem_ker, hpl x]
    change IsLocalRing.residue (valRingCp p)
      (algebraMap (embValRing (p := p)) (valRingCp p) (g_F x)) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      New.isUnit_integer_iff_norm_eq_one]
    have h_le : ‖((algebraMap (embValRing (p := p)) (valRingCp p) (g_F x) : valRingCp p) : ℂ_[p])‖ ≤ 1 :=
      (algebraMap (embValRing (p := p)) (valRingCp p) (g_F x)).2
    change ¬ ‖pl.ιₚ ((x : R.field) : ℂ)‖ = 1 ↔ ‖pl.ιₚ ((x : R.field) : ℂ)‖ < 1
    exact ⟨fun h ↦ lt_of_le_of_ne h_le h, fun h ↦ h.ne⟩
  -- Pull an integral chart of `S.principal.group` at `Spec embValRing` to `A_F` at `Spec Ω`.
  obtain ⟨W, w_p, mR, hW⟩ :=
    exists_isLieChart (O := 𝓞 (P.E s)) M_int.relativeDimension (integralBase TM.K.val.toRingHom p)
  have hbc_p := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase TM.K.val.toRingHom p)
    (A := S.principal.group)
  have hW1 : IsLieChart S.principal.group
      (𝟙 (Spec (of (embValRing (p := p)))) ≫ integralBase TM.K.val.toRingHom p) W w_p mR := by
    have h := hW (φ := 𝟙 (of (embValRing (p := p))))
      (t := 𝟙 (Spec (of (embValRing (p := p)))) ≫ integralBase TM.K.val.toRingHom p)
      (by rw [Spec.map_id])
    simpa using h
  have h_rows := M_int.separating_rows_at_primes p (New.IsLieChart.baseChange hbc_p hW1)
  have hg_comp : g_F.comp (algebraMap (𝓞 TM.K) (𝓞 R.field)) = g_K := by
    ext x; rfl
  have hbase_eq : Spec.map (ofHom (f.comp g_F)) ≫ bKF = Spec.map (ofHom (f.comp g_K)) := by
    dsimp only [bKF, New.Arakelov.intBase]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hΩ_K : IsLieChart S.principal.group (Spec.map (ofHom (f.comp g_K))) W w_p
      (fun a : 𝓞 (P.E s) ↦ (mR a).map (ofHom f)) :=
    hW (φ := ofHom f) (by
      change Spec.map (ofHom f) ≫ Spec.map (ofHom g_K) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
  have hΩ_F : IsLieChart A_F (Spec.map (ofHom (f.comp g_F))) (p_ext.left ⁻¹ᵁ W)
      (New.pullChart p_ext w_p) (fun a : 𝓞 (P.E s) ↦ (mR a).map (ofHom f)) :=
    New.IsLieChart.baseChange hp_ext (hbase_eq.symm ▸ hΩ_K)
  -- Fibre comparison on `A_F` composed with the `𝓞 R.field`-linear equivalence `B : markedAxisLattice ≃ lieLattice A_F`.
  let Ω := IsLocalRing.ResidueField (valRingCp p)
  obtain ⟨θ_ext, hθ_equiv, hθ_pair⟩ :=
    New.Arakelov.exists_fibre_comparison hsm_F Q_F hw_F (f.comp g_F) hker hΩ_F
  let 𝓛 : Submodule (𝓞 R.field) (P.Φ s → R.field) :=
    markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w)
  have h𝓛_fg : 𝓛.FG :=
    markedAxisLattice_fg R.extendsModel R.matrix (New.Arakelov.lieLattice_fg powers.relativeDimension hw)
  have h𝓛_stable : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → R.field), x ∈ 𝓛 →
      (fun τ ↦ scaledReciprocity_cmEmbedding hw R τ a * x τ) ∈ 𝓛 :=
    markedAxisLattice_stable_of_intertwine P s R.extendsModel (scaledReciprocity_cmEmbedding hw R)
      (fun _ _ ↦ rfl) hw R.matrix (S.scaledTangent_action hw R.native)
  let eB : 𝓛 ≃ₗ[𝓞 R.field] New.Arakelov.lieLattice A_F (New.pullChart p_ext w) :=
    { toFun := fun x ↦ ⟨R.matrix.val *ᵥ x.1, hlat_F.symm ▸ (mem_markedAxisLattice_iff R.extendsModel
        R.matrix (New.Arakelov.lieLattice S.principal.group w) x.1).1 x.2⟩
      invFun := fun y ↦ ⟨R.matrix⁻¹.val *ᵥ y.1,
        ⟨y.1, hlat_F ▸ y.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change R.matrix.val *ᵥ ((c : R.field) • x.1) = (c : R.field) • (R.matrix.val *ᵥ x.1)
        exact Matrix.mulVec_smul _ _ _)
      left_inv := fun x ↦ Subtype.ext (by
        change R.matrix⁻¹.val *ᵥ (R.matrix.val *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, show R.matrix⁻¹.val * R.matrix.val = 1 by simp, Matrix.one_mulVec])
      right_inv := fun y ↦ Subtype.ext (by
        change R.matrix.val *ᵥ (R.matrix⁻¹.val *ᵥ y.1) = y.1
        rw [Matrix.mulVec_mulVec, show R.matrix.val * R.matrix⁻¹.val = 1 by simp, Matrix.one_mulVec]) }
  let θ : 𝓛 →ₛₗ[f.comp g_F] (Fin (Fintype.card (P.Φ s)) → Ω) := θ_ext.comp eB.toLinearMap
  let φ : 𝓞 R.field ⧸ Q_F →+* Ω := Ideal.Quotient.lift Q_F (f.comp g_F) fun a ha ↦ by
    rw [← hker] at ha; exact ha
  have hφ (r : 𝓞 R.field) : φ (Ideal.Quotient.mk Q_F r) = (f.comp g_F) r := rfl
  have h_le : (Q_F • ⊤ : Submodule (𝓞 R.field) 𝓛) ≤ LinearMap.ker θ := by
    refine Submodule.smul_le.2 fun q hq x _ ↦ ?_
    have hq0 : (f.comp g_F) q = 0 := by rw [← RingHom.mem_ker, hker]; exact hq
    rw [LinearMap.mem_ker, map_smulₛₗ, hq0, zero_smul]
  let θ₀ : (𝓛 ⧸ (Q_F • ⊤ : Submodule (𝓞 R.field) 𝓛)) →ₛₗ[f.comp g_F] (Fin (Fintype.card (P.Φ s)) → Ω) :=
    Submodule.liftQ _ θ h_le
  let θ' : (𝓛 ⧸ (Q_F • ⊤ : Submodule (𝓞 R.field) 𝓛)) →ₛₗ[φ] (Fin (Fintype.card (P.Φ s)) → Ω) :=
    { toFun := θ₀
      map_add' := map_add θ₀
      map_smul' := fun r x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [Module.Quotient.mk_smul_mk]
        exact (map_smulₛₗ θ r x).trans (by rw [hφ]; rfl) }
  have hθ' (x : 𝓛) : θ' (Submodule.Quotient.mk x) = θ_ext (eB x) := rfl
  refine ERH.MarkedCotangent.h_cyc_of_separating_rows (scaledReciprocity_cmEmbedding hw R) 𝓛
    h𝓛_fg h𝓛_stable Q_F p hpQ φ θ' (fun a ↦ (mR a).map f) ?_ ?_ ?_
  · intro a v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change θ' (Submodule.Quotient.mk (New.Colmez.latticeAction
      (fun τ ↦ New.Arakelov.ringOfIntegersMap (scaledReciprocity_cmEmbedding hw R τ))
      𝓛 h𝓛_stable a x)) = ((mR a).map f).mulVec (θ' (Submodule.Quotient.mk x))
    rw [hθ', hθ']
    have h_cm : (eB (New.Colmez.latticeAction
        (fun τ ↦ New.Arakelov.ringOfIntegersMap (scaledReciprocity_cmEmbedding hw R τ))
        𝓛 h𝓛_stable a x)).1 =
        ((m a).map (ofHom (algebraMap TM.K R.field))).mulVec (eB x).1 :=
      intertwine_over_field_of_complex P s R.extendsModel (scaledReciprocity_cmEmbedding hw R)
        (fun _ _ ↦ rfl) R.matrix (S.scaledTangent_action hw R.native) a x.1
    have hac : ((m a).map (ofHom (algebraMap TM.K R.field))).mulVec (eB x).1 ∈
        New.Arakelov.lieLattice A_F (New.pullChart p_ext w) := h_cm ▸ Subtype.property _
    have h_eq : eB (New.Colmez.latticeAction
        (fun τ ↦ New.Arakelov.ringOfIntegersMap (scaledReciprocity_cmEmbedding hw R τ))
        𝓛 h𝓛_stable a x) = ⟨_, hac⟩ := Subtype.ext h_cm
    rw [h_eq]
    exact hθ_equiv a (eB x) hac
  · intro b hb
    have hb_eq : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
    have h_comp : θ' ∘ b = ![θ' (b 0), θ' (b 1)] := by funext i; fin_cases i <;> rfl
    rw [hb_eq] at hb
    rw [h_comp, LinearIndependent.pair_iff]
    intro s₀ t₀ hst
    by_contra h_ne
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (b 0)
    obtain ⟨x', hx'⟩ := Submodule.Quotient.mk_surjective _ (b 1)
    rw [← hx, ← hx', hθ', hθ'] at hst
    have h_ne' : s₀ ≠ 0 ∨ t₀ ≠ 0 := by by_contra h; push Not at h; exact h_ne h
    obtain ⟨c, c', hcc, h_mem⟩ := hθ_pair (eB x) (eB x') s₀ t₀ hst h_ne'
    have h_mem_L : (c • x + c' • x').1 ∈ Q_F • 𝓛 := by
      have h1 : (eB (c • x + c' • x')).1 ∈ Q_F • New.Arakelov.lieLattice A_F (New.pullChart p_ext w) := by
        simpa only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower] using h_mem
      have hmap : Q_F • 𝓛 = (Q_F • New.Arakelov.lieLattice A_F (New.pullChart p_ext w)).map
          ((Matrix.toLin' R.matrix⁻¹.val).restrictScalars (𝓞 R.field)) := by
        rw [Submodule.map_smul'']
        congr 1
        rw [hlat_F]
        rfl
      rw [hmap]
      refine ⟨(eB (c • x + c' • x')).1, h1, ?_⟩
      change R.matrix⁻¹.val *ᵥ (R.matrix.val *ᵥ (c • x + c' • x').1) = (c • x + c' • x').1
      rw [Matrix.mulVec_mulVec, show R.matrix⁻¹.val * R.matrix.val = 1 by simp, Matrix.one_mulVec]
    have h_mem' : c • x + c' • x' ∈ (Q_F • ⊤ : Submodule (𝓞 R.field) 𝓛) := by
      have h_map : (Q_F • 𝓛 : Submodule (𝓞 R.field) (P.Φ s → R.field)) =
          (Q_F • ⊤ : Submodule (𝓞 R.field) 𝓛).map 𝓛.subtype := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rw [h_map] at h_mem_L
      obtain ⟨y, hy, hy'⟩ := h_mem_L
      exact (Subtype.ext hy' : y = c • x + c' • x') ▸ hy
    have h_zero : Ideal.Quotient.mk Q_F c • b 0 + Ideal.Quotient.mk Q_F c' • b 1 = 0 := by
      rw [← hx, ← hx', Module.Quotient.mk_smul_mk, Module.Quotient.mk_smul_mk,
        ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      exact h_mem'
    have hpair := LinearIndependent.pair_iff.1 hb (Ideal.Quotient.mk Q_F c) (Ideal.Quotient.mk Q_F c') h_zero
    exact hcc.elim (fun hc ↦ hc (Ideal.Quotient.eq_zero_iff_mem.1 hpair.1))
      (fun hc' ↦ hc' (Ideal.Quotient.eq_zero_iff_mem.1 hpair.2))
  · intro w_p hw_p
    obtain ⟨r, H, μ, a, hμ, heig, hsep⟩ := h_rows w_p hw_p
    exact ⟨Fin r, H, μ, a, hμ, fun j v _ ↦ heig j v, hsep⟩

/-- **Unconditional `dual`-free, `diagonal`-free, `h_cyc`-free, `HasSeparatingRowsAt`-free
discharge of `erh-23`'s exact finite-correction equation (`8e043d532f5` `EndpointInputs.lean`):**
for ANY `MarkedPrincipalCMStage P s TM.K` with `HasMarkedThetaPowers`, ANY algebraic Lie chart `w`
over `TM.K` (`hw`), and `R := S.scaledReciprocity powers hvac hw`, proves
`2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)| = stageDiscrCorrection P s`
from marked-axis primitivity `h_eig` ALONE! -/
theorem scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_markedThetaPowers
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (h_eig : ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    2 * ERH.MarkedCotangent.coordinateLatticeDegree (A := S.principal.group) w +
      (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  exact finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice P s R.extendsModel
    (scaledReciprocity_cmEmbedding hw R) (fun _ _ ↦ rfl) powers.relativeDimension hw R.matrix
    (S.scaledTangent_action hw R.native)
    (fun Q_F hQ_F ↦ by
      have := hQ_F
      exact scaledReciprocity_markedAxisLattice_cyclic powers hw R Q_F) h_eig

/-- **Ultimate dual-chart-free, `h_cyc`-free, `HasSeparatingRowsAt`-free, host-variety-free,
`law`-free, `cube_fib`-free, `e_prod`-free, `faltingsHeight`-free, `stageDiscrCorrection`-free,
norm-identity-free eventual-stage `ERH.HasOneSidedConjugateDatum` caller on `MarkedScaledReciprocity`:**
takes ONLY `(TM, D₀, u, lat, powers, hvac)`, `(M_bot, hAvg)`, ONE stage-independent additive
isomorphism `e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ`, and at each stage `s ≥ s₁`:
`(action, cm)`, **ANY** algebraic Lie chart `(U, w, m, hw)` over `T.K` satisfying marked-axis
primitivity `h_eig`, and transitive `π`-orbit-constant polarized comparisons on `R.reading`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let ρ := emb.comp (IntermediateField.inclusion le)
                let ρ' := (r emb).comp (IntermediateField.inclusion le)
                let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (D₀ s).group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj (D₀ s).group,
                  ∃ hadd : IsAdditive f,
                    letI := hadd
                    Pic.pull f.left ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                      q • ((D₀ s).line.pull
                        ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                    (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                      Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_markedThetaPowers
        (powers s) hw R h_eig
      have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
        M_bot e_F S (powers s)
      have hdet := R.detHeight (powers s) hw
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      have hcomp (j : P.Φ s) : R.HasAxisComparisons i₀ j := by
        obtain ⟨L, _, le, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rows j
        simpa [hπj] using scaledReciprocity_hasAxisComparisons_of_perm R (powers s) le r π q hq
          a ha hnorm_orb hgeom i₀
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ
        (fun a b ↦ (R.equal_average (powers s) (hcomp a)).trans
          (R.equal_average (powers s) (hcomp b)).symm)
        hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-! ## Chart-Free (`exists_isLieChart`) Canonical `ScaledReciprocity` & Generic-Fibre Twist Endpoints -/

/-- **Unconditional existence of a `P.Φ s`-indexed algebraic `𝓞 (P.E s)`-Lie chart over `K`
on ANY `MarkedPrincipalCMStage P s K` with `HasMarkedThetaPowers`:**
applies `New.exists_isLieChart` at `genericBase K` and reindexes `Fin (card (P.Φ s)) ≃ P.Φ s`. -/
theorem exists_stage_isLieChart
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    ∃ (U : S.principal.group.left.Opens) (w : P.Φ s → Γ(S.principal.group.left, U))
      (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)),
      IsLieChart S.principal.group (New.Arakelov.genericBase K) U w m := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨U, w₀, m₀, hW⟩ :=
    exists_isLieChart (O := 𝓞 (P.E s)) powers.relativeDimension (New.Arakelov.genericBase K)
  have hw₀ : IsLieChart S.principal.group (New.Arakelov.genericBase K) U w₀ m₀ := by
    have h := hW (φ := 𝟙 (of K)) (t := New.Arakelov.genericBase K) (by simp)
    simpa using h
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  exact ⟨U, w₀ ∘ e, fun a ↦ (m₀ a).submatrix e e, hw₀.reindex e⟩

/-- Canonical algebraic open neighborhood `U` of the origin on `S.principal.group` over `K`. -/
def canonicalChartOpen
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    S.principal.group.left.Opens :=
  (exists_stage_isLieChart S powers).choose

/-- Canonical algebraic `P.Φ s`-indexed Lie coordinates `w` on `S.principal.group` over `K`. -/
def canonicalChartCoords
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    P.Φ s → Γ(S.principal.group.left, canonicalChartOpen S powers) :=
  (exists_stage_isLieChart S powers).choose_spec.choose

/-- Canonical `𝓞 (P.E s)`-action matrices in `canonicalChartCoords S powers`. -/
def canonicalChartMatrices
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K) :=
  (exists_stage_isLieChart S powers).choose_spec.choose_spec.choose

theorem canonicalChart_isLieChart
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    IsLieChart S.principal.group (New.Arakelov.genericBase K)
      (canonicalChartOpen S powers) (canonicalChartCoords S powers) (canonicalChartMatrices S powers) :=
  (exists_stage_isLieChart S powers).choose_spec.choose_spec.choose_spec

/-- **Chart-free canonical `ScaledReciprocity`** attached directly to `(S, powers, hvac)` with
ZERO Lie-chart input `(U, w, m, hw)`. -/
def canonicalScaledReciprocity
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    S.ScaledReciprocity (TM := TM) (canonicalChartCoords S powers) :=
  S.scaledReciprocity powers hvac (canonicalChart_isLieChart S powers)

/-- **Chart-free canonical marked-axis integral Lie lattice** over `𝓞 (canonicalScaledReciprocity ...).field`. -/
def canonicalMarkedAxisLattice
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    Submodule (𝓞 (canonicalScaledReciprocity S powers hvac).field)
      (P.Φ s → (canonicalScaledReciprocity S powers hvac).field) :=
  let R := canonicalScaledReciprocity S powers hvac
  letI : NumberField R.field := R.numberField
  markedAxisLattice R.extendsModel R.matrix
    (New.Arakelov.lieLattice S.principal.group (canonicalChartCoords S powers))

/-- **Chart-free, `dual`-free, `h_cyc`-free, host-variety-free, `law`-free, norm-identity-free
eventual-stage `ERH.HasOneSidedConjugateDatum` caller (`MarkedScaledReciprocity`):**
eliminates the entire Lie-chart existential `(U, w, m, hw)` as well (via `exists_stage_isLieChart`),
asking ONLY for:
1. ONE stage-independent additive isomorphism `e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ`,
2. at each stage `s ≥ s₁`: the CM action `(action, cm)` on `D₀ s`,
3. marked-axis primitivity `h_eig` on `canonicalMarkedAxisLattice`, and
4. transitive `π`-orbit-constant polarized comparisons on `canonicalScaledReciprocity`! -/
theorem eventually_hasOneSidedConjugateDatum_of_bottomCMVariety_and_canonicalScaledReciprocity
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        let R := canonicalScaledReciprocity S (powers s) (hvac s)
        letI : NumberField R.field := R.numberField
        (∀ (τ : P.Φ s) (y : R.field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice S (powers s) (hvac s) ↔
            y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
        ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
          ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
            (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
            π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
            (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
            ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
              let ρ := emb.comp (IntermediateField.inclusion le)
              let ρ' := (r emb).comp (IntermediateField.inclusion le)
              let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (D₀ s).group ⟶
                  (Over.pullback (New.Arakelov.complexBase η')).obj (D₀ s).group,
                ∃ hadd : IsAdditive f,
                  letI := hadd
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                  (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_perm
    P TM D₀ u lat powers hvac M_bot hAvg e_F (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, h_eig, i₀, rows⟩ := h_geom s hs
  let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
  exact ⟨action, cm, canonicalChartOpen S (powers s), canonicalChartCoords S (powers s),
    canonicalChartMatrices S (powers s), canonicalChart_isLieChart S (powers s), h_eig, i₀, rows⟩

/-- **Combined `bottomCMVariety` + `h_cyc`-free + `MarkedPolarizedGenericTwist` (`carbon-15` `9a31353fd28`)
dual-chart eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
consumes ONLY ONE generic-fibre `q = 1` polarized CM twist per pair `(i₀, j)` (ZERO `∀ emb`,
ZERO `f_emb`, ZERO `homTangent`, ZERO `a : L`, ZERO `|Nm(a)| = 1`, ZERO `R_emb`, ZERO integral
extension of the twist isomorphism!), together with ONE stage-independent
`e_F : bottomCMVariety P ≅ (M_bot.A Φ_vac)_ℂ` and a dual primitive Lie chart `(w, hw, dual, h_eig)`! -/
theorem eventually_hasOneSidedConjugateDatum_of_bottomCMVariety_dualChart_and_genericFibre_cmTwists
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (extK : T.K ≤ L)
              (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
              (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
              (_ : UniversallyClosed A_L.hom) (_ : UniversallyClosed B_L.hom)
              (d : ℕ) (_ : SmoothOfRelativeDimension d A_L.hom) (_ : SmoothOfRelativeDimension d B_L.hom)
              (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
              (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
              (p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
                New.Arakelov.intBase T.K L)).obj A_L ⟶ (D₀ s).group)
              (_ : letI := (IntermediateField.inclusion extK).toAlgebra
                letI := action; letI := hModA
                IsGroupBaseChange (New.Arakelov.intBase T.K L) (R := 𝓞 (P.E s)) p_ext)
              (p_bc : (Over.map (New.Arakelov.intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L)
              (_ : letI := hModA; letI := hModB
                IsGroupBaseChange (New.Arakelov.intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
              (X : Over (Spec (of L))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
              (p_X : (Over.map (New.Arakelov.genericBase L)).obj X ⟶ B_L)
              (q_X : (Over.map (New.Arakelov.genericBase L)).obj X ⟶ A_L)
              (_ : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.genericBase L) p_X)
              (_ : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.genericBase L) q_X),
              (letI := hModA_tw;
                IsLieChart A_L (New.Arakelov.genericBase L) (p_ext.left ⁻¹ᵁ U) (New.pullChart p_ext w)
                  (fun a ↦ (m (New.Arakelov.ringOfIntegersMap g.toRingHom a)).map
                    (ofHom (IntermediateField.inclusion extK).toRingHom))) ∧
              (((D₀ s).line.pull (q_X.left ≫ p_ext.left)).picClass =
                ((D₀ s).line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass) ∧
              (∀ a : 𝓞 (P.E s),
                α ((IntermediateField.inclusion extK) (S.cmEmbedding hw dual i₀ (a : P.E s))) =
                  (IntermediateField.inclusion extK) (S.cmEmbedding hw dual j (g (a : P.E s))))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let t (η : (TM s).K →ₐ[ℚ] ℂ) := (S.reciprocityWeil (powers s) hw dual η.toRingHom).scale
      let μ η i := Real.log (‖t η i‖ ^ 2)
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers S (powers s) hw dual h_eig
      have h_stage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
        M_bot e_F S (powers s)
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) M_bot
        hw dual h_integ h_idx h_stage
      have hsame (j : P.Φ s) :
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η j) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η i₀) := by
        obtain ⟨L, _, extK, α, g, A_L, B_L, _, _, _, _, d, hsmA, hsmB, hModA, hModB, hModA_tw,
          p_ext, hp_ext, p_bc, hp_bc, X, _, _, p_X, q_X, hp_X, hq_X, hz_tw, hpol, hΦ_eq⟩ := rows j
        exact ERH.MarkedPolarizedGenericTwist.avg_log_scale_eq_of_genericFibre_polarized_cmTwist
          S (powers s) hw dual extK α g hsmA hsmB hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X
          hz_tw hpol i₀ j (h_eig i₀) (h_eig j) hΦ_eq
      exact ⟨μ, fun _ ↦ ⟨fun i ↦
        ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s M_bot hAvg μ (fun i j ↦ (hsame i).trans (hsame j).symm) det i, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-! ## Unconditional `ERH.bottomCMModelFamily` (`C/END-18` Closed!) Endpoints — ZERO `M_bot`, ZERO `e_F`! -/

/-- **100% UNCONDITIONAL stage Faltings-height theorem on ANY `MarkedPrincipalCMStage P s K` with
`HasMarkedThetaPowers` (`ZERO M_bot`, `ZERO e_F`, `ZERO A_F`, `ZERO e_prod`!):**
composes `exists_iso_cmVariety_of_markedPrincipalCMStage` + `ERH.hasHeight_of_iso_cmVariety` with
`ERH.faltingsHeight_stage_eq_finrank_mul_bottomCMModelFamily` (`C/END-18` closed!). -/
theorem faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    New.Arakelov.faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨e, hlin⟩ := exists_iso_cmVariety_of_markedPrincipalCMStage S powers
  have : IsAdditive e.hom := hlin.toIsAddMonHom
  have hAs : New.Arakelov.HasHeight S.principal.group :=
    ERH.hasHeight_of_iso_cmVariety P s K.val.toRingHom e powers.relativeDimension
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  let hp_s := (IsGroupBaseChange.toInt
    (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group)
      (New.Arakelov.complexBase K.val.toRingHom))).precomp_iso e
  exact ERH.faltingsHeight_stage_eq_finrank_mul_bottomCMModelFamily P s K.val.toRingHom hAs hp_s

/-- **Ultimate ZERO-`M_bot`, ZERO-`e_F`, ZERO-`(U,w,m,hw)`, ZERO-`dual`, ZERO-`h_cyc`,
ZERO-`HasSeparatingRowsAt`, ZERO-`law`, ZERO-`stageDiscrCorrection`, ZERO-norm-identity
eventual-stage `ERH.HasOneSidedConjugateDatum` caller directly matching flagship `EndpointInputs.lean`:**
takes ONLY `(TM, D₀, u, lat, powers, hvac)`, `hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height`,
and at each stage `s ≥ s₁`: `(action, cm)`, `h_eig` on `canonicalMarkedAxisLattice`, and transitive
`π`-orbit-constant polarized comparisons on `canonicalScaledReciprocity`! -/
theorem eventually_hasOneSidedConjugateDatum_of_canonicalScaledReciprocity
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        let R := canonicalScaledReciprocity S (powers s) (hvac s)
        letI : NumberField R.field := R.numberField
        (∀ (τ : P.Φ s) (y : R.field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice S (powers s) (hvac s) ↔
            y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
        ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
          ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
            (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
            π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
            (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
            ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
              let ρ := emb.comp (IntermediateField.inclusion le)
              let ρ' := (r emb).comp (IntermediateField.inclusion le)
              let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (D₀ s).group ⟶
                  (Over.pullback (New.Arakelov.complexBase η')).obj (D₀ s).group,
                ∃ hadd : IsAdditive f,
                  letI := hadd
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                  (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := canonicalScaledReciprocity S (powers s) (hvac s)
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_markedThetaPowers
        (powers s) (canonicalChart_isLieChart S (powers s)) R h_eig
      have hstage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
        S (powers s)
      have hdet := R.detHeight (powers s) (canonicalChart_isLieChart S (powers s))
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      have hcomp (j : P.Φ s) : R.HasAxisComparisons i₀ j := by
        obtain ⟨L, _, le, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rows j
        simpa [hπj] using scaledReciprocity_hasAxisComparisons_of_perm R (powers s) le r π q hq
          a ha hnorm_orb hgeom i₀
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s (ERH.bottomCMModelFamily P) hAvg μ
        (fun a b ↦ (R.equal_average (powers s) (hcomp a)).trans
          (R.equal_average (powers s) (hcomp b)).symm)
        hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-- **ZERO-`M_bot`, ZERO-`e_F`, ZERO-`h_cyc`, ZERO-`law`, ZERO-`∀ emb` / ZERO-`a` / ZERO-`homTangent`
dual-chart + generic-fibre `q = 1` polarized CM twist eventual-stage `ERH.HasOneSidedConjugateDatum`
caller directly matching flagship `EndpointInputs.lean`!** -/
theorem eventually_hasOneSidedConjugateDatum_of_dualChart_and_genericFibre_cmTwists
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (extK : T.K ≤ L)
              (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
              (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
              (_ : UniversallyClosed A_L.hom) (_ : UniversallyClosed B_L.hom)
              (d : ℕ) (_ : SmoothOfRelativeDimension d A_L.hom) (_ : SmoothOfRelativeDimension d B_L.hom)
              (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
              (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
              (p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
                New.Arakelov.intBase T.K L)).obj A_L ⟶ (D₀ s).group)
              (_ : letI := (IntermediateField.inclusion extK).toAlgebra
                letI := action; letI := hModA
                IsGroupBaseChange (New.Arakelov.intBase T.K L) (R := 𝓞 (P.E s)) p_ext)
              (p_bc : (Over.map (New.Arakelov.intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L)
              (_ : letI := hModA; letI := hModB
                IsGroupBaseChange (New.Arakelov.intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
              (X : Over (Spec (of L))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
              (p_X : (Over.map (New.Arakelov.genericBase L)).obj X ⟶ B_L)
              (q_X : (Over.map (New.Arakelov.genericBase L)).obj X ⟶ A_L)
              (_ : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.genericBase L) p_X)
              (_ : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.genericBase L) q_X),
              (letI := hModA_tw;
                IsLieChart A_L (New.Arakelov.genericBase L) (p_ext.left ⁻¹ᵁ U) (New.pullChart p_ext w)
                  (fun a ↦ (m (New.Arakelov.ringOfIntegersMap g.toRingHom a)).map
                    (ofHom (IntermediateField.inclusion extK).toRingHom))) ∧
              (((D₀ s).line.pull (q_X.left ≫ p_ext.left)).picClass =
                ((D₀ s).line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass) ∧
              (∀ a : 𝓞 (P.E s),
                α ((IntermediateField.inclusion extK) (S.cmEmbedding hw dual i₀ (a : P.E s))) =
                  (IntermediateField.inclusion extK) (S.cmEmbedding hw dual j (g (a : P.E s))))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let t (η : (TM s).K →ₐ[ℚ] ℂ) := (S.reciprocityWeil (powers s) hw dual η.toRingHom).scale
      let μ η i := Real.log (‖t η i‖ ^ 2)
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers S (powers s) hw dual h_eig
      have h_stage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
        S (powers s)
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) (ERH.bottomCMModelFamily P)
        hw dual h_integ h_idx h_stage
      have hsame (j : P.Φ s) :
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η j) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η i₀) := by
        obtain ⟨L, _, extK, α, g, A_L, B_L, _, _, _, _, d, hsmA, hsmB, hModA, hModB, hModA_tw,
          p_ext, hp_ext, p_bc, hp_bc, X, _, _, p_X, q_X, hp_X, hq_X, hz_tw, hpol, hΦ_eq⟩ := rows j
        exact ERH.MarkedPolarizedGenericTwist.avg_log_scale_eq_of_genericFibre_polarized_cmTwist
          S (powers s) hw dual extK α g hsmA hsmB hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X
          hz_tw hpol i₀ j (h_eig i₀) (h_eig j) hΦ_eq
      exact ⟨μ, fun _ ↦ ⟨fun i ↦
        ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s (ERH.bottomCMModelFamily P) hAvg μ (fun i j ↦ (hsame i).trans (hsame j).symm) det i,
        raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-! ## Complete Chart-Independence of `markedAxisLattice` and `h_eig` (`chartChangeEquiv`) -/

/-- **Complete chart-independence of `markedAxisLattice`:**
for ANY two algebraic Lie charts `(U₁, w₁, m₁, hw₁)` and `(U₂, w₂, m₂, hw₂)` on `S.principal.group`
over `TM.K`, ANY field extension `le : TM.K ≤ F`, and ANY two native-derivative frame matrices
`B₁, B₂ : GL (P.Φ s) F` (`B_k *ᵥ x = coordinateDeriv w_k (s_upper * x)`),
`markedAxisLattice le B₂ (lieLattice S.principal.group w₂) = markedAxisLattice le B₁ (lieLattice S.principal.group w₁)`! -/
theorem markedAxisLattice_eq_of_isLieChart
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {F : IntermediateField ℚ ℂ} [NumberField F] (le : TM.K ≤ F)
    {U₁ U₂ : S.principal.group.left.Opens}
    {w₁ : P.Φ s → Γ(S.principal.group.left, U₁)}
    {w₂ : P.Φ s → Γ(S.principal.group.left, U₂)}
    {m₁ m₂ : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw₁ : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U₁ w₁ m₁)
    (hw₂ : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U₂ w₂ m₂)
    (B₁ B₂ : GL (P.Φ s) F)
    (hB₁ : ∀ x : P.Φ s → ℂ, B₁.val.map F.val *ᵥ x =
      S.geometricChart.chart.coordinateDeriv w₁ (fun p ↦ TM.s_upper p.1 * x p.1))
    (hB₂ : ∀ x : P.Φ s → ℂ, B₂.val.map F.val *ᵥ x =
      S.geometricChart.chart.coordinateDeriv w₂ (fun p ↦ TM.s_upper p.1 * x p.1)) :
    markedAxisLattice le B₂ (New.Arakelov.lieLattice S.principal.group w₂) =
      markedAxisLattice le B₁ (New.Arakelov.lieLattice S.principal.group w₁) := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : Algebra TM.K F := (IntermediateField.inclusion le).toAlgebra
  let f : (P.Φ s → TM.K) ≃ₗ[TM.K] (P.Φ s → TM.K) :=
    New.Arakelov.chartChangeEquiv w₂ hw₁ hw₂ (New.Arakelov.genDualBase_eq TM.K)
  let G : Matrix (P.Φ s) (P.Φ s) TM.K := LinearMap.toMatrix' (f : (P.Φ s → TM.K) →ₗ[TM.K] (P.Φ s → TM.K))
  have hB_rel : B₂.val = G.map (IntermediateField.inclusion le).toRingHom * B₁.val := by
    ext i j
    have hchain := New.Arakelov.fderiv_chart_eq_mulVec hw₁ hw₂ TM.K.val.toRingHom
      S.geometricChart.chart.expMap (S.geometricChart.chart.holomorphic 0)
      (fun p ↦ TM.s_upper p.1 * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) p.1)
    have h1 := hB₁ (Pi.single j 1)
    have h2 := hB₂ (Pi.single j 1)
    have h_eq : (B₂.val.map F.val *ᵥ Pi.single j 1) i =
        ((G.map TM.K.val.toRingHom) *ᵥ (B₁.val.map F.val *ᵥ Pi.single j 1)) i := by
      rw [h2, h1]
      exact congrFun hchain i
    have hL : (B₂.val.map F.val *ᵥ Pi.single j 1) i = (B₂.val i j : ℂ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hR : ((G.map TM.K.val.toRingHom) *ᵥ (B₁.val.map F.val *ᵥ Pi.single j 1)) i =
        ((G.map (IntermediateField.inclusion le).toRingHom * B₁.val) i j : ℂ) := by
      have hG_eq : G.map TM.K.val.toRingHom =
          (G.map (IntermediateField.inclusion le).toRingHom).map F.val := by
        ext a b; rfl
      rw [hG_eq, Matrix.mulVec_mulVec, ← Matrix.map_mul]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hL, ← hR]
    exact h_eq
  have hBinv_rel : B₂⁻¹.val * G.map (IntermediateField.inclusion le).toRingHom = B₁⁻¹.val := by
    have h1 := congrArg (B₂⁻¹.val * ·) hB_rel
    rw [show B₂⁻¹.val * B₂.val = 1 by simp, ← Matrix.mul_assoc] at h1
    have h2 := congrArg (· * B₁⁻¹.val) h1
    rw [one_mul, Matrix.mul_assoc, show B₁.val * B₁⁻¹.val = 1 by simp, mul_one] at h2
    exact h2.symm
  have hlat_eq : New.Arakelov.lieLattice S.principal.group w₂ =
      (New.Arakelov.lieLattice S.principal.group w₁).map
        ((f : (P.Φ s → TM.K) →ₗ[TM.K] (P.Φ s → TM.K)).restrictScalars (𝓞 TM.K)) :=
    (New.Arakelov.map_chartChangeEquiv_lieLattice w₂ hw₁ hw₂).symm
  have hcoord_f (z : P.Φ s → TM.K) :
      New.Arakelov.coordMap TM.K F (P.Φ s) (f z) =
        G.map (IntermediateField.inclusion le).toRingHom *ᵥ New.Arakelov.coordMap TM.K F (P.Φ s) z := by
    have hfz : f z = G *ᵥ z := (LinearMap.toMatrix'_mulVec _ z).symm
    rw [hfz]
    ext i
    simp only [New.Arakelov.coordMap_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_sum, map_mul]
    rfl
  have hext_eq :
      New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap TM.K F (P.Φ s))
          (New.Arakelov.lieLattice S.principal.group w₂) =
        (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap TM.K F (P.Φ s))
          (New.Arakelov.lieLattice S.principal.group w₁)).map
          ((Matrix.toLin' (G.map (IntermediateField.inclusion le).toRingHom)).restrictScalars (𝓞 F)) := by
    rw [hlat_eq]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨New.Arakelov.coordMap TM.K F (P.Φ s) z, Submodule.subset_span ⟨z, hz, rfl⟩,
        (hcoord_f z).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z, hz, rfl⟩
        change G.map (IntermediateField.inclusion le).toRingHom *ᵥ
            New.Arakelov.coordMap TM.K F (P.Φ s) z ∈ _
        rw [← hcoord_f z]
        exact Submodule.subset_span ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
      · simp
      · intro u v _ _ hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [map_smul]
        exact Submodule.smul_mem _ c hu
  dsimp only [markedAxisLattice]
  rw [hext_eq, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x ↦ by
    change B₂⁻¹.val *ᵥ (G.map (IntermediateField.inclusion le).toRingHom *ᵥ x) = B₁⁻¹.val *ᵥ x
    rw [Matrix.mulVec_mulVec, hBinv_rel]

/-- **Intrinsic characterization of `h_eig` on `canonicalMarkedAxisLattice` from ANY dual Lie chart:**
if `S.principal.group` admits ANY dual primitive Lie chart `(U, w, m, hw, dual, h_eig)` over `TM.K`,
then `h_eig` holds AUTOMATICALLY on `canonicalMarkedAxisLattice S powers hvac` over `𝓞 R.field`! -/
theorem h_eig_canonicalMarkedAxisLattice_of_dualChart
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (h_eig : ∀ (τ : P.Φ s) (y : TM.K),
      Pi.single τ y ∈ New.Arakelov.lieLattice S.principal.group w ↔
        y ∈ (algebraMap (𝓞 TM.K) TM.K).range) :
    let R := canonicalScaledReciprocity S powers hvac
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice S powers hvac ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  intro R
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  have hB1 : ∀ x : P.Φ s → ℂ, (1 : GL (P.Φ s) R.field).val.map R.field.val *ᵥ x =
      S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) := fun x ↦ by
    rw [dual x, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hlat_eq : canonicalMarkedAxisLattice S powers hvac =
      markedAxisLattice R.extendsModel (1 : GL (P.Φ s) R.field)
        (New.Arakelov.lieLattice S.principal.group w) :=
    markedAxisLattice_eq_of_isLieChart S R.extendsModel hw (canonicalChart_isLieChart S powers)
      (1 : GL (P.Φ s) R.field) R.matrix hB1 R.native
  have hlat_one : markedAxisLattice R.extendsModel (1 : GL (P.Φ s) R.field)
      (New.Arakelov.lieLattice S.principal.group w) =
      New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice S.principal.group w) := by
    ext x
    rw [mem_markedAxisLattice_iff]
    simp
  let bKF : Spec (of (𝓞 R.field)) ⟶ Spec (of (𝓞 TM.K)) := New.Arakelov.intBase TM.K R.field
  let A_F : Over (Spec (of (𝓞 R.field))) := (Over.pullback bKF).obj S.principal.group
  let p_ext : (Over.map bKF).obj A_F ⟶ S.principal.group :=
    (Over.mapPullbackAdj bKF).counit.app S.principal.group
  have hp_ext : IsGroupBaseChange (R := 𝓞 (P.E s)) bKF p_ext :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bKF (A := S.principal.group)
  have hlat_bc : New.Arakelov.lieLattice A_F (New.pullChart p_ext w) =
      New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice S.principal.group w) :=
    New.Arakelov.lieLattice_baseChange hp_ext powers.relativeDimension hw
  intro τ y
  rw [hlat_eq, hlat_one, ← hlat_bc]
  have hvec : Pi.single (M := fun _ : P.Φ s ↦ R.field) τ y = y • Pi.single τ 1 := by
    ext j; by_cases h : j = τ <;> simp [h]
  rw [hvec, ERH.MarkedPolarizedGenericTwist.primitive_eigenline_baseChange_of_ext R.extendsModel
    hp_ext powers.relativeDimension hw τ (h_eig τ) y]
  exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩

/-! ## Direct Flagship `h_conj_yz` Discharge on Canonical `MarkedPrincipalCMStage` over Stage Field -/

private theorem conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) (G s) (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_markedThetaPowers
    (powers s) (canonicalChart_isLieChart (G s) (powers s)) (R s) (h_eig s hs)
  have hstage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
    (G s) (powers s)
  have hdet := (R s).detHeight (powers s) (canonicalChart_isLieChart (G s) (powers s))
  refine hdet.trans ((add_assoc _ _ _).trans ?_)
  exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

private theorem conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_hasAxisComparisons_core
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) (G s) (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P TM G powers hvac
    h_eig fun s hs τ₁ τ₂ ↦ by
      obtain ⟨i₀, hc⟩ := h_comp s hs
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      exact (R.equal_average (powers s) (hc τ₁)).trans (R.equal_average (powers s) (hc τ₂)).symm

/-- **Direct flagship `h_conj_yz` discharge over ANY stage field `F_stage s ≥ (TM s).K` from
separated marked-axis primitivity `h_eig` (`M-TANGENT` / `C-HEIGHT-SCALE`) and scale constancy
`h_const` (`C-HEIGHT-SCALE`):** produces the exact 3-part `h_conj_yz P` conjunction of
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:311–324`), discharging `hμ_det`,
`stageDiscrCorrection`, `h_cyc`, `RawOneSidedCMThetaConjugation`, and `M_bot` unconditionally on
`canonicalScaledReciprocity` while keeping `h_eig` and `h_const` as explicit named dependencies. -/
theorem conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (F_stage : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F_stage s)]
    (hKF : ∀ s : ℕ, (TM s).K ≤ F_stage s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F_stage s))
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let T_ext := (TM s).extendField_of_v_eq_one (hv s) (F_stage s) (hKF s)
      let R := canonicalScaledReciprocity (TM := T_ext) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := T_ext) (G s) (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let T_ext := (TM s).extendField_of_v_eq_one (hv s) (F_stage s) (hKF s)
      let R := canonicalScaledReciprocity (TM := T_ext) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F_stage s) (hKF s)) G powers hvac h_eig h_const

/-! ## `EF-PLAN-002` `C-CONJ-RECIP`: Agreed M0 Realization (`ERH.canonicalCMStageOver`) `h_conj_yz` Suppliers -/

/-- **`EF-PLAN-002` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier on the exact M0
realization (`ERH.canonicalCMStage` / `ERH.canonicalCMStageOver`, `EndpointInputs.lean:296–324`):**
takes `(TM, hv, hvac)` verbatim from `ERH.main_of_thetaModel_cubicalSections` plus the two explicit
separated premises on `ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left`:
1. marked-axis primitivity `h_eig` (`M-TANGENT` / `C-HEIGHT-SCALE`), and
2. scale constancy `h_const` (`C-HEIGHT-SCALE`, `carbon-21`),
and returns the **exact** 3-part `h_conj_yz P` conjunction (`hμ_const ∧ hμ_det ∧ RawOneSidedCMThetaConjugation`)
on `(TM s).s_upper` and `ERH.bottomCMModelFamily P`! -/
theorem conj_yz_of_canonicalCMStageOver_and_constancy
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let T_ext := (TM s).extendField_of_v_eq_one (hv s)
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s)
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := T_ext) G powers hvac_over ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let T_ext := (TM s).extendField_of_v_eq_one (hv s)
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s)
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  letI : ∀ s : ℕ, NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    fun s ↦ { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy P TM hv
    (fun s ↦ ERH.canonicalCMStageField P s ⊔ (TM s).K) (fun _ ↦ le_sup_right)
    (fun s ↦ ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ ERH.canonicalCMStageOver_powers P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ (ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))
    h_eig h_const

/-- **`EF-PLAN-002` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier consuming `carbon-30`'s
`ScaledReciprocity.HasAxisComparisons` directly on the exact M0 realization (`ERH.canonicalCMStageOver`):**
outputs the exact 3-part `h_conj_yz P` conjunction of `EndpointInputs.lean:311–324` from explicit
marked-axis primitivity `h_eig` (`M-TANGENT`) and `ScaledReciprocity.HasAxisComparisons` (`C-CONJ-MAPS`). -/
theorem conj_yz_of_canonicalCMStageOver_and_hasAxisComparisons
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let T_ext := (TM s).extendField_of_v_eq_one (hv s)
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s)
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := T_ext) G powers hvac_over ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let T_ext := (TM s).extendField_of_v_eq_one (hv s)
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s)
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  letI : ∀ s : ℕ, NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    fun s ↦ { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_hasAxisComparisons_core P
    (fun s ↦ (TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (fun s ↦ ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ ERH.canonicalCMStageOver_powers P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ (ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))
    h_eig h_comp

/-! ## Unconditional `k = ℚ` (ZERO Isogenies, ZERO `h_cyc`, ZERO `M_bot`) & `[k : ℚ]`-Row-Only Flagship Discharges -/

/-- **UNCONDITIONAL `k = ℚ` Wave-29 flagship `h_conj_yz` discharge from `(w, hw, dual, h_eig)` ALONE:**
eliminates ALL of:
* `M_bot` / `e_F` / `e_prod` / `faltingsHeight` (`faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage`),
* `h_cyc` / `HasSeparatingRowsAt` / `hL1` / `integ` / `stageDiscrCorrection` (`markedPrincipalCMStage_h_idx_of_markedThetaPowers`),
* `law` / `cube_fib` (`parallelogramLaw_of_markedThetaPowers`), AND
* ALL isogenies / `HasAxisComparisons` / `hμ_const` (`carbon-21` `MarkedWithinRowConstancy.avg_log_scale_rat_const`)!
For `k = ℚ`, outputs the **exact** 3-part `h_conj_yz P` payload of
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:361–374`) from ONLY a dual primitive
Lie chart `(U, w, m, hw, dual, h_eig)` at each stage `s ≥ s₁`! -/
theorem conj_yz_rat_of_markedPrincipalCMStage_dualChart
    (P : Parameters ℚ)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      ∃ (U : (G s).principal.group.left.Opens) (w : P.Φ s → Γ((G s).principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (_ : letI := (G s).action
          IsLieChart (G s).principal.group (New.Arakelov.genericBase (TM s).K) U w m),
        (∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
          (fun p ↦ (TM s).s_upper p.1 * x p.1) = x) ∧
        (∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ New.Arakelov.lieLattice (G s).principal.group w ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₁) =
          avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨U, w, m, hw, dual, h_eig⟩ := h_chart s hs
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      let μ (η : (TM s).K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
        Real.log (‖(S.reciprocityWeil (powers s) hw dual η.toRingHom).scale τ‖ ^ 2)
      have h_integ : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (G s).principal.group w :=
        fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers S (powers s) hw dual h_eig
      have h_stage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
        S (powers s)
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) (ERH.bottomCMModelFamily P)
        hw dual h_integ h_idx h_stage
      have hprim (τ : P.Φ s) (c : (TM s).K) :
          c • Pi.single τ (1 : (TM s).K) ∈ New.Arakelov.lieLattice (G s).principal.group w ↔
            IsIntegral ℤ c := by
        have hvec : c • Pi.single τ (1 : (TM s).K) = Pi.single (M := fun _ : P.Φ s ↦ (TM s).K) τ c := by
          ext j; by_cases hj : j = τ <;> simp [hj]
        rw [hvec, h_eig τ c]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
      exact ⟨μ, fun _ ↦
        ⟨fun τ₁ τ₂ ↦ ERH.MarkedWithinRowConstancy.avg_log_scale_rat_const S (powers s) hw dual hprim τ₁ τ₂,
          det, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ⟨fun s ↦ (TM s).K, fun _ ↦ inferInstance, μ,
    fun s hs ↦ (hμ s hs).1, fun s hs ↦ (hμ s hs).2.1, fun s hs ↦ (hμ s hs).2.2⟩

/-- **UNCONDITIONAL `k = ℚ` eventual-stage `ERH.HasOneSidedConjugateDatum` caller from ONLY
`(U, w, m, hw, dual, h_eig)` (ZERO isogenies, ZERO `h_cyc`, ZERO `M_bot`, ZERO `e_prod`, ZERO `law`!)** -/
theorem eventually_hasOneSidedConjugateDatum_rat_of_markedPrincipalCMStage_dualChart
    (P : Parameters ℚ)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      ∃ (U : (G s).principal.group.left.Opens) (w : P.Φ s → Γ((G s).principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (_ : letI := (G s).action
          IsLieChart (G s).principal.group (New.Arakelov.genericBase (TM s).K) U w m),
        (∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
          (fun p ↦ (TM s).s_upper p.1 * x p.1) = x) ∧
        (∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ New.Arakelov.lieLattice (G s).principal.group w ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨F, hNF, μ_emb, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_rat_of_markedPrincipalCMStage_dualChart P TM G powers hvac h_chart
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **General totally real `k` Wave-29 flagship `h_conj_yz` discharge using ONLY `[k : ℚ]`
cross-row comparisons (ALL within-row equalities discharged unconditionally via `carbon-21`
`avg_log_scale_withinRow_eq`, ZERO `M_bot`/`e_F`/`e_prod`/`h_cyc`/`HasSeparatingRowsAt`/`law`/
`stageDiscrCorrection`/`|Nm(a)|^2 = q^[L:ℚ]`!):** -/
theorem conj_yz_of_markedPrincipalCMStage_dualChart_and_rowReps_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_stage : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      ∃ (U : (G s).principal.group.left.Opens) (w : P.Φ s → Γ((G s).principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (hw : letI := (G s).action
          IsLieChart (G s).principal.group (New.Arakelov.genericBase (TM s).K) U w m)
        (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
          (fun p ↦ (TM s).s_upper p.1 * x p.1) = x),
        (∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ New.Arakelov.lieLattice (G s).principal.group w ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range) ∧
        ∃ i₀ : P.Φ s, ∀ ρ : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = ρ ∧
          ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : (TM s).K ≤ L)
            (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
            π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
            (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
            ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
              let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
              let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
              ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (G s).principal.group ⟶
                  (Over.pullback (New.Arakelov.complexBase η')).obj (G s).principal.group,
                IsAdditive f ∧
                Pic.pull f.left ((G s).principal.line.pull
                  ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app
                    (G s).principal.group).left).picClass =
                  q • ((G s).principal.line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app
                      (G s).principal.group).left).picClass ∧
                (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                  Pi.single (π i) (emb (a i))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₁) =
          avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨U, w, m, hw, dual, h_eig, i₀, rowReps⟩ := h_stage s hs
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      let μ (η : (TM s).K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
        Real.log (‖(S.reciprocityWeil (powers s) hw dual η.toRingHom).scale τ‖ ^ 2)
      have h_integ : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (G s).principal.group w :=
        fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers S (powers s) hw dual h_eig
      have h_stage_ht := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
        S (powers s)
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) (ERH.bottomCMModelFamily P)
        hw dual h_integ h_idx h_stage_ht
      have hprim (τ : P.Φ s) (c : (TM s).K) :
          c • Pi.single τ (1 : (TM s).K) ∈ New.Arakelov.lieLattice (G s).principal.group w ↔
            IsIntegral ℤ c := by
        have hvec : c • Pi.single τ (1 : (TM s).K) = Pi.single (M := fun _ : P.Φ s ↦ (TM s).K) τ c := by
          ext j; by_cases hj : j = τ <;> simp [hj]
        rw [hvec, h_eig τ c]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
      have hwithin : ∀ τ₁ τ₂ : P.Φ s, P.placeRow s τ₁ = P.placeRow s τ₂ →
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₁) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₂) :=
        fun τ₁ τ₂ hrow ↦ ERH.MarkedWithinRowConstancy.avg_log_scale_withinRow_eq S (powers s) hw dual hprim hrow
      have hconst : ∀ τ₁ τ₂ : P.Φ s,
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₁) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₂) := by
        refine ERH.MarkedPolarizedConstancy.const_of_withinRow_and_rowReps P s
          (fun τ ↦ avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ)) hwithin i₀ fun ρ ↦ ?_
        obtain ⟨j, hρ, L, _, inc, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rowReps ρ
        have heq := (avg_log_scale_eq_and_norm_sq_eq_pow_of_polarizedHom_perm S (powers s) hw dual
          inc r π q hq a ha hnorm_orb hgeom).1 i₀
        exact ⟨j, hρ, hπj ▸ heq⟩
      exact ⟨μ, fun _ ↦ ⟨hconst, det, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ⟨fun s ↦ (TM s).K, fun _ ↦ inferInstance, μ,
    fun s hs ↦ (hμ s hs).1, fun s hs ↦ (hμ s hs).2.1, fun s hs ↦ (hμ s hs).2.2⟩

/-! ## `EF-PLAN-002` `M-JOINT` (`ERH.JointStageRealization`) + `M-TANGENT` → `h_eig` & `h_conj_yz` Suppliers -/

section JointStageRealizationReciprocity

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MvPowerSeries

/-- **Exact Lie-lattice identification on any integral étale chart at the origin:**
for ANY group scheme `A` over `Spec (𝓞 K)` and any integral étale chart `(V, z)` containing the
integral zero section (`LandsIn 0 V`), `New.Arakelov.lieLattice A z` is identically the standard
integral lattice `(𝓞 K)^ι`. -/
theorem mem_lieLattice_iff_of_isEtaleChart_zero
    {K : Type} [Field K] [NumberField K]
    (A : Over (Spec (of (𝓞 K)))) [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left V)
    (c : ι → K) :
    c ∈ New.Arakelov.lieLattice A z ↔ ∀ i : ι, c i ∈ (algebraMap (𝓞 K) K).range := by
  have h0_int : LandsIn (0 : Over.mk (New.Arakelov.intDualBase K) ⟶ A).left V := by
    have hcomp : (Over.homMk (New.Arakelov.intDualBase K) :
        Over.mk (New.Arakelov.intDualBase K) ⟶ Over.mk (𝟙 _)) ≫ (0 : Over.mk (𝟙 _) ⟶ A) = 0 :=
      comp_zero _
    rw [← hcomp]
    exact h0.comp (New.Arakelov.intDualBase K)
  constructor
  · intro hc
    let L_std : Submodule (𝓞 K) (ι → K) :=
      { carrier := { v | ∀ i : ι, v i ∈ (algebraMap (𝓞 K) K).range }
        zero_mem' := fun _ ↦ ⟨0, map_zero _⟩
        add_mem' := fun hx hy i ↦ by
          obtain ⟨a, ha⟩ := hx i
          obtain ⟨b, hb⟩ := hy i
          exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
        smul_mem' := fun r _ hx i ↦ by
          obtain ⟨a, ha⟩ := hx i
          exact ⟨r * a, by rw [map_mul, ha]; rfl⟩ }
    change c ∈ L_std
    refine (Submodule.span_le (p := L_std)).2 ?_ hc
    rintro _ ⟨y, hy, rfl⟩ i
    have hcomp := IsEtaleChart.tangentCoords_comp (z := z) h0_int hy
      (Over.homMk (Spec.map (ofHom (New.Arakelov.dualIncl K))) :
        Over.mk (New.Arakelov.genDualBase K) ⟶ Over.mk (New.Arakelov.intDualBase K)) rfl
    have h_eq : New.Arakelov.lieCoords A z y i =
        algebraMap (𝓞 K) K (tangentCoords z y i).snd := by
      change (tangentCoords z (New.Arakelov.genericTangent A y) i).snd = _
      rw [New.Arakelov.genericTangent, hcomp]
      change (New.Arakelov.dualIncl K (tangentCoords z y i)).snd = _
      simp [New.Arakelov.dualIncl, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
    exact ⟨(tangentCoords z y i).snd, h_eq.symm⟩
  · intro hc
    choose a ha using hc
    let l : ι → TrivSqZeroExt (𝓞 K) (𝓞 K) := fun i ↦ TrivSqZeroExt.inr (a i)
    obtain ⟨y, ⟨hy, hyt⟩, _⟩ :=
      hz.existsUnique_tangentCoords_eq h0_int isSqZeroExt_fstHom l (fun i ↦ by simp [l])
    refine Submodule.subset_span ⟨y, hy, funext fun i ↦ ?_⟩
    have hcomp := IsEtaleChart.tangentCoords_comp (z := z) h0_int hy
      (Over.homMk (Spec.map (ofHom (New.Arakelov.dualIncl K))) :
        Over.mk (New.Arakelov.genDualBase K) ⟶ Over.mk (New.Arakelov.intDualBase K)) rfl
    change (tangentCoords z (New.Arakelov.genericTangent A y) i).snd = c i
    rw [New.Arakelov.genericTangent, hcomp, Function.comp_apply, hyt]
    change (New.Arakelov.dualIncl K (l i)).snd = c i
    simpa [New.Arakelov.dualIncl, l, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl] using ha i

private lemma isEtaleChart_reindex {S X : Scheme} {f : X ⟶ S} {ι ι' : Type}
    {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) (e : ι' ≃ ι) :
    IsEtaleChart f V (z ∘ e) := by
  intro C D ψ _ t x l hx hxf hl
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz x (l ∘ e.symm) hx hxf (by
    funext i
    simpa [Function.comp_apply, e.apply_symm_apply] using congrFun hl (e.symm i))
  refine ⟨y, ⟨hy1, funext fun j ↦ ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ hyu y' ⟨hy'1, funext fun i ↦ ?_⟩⟩
  · simpa [Function.comp_apply, e.symm_apply_apply] using congrFun hy2 (e j)
  · simpa [Function.comp_apply, e.apply_symm_apply] using congrFun hy'2 (e.symm i)

/-- Any integral étale chart `(V, z)` containing the integral zero section of a group scheme `A`
over `Spec (𝓞 K)` with `O`-action automatically yields a generic-fibre `IsLieChart` over
`genericBase K`. -/
theorem exists_isLieChart_genericBase_of_isEtaleChart_zero
    {K : Type} [Field K] [NumberField K] {O : Type} [Ring O]
    (A : Over (Spec (of (𝓞 K)))) [AddObj A] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left V) :
    ∃ m : O → Matrix ι ι (of K), IsLieChart A (New.Arakelov.genericBase K) V z m := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨m₀, hm₀⟩ := (isEtaleChart_reindex hz e.symm).exists_isLieChart_on_base (O := O)
    (𝟙 (Spec (of (𝓞 K)))) h0
  have hgen : IsLieChart A (New.Arakelov.genericBase K) V (z ∘ e.symm)
      (fun a : O ↦ (m₀ a).map (ofHom (algebraMap (𝓞 K) K))) :=
    hm₀ (φ := ofHom (algebraMap (𝓞 K) K)) (t := New.Arakelov.genericBase K) (by simp)
  refine ⟨fun a ↦ ((m₀ a).map (ofHom (algebraMap (𝓞 K) K))).submatrix e e, ?_⟩
  simpa [Function.comp_def, e.symm_apply_apply] using hgen.reindex e

/-- **CM-linear complex-fibre isomorphisms of `realLattice (P.E s) Unit`-uniformized varieties
act by a global integral unit `u : (𝓞 (P.E s))ˣ`:**
if `e : A₁ ≅ A₂` is `𝓞 (P.E s)`-linear between two complex abelian varieties with marked
uniformisations `u₁, u₂` of lattice `realLattice (P.E s) Unit`, then there exists
`u : (𝓞 (P.E s))ˣ` such that `u₁.expMap z ≫ e.hom = u₂.expMap (cmActionFock (P.E s) Unit u z)`. -/
theorem exists_cmUnit_of_cmLinear_iso_realLattice
    {P : Parameters k} {s : ℕ}
    {A₁ A₂ : Over (Spec (of ℂ))} [IsAbelianScheme A₁] [IsAbelianScheme A₂]
    [ModuleObj (𝓞 (P.E s)) A₁] [ModuleObj (𝓞 (P.E s)) A₂]
    (u₁ : Uniformisation A₁ (P.Φ s × Unit → ℂ))
    (u₂ : Uniformisation A₂ (P.Φ s × Unit → ℂ))
    (hlat₁ : u₁.lattice = realLattice (P.E s) Unit)
    (hlat₂ : u₂.lattice = realLattice (P.E s) Unit)
    (hcm₁ : ∀ (a : 𝓞 (P.E s)) z, u₁.expMap (cmActionFock (P.E s) Unit a z) = a • u₁.expMap z)
    (hcm₂ : ∀ (a : 𝓞 (P.E s)) z, u₂.expMap (cmActionFock (P.E s) Unit a z) = a • u₂.expMap z)
    (e : A₁ ≅ A₂) [IsLinear (R := 𝓞 (P.E s)) e.hom] :
    ∃ u : (𝓞 (P.E s))ˣ, ∀ z : P.Φ s × Unit → ℂ,
      u₁.expMap z ≫ e.hom = u₂.expMap (cmActionFock (P.E s) Unit u.val z) := by
  have hinv_add : IsAdditive e.inv := by
    apply isAdditive_of_universal
    have hcomp := congrArg (· ≫ e.inv)
      (show ((fst A₂ A₂ + snd A₂ A₂) ≫ e.inv) ≫ e.hom =
          (fst A₂ A₂ ≫ e.inv + snd A₂ A₂ ≫ e.inv) ≫ e.hom by
        rw [Category.assoc, e.inv_hom_id, Category.comp_id, add_comp, Category.assoc,
          e.inv_hom_id, Category.comp_id, Category.assoc, e.inv_hom_id, Category.comp_id])
    simpa only [Category.assoc, e.hom_inv_id, Category.comp_id] using hcomp
  obtain ⟨L, hL⟩ := u₂.universal
    ((IsAddMonHom.addMonoidHom e.hom _).comp u₁.expMap)
    ((u₁.holomorphicAt 0).comp_hom e.hom.left)
  obtain ⟨L', hL'⟩ := u₁.universal
    ((IsAddMonHom.addMonoidHom e.inv _).comp u₂.expMap)
    ((u₂.holomorphicAt 0).comp_hom e.inv.left)
  have hLL' : L.comp L' = ContinuousLinearMap.id ℂ _ :=
    u₂.linear_ext fun z ↦ by
      change u₂.expMap (L (L' z)) = u₂.expMap z
      rw [hL, show ((IsAddMonHom.addMonoidHom e.hom _).comp u₁.expMap) (L' z) =
          u₁.expMap (L' z) ≫ e.hom from rfl, hL']
      change (u₂.expMap z ≫ e.inv) ≫ e.hom = u₂.expMap z
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hL'L : L'.comp L = ContinuousLinearMap.id ℂ _ :=
    u₁.linear_ext fun z ↦ by
      change u₁.expMap (L' (L z)) = u₁.expMap z
      rw [hL', show ((IsAddMonHom.addMonoidHom e.inv _).comp u₂.expMap) (L z) =
          u₂.expMap (L z) ≫ e.inv from rfl, hL]
      change (u₁.expMap z ≫ e.hom) ≫ e.inv = u₁.expMap z
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  let cmCLM (a : 𝓞 (P.E s)) : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := cmActionFock (P.E s) Unit a
        map_add' := fun x y ↦ by ext p; simp [cmActionFock, mul_add]
        map_smul' := fun c x ↦ by ext p; simp [cmActionFock] }
  have hL_comm (a : 𝓞 (P.E s)) : L.comp (cmCLM a) = (cmCLM a).comp L :=
    u₂.linear_ext fun z ↦ by
      change u₂.expMap (L (cmActionFock (P.E s) Unit a z)) =
        u₂.expMap (cmActionFock (P.E s) Unit a (L z))
      rw [hL, hcm₂]
      change u₁.expMap (cmActionFock (P.E s) Unit a z) ≫ e.hom = a • u₂.expMap (L z)
      rw [hcm₁, IsLinear.smul_comp, hL]
      rfl
  have hL_diag (z : P.Φ s × Unit → ℂ) (τ : P.Φ s) :
      L z (τ, ()) = L (Pi.single (τ, ()) 1) (τ, ()) * z (τ, ()) := by
    have hoff (τ₁ τ₂ : P.Φ s) (hne : τ₁ ≠ τ₂) : L (Pi.single (τ₁, ()) 1) (τ₂, ()) = 0 := by
      have hΦne : (Φ τ₁ : P.E s →+* ℂ) ≠ Φ τ₂ := fun h ↦ hne (by rw [← mk_Φ τ₁, ← mk_Φ τ₂, h])
      have hex : ∃ a : 𝓞 (P.E s), Φ τ₁ (a : P.E s) ≠ Φ τ₂ (a : P.E s) := by
        by_contra hall
        push Not at hall
        apply hΦne
        ext x
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
        simp only [map_div₀]
        exact congrArg₂ (· / ·) (hall a) (hall b)
      obtain ⟨a, ha⟩ := hex
      have hc := congrFun (congrArg (fun f : _ →L[ℂ] _ ↦ f (Pi.single (τ₁, ()) 1)) (hL_comm a)) (τ₂, ())
      have harg : cmCLM a (Pi.single (τ₁, ()) 1) = Φ τ₁ (a : P.E s) • Pi.single (τ₁, ()) 1 := by
        ext ⟨j, ⟨⟩⟩
        by_cases hj : j = τ₁
        · subst hj; simp [cmCLM, cmActionFock]
        · simp [cmCLM, cmActionFock, hj]
      change L (cmCLM a (Pi.single (τ₁, ()) 1)) (τ₂, ()) =
        Φ τ₂ (a : P.E s) * L (Pi.single (τ₁, ()) 1) (τ₂, ()) at hc
      rw [harg, map_smul, Pi.smul_apply, smul_eq_mul] at hc
      have hsub : (Φ τ₁ (a : P.E s) - Φ τ₂ (a : P.E s)) * L (Pi.single (τ₁, ()) 1) (τ₂, ()) = 0 := by
        linear_combination hc
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
    have hdecomp : z = ∑ τ' : P.Φ s, z (τ', ()) • Pi.single (τ', ()) (1 : ℂ) := by
      ext ⟨j, ⟨⟩⟩
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single τ]
    · simp [map_smul, mul_comm]
    · intro τ' _ hne; simp [map_smul, hoff τ' τ hne]
    · intro h; exact (h (Finset.mem_univ τ)).elim
  have hL'_diag (z : P.Φ s × Unit → ℂ) (τ : P.Φ s) :
      L' z (τ, ()) = L' (Pi.single (τ, ()) 1) (τ, ()) * z (τ, ()) := by
    have hmul : L' (Pi.single (τ, ()) 1) (τ, ()) * L (Pi.single (τ, ()) 1) (τ, ()) = 1 := by
      have h1 := congrFun (congrArg (fun f : _ →L[ℂ] _ ↦ f (Pi.single (τ, ()) 1)) hL'L) (τ, ())
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Pi.single_eq_same] at h1
      have h2 : L (Pi.single (τ, ()) 1) = L (Pi.single (τ, ()) 1) (τ, ()) • Pi.single (τ, ()) 1 := by
        ext ⟨j, ⟨⟩⟩
        rw [hL_diag, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj : j = τ <;> simp [hj]
      rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at h1
      exact h1
    have hcomp2 := congrFun (congrArg (fun f : _ →L[ℂ] _ ↦ f z) hLL') (τ, ())
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_diag] at hcomp2
    have hne : L (Pi.single (τ, ()) 1) (τ, ()) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    apply mul_left_cancel₀ hne
    calc L (Pi.single (τ, ()) 1) (τ, ()) * L' z (τ, ()) = z (τ, ()) := hcomp2
      _ = (L (Pi.single (τ, ()) 1) (τ, ()) * L' (Pi.single (τ, ()) 1) (τ, ())) * z (τ, ()) := by
          rw [mul_comm (L _ _), hmul, one_mul]
      _ = L (Pi.single (τ, ()) 1) (τ, ()) * (L' (Pi.single (τ, ()) 1) (τ, ()) * z (τ, ())) := by
          ring
  have hL_lat : ∀ v ∈ realLattice (P.E s) Unit, L v ∈ realLattice (P.E s) Unit := by
    intro v hv
    rw [← hlat₂, u₂.eq_zero_iff, hL]
    change u₁.expMap v ≫ e.hom = 0
    rw [(u₁.eq_zero_iff v).1 (hlat₁.symm ▸ hv)]
    exact (IsAddMonHom.addMonoidHom e.hom _).map_zero
  have hL'_lat : ∀ v ∈ realLattice (P.E s) Unit, L' v ∈ realLattice (P.E s) Unit := by
    intro v hv
    rw [← hlat₁, u₁.eq_zero_iff, hL']
    change u₂.expMap v ≫ e.inv = 0
    rw [(u₂.eq_zero_iff v).1 (hlat₂.symm ▸ hv)]
    exact (IsAddMonHom.addMonoidHom e.inv _).map_zero
  -- Pick a nonzero element `γ₀ ∈ idealLattice (P.E s) Unit`.
  have hlat_ne_bot : ∃ v ∈ realLattice (P.E s) Unit, v ≠ 0 := by
    by_contra h
    push Not at h
    have hspan : Submodule.span ℝ (u₁.lattice : Set (P.Φ s × Unit → ℂ)) = ⊤ :=
      IsZLattice.span_top (K := ℝ) (L := u₁.lattice)
    have hτ₀ : P.Φ s := Classical.arbitrary (P.Φ s)
    have hmem : (Pi.single (hτ₀, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) ∈
        Submodule.span ℝ (u₁.lattice : Set (P.Φ s × Unit → ℂ)) := by
      rw [hspan]; trivial
    have hsub : (u₁.lattice : Set (P.Φ s × Unit → ℂ)) ⊆ {0} := fun v hv ↦
      Set.mem_singleton_iff.2 (h v (hlat₁ ▸ hv))
    have hle := Submodule.span_mono (R := ℝ) hsub hmem
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hle
    have h01 := congrFun hle (hτ₀, ())
    simp at h01
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := hlat_ne_bot
  obtain ⟨γ₀, hγ₀_mem, rfl⟩ := mem_realLattice.1 hv₀
  have hreal_val (γ : Unit → P.E s) (τ : P.Φ s) :
      realImage γ (τ, ()) = Φ τ (γ ()) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ := rfl
  have hγ₀_ne : γ₀ () ≠ 0 := by
    intro h0
    apply hv₀_ne
    ext ⟨τ, ⟨⟩⟩
    rw [hreal_val, h0, map_zero, zero_div]
    rfl
  obtain ⟨γ₁, hγ₁_mem, hγ₁_eq⟩ := mem_realLattice.1 (hL_lat _ hv₀)
  obtain ⟨γ₂, hγ₂_mem, hγ₂_eq⟩ := mem_realLattice.1 (hL'_lat _ hv₀)
  let u₀ : P.E s := γ₁ () / γ₀ ()
  let u₀' : P.E s := γ₂ () / γ₀ ()
  have hc_eq (τ : P.Φ s) : L (Pi.single (τ, ()) 1) (τ, ()) = Φ τ u₀ := by
    have h := congrFun hγ₁_eq (τ, ())
    rw [hL_diag, hreal_val, hreal_val] at h
    have hsc : (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0 :=
      New.scaleIdele_fst_ne_zero (E := P.E s) τ
    have hγΦ : Φ τ (γ₀ ()) ≠ 0 := (map_ne_zero _).2 hγ₀_ne
    have hne : Φ τ (γ₀ ()) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0 :=
      div_ne_zero hγΦ hsc
    apply mul_right_cancel₀ hne
    rw [← h]
    simp only [u₀, map_div₀]
    field_simp [hγΦ, hsc]
  have hc'_eq (τ : P.Φ s) : L' (Pi.single (τ, ()) 1) (τ, ()) = Φ τ u₀' := by
    have h := congrFun hγ₂_eq (τ, ())
    rw [hL'_diag, hreal_val, hreal_val] at h
    have hsc : (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0 :=
      New.scaleIdele_fst_ne_zero (E := P.E s) τ
    have hγΦ : Φ τ (γ₀ ()) ≠ 0 := (map_ne_zero _).2 hγ₀_ne
    have hne : Φ τ (γ₀ ()) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0 :=
      div_ne_zero hγΦ hsc
    apply mul_right_cancel₀ hne
    rw [← h]
    simp only [u₀', map_div₀]
    field_simp [hγΦ, hsc]
  have hu_mul : u₀ * u₀' = 1 := by
    have hτ₀ : P.Φ s := Classical.arbitrary (P.Φ s)
    apply (Φ hτ₀).injective
    rw [map_mul, map_one, ← hc_eq hτ₀, ← hc'_eq hτ₀]
    have h1 := congrFun (congrArg (fun f : _ →L[ℂ] _ ↦ f (Pi.single (hτ₀, ()) 1)) hLL') (hτ₀, ())
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_diag, hL'_diag] at h1
    simpa using h1
  -- Both `u₀` and `u₀'` preserve the finitely-generated `ℤ`-lattice `u₁.lattice`, hence are integral.
  have hfin : Module.Finite ℤ u₁.lattice := ZLattice.module_finite ℝ u₁.lattice
  have hint_of_pres (x : P.E s) (T : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ))
      (hT_diag : ∀ z τ, T z (τ, ()) = Φ τ x * z (τ, ()))
      (hT_lat : ∀ v ∈ u₁.lattice, T v ∈ u₁.lattice) : IsIntegral ℤ x := by
    let f : u₁.lattice →ₗ[ℤ] u₁.lattice :=
      { toFun := fun v ↦ ⟨T v.1, hT_lat v.1 v.2⟩
        map_add' := fun a b ↦ Subtype.ext (map_add T a.1 b.1)
        map_smul' := fun n a ↦ Subtype.ext (map_zsmul T n a.1) }
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) f
    refine ⟨p, hp_monic, ?_⟩
    have hτ₀ : P.Φ s := Classical.arbitrary (P.Φ s)
    apply (Φ hτ₀).injective
    rw [map_zero]
    have heval_pow : ∀ (n : ℕ) (v : u₁.lattice),
        ((f ^ n) v).1 (hτ₀, ()) = (Φ hτ₀ x) ^ n * v.1 (hτ₀, ()) := by
      intro n v
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change T ((f ^ n) v).1 (hτ₀, ()) = _
        rw [hT_diag, ih, pow_succ', mul_assoc]
    have heval_poly : ∀ (q : Polynomial ℤ) (v : u₁.lattice),
        (Polynomial.aeval f q v).1 (hτ₀, ()) =
          Polynomial.aeval (Φ hτ₀ x) q * v.1 (hτ₀, ()) := by
      intro q v
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ih₁, ih₂, map_add,
          add_mul]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply,
          zsmul_eq_mul, heval_pow, eq_intCast, mul_assoc]
    have hp_aeval : Polynomial.aeval f p = 0 := hp_eval
    have h0 := heval_poly p ⟨realImage γ₀, hlat₁.symm ▸ hv₀⟩
    rw [hp_aeval, LinearMap.zero_apply] at h0
    have hne : realImage γ₀ (hτ₀, ()) ≠ 0 := by
      rw [hreal_val]
      exact div_ne_zero ((map_ne_zero _).2 hγ₀_ne) (New.scaleIdele_fst_ne_zero (E := P.E s) hτ₀)
    have hzero : Polynomial.aeval (Φ hτ₀ x) p = 0 :=
      (mul_eq_zero.1 h0.symm).resolve_right hne
    rw [Polynomial.hom_eval₂]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] using hzero
  have hu₀_int : IsIntegral ℤ u₀ :=
    hint_of_pres u₀ L (fun z τ ↦ by rw [hL_diag, hc_eq]) (fun v hv ↦ hlat₁.symm ▸ hL_lat v (hlat₁ ▸ hv))
  have hu₀'_int : IsIntegral ℤ u₀' :=
    hint_of_pres u₀' L' (fun z τ ↦ by rw [hL'_diag, hc'_eq])
      (fun v hv ↦ hlat₁.symm ▸ hL'_lat v (hlat₁ ▸ hv))
  let u : (𝓞 (P.E s))ˣ :=
    ⟨⟨u₀, (mem_integralClosure_iff ℤ (P.E s)).2 hu₀_int⟩,
      ⟨u₀', (mem_integralClosure_iff ℤ (P.E s)).2 hu₀'_int⟩,
      Subtype.ext hu_mul, Subtype.ext (by change u₀' * u₀ = 1; rw [mul_comm]; exact hu_mul)⟩
  refine ⟨u, fun z ↦ ?_⟩
  rw [show cmActionFock (P.E s) Unit u.val z = L z from by
    ext ⟨τ, ⟨⟩⟩
    rw [hL_diag, hc_eq]
    rfl]
  exact (hL z).symm

/-- **Pullback pasting for `IntegralCMStage.IsBaseChangeOf`:**
if two integral CM stages `G₁` (over `K₁`) and `G₂` (over `K₂`) with `K₀ ≤ K₁ ≤ K₂` are both
CM-linear base changes of a common stage `A₀` over `Spec (𝓞 K₀)`, then `G₂` is canonically a
CM-linear `IsGroupBaseChange` of `G₁` over `New.Arakelov.intBase K₁ K₂`. -/
theorem exists_groupBaseChange_of_baseChangeOf
    {P : Parameters k} {s : ℕ}
    {K₀ K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₀] [NumberField K₁] [NumberField K₂]
    (h₁₂ : K₁ ≤ K₂)
    (A₀ : Over (Spec (of (𝓞 K₀)))) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
    (G₁ : MarkedPrincipalCMStage P s K₁) (G₂ : MarkedPrincipalCMStage P s K₂)
    (hbc₁ : (G₁.toIntegralCMStage P s).IsBaseChangeOf A₀)
    (hbc₂ : (G₂.toIntegralCMStage P s).IsBaseChangeOf A₀) :
    letI : Algebra K₁ K₂ := (IntermediateField.inclusion h₁₂).toAlgebra
    letI : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
    letI : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
    ∃ p : (Over.map (New.Arakelov.intBase K₁ K₂)).obj G₂.principal.group ⟶ G₁.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase K₁ K₂) p := by
  let : Algebra K₁ K₂ := (IntermediateField.inclusion h₁₂).toAlgebra
  let : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
  let : ModuleObj (𝓞 (P.E s)) (G₁.toIntegralCMStage P s).principal.group := G₁.action
  let : ModuleObj (𝓞 (P.E s)) (G₂.toIntegralCMStage P s).principal.group := G₂.action
  obtain ⟨h₀₁', p₁_raw, hp₁_raw⟩ := hbc₁
  obtain ⟨h₀₂', p₂_raw, hp₂_raw⟩ := hbc₂
  let p₁ : (Over.map (specMap (ringOfIntegersIncl h₀₁'))).obj G₁.principal.group ⟶ A₀ := p₁_raw
  let p₂ : (Over.map (specMap (ringOfIntegersIncl h₀₂'))).obj G₂.principal.group ⟶ A₀ := p₂_raw
  have hp₁ : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl h₀₁')) p₁ := hp₁_raw
  have hp₂ : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl h₀₂')) p₂ := hp₂_raw
  have hb_comp : New.Arakelov.intBase K₁ K₂ ≫ specMap (ringOfIntegersIncl h₀₁') =
      specMap (ringOfIntegersIncl h₀₂') := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hw₂ : p₂.left ≫ A₀.hom = (G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂) ≫
      specMap (ringOfIntegersIncl h₀₁') := by
    rw [Category.assoc, hb_comp]
    exact Over.w p₂
  let f : G₂.principal.group.left ⟶ G₁.principal.group.left :=
    hp₁.isPullback.lift p₂.left (G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂) hw₂
  have hf1 : f ≫ p₁.left = p₂.left := hp₁.isPullback.lift_fst _ _ _
  have hf2 : f ≫ G₁.principal.group.hom = G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂ :=
    hp₁.isPullback.lift_snd _ _ _
  have hpb : IsPullback f G₂.principal.group.hom G₁.principal.group.hom
      (New.Arakelov.intBase K₁ K₂) := by
    have hp₂' : IsPullback p₂.left G₂.principal.group.hom A₀.hom
        (New.Arakelov.intBase K₁ K₂ ≫ specMap (ringOfIntegersIncl h₀₁')) := by
      rw [hb_comp]; exact hp₂.isPullback
    exact IsPullback.of_right (by simpa only [hf1] using hp₂') (by rw [hf2]) hp₁.isPullback
  let p : (Over.map (New.Arakelov.intBase K₁ K₂)).obj G₂.principal.group ⟶ G₁.principal.group :=
    Over.homMk f hf2
  let j (U : Over (Spec (of (𝓞 K₂)))) :
      (Over.map (specMap (ringOfIntegersIncl h₀₁'))).obj
          ((Over.map (New.Arakelov.intBase K₁ K₂)).obj U) ⟶
        (Over.map (specMap (ringOfIntegersIncl h₀₂'))).obj U :=
    Over.homMk (𝟙 U.left) (by simp [Category.assoc, hb_comp])
  have hpeq {U : Over (Spec (of (𝓞 K₂)))} (x : U ⟶ G₂.principal.group) :
      hp₁.pointEquiv ((Over.map (New.Arakelov.intBase K₁ K₂)).map x ≫ p) =
        j U ≫ hp₂.pointEquiv x := by
    apply Over.OverMorphism.ext
    change (x.left ≫ f) ≫ p₁.left = 𝟙 U.left ≫ (x.left ≫ p₂.left)
    rw [Category.id_comp, Category.assoc, hf1]
  refine ⟨p, ⟨hpb, fun {U} ↦ ⟨fun u v ↦ ?_, fun a u ↦ ?_⟩⟩⟩
  · apply hp₁.pointEquiv.injective
    rw [hpeq (u + v), hp₂.pointEquiv.map_add, comp_add, hp₁.pointEquiv.map_add, hpeq u, hpeq v]
  · apply hp₁.pointEquiv.injective
    rw [hpeq (a • u), hp₂.pointEquiv.map_smul, ModuleObj.comp_smul, hp₁.pointEquiv.map_smul, hpeq u]

/-- **Core `M-JOINT` characterization of `canonicalMarkedAxisLattice` via `J.model.X`:**
on ANY `J : ERH.JointStageRealization P s` and ANY `TM_F : ERH.ThetaModel P s` over a field
`TM_F.K ≥ J.model.K` (with `hF₀ : ERH.canonicalCMStageField P s ≤ TM_F.K`) sharing the same
`s_upper` and `F_vac` (covering BOTH `TM_F = J.model` on `J.modelStage` and
`TM_F = J.model.extendField_of_v_eq_one J.v_eq_one F hKF` on `ERH.canonicalCMStageOver P s F hF₀`),
for EVERY `τ : P.Φ s` and EVERY `y : R.field`:
`Pi.single τ y ∈ canonicalMarkedAxisLattice ↔ ∀ i : P.Φ s, (coeff (Finsupp.single τ 1) (J.model.X i) : R.field) * y ∈ (algebraMap (𝓞 R.field) R.field).range`! -/
theorem mem_canonicalMarkedAxisLattice_of_jointStageRealization_iff
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (TM_F : ERH.ThetaModel P s)
    (hKF : J.model.K ≤ TM_F.K) (hF₀ : ERH.canonicalCMStageField P s ≤ TM_F.K)
    (hs_eq : TM_F.s_upper = J.model.s_upper) (hFvac_eq : TM_F.F_vac = J.model.F_vac) :
    let G_F := ERH.canonicalCMStageOver P s TM_F.K hF₀
    let powers_F := ERH.canonicalCMStageOver_powers P s TM_F.K hF₀
    let hvac_F : G_F.geometricChart (TM := TM_F).chart.sectionFunction G_F.principal.section = TM_F.F_vac :=
      (J.hvac_over TM_F.K hF₀).trans hFvac_eq.symm
    let R := canonicalScaledReciprocity (TM := TM_F) G_F powers_F hvac_F
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM_F) G_F powers_F hvac_F ↔
        ∀ i : P.Φ s,
          IntermediateField.inclusion (hKF.trans R.extendsModel)
            (coeff (Finsupp.single τ 1) (J.model.X i)) * y ∈
              (algebraMap (𝓞 R.field) R.field).range := by
  intro G_F powers_F hvac_F R
  let G_ch := ERH.canonicalCMStageOver P s J.chartField J.le_chartField
  let : NumberField R.field := R.numberField
  let : Algebra J.chartField TM_F.K :=
    (IntermediateField.inclusion (J.chartField_le_modelK.trans hKF)).toAlgebra
  let : Algebra TM_F.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let : ModuleObj (𝓞 (P.E s)) G_ch.principal.group := G_ch.action
  let : ModuleObj (𝓞 (P.E s)) G_F.principal.group := G_F.action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  -- Step 1: Canonical CM-linear group base change `p : G_F ⟶ G_ch`.
  obtain ⟨p, hp⟩ := exists_groupBaseChange_of_baseChangeOf
    (J.chartField_le_modelK.trans hKF) (ERH.canonicalCMStage P s).principal.group
    G_ch G_F
    (ERH.canonicalCMStageOver_isBaseChangeOf P s J.chartField J.le_chartField)
    (ERH.canonicalCMStageOver_isBaseChangeOf P s TM_F.K hF₀)
  -- Step 2: Pull back `J.originCoords` along `p` to an integral étale chart `z_F` at `0` on `G_F`.
  let V_F : G_F.principal.group.left.Opens := p.left ⁻¹ᵁ J.originOpen
  let z_F : P.Φ s → Γ(G_F.principal.group.left, V_F) := New.pullChart p J.originCoords
  have hz_F_etale : IsEtaleChart G_F.principal.group.hom V_F z_F :=
    IsEtaleChart.baseChange hp J.originCoords_isEtale
  have h0_F : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 TM_F.K)))) ⟶ G_F.principal.group).left V_F := by
    rw [landsIn_preimage]
    have hpush := hp.push_zero (u := 𝟙 (Spec (of (𝓞 TM_F.K)))) (by rw [Category.id_comp])
    have hpt_eq : (0 : Over.mk (𝟙 (Spec (of (𝓞 TM_F.K)))) ⟶ G_F.principal.group).left ≫ p.left =
        (New.pushPoint p (u := 𝟙 (Spec (of (𝓞 TM_F.K)))) (by rw [Category.id_comp]) 0).left := rfl
    rw [hpt_eq, hpush]
    have hzero : (Over.homMk (New.Arakelov.intBase J.chartField TM_F.K) :
        Over.mk (New.Arakelov.intBase J.chartField TM_F.K) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ G_ch.principal.group) = 0 := comp_zero _
    rw [← hzero]
    exact J.origin_landsIn.comp (New.Arakelov.intBase J.chartField TM_F.K)
  obtain ⟨m_F, hz_F_lie⟩ :=
    exists_isLieChart_genericBase_of_isEtaleChart_zero (O := 𝓞 (P.E s)) G_F.principal.group
      hz_F_etale h0_F
  -- Step 3: Exact complex-fibre derivative of `J.originCoords` from `J.X_reads`.
  let L_X : Matrix (P.Φ s) (P.Φ s) J.model.K :=
    Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (J.model.X i)
  have h0_c : LandsIn (G_ch.chart.point 0) J.originOpen := by
    rw [SignedCharts.point_zero]
    exact J.origin_landsIn.comp (CubicalFibreModel.complexBase J.chartField.val.toRingHom)
  have hLX_deriv (v : P.Φ s → ℂ) :
      L_X.map J.model.K.val *ᵥ v =
        G_ch.chart.coordinateDeriv J.originCoords (fun y ↦ J.model.s_upper y.1 * v y.1) := by
    funext j
    have hread := congrArg (PowerSeries.coeff 1) (J.X_reads j v)
    rw [ERH.PhysicalTransport.coeff_one_alongLine_eq_sum_pderiv, New.coeff_taylorAtZero,
      Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hread
    have h_lhs : (L_X.map J.model.K.val *ᵥ v) j =
        ∑ i : P.Φ s, v i *
          constantCoeff (pderiv i ((J.model.X j).map J.model.K.val.toRingHom)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, L_X, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, coeff_map]
      simp [mul_comm]
    let g : (P.Φ s × Unit → ℂ) → ℂ :=
      fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point w)
    have hg_diff : DifferentiableAt ℂ g 0 :=
      (G_ch.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (J.originCoords j)) h0_c).2.differentiableAt
    let w_dir : P.Φ s × Unit → ℂ := fun y ↦ J.model.s_upper y.1 * v y.1
    have h_line : (fun c : ℂ ↦
        PointFn.ofSection (J.originCoords j) (of ℂ)
          (G_ch.chart.point (fun y ↦ J.model.s_upper y.1 * (c * v y.1))) -
        PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point 0)) =
        (fun c : ℂ ↦ g (c • w_dir) - g 0) := by
      funext c
      congr 1
      have hvec : (fun y : P.Φ s × Unit ↦ J.model.s_upper y.1 * (c * v y.1)) = c • w_dir := by
        funext y; simp [w_dir]; ring
      rw [hvec]
    change _ = deriv (fun c : ℂ ↦
        PointFn.ofSection (J.originCoords j) (of ℂ)
          (G_ch.chart.point (fun y ↦ J.model.s_upper y.1 * (c * v y.1))) -
        PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point 0)) 0 at hread
    rw [h_line, deriv_sub_const] at hread
    have hd : HasDerivAt (fun c : ℂ ↦ c • w_dir) w_dir 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const w_dir
    have hder : deriv (fun c : ℂ ↦ g (c • w_dir)) 0 = fderiv ℂ g 0 w_dir := by
      have h0' : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • w_dir) := by
        simpa using hg_diff.hasFDerivAt
      exact (h0'.comp_hasDerivAt 0 hd).deriv
    rw [h_lhs, hread, hder]
    rfl
  -- Step 4: Complex-fibre CM-linear isomorphism induced by `p` acts by a global unit `u : (𝓞 (P.E s))ˣ`.
  let bC_F := New.Arakelov.complexBase TM_F.K.val.toRingHom
  let bC_ch := New.Arakelov.complexBase J.chartField.val.toRingHom
  have hbC_comp : bC_F ≫ New.Arakelov.intBase J.chartField TM_F.K = bC_ch := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let A_FC := (Over.pullback bC_F).obj G_F.principal.group
  let A_chC := (Over.pullback bC_ch).obj G_ch.principal.group
  let q_F := (Over.mapPullbackAdj bC_F).counit.app G_F.principal.group
  let q_ch := (Over.mapPullbackAdj bC_ch).counit.app G_ch.principal.group
  have hpb_F := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bC_F (A := G_F.principal.group)
  have hpb_ch := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bC_ch (A := G_ch.principal.group)
  obtain ⟨r_comp, hr_comp, hr_left⟩ := New.ModelDescent.compose_linear_base_changes hbC_comp hpb_F hp
  obtain ⟨eC, heC_lin, heC_eq⟩ := New.ModelDescent.exists_linearIso_over_model hr_comp hpb_ch
  have : IsLinear (R := 𝓞 (P.E s)) eC.hom := heC_lin
  have heC_left : eC.hom.left ≫ q_ch.left = q_F.left ≫ p.left :=
    (congrArg CommaMorphism.left heC_eq).trans hr_left
  have hcm_FC : ∀ (a : 𝓞 (P.E s)) z,
      G_F.uniformisation.expMap (cmActionFock (P.E s) Unit a z) = a • G_F.uniformisation.expMap z := by
    intro a z
    apply hpb_F.pointEquiv.injective
    apply (cancel_epi (complexBaseIso TM_F.K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G_F.cm_marked a z
  have hcm_chC : ∀ (a : 𝓞 (P.E s)) z,
      G_ch.uniformisation.expMap (cmActionFock (P.E s) Unit a z) =
        a • G_ch.uniformisation.expMap z := by
    intro a z
    apply hpb_ch.pointEquiv.injective
    apply (cancel_epi (complexBaseIso J.chartField.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G_ch.cm_marked a z
  obtain ⟨u, hu⟩ := exists_cmUnit_of_cmLinear_iso_realLattice G_F.uniformisation
    G_ch.uniformisation G_F.lattice G_ch.lattice hcm_FC hcm_chC eC
  -- Step 5: Compute `G_F.chart.coordinateDeriv z_F (s_upper * x)` = `(L_X * diag(Φ u)) *ᵥ x`.
  let : ModuleObj ℤ G_F.principal.group := New.instModuleObjInt
  let : ModuleObj ℤ G_ch.principal.group := New.instModuleObjInt
  have hpt_p (w : P.Φ s × Unit → ℂ) :
      G_F.chart.point w ≫ p.left = G_ch.chart.point (cmActionFock (P.E s) Unit u.val w) := by
    have h1 : G_F.chart.point w = (G_F.uniformisation.expMap w).left ≫ q_F.left :=
      complexPointEquiv_left (M := G_F.principal.model G_F.parallelogram)
        (New.Variety.isGroupBaseChange_counit (O := ℤ) bC_F (A := G_F.principal.group))
        (G_F.uniformisation.expMap w)
    have h2 : G_ch.chart.point (cmActionFock (P.E s) Unit u.val w) =
        (G_ch.uniformisation.expMap (cmActionFock (P.E s) Unit u.val w)).left ≫ q_ch.left :=
      complexPointEquiv_left (M := G_ch.principal.model G_ch.parallelogram)
        (New.Variety.isGroupBaseChange_counit (O := ℤ) bC_ch (A := G_ch.principal.group))
        (G_ch.uniformisation.expMap (cmActionFock (P.E s) Unit u.val w))
    have h3 : (G_F.uniformisation.expMap w).left ≫ (q_F.left ≫ p.left) =
        (G_ch.uniformisation.expMap (cmActionFock (P.E s) Unit u.val w)).left ≫ q_ch.left := by
      rw [← heC_left, ← Category.assoc]
      exact congrArg (· ≫ q_ch.left) (congrArg CommaMorphism.left (hu w))
    exact ((congrArg (· ≫ p.left) h1).trans (Category.assoc _ _ _)).trans (h3.trans h2.symm)
  let cm_u : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := cmActionFock (P.E s) Unit u.val
        map_add' := fun x y ↦ by ext q; simp [cmActionFock, mul_add]
        map_smul' := fun c x ↦ by ext q; simp [cmActionFock] }
  let u_R (τ : P.Φ s) : R.field :=
    scaledReciprocity_cmEmbedding (canonicalChart_isLieChart G_F powers_F) R τ (u.val : P.E s)
  have hu_R_val (τ : P.Φ s) : (u_R τ : ℂ) = Φ τ (u.val : P.E s) := rfl
  let u_R_inv (τ : P.Φ s) : R.field :=
    scaledReciprocity_cmEmbedding (canonicalChart_isLieChart G_F powers_F) R τ (u⁻¹.val : P.E s)
  have hu_R_int (τ : P.Φ s) : IsIntegral ℤ (u_R τ) := by
    have hi : IsIntegral ℤ (u.val : P.E s) := u.val.2
    exact hi.map (scaledReciprocity_cmEmbedding (canonicalChart_isLieChart G_F powers_F) R τ).toIntAlgHom
  have hu_R_inv_int (τ : P.Φ s) : IsIntegral ℤ (u_R_inv τ) := by
    have hi : IsIntegral ℤ (u⁻¹.val : P.E s) := u⁻¹.val.2
    exact hi.map (scaledReciprocity_cmEmbedding (canonicalChart_isLieChart G_F powers_F) R τ).toIntAlgHom
  have hu_R_mul (τ : P.Φ s) : u_R τ * u_R_inv τ = 1 := by
    have hmul : (u.val : P.E s) * (u⁻¹.val : P.E s) = 1 := by
      have h : (u.val : 𝓞 (P.E s)) * (u⁻¹.val : 𝓞 (P.E s)) = 1 := u.val_inv
      simpa only [map_mul, map_one] using congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) h
    rw [← map_mul, hmul, map_one]
  let inc_KR : J.model.K →+* R.field := (IntermediateField.inclusion (hKF.trans R.extendsModel)).toRingHom
  let B_mat : Matrix (P.Φ s) (P.Φ s) R.field := L_X.map inc_KR * Matrix.diagonal u_R
  have hB_unit : IsUnit B_mat.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hdet : (L_X.map inc_KR).det = inc_KR L_X.det := by
      simpa using (RingHom.map_det inc_KR L_X).symm
    rw [hdet]
    exact (J.model.hX_lin.map inc_KR).mul (isUnit_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun τ _ ↦ left_ne_zero_of_mul_eq_one (hu_R_mul τ)))
  let B_GL : GL (P.Φ s) R.field := (Matrix.isUnit_iff_isUnit_det B_mat).2 hB_unit |>.unit
  have hB_native (x : P.Φ s → ℂ) :
      B_GL.val.map R.field.val *ᵥ x =
        G_F.geometricChart (TM := TM_F).chart.coordinateDeriv z_F (fun p ↦ TM_F.s_upper p.1 * x p.1) := by
    funext j
    have hcomp_fn : (fun w ↦ PointFn.ofSection (z_F j) (of ℂ) (G_F.chart.point w)) =
        (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point w)) ∘ cm_u := by
      funext w
      have hpull := New.ofSection_pull (p := p) (J.originCoords j) (of ℂ) (G_F.chart.point w)
      exact hpull.trans (congrArg (PointFn.ofSection (J.originCoords j) (of ℂ)) (hpt_p w))
    have hg_diff : DifferentiableAt ℂ
        (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point w)) 0 :=
      (G_ch.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (J.originCoords j)) h0_c).2.differentiableAt
    have hchain := HasFDerivAt.comp (x := (0 : P.Φ s × Unit → ℂ))
      (show HasFDerivAt _ _ (cm_u 0) by simpa using hg_diff.hasFDerivAt) cm_u.hasFDerivAt
    have h_rhs : G_F.geometricChart (TM := TM_F).chart.coordinateDeriv z_F
          (fun p ↦ TM_F.s_upper p.1 * x p.1) j =
        G_ch.chart.coordinateDeriv J.originCoords
          (fun p ↦ J.model.s_upper p.1 * (Φ p.1 (u.val : P.E s) * x p.1)) j := by
      change fderiv ℂ (fun w ↦ PointFn.ofSection (z_F j) (of ℂ) (G_F.chart.point w)) 0
          (fun p ↦ TM_F.s_upper p.1 * x p.1) = _
      rw [hcomp_fn]
      refine (congrFun (congrArg DFunLike.coe hchain.fderiv) _).trans ?_
      rw [ContinuousLinearMap.comp_apply, hs_eq]
      change fderiv ℂ (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point w)) 0
          (cm_u (fun p ↦ J.model.s_upper p.1 * x p.1)) =
        fderiv ℂ (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G_ch.chart.point w)) 0
          (fun p ↦ J.model.s_upper p.1 * (Φ p.1 (u.val : P.E s) * x p.1))
      congr 1
      funext ⟨τ, ⟨⟩⟩
      change Φ τ (u.val : P.E s) * (J.model.s_upper τ * x τ) = _
      ring
    rw [h_rhs, ← hLX_deriv (fun τ ↦ Φ τ (u.val : P.E s) * x τ)]
    change ((B_mat.map R.field.val) *ᵥ x) j = _
    have hmap : B_mat.map R.field.val =
        L_X.map J.model.K.val * Matrix.diagonal (fun τ ↦ Φ τ (u.val : P.E s)) := by
      change (L_X.map inc_KR * Matrix.diagonal u_R).map R.field.val = _
      rw [Matrix.map_mul, Matrix.map_map, Matrix.diagonal_map (map_zero _)]
      congr 1
    rw [hmap, ← Matrix.mulVec_mulVec]
    congr 1
    funext τ
    simp [Matrix.mulVec_diagonal]
  -- Step 6: Chart-independence (`markedAxisLattice_eq_of_isLieChart`) + `mem_lieLattice_iff_of_isEtaleChart_zero`.
  have hlat_eq : canonicalMarkedAxisLattice (TM := TM_F) G_F powers_F hvac_F =
      markedAxisLattice R.extendsModel B_GL (New.Arakelov.lieLattice G_F.principal.group z_F) :=
    markedAxisLattice_eq_of_isLieChart G_F R.extendsModel hz_F_lie
      (canonicalChart_isLieChart G_F powers_F) B_GL R.matrix hB_native R.native
  have hlat_std : New.Arakelov.lieLattice G_F.principal.group z_F =
      Submodule.span (𝓞 TM_F.K) (Set.range fun i : P.Φ s ↦ Pi.single i (1 : TM_F.K)) := by
    ext v
    rw [mem_lieLattice_iff_of_isEtaleChart_zero G_F.principal.group hz_F_etale h0_F]
    constructor
    · intro hv
      choose a ha using hv
      have hdecomp : v = ∑ i : P.Φ s, a i • Pi.single i (1 : TM_F.K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, ha j]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
    · intro hv
      refine Submodule.span_induction ?_ (fun _ ↦ ⟨0, map_zero _⟩)
        (fun x y _ _ hx hy i ↦ by
          obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
          exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩)
        (fun r x _ hx i ↦ by
          obtain ⟨a, ha⟩ := hx i
          exact ⟨r * a, by rw [map_mul, ha]; rfl⟩) hv
      rintro _ ⟨j, rfl⟩ i
      by_cases h : i = j
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [h]⟩
  have hext_std (w : P.Φ s → R.field) :
      w ∈ New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM_F.K R.field (P.Φ s))
          (New.Arakelov.lieLattice G_F.principal.group z_F) ↔
        ∀ i : P.Φ s, w i ∈ (algebraMap (𝓞 R.field) R.field).range := by
    rw [hlat_std]
    constructor
    · intro hw
      let L_R : Submodule (𝓞 R.field) (P.Φ s → R.field) :=
        { carrier := { v | ∀ i : P.Φ s, v i ∈ (algebraMap (𝓞 R.field) R.field).range }
          zero_mem' := fun _ ↦ ⟨0, map_zero _⟩
          add_mem' := fun hx hy i ↦ by
            obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
            exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
          smul_mem' := fun r _ hx i ↦ by
            obtain ⟨a, ha⟩ := hx i
            exact ⟨r * a, by rw [map_mul, ha]; rfl⟩ }
      change w ∈ L_R
      refine (Submodule.span_le (p := L_R)).2 ?_ hw
      rintro _ ⟨v, hv, rfl⟩ i
      have hv_int : v i ∈ (algebraMap (𝓞 TM_F.K) TM_F.K).range := by
        rw [← hlat_std] at hv
        exact (mem_lieLattice_iff_of_isEtaleChart_zero G_F.principal.group hz_F_etale h0_F v).1 hv i
      obtain ⟨a, ha⟩ := hv_int
      refine ⟨⟨IntermediateField.inclusion R.extendsModel (v i), ?_⟩, rfl⟩
      rw [← ha]
      exact (RingOfIntegers.isIntegral_coe a).map (IntermediateField.inclusion R.extendsModel).toRingHom.toIntAlgHom
    · intro hw
      choose a ha using hw
      have hdecomp : w = ∑ i : P.Φ s, a i • New.Arakelov.coordMap TM_F.K R.field (P.Φ s) (Pi.single i 1) := by
        ext j
        simp [Finset.sum_apply, Pi.smul_apply, New.Arakelov.coordMap_apply, Algebra.smul_def,
          Pi.single_apply, ha j]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨Pi.single i 1, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
  intro τ y
  rw [hlat_eq, mem_markedAxisLattice_iff, hext_std]
  refine forall_congr' fun i ↦ ?_
  have hmul_entry : (B_GL.val *ᵥ Pi.single τ y) i =
      (inc_KR (coeff (Finsupp.single τ 1) (J.model.X i)) * y) * u_R τ := by
    change ((L_X.map inc_KR * Matrix.diagonal u_R) *ᵥ Pi.single τ y) i = _
    rw [← Matrix.mulVec_mulVec]
    have hd : Matrix.diagonal u_R *ᵥ Pi.single τ y = Pi.single τ (u_R τ * y) := by
      ext j
      by_cases h : j = τ
      · subst h; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, h]
    rw [hd, Matrix.mulVec, dotProduct]
    simp only [L_X, Matrix.map_apply, Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hmul_entry]
  constructor
  · rintro ⟨a, ha⟩
    let uinv_O : 𝓞 R.field := ⟨u_R_inv τ, (mem_integralClosure_iff ℤ R.field).2 (hu_R_inv_int τ)⟩
    refine ⟨a * uinv_O, ?_⟩
    rw [(algebraMap (𝓞 R.field) R.field).map_mul, ha]
    change _ * u_R_inv τ = _
    rw [mul_assoc, hu_R_mul τ, mul_one]
    rfl
  · rintro ⟨a, ha⟩
    let u_O : 𝓞 R.field := ⟨u_R τ, (mem_integralClosure_iff ℤ R.field).2 (hu_R_int τ)⟩
    refine ⟨a * u_O, ?_⟩
    rw [(algebraMap (𝓞 R.field) R.field).map_mul, ha]
    rfl

/-- **Exact `M-JOINT` characterization of `canonicalMarkedAxisLattice` on `J.modelStage`:**
for EVERY `τ : P.Φ s` and `y : R.field`, `Pi.single τ y ∈ canonicalMarkedAxisLattice` on
`J.modelStage` iff `∀ i, coeff (Finsupp.single τ 1) (J.model.X i) * y ∈ (algebraMap (𝓞 R.field) R.field).range`. -/
theorem mem_canonicalMarkedAxisLattice_modelStage_iff
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
        ∀ i : P.Φ s,
          IntermediateField.inclusion R.extendsModel
            (coeff (Finsupp.single τ 1) (J.model.X i)) * y ∈
              (algebraMap (𝓞 R.field) R.field).range :=
  mem_canonicalMarkedAxisLattice_of_jointStageRealization_iff J J.model le_rfl J.le_modelK rfl rfl

/-- **Exact `M-JOINT` characterization of `canonicalMarkedAxisLattice` over ANY overfield `F ≥ J.model.K`:** -/
theorem mem_canonicalMarkedAxisLattice_of_jointStageRealization_over_iff
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : J.model.K ≤ F) (hF₀ : ERH.canonicalCMStageField P s ≤ F) :
    let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one F hKF
    let G_F := ERH.canonicalCMStageOver P s F hF₀
    let powers_F := ERH.canonicalCMStageOver_powers P s F hF₀
    let hvac_F := J.hvac_over F hF₀
    let R := canonicalScaledReciprocity (TM := T_ext) G_F powers_F hvac_F
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := T_ext) G_F powers_F hvac_F ↔
        ∀ i : P.Φ s,
          IntermediateField.inclusion (hKF.trans R.extendsModel)
            (coeff (Finsupp.single τ 1) (J.model.X i)) * y ∈
              (algebraMap (𝓞 R.field) R.field).range :=
  mem_canonicalMarkedAxisLattice_of_jointStageRealization_iff J
    (J.model.extendField_of_v_eq_one J.v_eq_one F hKF) hKF hF₀ rfl rfl

/-- **`EF-PLAN-002` `M-JOINT` + `M-TANGENT` → `h_eig` on `J.modelStage` directly
(feeding `carbon-21` `UnconditionalCMScaleConstancy` / `MarkedScaledRowConstancy` and `carbon-5`):**
if the linear-part columns of `J.model.X` are integral and primitive over `𝓞 J.model.K`, then
marked-axis primitivity `h_eig` holds UNCONDITIONALLY on `canonicalMarkedAxisLattice` of
`J.modelStage`! -/
theorem h_eig_modelStage_of_jointStageRealization_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hX_int : ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) (J.model.X i) ∈ (algebraMap (𝓞 J.model.K) J.model.K).range)
    (hX_prim : ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 J.model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 J.model.K) J.model.K (c i) *
        coeff (Finsupp.single τ 1) (J.model.X i) = 1) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  intro R τ y
  rw [mem_canonicalMarkedAxisLattice_modelStage_iff J τ y]
  let : NumberField R.field := R.numberField
  let inc : J.model.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := hX_prim τ
    choose a ha using hy
    let c_R (i : P.Φ s) : 𝓞 R.field :=
      ⟨inc (algebraMap (𝓞 J.model.K) J.model.K (c i)),
        (mem_integralClosure_iff ℤ R.field).2 ((RingOfIntegers.isIntegral_coe (c i)).map inc.toIntAlgHom)⟩
    refine ⟨∑ i : P.Φ s, c_R i * a i, ?_⟩
    rw [map_sum]
    calc ∑ i : P.Φ s, algebraMap (𝓞 R.field) R.field (c_R i * a i)
        = ∑ i : P.Φ s, inc (algebraMap (𝓞 J.model.K) J.model.K (c i)) *
            (inc (coeff (Finsupp.single τ 1) (J.model.X i)) * y) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ha i]
          rfl
      _ = inc (∑ i : P.Φ s, algebraMap (𝓞 J.model.K) J.model.K (c i) *
            coeff (Finsupp.single τ 1) (J.model.X i)) * y := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, mul_assoc]
      _ = y := by rw [hc, map_one, one_mul]
  · rintro ⟨a, rfl⟩ i
    obtain ⟨b, hb⟩ := hX_int i τ
    let b_R : 𝓞 R.field :=
      ⟨inc (algebraMap (𝓞 J.model.K) J.model.K b),
        (mem_integralClosure_iff ℤ R.field).2 ((RingOfIntegers.isIntegral_coe b).map inc.toIntAlgHom)⟩
    refine ⟨b_R * a, ?_⟩
    rw [(algebraMap (𝓞 R.field) R.field).map_mul]
    change inc (algebraMap (𝓞 J.model.K) J.model.K b) * _ = _
    rw [hb]
    rfl

/-- **`EF-PLAN-002` `M-JOINT` + `M-TANGENT` → `h_eig` on the exact endpoint compositum
`ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_left`:**
if the linear-part columns of `J.model.X` (`i ↦ coeff (Finsupp.single τ 1) (J.model.X i)`) are
integral and primitive over `𝓞 J.model.K`, then marked-axis primitivity `h_eig` holds
**UNCONDITIONALLY** on `canonicalMarkedAxisLattice` over the endpoint compositum stage! -/
theorem h_eig_canonicalCMStageOver_of_jointStageRealization_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hX_int : ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) (J.model.X i) ∈ (algebraMap (𝓞 J.model.K) J.model.K).range)
    (hX_prim : ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 J.model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 J.model.K) J.model.K (c i) *
        coeff (Finsupp.single τ 1) (J.model.X i) = 1) :
    letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ J.model.K) :=
      { to_finiteDimensional :=
        IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) J.model.K }
    let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one
      (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_right
    let G := ERH.canonicalCMStageOver P s
      (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_left
    let powers := ERH.canonicalCMStageOver_powers P s
      (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_left
    let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_left).symm.trans J.hvac
    let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := T_ext) G powers hvac_over ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  let : NumberField ↥(ERH.canonicalCMStageField P s ⊔ J.model.K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) J.model.K }
  intro T_ext G powers hvac_over R τ y
  rw [mem_canonicalMarkedAxisLattice_of_jointStageRealization_over_iff J
    (ERH.canonicalCMStageField P s ⊔ J.model.K) le_sup_right le_sup_left τ y]
  let : NumberField R.field := R.numberField
  let inc : J.model.K →+* R.field :=
    (IntermediateField.inclusion (le_sup_right.trans R.extendsModel)).toRingHom
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := hX_prim τ
    choose a ha using hy
    let c_R (i : P.Φ s) : 𝓞 R.field :=
      ⟨inc (algebraMap (𝓞 J.model.K) J.model.K (c i)),
        (mem_integralClosure_iff ℤ R.field).2 ((RingOfIntegers.isIntegral_coe (c i)).map inc.toIntAlgHom)⟩
    refine ⟨∑ i : P.Φ s, c_R i * a i, ?_⟩
    rw [map_sum]
    calc ∑ i : P.Φ s, algebraMap (𝓞 R.field) R.field (c_R i * a i)
        = ∑ i : P.Φ s, inc (algebraMap (𝓞 J.model.K) J.model.K (c i)) *
            (inc (coeff (Finsupp.single τ 1) (J.model.X i)) * y) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ha i]
          rfl
      _ = inc (∑ i : P.Φ s, algebraMap (𝓞 J.model.K) J.model.K (c i) *
            coeff (Finsupp.single τ 1) (J.model.X i)) * y := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, mul_assoc]
      _ = y := by rw [hc, map_one, one_mul]
  · rintro ⟨a, rfl⟩ i
    obtain ⟨b, hb⟩ := hX_int i τ
    let b_R : 𝓞 R.field :=
      ⟨inc (algebraMap (𝓞 J.model.K) J.model.K b),
        (mem_integralClosure_iff ℤ R.field).2 ((RingOfIntegers.isIntegral_coe b).map inc.toIntAlgHom)⟩
    refine ⟨b_R * a, ?_⟩
    rw [(algebraMap (𝓞 R.field) R.field).map_mul]
    change inc (algebraMap (𝓞 J.model.K) J.model.K b) * _ = _
    rw [hb]
    rfl

/-- **`EF-PLAN-002` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier on frozen `M-JOINT`
(`ERH.JointStageRealization`):** eliminates abstract `h_eig` on `canonicalMarkedAxisLattice`,
reducing the entire 3-part `h_conj_yz P` payload of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean:311–324`) on `TM s := (J s).model` to ONLY:
1. integral primitive linear-part columns of `(J s).model.X` (`M-TANGENT`), and
2. scale constancy `h_const` (`C-HEIGHT-SCALE`, `carbon-21`)! -/
theorem conj_yz_of_jointStageRealization_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) ((J s).model.X i) ∈
        (algebraMap (𝓞 (J s).model.K) (J s).model.K).range)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 (J s).model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 (J s).model.K) (J s).model.K (c i) *
        coeff (Finsupp.single τ 1) ((J s).model.X i) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (J s).model.K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (J s).model.K }
      let T_ext := (J s).model.extendField_of_v_eq_one (J s).v_eq_one
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left).symm.trans (J s).hvac
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_canonicalCMStageOver_and_constancy P (fun s ↦ (J s).model) (fun s ↦ (J s).v_eq_one)
    (fun s ↦ (J s).hvac)
    (fun s hs ↦ h_eig_canonicalCMStageOver_of_jointStageRealization_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_const

/-- **`EF-PLAN-002` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier on frozen `M-JOINT`
(`ERH.JointStageRealization`) consuming `carbon-30`'s `ScaledReciprocity.HasAxisComparisons`:**
outputs the exact 3-part `h_conj_yz P` payload of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean:311–324`) on `TM s := (J s).model` from integral primitive columns of
`(J s).model.X` (`M-TANGENT`) + `ScaledReciprocity.HasAxisComparisons` (`C-CONJ-MAPS`)! -/
theorem conj_yz_of_jointStageRealization_and_hasAxisComparisons
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) ((J s).model.X i) ∈
        (algebraMap (𝓞 (J s).model.K) (J s).model.K).range)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 (J s).model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 (J s).model.K) (J s).model.K (c i) *
        coeff (Finsupp.single τ 1) ((J s).model.X i) = 1)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (J s).model.K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (J s).model.K }
      let T_ext := (J s).model.extendField_of_v_eq_one (J s).v_eq_one
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_right
      let G := ERH.canonicalCMStageOver P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left
      let powers := ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left
      let hvac_over := (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (J s).model.K) le_sup_left).symm.trans (J s).hvac
      let R := canonicalScaledReciprocity (TM := T_ext) G powers hvac_over
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_canonicalCMStageOver_and_hasAxisComparisons P (fun s ↦ (J s).model)
    (fun s ↦ (J s).v_eq_one) (fun s ↦ (J s).hvac)
    (fun s hs ↦ h_eig_canonicalCMStageOver_of_jointStageRealization_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_comp

/-- **Local-to-global `p`-adic criterion for integral primitive columns over `𝓞 K`:**
if a finite family `v : ι → K` satisfies `‖ιₚ (K.val (v i))‖ ≤ 1` for all primes `p` and
`p`-adic places (so every `v i ∈ 𝓞 K`) and `∃ i, ‖ιₚ (K.val (v i))‖ = 1` at every `p`-adic place
(no maximal ideal of `𝓞 K` contains all `v i`), then `v` generates the unit ideal of `𝓞 K`. -/
theorem exists_int_primitive_of_forall_padicPlace
    {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι]
    (v : ι → K)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i : ι), ‖ιₚ (K.val (v i))‖ ≤ 1)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : ι, ‖ιₚ (K.val (v i))‖ = 1) :
    (∀ i : ι, v i ∈ (algebraMap (𝓞 K) K).range) ∧
    ∃ c : ι → 𝓞 K, ∑ i : ι, algebraMap (𝓞 K) K (c i) * v i = 1 := by
  have hint_mem (i : ι) : v i ∈ (algebraMap (𝓞 K) K).range := by
    have hC : IsIntegral ℤ (K.val (v i)) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ h_int p i
    have hK : IsIntegral ℤ (v i) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) Subtype.val_injective).1 hC
    exact ⟨⟨v i, (mem_integralClosure_iff ℤ K).2 hK⟩, rfl⟩
  refine ⟨hint_mem, ?_⟩
  choose a ha using hint_mem
  have htop : Ideal.span (Set.range a) = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range a)) hne
    have : Q.IsMaximal := hQmax
    have : Q.IsPrime := hQmax.isPrime
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
      obtain ⟨ι₂, -⟩ := New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
        (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
        (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective
      let : PadicPlace 2 := ⟨New.complexToCp (p := 2) ι₂⟩
      obtain ⟨i, hi⟩ := h_prim 2
      have hai : a i = 0 := Ideal.mem_bot.1 (hbot ▸ hle (Ideal.subset_span ⟨i, rfl⟩))
      have hvi : v i = 0 := by rw [← ha i, hai, map_zero]
      simp [hvi] at hi
    have : NeZero Q := ⟨hQ0⟩
    obtain ⟨p, -, -, hpQ, hp, -⟩ := Q.exists_prime_and_absNorm_eq_pow
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨pl, hpl⟩ := IntegralCMStage.exists_padicPlace_of_prime p Q hpQ
    let : PadicPlace p := pl
    obtain ⟨i, hi⟩ := h_prim p
    have haiQ : a i ∈ Q := hle (Ideal.subset_span ⟨i, rfl⟩)
    have hlt : ‖pl.ιₚ ((a i : K) : ℂ)‖ < 1 := (hpl (a i)).1 haiQ
    have heq : ((a i : K) : ℂ) = K.val (v i) := congrArg K.val (ha i)
    rw [heq] at hlt
    exact (ne_of_lt hlt) hi
  have h1 : (1 : 𝓞 K) ∈ Ideal.span (Set.range a) := by rw [htop]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  have hmap := congrArg (algebraMap (𝓞 K) K) hc
  simp only [map_sum, map_mul, map_one, ha] at hmap
  exact hmap

/-- **`EF-PLAN-002` `M-JOINT` + `p`-adic local `M-TANGENT` → `h_eig` on `J.modelStage`:**
if at EVERY prime `p` and EVERY `PadicPlace p`, the linear-part columns of `J.model.X` are
`p`-adically integral (`‖ιₚ (coeff (single τ 1) (J.model.X i))‖ ≤ 1`) and per-mark primitive
mod `p` (`∃ i, ‖ιₚ (coeff (single τ 1) (J.model.X i))‖ = 1`), then marked-axis primitivity
`h_eig` holds UNCONDITIONALLY on `canonicalMarkedAxisLattice` of `J.modelStage`! -/
theorem h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hX_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1)
    (hX_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  have hcol (τ : P.Φ s) := exists_int_primitive_of_forall_padicPlace
    (fun i : P.Φ s ↦ coeff (Finsupp.single τ 1) (J.model.X i))
    (fun p _ _ i ↦ hX_int p i τ) (fun p _ _ ↦ hX_prim p τ)
  exact h_eig_modelStage_of_jointStageRealization_primitive_X_columns J
    (fun i τ ↦ (hcol τ).1 i) (fun τ ↦ (hcol τ).2)

/-- **Direct Wave-32 M1 `J.modelStage` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier
(ZERO `⊔` compositum, matching `EndpointInputs.lean:327–340` verbatim):**
outputs the exact 3-part `h_conj_yz P` conjunction on `(J s).model.s_upper` from integral primitive
linear-part columns of `(J s).model.X` (`M-TANGENT`) + scale constancy `h_const` (`C-HEIGHT-SCALE`,
`carbon-21`) directly on `(J s).modelStage`! -/
theorem conj_yz_of_jointStageRealization_modelStage_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) ((J s).model.X i) ∈
        (algebraMap (𝓞 (J s).model.K) (J s).model.K).range)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 (J s).model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 (J s).model.K) (J s).model.K (c i) *
        coeff (Finsupp.single τ 1) ((J s).model.X i) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_jointStageRealization_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_const

/-- **Direct Wave-32 M1 `J.modelStage` `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) supplier
consuming `carbon-30`'s `ScaledReciprocity.HasAxisComparisons` (ZERO `⊔` compositum):**
outputs the exact 3-part `h_conj_yz P` conjunction on `(J s).model.s_upper` from integral primitive
linear-part columns of `(J s).model.X` (`M-TANGENT`) + `HasAxisComparisons` (`C-CONJ-MAPS`)
directly on `(J s).modelStage`! -/
theorem conj_yz_of_jointStageRealization_modelStage_and_hasAxisComparisons
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ i τ : P.Φ s,
      coeff (Finsupp.single τ 1) ((J s).model.X i) ∈
        (algebraMap (𝓞 (J s).model.K) (J s).model.K).range)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s, ∃ c : P.Φ s → 𝓞 (J s).model.K,
      ∑ i : P.Φ s, algebraMap (𝓞 (J s).model.K) (J s).model.K (c i) *
        coeff (Finsupp.single τ 1) ((J s).model.X i) = 1)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_hasAxisComparisons_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_jointStageRealization_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_comp

/-- **Direct Wave-32 M1 `J.modelStage` `C-CONJ-RECIP` supplier from `p`-adic local `M-TANGENT` +
`C-HEIGHT-SCALE` constancy (`carbon-21`):** -/
theorem conj_yz_of_jointStageRealization_modelStage_padic_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_const

/-- **Direct Wave-32 M1 `J.modelStage` `C-CONJ-RECIP` supplier from `p`-adic local `M-TANGENT` +
`C-CONJ-MAPS` `HasAxisComparisons` (`carbon-30`):** -/
theorem conj_yz_of_jointStageRealization_modelStage_padic_and_hasAxisComparisons
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ = 1)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_hasAxisComparisons_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_comp

/-- **Ultrametric column primitivity from unit determinant:**
if a square matrix `A` over `ℂ_[p]` has all entries of norm `≤ 1` and `‖A.det‖ = 1`, then every
column `τ` has an entry of norm `= 1`. -/
theorem exists_norm_col_eq_one_of_norm_entries_le_one_and_norm_det_eq_one
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ_[p])
    (h_le : ∀ i j : ι, ‖A i j‖ ≤ 1)
    (h_det : ‖A.det‖ = 1) (τ : ι) :
    ∃ i : ι, ‖A i τ‖ = 1 := by
  by_contra h
  push Not at h
  have hlt (i : ι) : ‖A i τ‖ < 1 := lt_of_le_of_ne (h_le i τ) (h i)
  have hterm (σ : Equiv.Perm ι) : ‖Equiv.Perm.sign σ • ∏ j : ι, A (σ j) j‖ < 1 := by
    have hsmul : ‖Equiv.Perm.sign σ • ∏ j : ι, A (σ j) j‖ = ‖∏ j : ι, A (σ j) j‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsmul, ← Finset.mul_prod_erase Finset.univ (fun j ↦ A (σ j) j) (Finset.mem_univ τ),
      norm_mul, norm_prod]
    have hprod_le : ∏ j ∈ Finset.univ.erase τ, ‖A (σ j) j‖ ≤ 1 := by
      have h01 : 0 ≤ ∏ j ∈ Finset.univ.erase τ, ‖A (σ j) j‖ ∧
          ∏ j ∈ Finset.univ.erase τ, ‖A (σ j) j‖ ≤ 1 :=
        Finset.prod_induction (fun j ↦ ‖A (σ j) j‖) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
            (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩)
          ⟨zero_le_one, le_rfl⟩ (fun j _ ↦ ⟨norm_nonneg _, h_le (σ j) j⟩)
      exact h01.2
    calc ‖A (σ τ) τ‖ * ∏ j ∈ Finset.univ.erase τ, ‖A (σ j) j‖
        ≤ ‖A (σ τ) τ‖ * 1 := by gcongr
      _ = ‖A (σ τ) τ‖ := mul_one _
      _ < 1 := hlt (σ τ)
  have hdet_lt : ‖A.det‖ < 1 := by
    rw [Matrix.det_apply]
    let f : Equiv.Perm ι → ℂ_[p] := fun σ ↦ Equiv.Perm.sign σ • ∏ j : ι, A (σ j) j
    let S_im : Finset ℝ := Finset.univ.image fun σ : Equiv.Perm ι ↦ ‖f σ‖
    have h1_mem : ‖f 1‖ ∈ S_im := Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Equiv.Perm ι))
    let M : ℝ := S_im.max' ⟨‖f 1‖, h1_mem⟩
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (f 1)) (Finset.le_max' S_im ‖f 1‖ h1_mem)
    have hM_lt : M < 1 := by
      obtain ⟨σ, -, hσ⟩ := Finset.mem_image.1 (Finset.max'_mem S_im ⟨‖f 1‖, h1_mem⟩)
      change S_im.max' ⟨‖f 1‖, h1_mem⟩ < 1
      rw [← hσ]
      exact hterm σ
    exact lt_of_le_of_lt
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := M) hM_nonneg
        (fun σ _ ↦ Finset.le_max' S_im ‖f σ‖ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))) hM_lt
  linarith

/-- **`EF-PLAN-002` `M-JOINT` + non-split `p`-adic `M-TANGENT` → `h_eig` on `J.modelStage`
(completely split primes discharged AUTOMATICALLY from `J.split_unit`!):**
for ANY `J : ERH.JointStageRealization P s`, completely split primes automatically satisfy
`p`-adic integrality and column primitivity via `J.split_unit`; hence marked-axis primitivity
`h_eig` on `J.modelStage` reduces to `p`-adic integrality and per-mark mod-`p` nonvanishing at
**non-split primes `¬ SplitsCompletely (P.E s) p` ALONE**! -/
theorem h_eig_modelStage_of_jointStageRealization_nonSplit_padic_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hX_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      ∀ i τ : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1)
    (hX_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  have h_all_int (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
      ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1 := by
    by_cases hspl : SplitsCompletely (P.E s) p
    · have hsp := J.split_unit hspl
      have hdeg : (Finsupp.single τ 1).degree < p := by
        simpa [Finsupp.degree_single] using hp.out.one_lt
      exact hsp.2.2.1 i (Finsupp.single τ 1) hdeg
    · exact hX_int p hspl i τ
  have h_all_prim (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ∃ i : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1 := by
    by_cases hspl : SplitsCompletely (P.E s) p
    · have hsp := J.split_unit hspl
      let φ : J.model.K →+* ℂ_[p] := ιₚ.comp J.model.K.val.toRingHom
      let A : Matrix (P.Φ s) (P.Φ s) ℂ_[p] :=
        Matrix.of fun i j ↦ φ (coeff (Finsupp.single j 1) (J.model.X i))
      have hdet : ‖A.det‖ = 1 := by
        have hmap : A = φ.mapMatrix (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (J.model.X i)) := rfl
        rw [hmap, ← RingHom.map_det]
        exact hsp.2.2.2
      exact exists_norm_col_eq_one_of_norm_entries_le_one_and_norm_det_eq_one A
        (fun i j ↦ h_all_int p i j) hdet τ
    · exact hX_prim p hspl τ
  exact h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns J h_all_int h_all_prim

/-- **Direct Wave-32 M1 `J.modelStage` `C-CONJ-RECIP` supplier from non-split `p`-adic `M-TANGENT` +
`C-HEIGHT-SCALE` constancy (`carbon-21`)** (completely split primes discharged automatically by `J.split_unit`): -/
theorem conj_yz_of_jointStageRealization_modelStage_nonSplit_padic_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hX_int : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ SplitsCompletely (P.E s) p →
      ∀ i τ : P.Φ s, ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (hX_prim : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ SplitsCompletely (P.E s) p →
      ∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ ((J s).model.K.val (coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_jointStageRealization_nonSplit_padic_primitive_X_columns (J s)
      (hX_int s hs) (hX_prim s hs))
    h_const

/-- **Exact all-prime `p`-adic `↔` characterization of `h_eig` on `J.modelStage`:**
for ANY `J : ERH.JointStageRealization P s`, marked-axis primitivity `h_eig` on
`canonicalMarkedAxisLattice` of `J.modelStage` holds **IF AND ONLY IF** at every prime `p` and
every `PadicPlace p`, the linear-part columns of `J.model.X` are `p`-adically integral and
per-mark primitive mod `p` (ZERO unit-determinant condition at ramified primes or `p = 2`). -/
theorem h_eig_modelStage_iff_padic_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (∀ i τ : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1)) := by
  constructor
  · intro h_eig p _ _
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    let : NumberField R.field := R.numberField
    let F := R.field
    have hmem_int (i τ : P.Φ s) :
        IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (J.model.X i)) ∈
          (algebraMap (𝓞 F) F).range := by
      have h1 : (Pi.single τ (1 : F) : P.Φ s → F) ∈
          canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage :=
        (h_eig τ 1).2 ⟨1, map_one _⟩
      simpa only [mul_one] using (mem_canonicalMarkedAxisLattice_modelStage_iff J τ 1).1 h1 i
    have htan (i τ : P.Φ s) :
        ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1 := by
      obtain ⟨a, ha⟩ := hmem_int i τ
      have hC : J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) =
          F.val (algebraMap (𝓞 F) F a) := by
        rw [ha]; rfl
      rw [hC]
      exact New.norm_iota_le_one_of_isIntegral
        ((RingOfIntegers.isIntegral_coe a).map (F.val.restrictScalars ℤ)) p
    refine ⟨htan, fun τ ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hlt (i : P.Φ s) :
        ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ < 1 :=
      lt_of_le_of_ne (htan i τ) (hno i)
    let 𝔭 : Ideal (𝓞 F) :=
      { carrier := {a : 𝓞 F | ‖ιₚ (F.val (a : F))‖ < 1}
        add_mem' := fun {a b} ha hb ↦ by
          change ‖ιₚ (F.val (algebraMap (𝓞 F) F (a + b)))‖ < 1
          rw [map_add, map_add, map_add]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
        zero_mem' := by change ‖ιₚ (F.val (algebraMap (𝓞 F) F 0))‖ < 1; simp
        smul_mem' := fun r {a} ha ↦ by
          change ‖ιₚ (F.val (algebraMap (𝓞 F) F (r * a)))‖ < 1
          rw [map_mul, map_mul, map_mul, norm_mul]
          have hr : ‖ιₚ (F.val (r : F))‖ ≤ 1 :=
            New.norm_iota_le_one_of_isIntegral
              ((RingOfIntegers.isIntegral_coe r).map (F.val.restrictScalars ℤ)) p
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr) ha }
    have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
      intro htop
      have h1 : (1 : 𝓞 F) ∈ 𝔭 := htop ▸ Submodule.mem_top
      change ‖ιₚ (F.val ((1 : 𝓞 F) : F))‖ < 1 at h1
      simp at h1
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
      intro hbot
      have hp_mem : (p : 𝓞 F) ∈ 𝔭 := by
        change ‖ιₚ (F.val ((p : 𝓞 F) : F))‖ < 1
        have hcast : ιₚ (F.val ((p : 𝓞 F) : F)) = (p : ℂ_[p]) := by simp
        rw [hcast, norm_p_eq_inv]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        rw [inv_lt_one_iff₀]
        right; linarith
      rw [hbot, Ideal.mem_bot] at hp_mem
      exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp hp_mem)
    have h𝔭_frac_ne : (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := fun h0 ↦
      h𝔭_ne_bot (FractionalIdeal.coeIdeal_eq_zero.mp h0)
    have hnot_le : ¬ ((𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ ≤ 1) := by
      intro hle
      have h1_le : (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ 𝔭 := by
        calc (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
            = (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) *
                (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ :=
              (mul_inv_cancel₀ h𝔭_frac_ne).symm
          _ ≤ (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) * 1 := by gcongr
          _ = 𝔭 := mul_one _
      have htop : (⊤ : Ideal (𝓞 F)) ≤ 𝔭 := by
        rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := F), FractionalIdeal.coeIdeal_top]
        exact h1_le
      exact h𝔭_ne_top (top_le_iff.mp htop)
    obtain ⟨y, hy_inv, hy_not_one⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hy_not_int : y ∉ (algebraMap (𝓞 F) F).range := fun hy_int ↦
      hy_not_one (by simpa [FractionalIdeal.mem_one_iff] using hy_int)
    have hy_mul_int (i : P.Φ s) :
        IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (J.model.X i)) * y ∈
          (algebraMap (𝓞 F) F).range := by
      obtain ⟨a, ha⟩ := hmem_int i τ
      have ha_mem : a ∈ 𝔭 := by
        change ‖ιₚ (F.val (a : F))‖ < 1
        have hC : F.val (a : F) = J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) := by
          change F.val (algebraMap (𝓞 F) F a) = _
          rw [ha]; rfl
        rw [hC]
        exact hlt i
      have hprod : algebraMap (𝓞 F) F a * y ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
        rw [← mul_inv_cancel₀ h𝔭_frac_ne]
        exact FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mpr ⟨a, ha_mem, rfl⟩) hy_inv
      rw [← ha]
      simpa [FractionalIdeal.mem_one_iff] using hprod
    exact hy_not_int ((h_eig τ y).1 ((mem_canonicalMarkedAxisLattice_modelStage_iff J τ y).2 hy_mul_int))
  · intro h
    exact h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns J
      (fun p _ _ i τ ↦ (h p).1 i τ) (fun p _ _ τ ↦ (h p).2 τ)

/-- **Exact non-split `p`-adic `↔` characterization of `h_eig` on `J.modelStage`:**
combines `h_eig_modelStage_iff_padic_primitive_X_columns` with automatic split-prime discharge from
`J.split_unit`, proving `h_eig` on `J.modelStage` **IF AND ONLY IF** non-split primes satisfy
`p`-adic entry integrality and 1D column primitivity for `J.model.X`! -/
theorem h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      (∀ i τ : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1)) :=
  ⟨fun h p _ _ _ ↦ (h_eig_modelStage_iff_padic_primitive_X_columns J).1 h p,
   fun h ↦ h_eig_modelStage_of_jointStageRealization_nonSplit_padic_primitive_X_columns J
     (fun p _ _ hns i τ ↦ (h p hns).1 i τ) (fun p _ _ hns τ ↦ (h p hns).2 τ)⟩

end JointStageRealizationReciprocity

/-! ## Unconditional Axis-Primitive Rescaling of Any `ERH.JointStageRealization` (`M6` / `H2` / `H4` / `D1`) -/

section UnconditionalPrimitiveAxesRescaling

open MvPowerSeries

private lemma rescale_subst_local {σ τ R : Type*} [CommRing R]
    (a : σ → R) {F : τ → MvPowerSeries σ R} (hF : HasSubst F) (f : MvPowerSeries τ R) :
    (f.subst F).rescale a = f.subst (fun t ↦ (F t).rescale a) := by
  rw [rescale_eq_subst, subst_comp_subst_apply hF (HasSubst.smul_X a)]
  congr 1
  funext t
  exact (rescale_eq_subst a (F t)).symm

private lemma constantCoeff_rescale_local {σ R : Type*} [CommRing R]
    (a : σ → R) (f : MvPowerSeries σ R) :
    constantCoeff (f.rescale a) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private lemma rescale_C_local {σ R : Type*} [CommRing R]
    (a : σ → R) (r : R) :
    (C r : MvPowerSeries σ R).rescale a = C r := by
  ext α
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

private lemma coeff_single_one_rescale_local {σ R : Type*} [CommRing R]
    (a : σ → R) (f : MvPowerSeries σ R) (j : σ) :
    coeff (Finsupp.single j 1) (f.rescale a) = a j * coeff (Finsupp.single j 1) f := by
  rw [coeff_rescale]
  have hp : (Finsupp.single j 1).prod (fun s m ↦ a s ^ m) = a j := by
    rw [Finsupp.prod_single_index (h := fun s m ↦ a s ^ m) (pow_zero _), pow_one]
  rw [hp]

private lemma rescale_map_local {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : σ → R) (f : MvPowerSeries σ R) :
    (f.rescale c).map φ = (f.map φ).rescale (fun x ↦ φ (c x)) := by
  ext α
  simp only [coeff_map, coeff_rescale, map_mul, Finsupp.prod, map_prod, map_pow]

private lemma rename_rescale_fst_local {α β R : Type*} [Fintype α] [CommRing R]
    (b : β) (a : α → R) (f : MvPowerSeries α R) :
    (MvPowerSeries.rename (fun τ : α ↦ (τ, b)) f).rescale (fun y : α × β ↦ a y.1) =
      MvPowerSeries.rename (fun τ : α ↦ (τ, b)) (f.rescale a) := by
  ext d
  simp only [coeff_rescale, coeff_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₀ hd₀ ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd₀
  rw [← hd₀, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

private def jetRescaleMap_local {X K : Type*} [CommRing K] (d : ℕ) (u : X → K) :
    JetModuleCriterion.JetSpace X d K →ₗ[K] JetModuleCriterion.JetSpace X d K where
  toFun v α := (α.1.prod fun x k ↦ u x ^ k) * v α
  map_add' _ _ := by ext α; simp [mul_add]
  map_smul' _ _ := by ext α; simp [mul_left_comm]

private lemma jetRescaleMap_jetTrunc_local {X K : Type*} [CommRing K] (d : ℕ) (u : X → K)
    (F : MvPowerSeries X K) :
    jetRescaleMap_local d u (JetModuleCriterion.jetTrunc d F) =
      JetModuleCriterion.jetTrunc d (F.rescale u) := by
  ext α
  simp [jetRescaleMap_local, JetModuleCriterion.jetTrunc, coeff_rescale]

private lemma jetFrameLattice_rescale_local {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime]
    (d : ℕ) (a : X → ℂ_[p]) (f : MvPowerSeries X ℂ_[p]) (T : X → MvPowerSeries X ℂ_[p])
    (hT : ∀ i, constantCoeff (T i) = 0) :
    let Z := fun i ↦ (T i).rescale a
    let L := jetRescaleMap_local d a
    JetModuleCriterion.jetFrameLattice (R := valRingCp p) d (f.rescale a) (T := Z)
        (fun i ↦ by rw [constantCoeff_rescale_local, hT i]) =
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) d f hT).map
        (L.restrictScalars (valRingCp p)) := by
  intro Z L
  have he (h : MvPowerSeries X (valRingCp p)) :
      JetModuleCriterion.jetTrunc d
          ((f.rescale a) * (h.map (algebraMap (valRingCp p) ℂ_[p])).subst Z) =
        L (JetModuleCriterion.jetTrunc d
          (f * (h.map (algebraMap (valRingCp p) ℂ_[p])).subst T)) := by
    rw [show (h.map (algebraMap (valRingCp p) ℂ_[p])).subst Z =
          ((h.map (algebraMap (valRingCp p) ℂ_[p])).subst T).rescale a from
        (rescale_subst_local a (hasSubst_of_constantCoeff_zero hT) _).symm,
      ← map_mul, jetRescaleMap_jetTrunc_local]
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, (he h).symm⟩
  · rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, he h⟩

private lemma jetRescaleMap_comm_lsmul_local {X : Type*} [Fintype X] {R K : Type*}
    [CommRing R] [CommRing K] [Algebra R K] (d : ℕ) (u : X → K) (a : K) :
    ((jetRescaleMap_local d u).restrictScalars R).comp
        ((LinearMap.lsmul K (JetModuleCriterion.JetSpace X d K) a).restrictScalars R) =
      ((LinearMap.lsmul K (JetModuleCriterion.JetSpace X d K) a).restrictScalars R).comp
        ((jetRescaleMap_local d u).restrictScalars R) := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  change (α.1.prod fun x k ↦ u x ^ k) * (a * v α) = a * ((α.1.prod fun x k ↦ u x ^ k) * v α)
  ring

private lemma jetFrameLattice_congr_local {X : Type*} [Fintype X] {R : Type*} [CommRing R]
    {K : Type*} [CommRing K] [Algebra R K] (d : ℕ) {f₁ f₂ : MvPowerSeries X K} (hf : f₁ = f₂)
    {T₁ T₂ : X → MvPowerSeries X K} (hT : T₁ = T₂)
    (hT₁ : ∀ i, constantCoeff (T₁ i) = 0) (hT₂ : ∀ i, constantCoeff (T₂ i) = 0) :
    JetModuleCriterion.jetFrameLattice (R := R) d f₁ hT₁ =
      JetModuleCriterion.jetFrameLattice (R := R) d f₂ hT₂ := by
  subst hf; subst hT; rfl

private theorem thetaModel_rescaleAxes_hX_lin {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F) (hc_ne : ∀ τ : P.Φ s, c τ ≠ 0) :
    let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (((M.X i).map ι).rescale c)).det := by
  intro ι
  have hmat :
      (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (((M.X i).map ι).rescale c)) =
      ι.mapMatrix (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (M.X i)) *
        Matrix.diagonal c := by
    ext i j
    rw [Matrix.of_apply, coeff_single_one_rescale_local, coeff_map, Matrix.mul_diagonal,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, mul_comm]
  rw [hmat, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  exact (M.hX_lin.map ι).mul (isUnit_iff_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun τ _ ↦ hc_ne τ))

private theorem thetaModel_rescaleAxes_frame {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F) :
    (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F_K : MvPowerSeries (P.Φ s × n) F,
        F_K.map F.val.toRingHom =
          (M.a ^ Fintype.card n) • V.jetSeriesPi (fun τ ↦ F.val (c τ) * M.s_upper τ) V.vacElem) ∧
    (∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ratShift γ₂
        (M.a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ F) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ),
      IsAlgebraic ℚ (MvPowerSeries.coeff α
        ((M.a ^ Fintype.card n) • V.jetSeriesPi (fun τ ↦ F.val (c τ) * M.s_upper τ)
          (V.finHeisenbergOp x V.vacElem)))) := by
  let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
  have hcomp_C : F.val.toRingHom.comp ι = M.K.val.toRingHom := rfl
  refine ⟨fun {n} _ _ {ε} V _ ↦ ?_, fun γ₂ hγ₂ ↦ hKF (M.frame.2.1 γ₂ hγ₂),
    fun {n} _ _ {ε} V _ x α ↦ ?_⟩
  · obtain ⟨F_K, hF_K⟩ := M.frame.1 V
    refine ⟨(F_K.map ι).rescale (fun y : P.Φ s × n ↦ c y.1), ?_⟩
    rw [rescale_map_local, MvPowerSeries.map_map, hcomp_C, hF_K,
      Space.jetSeriesPi_mul_eq_rescale, smul_eq_C_mul, map_mul, rescale_C_local, ← smul_eq_C_mul]
    rfl
  · rw [Space.jetSeriesPi_mul_eq_rescale, smul_eq_C_mul,
      ← rescale_C_local (fun y : P.Φ s × n ↦ F.val (c y.1)),
      ← map_mul, coeff_rescale, ← smul_eq_C_mul]
    have halg_prod : IsAlgebraic ℚ (α.prod fun y k ↦ F.val (c y.1) ^ k) := by
      unfold Finsupp.prod
      refine Finset.prod_induction _ (fun z : ℂ ↦ IsAlgebraic ℚ z)
        (fun _ _ ha hb ↦ ha.mul hb) isAlgebraic_one fun y _ ↦ ?_
      have hy : IsAlgebraic ℚ (F.val (c y.1)) :=
        ((Algebra.IsIntegral.isIntegral (R := ℚ) (c y.1)).map
          (IsScalarTower.toAlgHom ℚ F ℂ)).isAlgebraic
      exact hy.pow (α y)
    exact halg_prod.mul (M.frame.2.2 V x α)

private theorem thetaModel_rescaleAxes_upper {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F) :
    let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {δ : 𝓞 P.F} {M_nat : ℕ}, M_nat ≠ 0 → δ * star δ = (M_nat : 𝓞 P.F) →
      ¬ p ∣ M_nat → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
      ∀ {x : n → 𝔸f (P.E s)},
        (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
          Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
            (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
        ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
          ((M.a ^ Fintype.card n • V.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
                (F.val (c τ) * M.s_upper τ))
              (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
            (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
              (((M.U.map ι).rescale c).map (ιₚ.comp F.val.toRingHom))) ^ M_nat) *
            (H.map (valRingCp p).subtype).subst
              (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
                ((((M.X y.1).map ι).rescale c).map (ιₚ.comp F.val.toRingHom))) := by
  intro ι n _ _ ε V _ p _ _ δ M_nat hM0 hδM hpM hpq hpd hdisc x hx
  have hcomp_Cp : (ιₚ.comp F.val.toRingHom).comp ι = ιₚ.comp M.K.val.toRingHom := rfl
  have hU_map : ((M.U.map ι).rescale c).map (ιₚ.comp F.val.toRingHom) =
      (M.U.map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (F.val (c τ))) := by
    rw [rescale_map_local, MvPowerSeries.map_map, hcomp_Cp]; rfl
  have hX_map (i : P.Φ s) : (((M.X i).map ι).rescale c).map (ιₚ.comp F.val.toRingHom) =
      ((M.X i).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (F.val (c τ))) := by
    rw [rescale_map_local, MvPowerSeries.map_map, hcomp_Cp]; rfl
  obtain ⟨H, hH⟩ := M.upper V hM0 hδM hpM hpq hpd hdisc hx
  refine ⟨H, ?_⟩
  let c_p : P.Φ s × n → ℂ_[p] := fun y ↦ ιₚ (F.val (c y.1))
  have hs_eq : (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
        (F.val (c τ) * M.s_upper τ)) =
      (fun τ ↦ F.val (c τ) * (Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
        M.s_upper τ)) := funext fun τ ↦ by ring
  rw [hs_eq, Space.jetSeriesPi_mul_eq_rescale, smul_eq_C_mul,
    ← rescale_C_local (fun y : P.Φ s × n ↦ F.val (c y.1)), ← map_mul,
    rescale_map_local, ← smul_eq_C_mul, hH, map_mul, map_prod]
  have hhs : HasSubst (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
      ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))) :=
    hasSubst_of_constantCoeff_zero fun y ↦ by
      rw [constantCoeff_rename, constantCoeff_map, M.hX₀ y.1, map_zero]
  rw [rescale_subst_local c_p hhs]
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun b _ ↦ by
      rw [map_pow, rename_rescale_fst_local b (fun τ ↦ ιₚ (F.val (c τ))), hU_map])
    (congrArg (fun T ↦ (H.map (valRingCp p).subtype).subst T) (funext fun y ↦ by
      rw [rename_rescale_fst_local y.2 (fun τ ↦ ιₚ (F.val (c τ))), hX_map y.1]))

private theorem thetaModel_rescaleAxes_level {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F) :
    let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
      (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ (𝔪 : Modulus (P.E s)),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
        ∀ (c_v : ℂ_[p]),
          (∀ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) → ‖ιₚ (F.val x)‖ ≤ ‖c_v‖) →
          (∃ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ∧ ‖ιₚ (F.val x)‖ = ‖c_v‖) →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let c_ratio : ℂ_[p] := c_v / ιₚ D_β
          let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
              ((((M.U.map ι).rescale c).map (ιₚ.comp F.val.toRingHom)) ^ (p₀ * p₁))
          let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
              ((((M.X y.1).map ι).rescale c).map (ιₚ.comp F.val.toRingHom))
          Submodule.span (valRingCp p)
            (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
              JetModuleCriterion.jetTrunc D
                (((M.a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (F.val (c τ) * M.s_upper τ))
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                      𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
          Submodule.map
            ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
              (c_ratio ^ 12)).restrictScalars (valRingCp p))
            (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
              (fun y ↦ by
                change MvPowerSeries.constantCoeff
                  (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                    ((((M.X y.1).map ι).rescale c).map (ιₚ.comp F.val.toRingHom))) = 0
                rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
                  constantCoeff_rescale_local, constantCoeff_map, M.hX₀, map_zero, map_zero])) := by
  intro ι p _ _ β p₀ p₁ hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle heq
  have hcomp_Cp : (ιₚ.comp F.val.toRingHom).comp ι = ιₚ.comp M.K.val.toRingHom := rfl
  have hU_map : ((M.U.map ι).rescale c).map (ιₚ.comp F.val.toRingHom) =
      (M.U.map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (F.val (c τ))) := by
    rw [rescale_map_local, MvPowerSeries.map_map, hcomp_Cp]; rfl
  have hX_map (i : P.Φ s) : (((M.X i).map ι).rescale c).map (ιₚ.comp F.val.toRingHom) =
      ((M.X i).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (F.val (c τ))) := by
    rw [rescale_map_local, MvPowerSeries.map_map, hcomp_Cp]; rfl
  have hcv : ‖c_v‖ = 1 := by
    have h1 : ‖ιₚ (F.val (1 : F))‖ ≤ ‖c_v‖ := hle 1 (by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩)
    rw [map_one, map_one, norm_one] at h1
    obtain ⟨x, hx, hxeq⟩ := heq
    rw [FractionalIdeal.mem_one_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    have h2 : ‖ιₚ (F.val (algebraMap (𝓞 F) F y))‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral
        ((RingOfIntegers.isIntegral_coe y).map (F.val.restrictScalars ℤ)) p
    exact le_antisymm (hxeq ▸ h2) h1
  have hle_K : ∀ x : M.K, x ∈ M.v → ‖ιₚ (M.K.val x)‖ ≤ ‖c_v‖ := by
    intro x hx
    rw [hv, FractionalIdeal.mem_one_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [hcv]
    exact New.norm_iota_le_one_of_isIntegral
      ((RingOfIntegers.isIntegral_coe y).map (M.K.val.restrictScalars ℤ)) p
  have heq_K : ∃ x : M.K, x ∈ M.v ∧ ‖ιₚ (M.K.val x)‖ = ‖c_v‖ :=
    ⟨1, by rw [hv, FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩,
      by rw [map_one, map_one, norm_one, hcv]⟩
  have hbase := M.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle_K heq_K
  let c_12 : P.Φ s × Fin 12 × Unit → ℂ_[p] := fun y ↦ ιₚ (F.val (c y.1))
  let L := jetRescaleMap_local D c_12
  have hmap_base := congrArg (Submodule.map (L.restrictScalars (valRingCp p))) hbase
  rw [Submodule.map_span, ← Set.range_comp] at hmap_base
  have hLHS_eq :
      (fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((M.a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (F.val (c τ) * M.s_upper τ))
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
      (L.restrictScalars (valRingCp p)) ∘ fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((M.a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
    funext y₀
    have hs_eq : (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (F.val (c τ) * M.s_upper τ)) =
        (fun τ ↦ F.val (c τ) * (Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)) :=
      funext fun τ ↦ by ring
    rw [Function.comp_apply, LinearMap.coe_restrictScalars, jetRescaleMap_jetTrunc_local,
      hs_eq, Space.jetSeriesPi_mul_eq_rescale, smul_eq_C_mul,
      ← rescale_C_local (fun y : P.Φ s × Fin 12 × Unit ↦ F.val (c y.1)), ← map_mul,
      rescale_map_local, ← smul_eq_C_mul]
  rw [hLHS_eq, hmap_base, ← Submodule.map_comp]
  rw [jetRescaleMap_comm_lsmul_local D c_12
      ((c_v / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))) ^ 12),
    Submodule.map_comp, ← jetFrameLattice_rescale_local]
  have hf_eq : (∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
        ((M.U.map (ιₚ.comp M.K.val.toRingHom)) ^ (p₀ * p₁))).rescale c_12 =
      ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
        ((((M.U.map ι).rescale c).map (ιₚ.comp F.val.toRingHom)) ^ (p₀ * p₁)) := by
    rw [map_prod (rescale c_12)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [rename_rescale_fst_local (b, ()) (fun τ ↦ ιₚ (F.val (c τ))), map_pow, hU_map]
  have hX_eq : (fun y : P.Φ s × Fin 12 × Unit ↦
        (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
          ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))).rescale c_12) =
      (fun y : P.Φ s × Fin 12 × Unit ↦
        MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
          ((((M.X y.1).map ι).rescale c).map (ιₚ.comp F.val.toRingHom))) := by
    funext y
    rw [rename_rescale_fst_local (y.2.1, ()) (fun τ ↦ ιₚ (F.val (c τ))), hX_map y.1]
  exact congrArg (Submodule.map _) (jetFrameLattice_congr_local D hf_eq hX_eq _ _)

private theorem thetaModel_rescaleAxes_split_unit {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F)
    (hc_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ τ : P.Φ s, ‖ιₚ (F.val (c τ))‖ = 1) :
    let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p →
      ‖ιₚ (F.val (MvPowerSeries.constantCoeff ((M.U.map ι).rescale c)))‖ = 1 ∧
      (∀ α : P.Φ s →₀ ℕ, α.degree < p →
        ‖ιₚ (F.val (MvPowerSeries.coeff α ((M.U.map ι).rescale c)))‖ ≤ 1) ∧
      (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
        ‖ιₚ (F.val (MvPowerSeries.coeff α (((M.X τ).map ι).rescale c)))‖ ≤ 1) ∧
      ‖ιₚ (F.val (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (((M.X τ).map ι).rescale c)).det)‖ = 1 := by
  intro ι p _ _ hspl
  have hsp := M.split_unit hspl
  have hc_p (τ : P.Φ s) : ‖ιₚ (F.val (c τ))‖ = 1 := hc_split p hspl τ
  have hprod_one (α : P.Φ s →₀ ℕ) :
      ‖ιₚ (F.val (α.prod fun τ k ↦ c τ ^ k))‖ = 1 := by
    rw [Finsupp.prod, map_prod, map_prod, norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [map_pow, map_pow, norm_pow, hc_p τ, one_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [constantCoeff_rescale_local, constantCoeff_map]
    exact hsp.1
  · intro α hα
    rw [coeff_rescale, coeff_map, map_mul, map_mul, norm_mul, hprod_one α, one_mul]
    exact hsp.2.1 α hα
  · intro i α hα
    rw [coeff_rescale, coeff_map, map_mul, map_mul, norm_mul, hprod_one α, one_mul]
    exact hsp.2.2.1 i α hα
  · have hmat :
        (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (((M.X i).map ι).rescale c)) =
        ι.mapMatrix (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (M.X i)) *
          Matrix.diagonal c := by
      ext i j
      rw [Matrix.of_apply, coeff_single_one_rescale_local, coeff_map, Matrix.mul_diagonal,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, mul_comm]
    rw [hmat, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal, map_mul, map_mul,
      norm_mul, map_prod, map_prod, norm_prod,
      Finset.prod_eq_one fun τ _ ↦ hc_p τ, mul_one]
    exact hsp.2.2.2

/-- **Axis-rescaling of any `ERH.ThetaModel P s` with `M.v = 1`:**
for ANY finite number field extension `F ≥ M.K` and ANY nonzero `c : P.Φ s → F` that is a `p`-adic
unit at every completely split prime `p` (`SplitsCompletely (P.E s) p`), rescales
`s_upper τ ↦ F.val (c τ) * M.s_upper τ`, `U ↦ (M.U.map ι).rescale c`, and
`X i ↦ ((M.X i).map ι).rescale c` while preserving `M.a`, `M.F_vac`, `v = 1`, and all five
predicates (`frame`, `upper`, `level`, `split_unit`, `torsion_readings`)! -/
def thetaModel_rescaleAxes {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (c : P.Φ s → F) (hc_ne : ∀ τ : P.Φ s, c τ ≠ 0)
    (hc_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ τ : P.Φ s, ‖ιₚ (F.val (c τ))‖ = 1) :
    ERH.ThetaModel P s :=
  let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
  { K := F
    a := M.a
    ha_ne := M.ha_ne
    s_upper := fun τ ↦ F.val (c τ) * M.s_upper τ
    hs_upper_ne := fun τ ↦ mul_ne_zero ((map_ne_zero F.val).2 (hc_ne τ)) (M.hs_upper_ne τ)
    v := 1
    hv_ne := one_ne_zero
    U := (M.U.map ι).rescale c
    hU₀ := by
      rw [constantCoeff_rescale_local, constantCoeff_map]
      exact (map_ne_zero ι).2 M.hU₀
    X := fun i ↦ ((M.X i).map ι).rescale c
    hX₀ := fun i ↦ by rw [constantCoeff_rescale_local, constantCoeff_map, M.hX₀ i, map_zero]
    hX_lin := thetaModel_rescaleAxes_hX_lin M F hKF c hc_ne
    frame := thetaModel_rescaleAxes_frame M F hKF c
    upper := thetaModel_rescaleAxes_upper M F hKF c
    level := thetaModel_rescaleAxes_level M hv F hKF c
    split_unit := thetaModel_rescaleAxes_split_unit M F hKF c hc_split
    torsion_readings := M.torsion_readings }

private theorem jointStageRealization_rescaleAxes_U_reads {P : Parameters k} {s : ℕ}
    (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : J.model.K ≤ F)
    (c : P.Φ s → F) (v : P.Φ s → ℂ) :
    let G := ERH.canonicalCMStageOver P s J.chartField J.le_chartField
    let ι : J.model.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    rename (fun _ : P.Φ s ↦ ()) (rescale v (((J.model.U.map ι).rescale c).map F.val.toRingHom)) =
      New.taylorAtZero (fun t : ℂ ↦
        G.chart.basis (fun y ↦ F.val (c y.1) * J.model.s_upper y.1 * (t * v y.1)) J.originChartIdx /
          G.chart.basis 0 J.originChartIdx) := by
  intro G ι
  rw [rescale_map_local, MvPowerSeries.map_map, rescale_rescale]
  have hcomp : F.val.toRingHom.comp ι = J.model.K.val.toRingHom := rfl
  rw [hcomp]
  refine (J.U_reads (fun τ ↦ F.val (c τ) * v τ)).trans ?_
  refine congrArg New.taylorAtZero (funext fun t ↦ ?_)
  have hpt : (fun y : P.Φ s × Unit ↦ J.model.s_upper y.1 * (t * (F.val (c y.1) * v y.1))) =
      (fun y : P.Φ s × Unit ↦ F.val (c y.1) * J.model.s_upper y.1 * (t * v y.1)) :=
    funext fun y ↦ by ring
  rw [hpt]

private theorem jointStageRealization_rescaleAxes_X_reads {P : Parameters k} {s : ℕ}
    (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : J.model.K ≤ F)
    (c : P.Φ s → F) (j : P.Φ s) (v : P.Φ s → ℂ) :
    let G := ERH.canonicalCMStageOver P s J.chartField J.le_chartField
    let ι : J.model.K →+* F := (IntermediateField.inclusion hKF).toRingHom
    rename (fun _ : P.Φ s ↦ ())
        (rescale v ((((J.model.X j).map ι).rescale c).map F.val.toRingHom)) =
      New.taylorAtZero (fun t : ℂ ↦
        PointFn.ofSection (J.originCoords j) _
          (G.chart.point (fun y ↦ F.val (c y.1) * J.model.s_upper y.1 * (t * v y.1))) -
        PointFn.ofSection (J.originCoords j) _ (G.chart.point 0)) := by
  intro G ι
  rw [rescale_map_local, MvPowerSeries.map_map, rescale_rescale]
  have hcomp : F.val.toRingHom.comp ι = J.model.K.val.toRingHom := rfl
  rw [hcomp]
  refine (J.X_reads j (fun τ ↦ F.val (c τ) * v τ)).trans ?_
  refine congrArg New.taylorAtZero (funext fun t ↦ ?_)
  have hpt : (fun y : P.Φ s × Unit ↦ J.model.s_upper y.1 * (t * (F.val (c y.1) * v y.1))) =
      (fun y : P.Φ s × Unit ↦ F.val (c y.1) * J.model.s_upper y.1 * (t * v y.1)) :=
    funext fun y ↦ by ring
  rw [hpt]

/-- **Axis-rescaling of any `ERH.JointStageRealization P s`:**
preserves the canonical stage `ERH.canonicalCMStage P s`, `chartField`, `originChartIdx`,
`originOpen`, `originCoords`, `v = 1`, `F_vac`, and `hvac` identically, while rescaling
`s_upper τ ↦ F.val (c τ) * J.model.s_upper τ`, `U ↦ (J.model.U.map ι).rescale c`, and
`X i ↦ ((J.model.X i).map ι).rescale c` over `F ≥ J.model.K`. -/
def jointStageRealization_rescaleAxes {P : Parameters k} {s : ℕ}
    (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : J.model.K ≤ F)
    (c : P.Φ s → F) (hc_ne : ∀ τ : P.Φ s, c τ ≠ 0)
    (hc_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ τ : P.Φ s, ‖ιₚ (F.val (c τ))‖ = 1) :
    ERH.JointStageRealization P s where
  chartField := J.chartField
  chartField_nf := J.chartField_nf
  le_chartField := J.le_chartField
  model := thetaModel_rescaleAxes J.model J.v_eq_one F hKF c hc_ne hc_split
  chartField_le_modelK := J.chartField_le_modelK.trans hKF
  v_eq_one := rfl
  hvac := J.hvac
  originChartIdx := J.originChartIdx
  originOpen := J.originOpen
  originOpen_isAffine := J.originOpen_isAffine
  originOpen_le_line := J.originOpen_le_line
  originCoords := J.originCoords
  originCoords_isEtale := J.originCoords_isEtale
  origin_landsIn := J.origin_landsIn
  U_reads := jointStageRealization_rescaleAxes_U_reads J F hKF c
  X_reads := jointStageRealization_rescaleAxes_X_reads J F hKF c

/-- **Unconditional axis-primitive rescaling data for ANY `ERH.JointStageRealization P s`:**
produces a finite number field extension `F ≥ J.model.K` and nonzero axis scaling `c : P.Φ s → F`
making every linear-part column of `J.model.X` integral and 1D-primitive at EVERY prime `p` and
every `PadicPlace p`, and automatically a `p`-adic unit `‖ιₚ (F.val (c τ))‖ = 1` at every prime
where column `τ` of `J.model.X` is already integral and primitive (in particular, at every
completely split prime `SplitsCompletely (P.E s) p`). -/
theorem exists_primitiveAxes_rescaling
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : J.model.K ≤ F) (c : P.Φ s → F),
      (∀ τ : P.Φ s, c τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (F.val (c τ) * J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s,
          ‖ιₚ (F.val (c τ) * J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        (∀ i : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) →
        (∃ i : P.Φ s, ‖ιₚ (J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) →
        ‖ιₚ (F.val (c τ))‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ∀ τ : P.Φ s, ‖ιₚ (F.val (c τ))‖ = 1) := by
  let L_X : Matrix (P.Φ s) (P.Φ s) J.model.K :=
    Matrix.of fun i τ ↦ coeff (Finsupp.single τ 1) (J.model.X i)
  have hcol_ne (τ : P.Φ s) : ∃ i₀ : P.Φ s, L_X i₀ τ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hdet0 : L_X.det = 0 := Matrix.det_eq_zero_of_column_eq_zero τ (fun i ↦ h0 i)
    exact J.model.hX_lin.ne_zero hdet0
  have hcol_gen (τ : P.Φ s) :
      ∃ (L_τ : IntermediateField ℚ ℂ) (_ : NumberField L_τ) (γ : L_τ),
        γ ≠ 0 ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i : P.Φ s),
          ‖ιₚ (L_τ.val γ * J.model.K.val (L_X i τ))‖ ≤ 1) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
          ∃ i : P.Φ s, ‖ιₚ (L_τ.val γ * J.model.K.val (L_X i τ))‖ = 1) := by
    obtain ⟨i₀, hi₀⟩ := hcol_ne τ
    let u₀ : J.model.K := L_X i₀ τ
    have hu₀_C : J.model.K.val u₀ ≠ 0 := (map_ne_zero J.model.K.val).2 hi₀
    let U_τ : Finset ℂ := Finset.univ.image fun i : P.Φ s ↦ J.model.K.val (L_X i τ) / J.model.K.val u₀
    have h1_mem : (1 : ℂ) ∈ U_τ := Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, div_self hu₀_C⟩
    have hU_alg : ∀ u ∈ U_τ, IsAlgebraic ℚ u := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      have hx : IsAlgebraic ℚ (J.model.K.val (L_X i τ / u₀)) :=
        ((Algebra.IsIntegral.isIntegral (R := ℚ) (L_X i τ / u₀)).map
          (IsScalarTower.toAlgHom ℚ J.model.K ℂ)).isAlgebraic
      simpa only [map_div₀] using hx
    obtain ⟨L₀, hNF₀, β, hβ_ne, hβ_le, ⟨f, hf_le, hβ_sum⟩, -⟩ :=
      New.exists_principal_fractionalIdeal_gen_of_finset U_τ h1_mem hU_alg
    let L_τ : IntermediateField ℚ ℂ := J.model.K ⊔ L₀
    have hNF_τ : NumberField L_τ :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup J.model.K L₀ }
    let γ : L_τ :=
      (IntermediateField.inclusion le_sup_left u₀ * IntermediateField.inclusion le_sup_right β)⁻¹
    have hβ_C : L₀.val β ≠ 0 := (map_ne_zero L₀.val).2 hβ_ne
    have hγ_val : L_τ.val γ = (J.model.K.val u₀ * L₀.val β)⁻¹ := by
      dsimp only [γ]
      rw [map_inv₀, map_mul]
      rfl
    have hγ_ne : γ ≠ 0 := inv_ne_zero (mul_ne_zero
      ((map_ne_zero _).2 hi₀) ((map_ne_zero _).2 hβ_ne))
    have hprod_eq (i : P.Φ s) :
        L_τ.val γ * J.model.K.val (L_X i τ) =
          (J.model.K.val (L_X i τ) / J.model.K.val u₀) / L₀.val β := by
      rw [hγ_val]
      field_simp [hu₀_C, hβ_C]
    have hle_all (p : ℕ) [Fact p.Prime] [PadicPlace p] (i : P.Φ s) :
        ‖ιₚ (L_τ.val γ * J.model.K.val (L_X i τ))‖ ≤ 1 := by
      rw [hprod_eq i]
      exact hβ_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) p
    refine ⟨L_τ, hNF_τ, γ, hγ_ne, hle_all, fun p _ _ ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hlt_u (u : ℂ) (hu : u ∈ U_τ) : ‖ιₚ (u / L₀.val β)‖ < 1 := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      rw [← hprod_eq i]
      exact lt_of_le_of_ne (hle_all p i) (hno i)
    have h1_sum : (1 : ℂ) = ∑ u ∈ U_τ, f u * (u / L₀.val β) := by
      have hβ_sum' : L₀.val β = ∑ u ∈ U_τ, f u * u := hβ_sum
      calc (1 : ℂ) = L₀.val β / L₀.val β := (div_self hβ_C).symm
        _ = (∑ u ∈ U_τ, f u * u) / L₀.val β := by rw [hβ_sum']
        _ = ∑ u ∈ U_τ, f u * (u / L₀.val β) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun u _ ↦ mul_div_assoc _ _ _
    have hterm_lt (u : ℂ) (hu : u ∈ U_τ) : ‖ιₚ (f u * (u / L₀.val β))‖ < 1 := by
      rw [map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hf_le u hu p)) (hlt_u u hu)
    let S_im : Finset ℝ := U_τ.image fun u ↦ ‖ιₚ (f u * (u / L₀.val β))‖
    have h1_im : ‖ιₚ (f 1 * (1 / L₀.val β))‖ ∈ S_im := Finset.mem_image_of_mem _ h1_mem
    let M_max : ℝ := S_im.max' ⟨_, h1_im⟩
    have hM_nn : 0 ≤ M_max := le_trans (norm_nonneg _) (Finset.le_max' S_im _ h1_im)
    have hM_lt : M_max < 1 := by
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.1 (Finset.max'_mem S_im ⟨_, h1_im⟩)
      change S_im.max' ⟨_, h1_im⟩ < 1
      rw [← hEq]
      exact hterm_lt u hu
    have hsum_lt : ‖ιₚ (1 : ℂ)‖ < 1 := by
      rw [h1_sum, map_sum]
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := M_max) hM_nn
          (fun u hu ↦ Finset.le_max' S_im _ (Finset.mem_image_of_mem _ hu))) hM_lt
    simp at hsum_lt
  choose L_τ hNF_τ γ hγ_ne hγ_le hγ_prim using hcol_gen
  let F : IntermediateField ℚ ℂ :=
    J.model.K ⊔ Finset.univ.sup L_τ
  have hNF_F : NumberField F := by
    have hbot : FiniteDimensional ℚ ↥(⊥ : IntermediateField ℚ ℂ) :=
      (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv.finiteDimensional
    have hfin_sup : ∀ s_fin : Finset (P.Φ s), FiniteDimensional ℚ ↥(s_fin.sup L_τ) := by
      intro s_fin
      induction s_fin using Finset.induction_on with
      | empty => exact Finset.sup_empty (f := L_τ) ▸ hbot
      | insert a s_fin _ ih =>
        rw [Finset.sup_insert]
        exact IntermediateField.finiteDimensional_sup (L_τ a) (s_fin.sup L_τ)
    have : FiniteDimensional ℚ ↥(Finset.univ.sup L_τ) := hfin_sup Finset.univ
    exact { to_finiteDimensional := IntermediateField.finiteDimensional_sup J.model.K _ }
  have hKF : J.model.K ≤ F := le_sup_left
  have hL_le (τ : P.Φ s) : L_τ τ ≤ F :=
    le_trans (Finset.le_sup (f := L_τ) (Finset.mem_univ τ)) le_sup_right
  let c : P.Φ s → F := fun τ ↦ IntermediateField.inclusion (hL_le τ) (γ τ)
  have hc_val (τ : P.Φ s) : F.val (c τ) = (L_τ τ).val (γ τ) := rfl
  have hc_ne (τ : P.Φ s) : c τ ≠ 0 := (map_ne_zero _).2 (hγ_ne τ)
  have hc_unit_of_prim (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s)
      (h_int : ∀ i : P.Φ s, ‖ιₚ (J.model.K.val (L_X i τ))‖ ≤ 1)
      (h_prim : ∃ i : P.Φ s, ‖ιₚ (J.model.K.val (L_X i τ))‖ = 1) :
      ‖ιₚ (F.val (c τ))‖ = 1 := by
    obtain ⟨i₁, hi₁⟩ := h_prim
    have hle1 : ‖ιₚ (F.val (c τ))‖ ≤ 1 := by
      have h1 := hγ_le τ p i₁
      rw [← hc_val τ, map_mul, norm_mul] at h1
      rwa [hi₁, mul_one] at h1
    obtain ⟨i₂, hi₂⟩ := hγ_prim τ p
    have hge1 : 1 ≤ ‖ιₚ (F.val (c τ))‖ := by
      rw [← hc_val τ, map_mul, norm_mul] at hi₂
      calc (1 : ℝ) = ‖ιₚ (F.val (c τ))‖ * ‖ιₚ (J.model.K.val (L_X i₂ τ))‖ := hi₂.symm
        _ ≤ ‖ιₚ (F.val (c τ))‖ * 1 :=
            mul_le_mul_of_nonneg_left (h_int i₂) (norm_nonneg _)
        _ = ‖ιₚ (F.val (c τ))‖ := mul_one _
    exact le_antisymm hle1 hge1
  have hc_split (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (hspl : SplitsCompletely (P.E s) p)
      (τ : P.Φ s) : ‖ιₚ (F.val (c τ))‖ = 1 := by
    have hsp := J.split_unit hspl
    have h_int_sp (i j : P.Φ s) : ‖ιₚ (J.model.K.val (L_X i j))‖ ≤ 1 := by
      have hdeg : (Finsupp.single j 1).degree < p := by
        simpa [Finsupp.degree_single] using hp.out.one_lt
      exact hsp.2.2.1 i (Finsupp.single j 1) hdeg
    let φ : J.model.K →+* ℂ_[p] := ιₚ.comp J.model.K.val.toRingHom
    let A : Matrix (P.Φ s) (P.Φ s) ℂ_[p] := Matrix.of fun i j ↦ φ (L_X i j)
    have hdet : ‖A.det‖ = 1 := by
      have hmap : A = φ.mapMatrix L_X := rfl
      rw [hmap, ← RingHom.map_det]
      exact hsp.2.2.2
    exact hc_unit_of_prim p τ (fun i ↦ h_int_sp i τ)
      (exists_norm_col_eq_one_of_norm_entries_le_one_and_norm_det_eq_one A h_int_sp hdet τ)
  exact ⟨F, hNF_F, hKF, c, hc_ne, fun p _ _ i τ ↦ hc_val τ ▸ hγ_le τ p i,
    fun p _ _ τ ↦ by obtain ⟨i, hi⟩ := hγ_prim τ p; exact ⟨i, hc_val τ ▸ hi⟩,
    hc_unit_of_prim, hc_split⟩

/-- **Field-extension invariance of `h_eig` (`HasPrimitiveJointAxesAt`) on the SAME scale `s_upper`
under `JointStageRealization.extendField` (`EF-PLAN-002 · ONE SCALE`):**
for ANY `J : ERH.JointStageRealization P s` and ANY finite extension `F ≥ J.model.K`, marked-axis
primitivity holds on `(J.extendField F hKF).modelStage` if and only if it holds on `J.modelStage`
(zero rescaling of `s_upper`, `U`, or `X`). -/
theorem h_eig_extendField_iff
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : J.model.K ≤ F) :
    (let J' := J.extendField F hKF
     let R' := canonicalScaledReciprocity (TM := J'.model) J'.modelStage
       J'.modelStage_powers J'.hvac_modelStage
     letI : NumberField R'.field := R'.numberField
     ∀ (τ : P.Φ s) (y : R'.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J'.model) J'.modelStage
           J'.modelStage_powers J'.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R'.field) R'.field).range) ↔
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) := by
  rw [h_eig_modelStage_iff_padic_primitive_X_columns (J.extendField F hKF),
    h_eig_modelStage_iff_padic_primitive_X_columns J]
  have hval (i τ : P.Φ s) :
      (J.extendField F hKF).model.K.val
          (coeff (Finsupp.single τ 1) ((J.extendField F hKF).model.X i)) =
        J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) := by
    change F.val (coeff (Finsupp.single τ 1) ((J.model.X i).map _)) = _
    rw [coeff_map]
    rfl
  simp only [hval]

/-- **ONE-SCALE `M-JOINT` (`carbon-24`) exact `↔` criterion on `JointStageRealization.ofFactory`:**
for ANY `C : ERH.JointStageChartData P s`, `T : ERH.JointStageTangentData P s C`, and
`L : ERH.JointStageSplitLevelData P s C`, the ONE constructed realization
`R := ERH.JointStageRealization.ofFactory C T L` satisfies marked-axis primitivity
(`HasPrimitiveJointAxesAt R`, ZERO post-hoc rescaling!) **IF AND ONLY IF** `C.X₀` has all-prime
`p`-adically integral and 1D-primitive linear-part columns over `C.chartField`! -/
theorem h_eig_ofFactory_iff_padic_primitive_X₀
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C) :
    let J := ERH.JointStageRealization.ofFactory C T L
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (∀ i τ : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1)) := by
  let J := ERH.JointStageRealization.ofFactory C T L
  have hX_eq (i τ : P.Φ s) :
      J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) =
        C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) := by
    have hmap := (ERH.JointStageRealization.exists_ofFactory C T L).choose_spec.2.2.2.2 i
    have hc := congrArg (coeff (Finsupp.single τ 1)) hmap
    rw [coeff_map, coeff_map] at hc
    exact hc
  simpa only [hX_eq] using h_eig_modelStage_iff_padic_primitive_X_columns J

/-- **ONE-SCALE `M-JOINT` (`carbon-24`) non-split `↔` criterion on `JointStageRealization.ofFactory`:**
because `L.split_unit` discharges every completely split prime automatically, the ONE constructed
realization `R := ERH.JointStageRealization.ofFactory C T L` satisfies `HasPrimitiveJointAxesAt R`
(ZERO post-hoc rescaling!) **IF AND ONLY IF** `C.X₀` has non-split `p`-adically integral and
1D-primitive linear-part columns over `C.chartField`! -/
theorem h_eig_ofFactory_iff_nonSplit_padic_primitive_X₀
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C) :
    let J := ERH.JointStageRealization.ofFactory C T L
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      (∀ i τ : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1)) := by
  let J := ERH.JointStageRealization.ofFactory C T L
  have hX_eq (i τ : P.Φ s) :
      J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) =
        C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) := by
    have hmap := (ERH.JointStageRealization.exists_ofFactory C T L).choose_spec.2.2.2.2 i
    have hc := congrArg (coeff (Finsupp.single τ 1)) hmap
    rw [coeff_map, coeff_map] at hc
    exact hc
  simpa only [hX_eq] using h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns J

/-- **Existence lemma (NOT an endpoint route — `EF-PLAN-002 · ONE SCALE`):**
for any `J : ERH.JointStageRealization P s`, there exists a rescaled `J'` over a finite extension
`J.model.K ≤ J'.model.K` with `J'.chartField = J.chartField`, `J'.model.F_vac = J.model.F_vac`,
and marked-axis primitivity on `J'.modelStage`. Because `J'` rescales `s_upper`, `U`, and `X`,
endpoint assembly should instead pick the primitive scale once at construction (cf.
`h_eig_ofFactory_iff_nonSplit_padic_primitive_X₀`). -/
theorem exists_primitiveAxes_jointStageRealization
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    ∃ J' : ERH.JointStageRealization P s,
      J'.chartField = J.chartField ∧
      J.model.K ≤ J'.model.K ∧
      J'.model.F_vac = J.model.F_vac ∧
      (let R := canonicalScaledReciprocity (TM := J'.model) J'.modelStage
          J'.modelStage_powers J'.hvac_modelStage
       letI : NumberField R.field := R.numberField
       ∀ (τ : P.Φ s) (y : R.field),
         Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J'.model) J'.modelStage
             J'.modelStage_powers J'.hvac_modelStage ↔
           y ∈ (algebraMap (𝓞 R.field) R.field).range) := by
  obtain ⟨F, hNF, hKF, c, hc_ne, hc_le, hc_prim, -, hc_split⟩ := exists_primitiveAxes_rescaling J
  let J' : ERH.JointStageRealization P s :=
    jointStageRealization_rescaleAxes J F hKF c hc_ne hc_split
  refine ⟨J', rfl, hKF, rfl, ?_⟩
  refine h_eig_modelStage_of_jointStageRealization_padic_primitive_X_columns J'
    (fun p _ _ i τ ↦ ?_) (fun p _ _ τ ↦ ?_)
  · have hcoeff : J'.model.K.val (coeff (Finsupp.single τ 1) (J'.model.X i)) =
        F.val (c τ) * J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) := by
      change F.val (coeff (Finsupp.single τ 1) (((J.model.X i).map _).rescale c)) = _
      rw [coeff_single_one_rescale_local, coeff_map, map_mul]
      rfl
    rw [hcoeff]
    exact hc_le p i τ
  · obtain ⟨i, hi⟩ := hc_prim p τ
    refine ⟨i, ?_⟩
    have hcoeff : J'.model.K.val (coeff (Finsupp.single τ 1) (J'.model.X i)) =
        F.val (c τ) * J.model.K.val (coeff (Finsupp.single τ 1) (J.model.X i)) := by
      change F.val (coeff (Finsupp.single τ 1) (((J.model.X i).map _).rescale c)) = _
      rw [coeff_single_one_rescale_local, coeff_map, map_mul]
      rfl
    rw [hcoeff]
    exact hi

end UnconditionalPrimitiveAxesRescaling

section OneScaleHasPrimitiveMarkedAxesBridge

/-! ## `EF-PLAN-002 · ONE SCALE`: Exact `ERH.HasPrimitiveMarkedAxes` ↔ `HasPrimitiveJointAxesAt` Bridge -/

private theorem exists_canonicalCMStageOver_factorThrough_local
    (P : Parameters k) (s : ℕ)
    {K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₁] [NumberField K₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ K₁) (hK : K₁ ≤ K₂) :
    let G₁ := ERH.canonicalCMStageOver P s K₁ h₁
    let G₂ := ERH.canonicalCMStageOver P s K₂ (h₁.trans hK)
    letI := G₁.action
    letI := G₂.action
    letI := (IntermediateField.inclusion hK).toAlgebra
    ∃ π : (Over.map (New.Arakelov.intBase K₁ K₂)).obj G₂.principal.group ⟶ G₁.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase K₁ K₂) π ∧
      ∀ z : P.Φ s × Unit → ℂ, G₂.chart.point z ≫ π.left = G₁.chart.point z := by
  intro G₁ G₂
  let := (ERH.canonicalCMStage P s).action
  let := G₁.action
  let := G₂.action
  let : Algebra K₁ K₂ := (IntermediateField.inclusion hK).toAlgebra
  obtain ⟨π₁, _, hπ₁, -, hpt₁, -⟩ := ERH.canonicalCMStageOver_chartFrame P s K₁ h₁
  obtain ⟨π₂, _, hπ₂, -, hpt₂, -⟩ := ERH.canonicalCMStageOver_chartFrame P s K₂ (h₁.trans hK)
  have hbase : New.Arakelov.intBase K₁ K₂ ≫ specMap (ringOfIntegersIncl h₁) =
      specMap (ringOfIntegersIncl (h₁.trans hK)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  obtain ⟨π, hπ_bc, hπ_comp⟩ := IsGroupBaseChange.exists_factorThrough hπ₁ hπ₂ hbase
  refine ⟨π, hπ_bc, fun z ↦ ?_⟩
  let pt₁ : Spec (of ℂ) ⟶ G₁.principal.group.left := G₁.chart.point z
  let pt₂ : Spec (of ℂ) ⟶ G₂.principal.group.left := G₂.chart.point z
  have h1 : (pt₂ ≫ π.left) ≫ π₁.left = pt₁ ≫ π₁.left :=
    (Category.assoc pt₂ π.left π₁.left).trans
      ((congrArg (pt₂ ≫ ·) hπ_comp).trans ((hpt₂ z).trans (hpt₁ z).symm))
  have h2 : (pt₂ ≫ π.left) ≫ G₁.principal.group.hom = pt₁ ≫ G₁.principal.group.hom := by
    have hw₁ : pt₁ ≫ G₁.principal.group.hom =
        CubicalFibreModel.complexBase K₁.val.toRingHom := Over.w (G₁.chart.expMap z)
    have hw₂ : pt₂ ≫ G₂.principal.group.hom =
        CubicalFibreModel.complexBase K₂.val.toRingHom := Over.w (G₂.chart.expMap z)
    have hwπ : π.left ≫ G₁.principal.group.hom =
        G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂ := Over.w π
    calc (pt₂ ≫ π.left) ≫ G₁.principal.group.hom
        = pt₂ ≫ (π.left ≫ G₁.principal.group.hom) := Category.assoc _ _ _
      _ = pt₂ ≫ (G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂) := by rw [hwπ]
      _ = (pt₂ ≫ G₂.principal.group.hom) ≫ New.Arakelov.intBase K₁ K₂ :=
          (Category.assoc _ _ _).symm
      _ = CubicalFibreModel.complexBase K₂.val.toRingHom ≫ New.Arakelov.intBase K₁ K₂ := by
          rw [hw₂]
      _ = CubicalFibreModel.complexBase K₁.val.toRingHom := by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp]
          congr 1
      _ = pt₁ ≫ G₁.principal.group.hom := hw₁.symm
  exact hπ₁.isPullback.hom_ext h1 h2

private lemma ne_zero_of_hasPrimitiveMarkedAxes_local
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K} {s_upper : P.Φ s → ℂ}
    (hprim : ERH.HasPrimitiveMarkedAxes G s_upper) (τ : P.Φ s) :
    s_upper τ ≠ 0 := by
  obtain ⟨U, w, m, -, hdual, -⟩ := hprim
  intro h0
  have hzero : (fun p : P.Φ s × Unit ↦ s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1) = 0 := by
    ext ⟨j, ⟨⟩⟩
    by_cases hj : j = τ
    · subst hj; simp [h0]
    · simp [Pi.single_eq_of_ne hj]
  have h1 := congrFun (hdual (Pi.single τ 1)) τ
  rw [hzero] at h1
  change fderiv ℂ (fun v ↦ PointFn.ofSection (w τ) (of ℂ) (G.chart.expMap v).left) 0 0 =
      (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) τ at h1
  rw [ContinuousLinearMap.map_zero, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- **ONE-SCALE forward bridge (`ERH.HasPrimitiveMarkedAxes` → `canonicalMarkedAxisLattice` `h_eig`):**
for ANY `(TM, G, powers, hvac)`, `ERH.HasPrimitiveMarkedAxes G TM.s_upper` directly implies
marked-axis primitivity `h_eig` on `canonicalMarkedAxisLattice G powers hvac` (ZERO rescaling). -/
theorem h_eig_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac)
    (hprim : ERH.HasPrimitiveMarkedAxes G TM.s_upper) :
    let R := canonicalScaledReciprocity (TM := TM) G powers hvac
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM) G powers hvac ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  obtain ⟨U, w, m, hw, hdual, heig⟩ := hprim
  exact h_eig_canonicalMarkedAxisLattice_of_dualChart G powers hvac hw hdual heig

/-- **ONE-SCALE `M1` forward bridge (`ERH.HasPrimitiveMarkedAxes J.modelStage J.model.s_upper` →
`HasPrimitiveJointAxesAt J`):** discharges `h_conj_axes` directly on the ONE realization `J`! -/
theorem h_eig_modelStage_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes J.modelStage J.model.s_upper) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
      J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
          J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range :=
  h_eig_of_hasPrimitiveMarkedAxes J.modelStage J.modelStage_powers J.hvac_modelStage hprim

/-- **ONE-SCALE `M1` chart-stage forward bridge (`ERH.HasPrimitiveMarkedAxes J.chartStage J.model.s_upper`
→ `HasPrimitiveJointAxesAt J`):** transports `HasPrimitiveMarkedAxes` from `J.chartStage` to
`J.modelStage` via `of_canonicalCMStageOver_le` and discharges `h_conj_axes` on `J` (ZERO rescaling)! -/
theorem h_eig_modelStage_of_chartStage_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes J.chartStage J.model.s_upper) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
      J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
          J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range :=
  h_eig_modelStage_of_hasPrimitiveMarkedAxes J
    (hprim.of_canonicalCMStageOver_le J.le_chartField J.chartField_le_modelK)

/-- **ONE-SCALE `M-JOINT` factory discharge (`ERH.HasPrimitiveMarkedAxes C.stage C.s_upper` →
`HasPrimitiveJointAxesAt (ERH.JointStageRealization.ofFactory C T L)`):**
for ANY `C : ERH.JointStageChartData P s` built at a primitive scale (`ERH.HasPrimitiveMarkedAxes
C.stage C.s_upper`), ANY `T : ERH.JointStageTangentData P s C` (e.g.
`ERH.JointStageTangentData.of_hasPrimitiveMarkedAxes C hprim`), and ANY
`L : ERH.JointStageSplitLevelData P s C`, the ONE constructed realization
`R := ERH.JointStageRealization.ofFactory C T L` satisfies `HasPrimitiveJointAxesAt R` directly by
construction (ZERO post-hoc rescaling)! -/
theorem h_eig_ofFactory_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C) :
    let J := ERH.JointStageRealization.ofFactory C T L
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
      J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
          J.modelStage_powers J.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
  let J := ERH.JointStageRealization.ofFactory C T L
  have hCF : J.chartField = C.chartField := ERH.JointStageRealization.ofFactory_chartField C T L
  have hs : J.model.s_upper = C.s_upper := ERH.JointStageRealization.ofFactory_s_upper C T L
  have hprim_J : ERH.HasPrimitiveMarkedAxes J.chartStage J.model.s_upper := by
    rw [hs]
    exact hprim.of_canonicalCMStageOver_le C.le_chartField (le_of_eq hCF.symm)
  exact h_eig_modelStage_of_chartStage_hasPrimitiveMarkedAxes J hprim_J

/-- **Constructive converse (dual Lie chart over `R.field` realizing `canonicalMarkedAxisLattice`):**
for ANY `(TM, G, powers, hvac)` with `R := canonicalScaledReciprocity G powers hvac`, and ANY
base-changed stage `G_F` over `R.field` with CM-linear base-change projection `π : G_F → G`
preserving `chart.point`, constructs an explicit algebraic Lie chart `(V', w', m', hw')` on `G_F`
over `genericBase R.field` that is dual to `TM.s_upper` and whose `lieLattice` equals
`canonicalMarkedAxisLattice G powers hvac` identically. -/
theorem exists_dual_isLieChart_of_scaledReciprocity
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac)
    (G_F : let R := canonicalScaledReciprocity (TM := TM) G powers hvac
      letI : NumberField R.field := R.numberField
      MarkedPrincipalCMStage P s R.field)
    (π : let R := canonicalScaledReciprocity (TM := TM) G powers hvac
      letI : NumberField R.field := R.numberField
      letI : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
      (Over.map (New.Arakelov.intBase TM.K R.field)).obj G_F.principal.group ⟶ G.principal.group)
    (hπ : let R := canonicalScaledReciprocity (TM := TM) G powers hvac
      letI : NumberField R.field := R.numberField
      letI : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
      letI := G.action; letI := G_F.action
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase TM.K R.field) π)
    (hpt : ∀ z : P.Φ s × Unit → ℂ, G_F.chart.point z ≫ π.left = G.chart.point z) :
    let R := canonicalScaledReciprocity (TM := TM) G powers hvac
    letI : NumberField R.field := R.numberField
    letI := G_F.action
    ∃ (V' : G_F.principal.group.left.Opens)
      (w' : P.Φ s → Γ(G_F.principal.group.left, V'))
      (m' : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of R.field)),
      IsLieChart G_F.principal.group (New.Arakelov.genericBase R.field) V' w' m' ∧
      (∀ x : P.Φ s → ℂ, G_F.chart.coordinateDeriv w' (fun p ↦ TM.s_upper p.1 * x p.1) = x) ∧
      New.Arakelov.lieLattice G_F.principal.group w' =
        canonicalMarkedAxisLattice (TM := TM) G powers hvac := by
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  let : NumberField R.field := R.numberField
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let := G.action
  let := G_F.action
  let U := canonicalChartOpen G powers
  let w := canonicalChartCoords G powers
  let m := canonicalChartMatrices G powers
  have hw := canonicalChart_isLieChart G powers
  let U_F : G_F.principal.group.left.Opens := π.left ⁻¹ᵁ U
  let w_F : P.Φ s → Γ(G_F.principal.group.left, U_F) := New.pullChart π w
  let m_F : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of R.field) :=
    fun r ↦ (m r).map (ofHom (algebraMap TM.K R.field))
  have hw_F : IsLieChart G_F.principal.group (New.Arakelov.genericBase R.field) U_F w_F m_F :=
    New.Arakelov.isLieChart_pullChart hπ hw
  have hlat_F : New.Arakelov.lieLattice G_F.principal.group w_F =
      New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice G.principal.group w) :=
    New.Arakelov.lieLattice_baseChange hπ powers.relativeDimension hw
  have hder_F (v : P.Φ s × Unit → ℂ) :
      G_F.chart.coordinateDeriv w_F v = G.chart.coordinateDeriv w v := by
    funext i
    have hfun : (fun u : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (w_F i) (of ℂ) (G_F.chart.expMap u).left) =
        fun u ↦ PointFn.ofSection (w i) (of ℂ) (G.chart.expMap u).left := by
      funext u
      exact (New.ofSection_pull (p := π) (w i) (of ℂ) (G_F.chart.point u)).trans
        (congrArg (PointFn.ofSection (w i) (of ℂ)) (hpt u))
    change fderiv ℂ (fun u ↦ PointFn.ofSection (w_F i) (of ℂ) (G_F.chart.expMap u).left) 0 v = _
    rw [hfun]
    rfl
  let W : Matrix (P.Φ s) (P.Φ s) R.field := R.matrix⁻¹.val
  let U_mat : Matrix (P.Φ s) (P.Φ s) R.field := R.matrix.val
  have hWU : W * U_mat = 1 := by simp [W, U_mat]
  have hUW : U_mat * W = 1 := by simp [W, U_mat]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 R.field))
    (Sum.elim (fun q : P.Φ s × P.Φ s ↦ W q.1 q.2) (fun q : P.Φ s × P.Φ s ↦ U_mat q.1 q.2))
  let d : 𝓞 R.field := b
  have hd0 : algebraMap (𝓞 R.field) R.field d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 R.field) R.field)).2
      (nonZeroDivisors.ne_zero b.2)
  choose a ha using fun (i j : P.Φ s) ↦ hb (Sum.inl (i, j))
  choose a' ha' using fun (j i : P.Φ s) ↦ hb (Sum.inr (j, i))
  have haW (i j : P.Φ s) :
      algebraMap (𝓞 R.field) R.field (a i j) = algebraMap (𝓞 R.field) R.field d * W i j := by
    rw [ha i j, Algebra.smul_def]; rfl
  have haU (j i : P.Φ s) :
      algebraMap (𝓞 R.field) R.field (a' j i) = algebraMap (𝓞 R.field) R.field d * U_mat j i := by
    rw [ha' j i, Algebra.smul_def]; rfl
  have hprod (A B : Matrix (P.Φ s) (P.Φ s) R.field) (hAB : A * B = 1)
      (p q : P.Φ s → P.Φ s → 𝓞 R.field)
      (hp : ∀ i j, algebraMap (𝓞 R.field) R.field (p i j) =
        algebraMap (𝓞 R.field) R.field d * A i j)
      (hq : ∀ i j, algebraMap (𝓞 R.field) R.field (q i j) =
        algebraMap (𝓞 R.field) R.field d * B i j) (i i' : P.Φ s) :
      ∑ j, p i j * q j i' = if i = i' then d * d else 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 R.field) R.field
    have h3 := congrFun (congrFun hAB i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [map_sum]
    simp only [map_mul, hp, hq]
    have h4 : ∑ j, algebraMap (𝓞 R.field) R.field d * A i j *
          (algebraMap (𝓞 R.field) R.field d * B j i') =
        algebraMap (𝓞 R.field) R.field d * algebraMap (𝓞 R.field) R.field d *
          ∑ j, A i j * B j i' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h4, h3]
    by_cases h : i = i'
    · subst h; simp
    · simp [h]
  obtain ⟨V', hV, ww, ww', hc, hland, hval, hp1, hp2⟩ := New.exists_matrix_sections
    (A := G_F.principal.group) U_F a a' d
    (hprod W U_mat hWU a a' haW haU) (hprod U_mat W hUW a' a haU haW)
  have h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of R.field ⟶ C⦄ ⦃t' : Spec C ⟶ Spec (of (𝓞 R.field))⦄,
      Spec.map φ ≫ New.Arakelov.genericBase R.field = t' →
      LandsIn (0 : Over.mk t' ⟶ G_F.principal.group).left V' := by
    intro C φ t' ht'
    refine hland _ (ofHom (algebraMap (𝓞 R.field) R.field) ≫ φ) ?_ (hw_F.zero_landsIn ht') ?_
    · refine (Over.w (0 : Over.mk t' ⟶ G_F.principal.group)).trans ?_
      rw [← ht', Spec.map_comp]
      rfl
    · exact (isUnit_iff_ne_zero.2 hd0).map φ.hom
  have hW (i j : P.Φ s) :
      PointFn.ofSection (ww i j) (of R.field)
        (0 : Over.mk (New.Arakelov.genericBase R.field) ⟶ G_F.principal.group).left = W i j := by
    have h0s := h0 (φ := 𝟙 (of R.field)) (by rw [Spec.map_id, Category.id_comp])
    have hv := hval i j
      (0 : Over.mk (New.Arakelov.genericBase R.field) ⟶ G_F.principal.group).left
      (ofHom (algebraMap (𝓞 R.field) R.field))
      (Over.w (0 : Over.mk (New.Arakelov.genericBase R.field) ⟶ G_F.principal.group)) h0s
    change _ * algebraMap (𝓞 R.field) R.field d = algebraMap (𝓞 R.field) R.field (a i j) at hv
    rw [haW] at hv
    exact mul_right_cancel₀ hd0 (hv.trans (mul_comm _ _))
  let m' : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of R.field) := fun r ↦ W * m_F r * U_mat
  have hw' : IsLieChart G_F.principal.group (New.Arakelov.genericBase R.field) V'
      (New.linearChart hV ww w_F) m' := by
    refine New.IsLieChart.linear hV hw_F hc hp1 hp2 h0 fun r ↦ ?_
    have hWm : Matrix.of (fun i j ↦ PointFn.ofSection (ww i j) (of R.field)
        (0 : Over.mk (New.Arakelov.genericBase R.field) ⟶ G_F.principal.group).left) = W :=
      Matrix.ext hW
    rw [hWm]
    calc W * m_F r * U_mat * W = W * m_F r * (U_mat * W) := by simp [Matrix.mul_assoc]
      _ = W * m_F r := by rw [hUW, Matrix.mul_one]
  have hcc (c : P.Φ s → R.field) :
      New.Arakelov.chartChange (New.linearChart hV ww w_F) hw_F
        (New.Arakelov.genDualBase_eq R.field) c = W *ᵥ c := by
    funext i
    simp only [New.Arakelov.chartChange, Matrix.mulVec, dotProduct]
    rw [New.tangentCoords_linearChart hV hc h0 (New.Arakelov.genDualBase_eq R.field)
      (New.Arakelov.isInfinitesimal_tangentOf hw_F (New.Arakelov.genDualBase_eq R.field) c) i,
      TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := New.Arakelov.snd_tangentCoords_tangentOf hw_F (New.Arakelov.genDualBase_eq R.field) c j
    simp [hW i j, h]
  have htoMat : LinearMap.toMatrix' (New.Arakelov.chartChangeEquiv (New.linearChart hV ww w_F)
      hw_F hw' (New.Arakelov.genDualBase_eq R.field) :
        (P.Φ s → R.field) →ₗ[R.field] (P.Φ s → R.field)) = W := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix'_apply]
    change New.Arakelov.chartChange (New.linearChart hV ww w_F) hw_F
      (New.Arakelov.genDualBase_eq R.field) (Pi.single j 1) i = W i j
    rw [hcc]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨V', New.linearChart hV ww w_F, m', hw', ?_, ?_⟩
  · intro x
    have hchain := New.Arakelov.fderiv_chart_eq_mulVec hw_F hw' R.field.val.toRingHom
      G_F.chart.expMap (G_F.chart.holomorphic 0) (fun p ↦ TM.s_upper p.1 * x p.1)
    rw [htoMat] at hchain
    change G_F.chart.coordinateDeriv (New.linearChart hV ww w_F) (fun p ↦ TM.s_upper p.1 * x p.1) =
      W.map R.field.val.toRingHom *ᵥ G_F.chart.coordinateDeriv w_F (fun p ↦ TM.s_upper p.1 * x p.1)
      at hchain
    refine hchain.trans ?_
    refine (congrArg (W.map R.field.val.toRingHom *ᵥ ·)
      ((hder_F _).trans (R.native x).symm)).trans ?_
    rw [Matrix.mulVec_mulVec]
    have hmul : W.map R.field.val.toRingHom * U_mat.map R.field.val = 1 := by
      change W.map R.field.val.toRingHom * U_mat.map R.field.val.toRingHom = 1
      rw [← Matrix.map_mul, hWU, Matrix.map_one _ (map_zero _) (map_one _)]
    change (W.map R.field.val.toRingHom * U_mat.map R.field.val) *ᵥ x = x
    rw [hmul, Matrix.one_mulVec]
  · rw [← New.Arakelov.map_chartChangeEquiv_lieLattice (New.linearChart hV ww w_F) hw_F hw', hlat_F]
    change (New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice G.principal.group w)).map _ =
      (New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
        (New.Arakelov.lieLattice G.principal.group w)).map
        ((Matrix.toLin' W).restrictScalars (𝓞 R.field))
    congr 1
    exact LinearMap.ext fun c ↦ hcc c

/-- **ONE-SCALE converse (`HasPrimitiveJointAxesAt J` → `ERH.HasPrimitiveMarkedAxes` over `R.field`):**
if `J : ERH.JointStageRealization P s` satisfies `h_eig` on `J.modelStage`, then
`ERH.HasPrimitiveMarkedAxes` holds for `J.model.s_upper` on `ERH.canonicalCMStageOver P s R.field _`
where `R := canonicalScaledReciprocity J.modelStage J.modelStage_powers J.hvac_modelStage`! -/
theorem hasPrimitiveMarkedAxes_over_reciprocityField_of_h_eig
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_eig :
      let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
        J.modelStage_powers J.hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
            J.modelStage_powers J.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
      J.modelStage_powers J.hvac_modelStage
    letI : NumberField R.field := R.numberField
    ERH.HasPrimitiveMarkedAxes
      (ERH.canonicalCMStageOver P s R.field (J.le_modelK.trans R.extendsModel))
      J.model.s_upper := by
  let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
    J.modelStage_powers J.hvac_modelStage
  let : NumberField R.field := R.numberField
  let : Algebra J.model.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  obtain ⟨π, hπ, hpt⟩ :=
    exists_canonicalCMStageOver_factorThrough_local P s J.le_modelK R.extendsModel
  obtain ⟨V', w', m', hw', hdual', hlat'⟩ := exists_dual_isLieChart_of_scaledReciprocity
    (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage
    (ERH.canonicalCMStageOver P s R.field (J.le_modelK.trans R.extendsModel)) π hπ hpt
  exact ⟨V', w', m', hw', hdual', fun τ y ↦ by rw [hlat']; exact h_eig τ y⟩

/-- **EXACT ONE-SCALE `↔` CHARACTERIZATION (`HasPrimitiveJointAxesAt J ↔ ∃ F ≥ J.model.K, HasPrimitiveMarkedAxes`):**
for EVERY `J : ERH.JointStageRealization P s`, marked-axis primitivity `h_eig` on `J.modelStage`
(`HasPrimitiveJointAxesAt J` — the exact `h_conj_axes` predicate of `EndpointInputs.lean`!) holds
**IF AND ONLY IF** `ERH.HasPrimitiveMarkedAxes` holds for `J.model.s_upper` on
`ERH.canonicalCMStageOver P s F _` over some finite extension `F ≥ J.model.K`! -/
theorem h_eig_modelStage_iff_exists_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (hKF : J.model.K ≤ F),
      ERH.HasPrimitiveMarkedAxes
        (ERH.canonicalCMStageOver P s F (J.le_modelK.trans hKF))
        J.model.s_upper := by
  constructor
  · intro h_eig
    let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
      J.modelStage_powers J.hvac_modelStage
    exact ⟨R.field, R.numberField, R.extendsModel,
      hasPrimitiveMarkedAxes_over_reciprocityField_of_h_eig J h_eig⟩
  · rintro ⟨F, hNF, hKF, hprim⟩
    exact (h_eig_extendField_iff J F hKF).1
      (h_eig_modelStage_of_hasPrimitiveMarkedAxes (J.extendField F hKF) hprim)

/-- **EXACT ONE-SCALE UNIT-CLASSIFICATION `↔` THEOREM (`EF-PLAN-002 · ONE SCALE`):**
for EVERY `J : ERH.JointStageRealization P s` and ANY primitive marked axis profile `(L, hFL, s_prim)`
on `ERH.canonicalCMStageOver P s L hFL` (e.g. `carbon-8`'s unconditional
`ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s`), `HasPrimitiveJointAxesAt J` holds on
the **ONE** realization `J` (ZERO post-hoc rescaling, ZERO changing `J.model.K`!) **IF AND ONLY IF**
over some finite extension `F ≥ L ⊔ J.model.K`, `J.model.s_upper` equals `s_prim` times a
coordinatewise global unit `u : P.Φ s → (𝓞 F)ˣ`! -/
theorem h_eig_modelStage_iff_unit_mul_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    {L : IntermediateField ℚ ℂ} [NumberField L] (hFL : ERH.canonicalCMStageField P s ≤ L)
    {s_prim : P.Φ s → ℂ}
    (hprim : ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s L hFL) s_prim) :
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : L ≤ F) (_ : J.model.K ≤ F)
      (u : P.Φ s → (𝓞 F)ˣ), ∀ τ : P.Φ s,
        J.model.s_upper τ = F.val (algebraMap (𝓞 F) F (u τ : 𝓞 F)) * s_prim τ := by
  rw [h_eig_modelStage_iff_exists_hasPrimitiveMarkedAxes J]
  constructor
  · rintro ⟨F₁, hNF₁, hKF₁, hprim₁⟩
    let F : IntermediateField ℚ ℂ := L ⊔ F₁
    have hNF : NumberField F :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup L F₁ }
    have hLF : L ≤ F := le_sup_left
    have hF₁F : F₁ ≤ F := le_sup_right
    have hp₁ : ERH.HasPrimitiveMarkedAxes
        (ERH.canonicalCMStageOver P s F (hFL.trans hLF)) J.model.s_upper :=
      hprim₁.of_canonicalCMStageOver_le (J.le_modelK.trans hKF₁) hF₁F
    have hp₂ : ERH.HasPrimitiveMarkedAxes
        (ERH.canonicalCMStageOver P s F (hFL.trans hLF)) s_prim :=
      hprim.of_canonicalCMStageOver_le hFL hLF
    obtain ⟨u, hu⟩ := hp₁.unique_up_to_unit
      (ne_zero_of_hasPrimitiveMarkedAxes_local hp₁)
      (ne_zero_of_hasPrimitiveMarkedAxes_local hp₂) hp₂
    exact ⟨F, hNF, hLF, hKF₁.trans hF₁F, u, hu⟩
  · rintro ⟨F, hNF, hLF, hKF, u, hu⟩
    have hp_prim : ERH.HasPrimitiveMarkedAxes
        (ERH.canonicalCMStageOver P s F (J.le_modelK.trans hKF)) s_prim :=
      hprim.of_canonicalCMStageOver_le hFL hLF
    have hseq : J.model.s_upper = fun τ ↦ F.val (algebraMap (𝓞 F) F (u τ : 𝓞 F)) * s_prim τ :=
      funext hu
    exact ⟨F, hNF, hKF, hseq ▸ hp_prim.of_unit_mul u⟩

/-- **EXACT ONE-SCALE CANONICAL-PROFILE `↔` THEOREM (`EF-PLAN-002 · ONE SCALE`):**
for EVERY `J : ERH.JointStageRealization P s` (ZERO extra parameters!), `HasPrimitiveJointAxesAt J`
holds on the **ONE** realization `J` **IF AND ONLY IF** `J.model.s_upper` equals `carbon-8`'s
unconditional canonical scale `ERH.primitiveMarkedAxesScale P s (ERH.primitiveMarkedAxesField P s) le_rfl`
up to coordinatewise global units `u : P.Φ s → (𝓞 F)ˣ` in some finite extension `F`! -/
theorem h_eig_modelStage_iff_unit_mul_primitiveMarkedAxesScale
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    (let R := canonicalScaledReciprocity (TM := J.model) J.modelStage
       J.modelStage_powers J.hvac_modelStage
     letI : NumberField R.field := R.numberField
     ∀ (τ : P.Φ s) (y : R.field),
       Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := J.model) J.modelStage
           J.modelStage_powers J.hvac_modelStage ↔
         y ∈ (algebraMap (𝓞 R.field) R.field).range) ↔
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (_ : ERH.primitiveMarkedAxesField P s ≤ F) (_ : J.model.K ≤ F)
      (u : P.Φ s → (𝓞 F)ˣ), ∀ τ : P.Φ s,
        J.model.s_upper τ =
          F.val (algebraMap (𝓞 F) F (u τ : 𝓞 F)) *
            ERH.primitiveMarkedAxesScale P s (ERH.primitiveMarkedAxesField P s) le_rfl τ :=
  h_eig_modelStage_iff_unit_mul_hasPrimitiveMarkedAxes J
    (ERH.le_primitiveMarkedAxesField P s)
    (ERH.primitiveMarkedAxesScale_isPrimitive P s (ERH.primitiveMarkedAxesField P s) le_rfl)

/-- **ONE-SCALE `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) `h_conj_yz` supplier from
`ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper` + `h_const` (`carbon-21`):** -/
theorem conj_yz_of_jointStageRealization_hasPrimitiveMarkedAxes_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_chartStage_hasPrimitiveMarkedAxes (J s) (hprim s hs))
    h_const

/-- **ONE-SCALE `C-CONJ-RECIP` -> `C-CONJ-ASSEMBLE` (`carbon-5`) `h_conj_yz` supplier from
`ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper` + `carbon-30` `HasAxisComparisons`:** -/
theorem conj_yz_of_jointStageRealization_hasPrimitiveMarkedAxes_and_hasAxisComparisons
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper)
    (h_comp : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model)
        (J s).modelStage (J s).modelStage_powers (J s).hvac_modelStage
      ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_hasAxisComparisons_core P
    (fun s ↦ (J s).model) (fun s ↦ (J s).modelStage) (fun s ↦ (J s).modelStage_powers)
    (fun s ↦ (J s).hvac_modelStage)
    (fun s hs ↦ h_eig_modelStage_of_chartStage_hasPrimitiveMarkedAxes (J s) (hprim s hs))
    h_comp

/-- **ONE-SCALE `M-JOINT` factory `h_conj_yz` supplier directly on
`ERH.JointStageRealization.ofFactory (C s) (T s) (L s)` from `ERH.HasPrimitiveMarkedAxes (C s).stage
(C s).s_upper` + `h_const` (`carbon-21`):** -/
theorem conj_yz_of_ofFactory_hasPrimitiveMarkedAxes_and_constancy
    (P : Parameters k)
    (C : ∀ s : ℕ, ERH.JointStageChartData P s)
    (T : ∀ s : ℕ, ERH.JointStageTangentData P s (C s))
    (L : ∀ s : ℕ, ERH.JointStageSplitLevelData P s (C s))
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s → ERH.HasPrimitiveMarkedAxes (C s).stage (C s).s_upper)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let J := ERH.JointStageRealization.ofFactory (C s) (T s) (L s)
      let R := canonicalScaledReciprocity (TM := J.model)
        J.modelStage J.modelStage_powers J.hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s
          (ERH.JointStageRealization.ofFactory (C s) (T s) (L s)).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity_and_constancy_core P
    (fun s ↦ (ERH.JointStageRealization.ofFactory (C s) (T s) (L s)).model)
    (fun s ↦ (ERH.JointStageRealization.ofFactory (C s) (T s) (L s)).modelStage)
    (fun s ↦ (ERH.JointStageRealization.ofFactory (C s) (T s) (L s)).modelStage_powers)
    (fun s ↦ (ERH.JointStageRealization.ofFactory (C s) (T s) (L s)).hvac_modelStage)
    (fun s hs ↦ h_eig_ofFactory_of_hasPrimitiveMarkedAxes (C s) (hprim s hs) (T s) (L s))
    h_const

end OneScaleHasPrimitiveMarkedAxesBridge

end ERH.ConjugateHostEndpoint

end
