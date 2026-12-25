module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Congr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem powBoundInProof_21 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem zModIdentity_26 (n : ℕ) : digitAt p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b :=
  Finsupp.ext fun i => zModIdentity_5 (a i) (b i)
theorem zModIdentity_11 (s : ZMod p) (a : VectorModPow p j) : reduceModP ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceModP a :=
  Finsupp.ext fun i => (zModIdentity_6 _ (a i)).trans (by rw [zModIdentity_26, ZMod.natCast_zmod_val]; rfl)
theorem zModEqFinsupp (i : ℕ) : reduceModP (basisVec i : VectorModPow p j) = Finsupp.single i 1 := by
  rw [reduceModP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zModIdentity_26, Nat.cast_one]
theorem linearIndependentZMod (g : stableGLModPow p j) : LinearIndependent (ZMod p) ![reduceModP (column g 0), reduceModP (column g 1)] := by
  obtain ⟨b, -, hb, -⟩ := subgroupIdentity (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : FpSpace p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, zModEqFinsupp]

def onePointZMod_15 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem sDistinct (s : OnePoint (ZMod p)) : s ≠ onePointZMod_15 s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem linearIndependentZMod_4 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![onePointZMod_9 p d d' s, onePointZMod_9 p d d' (onePointZMod_15 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [onePointZMod_9, onePointZMod_15] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem valueNeZero_60 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    onePointZMod_9 p d d' s ≠ 0 := (linearIndependentZMod_4 h s).ne_zero 0

structure SubgroupZModOnePointZModPairAddData (g g' : stableGLModPow p j) (s : OnePoint (ZMod p)) : Prop where
  line : evenForm (column g' 0) = onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) s
  hSubmoduleZModIdentity : evenForm (column g' 1) = onePointZMod_2 (evenForm (column g 0)) (evenForm (column g 1)) s
  hZModIdentity_5 : reduceModP (column g' 0) = onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s
  hZModIdentity_4 : reduceModP (column g' 1) = onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (onePointZMod_15 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (column g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (column g '' ({0, 1} : Finset ℕ))
private theorem existsFilterUpwardsOnePoint {a b : VectorModPow p j} (h : LinearIndependent (ZMod p) ![reduceModP a, reduceModP b]) :
    ∃ g : stableGLModPow p j, column g 0 = a ∧ column g 1 = b := by
  obtain ⟨g, hg⟩ := derivationIdentity ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem fieldIdentityEqCoord (g : stableGLModPow p j) (s : OnePoint (ZMod p)) : ∃ g', SubgroupZModOnePointZModPairAddData g g' s := by
  have h := linearIndependentZMod g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := existsFilterUpwardsOnePoint (a := column g 1) (b := column g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg evenForm e₀, congrArg evenForm e₁, congrArg reduceModP e₀, by simp [e₁, onePointZMod_9, onePointZMod_15], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have grpOver : reduceModP (column g 0 + (s.val : ZMod (p ^ (j + 1))) • column g 1) = reduceModP (column g 0) + s • reduceModP (column g 1) := by
      rw [zModIdentity_4, zModIdentity_11]
    obtain ⟨g', e₀, e₁⟩ := existsFilterUpwardsOnePoint (grpOver ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg evenForm e₁, (congrArg reduceModP e₀).trans grpOver, congrArg reduceModP e₁, ?_⟩
    · rw [e₀, evenForm, formEqSym, mulEqMvPolynomial]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem finrankLeTotalDegree (i : ℕ) : evenForm (column (1 : stableGLModPow p j) i) = coordVar (p ^ (j + 1)) (evenEmbedding i) := finsuppEqCoord evenEmbedding i
theorem submoduleZModFinrankIdentity_4 (g : stableGLModPow p j) : IsUniformLocal (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) :=
  (submoduleZModGt g Fin.valEmbedding).comp (uniqueApplySymmApply (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem submoduleZModFinrankIdentity_6 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) :=
  (iffCardSubmoduleIndep.1 (submoduleZModGt g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem IooCarrierCondition.monoValueNonneg {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem algebraicNumbersEqConj {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    ∃ σ : mixedRenamingGroup, moveVar σ E₁ = evenForm (column (1 : stableGLModPow p j) 0) ∧ moveVar σ E₂ = evenForm (column (1 : stableGLModPow p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (submoduleZModFinrankIdentity_4 1).1 (IooCarrierCondition.monoValueNonneg hE (submoduleZModFinrankIdentity_4 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem existsLoc {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) : ∃ σ : mixedRenamingGroup, DependsOnSubgroupZModCondition p j (moveVar σ Z) := by
  obtain ⟨I, hI⟩ := hZImpl
  let Γ := (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := powBoundInProof_21 p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : IsUniformLocal (coordVar N 0) :=
    (iffCardSubmoduleIndep.1 (coordGt (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : IsUniformLocal (Prod.fst ∘ e ∘ coordVar N 0) :=
    (indepIff.1 (show IsUniformLocal (pairVariables _ (Prod.snd ∘ e ∘ coordVar N 0)) from u.comp (uniqueApplySymmApply e))).1
  obtain ⟨σ, hσ⟩ := conj' (submoduleSize_4 I).1 u'.1 (IooCarrierCondition.monoValueNonneg (submoduleSize_4 I) u')
  refine ⟨σ, {coordIndex N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : coordVar N 0 ω = coordVar N 0 ω' := by rw [coordVar, coordVar, h _ (by simp)]
    have : moveVar σ (submoduleSize I) ω = moveVar σ (submoduleSize I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [coordIndex] at this
    omega
theorem locEqSubmoduleZMod_2 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Indep (pairVariables E₁ E₂) Z) : ∃ σ : mixedRenamingGroup, moveVar σ E₁ = evenForm (column (1 : stableGLModPow p j) 0) ∧
      moveVar σ E₂ = evenForm (column (1 : stableGLModPow p j) 1) ∧ DependsOnSubgroupZModCondition p j (moveVar σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := existsLoc (p := p) (j := j) hZImpl.2.1
  have u := submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j)
  have dep : DependsOn (pairVariables (evenForm (column (1 : stableGLModPow p j) 0)) (evenForm (column (1 : stableGLModPow p j) 1)))
      (({coordIndex (p ^ (j + 1)) (evenEmbedding 0), coordIndex (p ^ (j + 1)) (evenEmbedding 1)} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' h => by
    simp only [finrankLeTotalDegree, pairVariables, coordVar]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indepInProof dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.evalEqZero hZImpl.2.1) (u.1.evalEqZero ind.2.1) fun c => by
    have law : eventProbability (fun ω => moveVar τ Z ω = c.2) = eventProbability fun ω => Z ω = c.2 := locIdentity_2 τ (hZImpl.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [hZImpl.2.2, ind.2.2, law, IooCarrierCondition.monoValueNonneg hE u]
  have eZ : moveVar σ Z = moveVar τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem distSmulEqvEq (σ : mixedRenamingGroup) (x : W.M.F) : radius (σ • x) = radius x := by rw [radius, radius, ← dist_smul σ x, valueEqZero_4]
theorem labIdentity_5 {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (σ : mixedRenamingGroup) (s) : σ • lab q y E₁ E₂ s = lab q y (moveVar σ E₁) (moveVar σ E₂) s := by
  obtain ⟨u, u', -⟩ := indepIff.1 (zModInfty hE s).1
  rw [lab, isometrySmulLipschitzWithEq, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem depDependsOn {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) : (matrixZModSubgroupZMod evenEmbedding g 0).subalgebraMvPolynomial W (x (evenForm (column g 1))) := by
  have u := (indepIff.1 (submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j))).2.1
  have e : x (evenForm (column g 1)) = stableGLToRenaming _ evenEmbedding g • x (evenForm (column 1 1)) := by
    rw [hx _ _ u, matrixZModIdentity_2 evenEmbedding (powBoundInProof_21 p j)]
    rfl
  rw [e, FamElimInrDepNilData.subalgebraMvPolynomial, matrixZModSubgroupZMod, inv_smul_smul]
  refine ((hx.aevalEqU u).renamingZIdentity (I := {coordIndex (p ^ (j + 1)) (evenEmbedding 1)}) fun ω ω' h => ?_).existsMvPolynomialAeval
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (evenEmbedding.injective (congrArg Prod.snd e)))
  rw [finrankLeTotalDegree, coordVar, coordVar, h _ (by simp)]
theorem SubmoduleDependsOnCondition.existsMvPolynomialAeval {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) (i : ℕ) : (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).subalgebraMvPolynomial W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, matrixZModSubgroupZMod, map_one, inv_one, one_smul]
  exact hI.existsMvPolynomialAeval (by simp [off])

end ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
