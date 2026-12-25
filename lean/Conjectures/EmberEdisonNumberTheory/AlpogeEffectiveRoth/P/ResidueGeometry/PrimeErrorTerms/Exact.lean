module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.BackLine
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.MatrixConditionGtFinsuppSingle
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.AlgebraMapIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ windowRange p) {lam : ℝ≥0} (ok : SubringLamCondition p (gam U) lam)
namespace PrimePowerFiltrationSystem
include hU hI ok

theorem measurePrimeGam (m : ℕ) (ι : ℕ ↪ ℕ) : SubfieldSubringFlatModulesData m (weightInner p (gam U) (gam U)) (S.wittVectorLow (gam U) lam ι) where
  toSubfieldSubringMassModulesData := S.lamInProof_23 ok
  flat := S.coneLam_2 ok
  normal := S.atTopAnd ok
  base g := (S.algebraMapIdentity hU hI ok g).1
  zMod_43 g := (S.algebraMapIdentity hU hI ok g).2

theorem gamIdentity_4 (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N :=
  PrimePowerModules.gamIdentity_4 (S.measurePrimeGam hU hI ok m ι) (S.matrixConditionGtFinsuppSingle ok) fun l _ hj => S.lamEqFinrankIdentity ok l hj

omit hU hI in
private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : mixedRenamingGroup) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

omit hU hI in
private theorem matrixEqZero_51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : subringInProof_5 p m} {N' : subringInProof_5 p m'}
    (hN : ModulesCondition N) (hN' : ModulesCondition N') : conePairing (S.wittVectorLow (gam U) lam ι N) (S.wittVectorLow (gam U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.lamRangeImage ok hN
  let ⟨_, _, hcovInProof⟩ := S.lamRangeImage ok hN'
  matrixEqZero_6 (disjointInProof h _ _ _ _) n on hcovInProof

variable [NeZero p]

omit hU hI in
private theorem gamIdentity_16 {m n : ℕ} (hm : m < n) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsuppIdentity_3 ok.pf hL, ← S.addIdentityFilterEq (Nat.succ_le_succ hi) hm]

theorem detGtFromBlocks {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) :
    Nonempty (SubmoduleZModSubfieldModulesData (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gamIdentity_4 hU hI ok (j β) (ι β)
  have logLeNatAbs : ∀ β, FiniteMassSubmoduleSystem.SubAppCondition ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.rank_act g)
  have val : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration _ (logLeNatAbs β Unit) ((X β).ζ N) = g • S.wittVectorLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, logLeNatAbs, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', matrixIdentity_11]
    exact S.matrixEqZero_51 ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), S.gamIdentity_5 ok _ g (submoduleSubfield_16 _) (Nat.succ_le_succ hi),
      ← S.gamIdentity_16 ok (hj β) (addGt_26 hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial, finsuppEqCoord, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      polynomialIdentityIdentity_2 (hj β), polynomialIdentityIdentity (hj β), Z, X]
  · rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), S.gamIdentity_5 ok _ g submoduleSubfield_19 (Nat.succ_le_succ hi),
      ← S.gamIdentity_16 ok (hj β) (addMonoidHomEvalAddMonoidHomGt hE β) hi, isHomogeneousIdentity, finsuppEqCoord, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : ValuationSubringMvPolynomial (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.lamInProof_3 ok.pf ok.le⟩
  normal _ a hE := S.spanGeDigits ok.pf hE a
  blocks := S.detGtFromBlocks hU hI ok

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
