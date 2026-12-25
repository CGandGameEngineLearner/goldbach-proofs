module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MatrixEqLinearMap

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem filterEqIdealInclusion {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, Action (H i) (P i)) : ∃ (B : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.subEqApp fun i => ⟨(b i).toAction, (b i).rank_hom_app⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjectiveComap S
    rw [hB, hB]
    exact U.clsIdentity (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.logLeNatAbs (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure TowerConstantsImpl (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) where
  N : ℕ → FiniteMassSubmoduleSystem.{0} K
  c : ∀ n, FiniteMassSubmoduleSystem.LaxHom O.M (N n)
  V' : ∀ n, (N n).F
  filterInProof_3 : ∀ n, FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe (c n) (supportLeUniv Q (A p n)) (V' n)
  Ω : FamIsClosedIInterData K (eventuallyFixingGL p)
  U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct (hyperfilter ℕ) N Ω.M
  zMod_5 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.valueNonnegPolynomialLe c).app ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.valueNonnegPolynomialLe c).app ι S)
  hHyperfilterGt : ∀ g (x : ℕ → O.M.F), (L2Filtration.FilterDistCondition (hyperfilter ℕ) fun n => (c n).mapFiltration (x n) ⊞₂ V' n) →
    Ω.a.smul g (U.mvPolynomialIffHyperfilter fun n => (c n).mapFiltration (x n) ⊞₂ V' n) = U.mvPolynomialIffHyperfilter fun n => (c n).mapFiltration (O.a.smul g (x n)) ⊞₂ V' n

variable {O : FamIsClosedIInterData K (eventuallyFixingGL p)} {Q : SubDegLowFlagData O.a}
private theorem signIdentity {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem existsWittVectorTruncate (hQ : Q.AtTopHQCondition) : Nonempty (TowerConstantsImpl O Q) := by
  choose O' c V' filterInProof_3 fix using fun n => existsZModFix (O.finrankBound (adjoinLeSubmodule (A p n)).subtype) (supportLeUniv Q (A p n))
    fun g => (toLinearMapIdentity_3 hQ g.1 _).trans (congrArg _ (toLinearMapEqB g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteMassSubmoduleSystem.subGt (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := filterEqIdealInclusion U _ (fun g => signIdentity (gMembership_12 g)) fun n => (O' n).a
  have zMod_5 : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).app ι S) = (c n).app ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).zMod_5 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).app ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toLaxHom
    V' := V'
    filterInProof_3 := filterInProof_3
    Ω := ⟨Ω, ⟨B.toAction, B.logLeNatAbs⟩, (U.valueNonnegPolynomialLe fun n => (c n).toLaxHom).eNNRealLeMetric.trans O.one⟩
    U := U
    zMod_5 := fun g ι _ S => ((hB g ι _).trans (U.clsIdentity ((zMod_5 g).mono fun n hn => hn ι S))).symm
    hHyperfilterGt := fun g x hx => ?_ }⟩
  refine (U.srcEqLim (b := B) (fun n => (O' n).a.rank_hom_app (π g n)) (hB g Unit) hx).trans ?_
  refine (U.subInProof_35 Unit).limsupCongrMonoEq ((zMod_5 g).mono fun n hn => ?_)
  rw [FiniteMassSubmoduleSystem.coneIdentity]
  exact congrArg₂ _ (L2Filtration.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace TowerConstantsImpl
variable (T : TowerConstantsImpl O Q)
def d : ZModSubAppLeComapData O.a T.Ω.a := ⟨T.U.valueNonnegPolynomialLe T.c, T.zMod_5⟩
def low (φ : FpDual p) (n : ℕ) : (T.N n).F := (T.c n).mapFiltration (supportLeUniv Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : FpDual p) : T.Ω.M.F := T.U.mvPolynomialIffHyperfilter (T.low φ)

theorem appGtHyperfilterGt (x : O.M.F) : T.d.linearMapIff x = T.U.mvPolynomialIffHyperfilter fun n => (T.c n).mapFiltration x := T.U.appGt T.c x
private theorem matrixEqZero_123 {x y : ∀ n, (T.N n).F} (hx : L2Filtration.FilterDistCondition (hyperfilter ℕ) x) (hy : L2Filtration.FilterDistCondition (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, conePairing (x n) (y n) = 0) : conePairing (T.U.mvPolynomialIffHyperfilter x) (T.U.mvPolynomialIffHyperfilter y) = 0 :=
  tendsto_nhds_unique ((T.U.subInProof_35 Unit).tendstoGtLim hx hy) (tendsto_const_nhds.congr' (signIdentity (h.mono fun _ => .symm)))

variable (hQ : Q.AtTopHQCondition) {u v : FpSpace p} {φ ψ : FpDual p}
include hQ
theorem atTopLow_2 (h : φ u ≠ 0) : ∀ᶠ n in atTop, L2Filtration.IsOpposite ((T.c n).mapFiltration (Q.F u)) (T.low φ n) :=
  (vMembership_12 u).mono fun n hn => Top.atTopLow_2 hQ (T.filterInProof_3 n) hn h
theorem hyperfilterLow (h : φ ≠ 0) : L2Filtration.FilterDistCondition (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .boxLimIdentity (signIdentity ((T.atTopLow_2 hQ hu).mono fun n hn => by rw [hn.castGtNeSec, matrixAntisymmEq_2]))
theorem topInProof (h : φ u ≠ 0) : L2Filtration.IsOpposite (T.d.linearMapIff (Q.F u)) (T.H φ) := by
  have lamGt := T.hyperfilterLow hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [L2Filtration.IsOpposite, appGtHyperfilterGt, H, ← ((T.U.subInProof_35 Unit).limIdentity (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c _) lamGt).2,
    (T.U.subInProof_35 Unit).limsupCongrMonoEq (y := fun _ => L2Filtration.const 0) (signIdentity (T.atTopLow_2 hQ h)),
    ((T.U.subInProof_35 Unit).constIdentity_4 0).2, L2Filtration.constIdentity_2]
theorem matrixIdentity_283 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.d.linearMapIff (Q.F u)) (T.d.linearMapIff (Q.F v)) = 0 ∧ conePairing (T.d.linearMapIff (Q.F u)) (T.H ψ) = 0 := by
  have level := ((vMembership_12 u).and (vMembership_12 v)).mono fun n hn =>
    Top.matrixIdentity_283 hQ (T.filterInProof_3 n) hn.1 hn.2 u0 h₀ h₁
  rw [appGtHyperfilterGt, appGtHyperfilterGt]
  exact ⟨T.matrixEqZero_123 (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c _) (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c _) (level.mono fun _ => And.left),
    T.matrixEqZero_123 (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c _) (T.hyperfilterLow hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem matrixEqLinearMap_3 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : conePairing (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.mvPolynomialIffHyperfilter fun n => (T.c n).mapFiltration (supportLeUniv Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((vMembership_12 u).and (vMembership_12 v)).mono fun n hn =>
    Top.matrixEqLinearMap_3 hQ (T.filterInProof_3 n) hn.1 hn.2 hφ h₀ h₁
  have lamGt := T.hyperfilterLow hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have hHyperfilterLowIdentity := T.hyperfilterLow hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.matrixEqZero_123 lamGt hHyperfilterLowIdentity (level.mono fun _ => And.left), ((T.U.subInProof_35 Unit).limIdentity lamGt hHyperfilterLowIdentity).2.symm.trans
    ((T.U.subInProof_35 Unit).limsupCongrMonoEq (signIdentity (level.mono fun _ => And.right)))⟩
theorem hyperfilterLowSignIdentityEq (g : eventuallyFixingGL p) (h : φ ≠ 0) : T.Ω.a.smul g (T.H φ) = T.H (toLinearMapOnePoint g φ) := by
  refine (T.hHyperfilterGt g _ (T.hyperfilterLow hQ h)).trans ((T.U.subInProof_35 Unit).limsupCongrMonoEq (signIdentity ?_))
  filter_upwards [gMembership_12 g] with n hn
  rw [toLinearMapIdentity_3 hQ, linearMapIdentity_2 hn, low]
theorem matrixIdentityTransLeEq (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.linearMapIff (Q.F u ⊞₂ Q.F v) = T.d.linearMapIff (Q.F u) ⊞₂ T.d.linearMapIff (Q.F v) :=
  antisymmMatrixBoundEq _ ((T.matrixIdentity_283 hQ u0 h₀ h₁).1.trans_le (valueNonneg_95 Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem smulEqLowGt : IsPointHyperplaneModel T.Ω.a (fun v => T.d.linearMapIff (Q.F v)) T.H where
  smul_F g v hvImpl := by rw [← T.d.zModEq, Q.subgroupZMod_4 g v hvImpl]
  smul_H g φ hφ := T.hyperfilterLowSignIdentityEq hQ g hφ.1
  F_smul c v hc := by rw [Q.smulEq c v hc]
  H_smul c φ hc := congrArg T.U.mvPolynomialIffHyperfilter (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (matrixAntisymmEq _ _).trans Q.mean
  antipodal := T.topInProof hQ (by simp)
  conePairing_F_F_eq_zero := (T.matrixIdentity_283 hQ (ψ := coordFunctional p 1) (valueNeZero_3 0) (by simp) (by simp)).1
  conePairing_F_H_eq_zero := (T.matrixIdentity_283 hQ (v := e p 1) (valueNeZero_3 0) (by simp) (by simp)).2
  conePairing_H_H_eq_zero := (T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  box_F_add_self_left := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
    rw [← T.matrixIdentityTransLeEq hQ (ψ := coordFunctional p 1 - coordFunctional p 0) ne (by simp) (by simp),
      ← T.matrixIdentityTransLeEq hQ (ψ := coordFunctional p 1) (valueNeZero_3 0) (by simp) (by simp), Q.addIdentity_9]
  box_H_add_self_left := by
    rw [(T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.matrixEqLinearMap_3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.mvPolynomialIffHyperfilter (funext fun n => congrArg (fun B => (T.c n).mapFiltration (supportLeUniv Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem comapBound {n n' : O.M.F} (ho : L2Filtration.IsOpposite n n') (hk : ∀ i, L2Filtration.PairingsCancelOnSteps n n' (Q.F (e p i))) :
    L2Filtration.IsOpposite (T.d.linearMapIff n) (T.d.linearMapIff n') ∧ ∀ i, L2Filtration.PairingsCancelOnSteps (T.d.linearMapIff n) (T.d.linearMapIff n') (T.H (coordFunctional p i)) := by
  have level := fun i m => topStep_2 (T.filterInProof_3 m) ho (coordInProof_8 hQ ho hk _)
    (coordIdentity_7 (p := p) (Finset.range m) i ▸ coordInProof_8 hQ ho hk _)
  have topInProof : L2Filtration.IsOpposite (T.d.linearMapIff n) (T.d.linearMapIff n') := T.U.matrixIdentity_124 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨topInProof, fun i => (topInProof.sEqStep _).2 ?_⟩
  have lamGt := T.hyperfilterLow hQ (eventuallyGtAtTopMono i).1
  have lim := ((T.U.subInProof_35 Unit).tendstoGtLim lamGt (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c n)).add
    ((T.U.subInProof_35 Unit).tendstoGtLim lamGt (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt T.c n'))
  rw [appGtHyperfilterGt, appGtHyperfilterGt]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.sEqStep _).1 (level i m).2).symm)
end TowerConstantsImpl

theorem existsNullCondition_3 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (P : PointHyperplaneModel O'.a), (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G → ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ PointHyperplaneModel.Compatible G' P := by
  obtain ⟨T⟩ := existsWittVectorTruncate hQ
  refine ⟨T.Ω, T.d, (T.smulEqLowGt hQ).toModel, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨topInProof, comapBoundZeroLeOneLe⟩ := T.comapBound hQ G.antipodal (eqOrNeFix hG)
  have hTopIdentity_27 := fun i => (matrixIdentity_36 T.d.toLaxHom topInProof (eqOrNeFix hG i)).1
  exact ⟨G.map T.d topInProof, PointHyperplaneModel.nullCondition_6 T.d topInProof, PointHyperplaneModel.Compatible.symm ⟨hTopIdentity_27 0, comapBoundZeroLeOneLe 0, hTopIdentity_27 1, comapBoundZeroLeOneLe 1⟩⟩

end ArithmeticProofFramework.ResidueGeometry.Top
