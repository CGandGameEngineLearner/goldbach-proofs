module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OffPar
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.CardIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 RenamingSupportSingleSubsetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem submoduleZModGt (g : stableGLModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => evenForm (column g (i α)) ω := coordGtLocGt evenEmbedding g i
theorem submoduleZModFinrankIdentity_2 (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod evenEmbedding g l).Is (evenForm (column g l)) := coordSubgroupZMod evenEmbedding g l
theorem submoduleZMod_15 {a : VectorModPow p j} (h : reduceModP a ≠ 0) : IsUniformLocal (evenForm a) :=
  (iffCardSubmoduleIndep.1 (finsuppIdentityEquivFinGt evenEmbedding (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG
theorem leSuccSubgroupZModEq (g g' : stableGLModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s')) :
    columnBoxSum G g s = columnBoxSum G g' s' := rowFlatEq (leSucc h hG) e
theorem subgroupZModEqRangeRenaming (g : stableGLModPow p j) : ∀ᶠ d in atTop, (stableGLAction W j).smul g (coordBoxSum G d) = coordBoxSum G d ∧ coordBoxSum G d = columnBoxSum G g (Finset.range d) :=
  (stableGL.atTopSubgroup g).mono fun d hd => have range := rangeIdentity_22 (ι := evenEmbedding) (leSucc h hG) hd
    ⟨(subgroupZModEqMatrixZMod g _).trans ((matrixZModEqMul_2 (leSucc h hG).eqvRefl.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem matrixEqSum_13 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) = (β.sum fun _ b => b) * (j * windowMass η) :=
  (congrArg (conePairing · _) (rangeIdentity_22 (leSucc h hG) hg)).trans (matrixEqSum_2 (leSucc h hG) hβ)
theorem matrixEqSum_5 (g : stableGLModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) = (β.sum fun _ b => b) * (j * windowMass η) :=
  (subgroupSubsetRange g β).mono fun _ hd => matrixEqSum_13 h hG hd.1 hd.2
theorem matrixBound_32 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : RangeImageTopCondition d g β u) : conePairing (coordBoxSum G d) u ≤ conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) :=
  (matrixLeSum (leSucc h hG) hg hβ hu).trans_eq (matrixEqSum_13 h hG hg hβ).symm
private theorem matrixIdentity_204 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (β v)) := by
  have comapBoundZeroLeOneLe : coordBoxSum G d ∈ finrankIdentityLowRange W evenEmbedding g :=
    Set.mem_of_eq_of_mem (rangeIdentity_22 (leSucc h hG) hg) (spanMem (leSucc h hG).eqvRefl.eqv)
  rw [(sumGt_3 evenEmbedding g C β).lowIdentity _ comapBoundZeroLeOneLe]
  exact Finset.sum_congr rfl fun v _ => ((sumGt evenEmbedding g (β v)).lowIdentity _ comapBoundZeroLeOneLe).symm
theorem offPar {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : RangeImageTopCondition d g β u) (hu' : RangeImageTopCondition d g β' u')
    (e : conePairing (coordBoxSum G d) u = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β)) (e' : conePairing (coordBoxSum G d) u' = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β')) :
    RangeImageTopCondition d g (β + β') (u ⊞₂ u') ∧ conePairing (coordBoxSum G d) (u ⊞₂ u') = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (β + β')) ∧
      conePairing (coordBoxSum G d) (u ⊞₂ u') = conePairing (coordBoxSum G d) u + conePairing (coordBoxSum G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := matrixBound_32 h hG hg supp (RenamingSupportSingleSubsetTheory.offPar hu hu')
  have lower := matrixBound (coordBoxSum G d) u u'
  have add : conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (β + β')) = conePairing (coordBoxSum G d) u + conePairing (coordBoxSum G d) u' := by
    rw [e, e', matrixEqSum_13 h hG hg supp, matrixEqSum_13 h hG hg hβ, matrixEqSum_13 h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨RenamingSupportSingleSubsetTheory.offPar hu hu', by linarith, by linarith⟩
theorem monoOffPar (g : stableGLModPow p j) (β : ℕ →₀ ℝ) : AtTopMatrixCondition G g β (AddSubmonoidIsFormCondition W evenEmbedding g β) :=
  (subgroupSubsetRange g β).mono fun _ hd => ⟨offPar_2 hd.1 hd.2, rfl⟩
theorem subgroupMono (g : stableGLModPow p j) {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : AtTopMatrixCondition G g 0 y :=
  (stableGL.atTopSubgroup g).mono fun d hd => ⟨offSubmoduleSize hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := leSucc h hG
    rw [valueEqZero_109, matrixEqZero]
    exact matrixEqZero_6 (disjointInProof (fun l => off _) d).symm (matrixCondition_16 nice.eqvRefl)
      ((rangeIdentity_22 nice hd).symm ▸ rangeImageRange nice.eqvRefl.eqv hd) on⟩
theorem finsuppSingle_4 (g : stableGLModPow p j) (i : ℕ) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • entropyFiltration W E)
    (hip : ∀ L, IsUniformLocal L → conePairing (x L) (G.up (j + 1) L) = ϱ * (j * windowMass η)) :
    AtTopMatrixCondition G g (Finsupp.single i ϱ) (x (evenForm (column g i))) := by
  filter_upwards [subgroupSubsetRange g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨finsuppEqMatrix hd.1 hi hx hle, ?_⟩
  have nice := leSucc h hG
  rw [matrixEqSum_13 h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (memSingletonSelfSubgroupZMod evenEmbedding g i), matrixIdentity (x _),
    ← matrixIdentity_223 nice.eqvRefl (Finset.mem_range.2 hi) (hx.aevalEqU (memSingletonSelfSubgroupZMod evenEmbedding g i)), ← rangeIdentity_22 nice hd.1]
  rfl
theorem AtTopMatrixCondition.box {g : stableGLModPow p j} {β β'} {u u' : W.M.F} (hu : AtTopMatrixCondition G g β u) (hu' : AtTopMatrixCondition G g β' u') :
    AtTopMatrixCondition G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', subgroupSubsetRange g β, subgroupSubsetRange g β'] with d a a' b b'
  exact (offPar h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem AtTopMatrixCondition.smul {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (c : ℝ≥0) : AtTopMatrixCondition G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨offPar_3 hd.1 c, by rw [sumGtIsomorphicEq, matrixIdentity_2, matrixIdentity_2, hd.2]⟩
theorem AtTopMatrixCondition.mvPolynomialNeIsHomogeneous {g : stableGLModPow p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, AtTopMatrixCondition G g β (u i)) (N : ℕ) : AtTopMatrixCondition G g β (grpOver u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, subgroupSubsetRange g β] with d a b
  have prec := grpOver_5 (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (matrixBound_32 h hG b.1 b.2 prec) ?_⟩
  have lower := (grpOverMembership u N).1 (coordBoxSum G d)
  rw [Finset.sum_congr rfl fun i hi => (matrixIdentity _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (matrixIdentity _ _)
theorem AtTopMatrixCondition.ringHomBound {g : stableGLModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopMatrixCondition G g (β v) (z v)) (s) :
    AtTopMatrixCondition G g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, subgroupSubsetRange g (∑ v ∈ C, β v)] with d a b
  have prec := sumMembership_8 (fun v hvImpl => (a v hvImpl).1) s
  refine ⟨prec, le_antisymm (matrixBound_32 h hG b.1 b.2 prec) ?_⟩
  rw [matrixIdentity_204 h hG b.1, ← Finset.sum_congr rfl fun v hvImpl => (a v hvImpl).2]
  exact sumBound_10 _
theorem AtTopMatrixCondition.move {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (g' : stableGLModPow p j) :
    AtTopMatrixCondition G (g' * g) β (stableGLToRenaming _ evenEmbedding g' • u) := by
  filter_upwards [hu, subgroupSubsetRange g β, stableGL.atTopSubgroup g', subgroupZModEqRangeRenaming h hG g'] with d a b hg' fix
  refine ⟨matrixZMod_17 b.1 b.2 hg' a.1, ?_⟩
  rw [← matrixZModEqMul, ← fix.1, subgroupZModEqMatrixZMod, matrixIdentity_11, matrixIdentity_11, a.2]
theorem AtTopMatrixCondition.congr {g g' : stableGLModPow p j} {β β'} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (e : AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W evenEmbedding g' β') :
    AtTopMatrixCondition G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((subgroupSubsetRange g β).and (subgroupSubsetRange g' β')).exists
  obtain ⟨τ, flip⟩ := existsSubgroupZModSubgroup W j d
  have e' : AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β = AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [AtTopMatrixCondition, RangeImageTopCondition, e, e'] using hu
theorem onesFinsuppEq (g g' : stableGLModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W evenEmbedding g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', sumGtIsomorphicEq, sumGtIsomorphicEq, finsuppIdentity_22, finsuppIdentity_22]
  refine congrArg _ (leAntisymmSetoidBoundEq (fun _ _ statement_eq_proof_type => funext fun i => evalIdentityLinearMapGt ?_ _ _ statement_eq_proof_type)
    fun _ _ statement_eq_proof_type => funext fun i => evalIdentityLinearMapGt ?_ _ _ statement_eq_proof_type)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem isClosedInProof_3 (g : stableGLModPow p j) : SmulBoxSpanDisjointUnionRightData (subInProof_15 G g) ∧ IsClosed (subInProof_15 G g) :=
  ⟨SmulBoxSpanDisjointUnionRightData.existsCharZeroIsAlgClosed_2 ⟨⟨0, valueEqZero_109 (W := W) ▸ monoOffPar h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))
theorem distIdentity_9 {g : stableGLModPow p j} {u u' : W.M.F} (hu : u ∈ subInProof_15 G g) (hu' : u' ∈ subInProof_15 G g) :
    dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' ∧ T.embed.mapFiltration (u ⊞₂ u') = T.embed.mapFiltration u ⊞₂ T.embed.mapFiltration u' ∧
      conePairing (T.embed.mapFiltration u) (T.embed.mapFiltration u') = conePairing u u' := by
  have norm : ∀ x, radius (T.embed.mapFiltration x) = radius x := fun x => (L2Filtration.matrixIdentity_18 _ _ _ x x).2
  have evalBoundInProof : LipschitzWith 1 T.embed.mapFiltration := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : conePairing x y ≤ conePairing (T.embed.mapFiltration x) (T.embed.mapFiltration y) := (L2Filtration.matrixIdentity_18 _ _ _ x y).1
      rw [integrableOnEqIoi, integrableOnEqIoi, norm, norm]
      linarith)
  have cont := evalBoundInProof.continuous
  have iso : dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.embed.mapFiltration q.1) (T.embed.mapFiltration q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.distIdentity_27 ?_).1
    filter_upwards [hx, hx', subgroupSubsetRange g β, subgroupSubsetRange g β'] with d a a' b b'
    exact (offPar h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, boxMidEq evalBoundInProof T.huMatrixEq iso, by rw [conePairing, conePairing, norm, norm, iso]⟩
theorem grpOverIdentity_4 {g : stableGLModPow p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ subInProof_15 G g) (N : ℕ) :
    T.embed.mapFiltration (grpOver u N) = grpOver (fun i => T.embed.mapFiltration (u i)) N :=
  grpOverIdentity_6 ((isClosedInProof_3 h hG g).1.projIdentitySmul isClosed_closure) (fun _ hx _ hy => (distIdentity_9 h hG T hx hy).1) hu N
theorem labEqCard {g : stableGLModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopMatrixCondition G g (β v) (z v)) (s) :
    T.embed.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => T.embed.mapFiltration (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [AtTopMatrixCondition.ringHomBound h hG C hz s, (eventually_all_finset C).2 hz, stableGL.atTopSubgroup g] with d a b hg
  rw [a.2, matrixIdentity_204 h hG hg, Finset.sum_congr rfl fun v hvImpl => (b v hvImpl).2]

end ArithmeticProofFramework.ResidueGeometry
