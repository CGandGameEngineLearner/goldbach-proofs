module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FinrankIdentityLowRange
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : stableGLModPow p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem evalIdentity_11 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : MixedSampleSpace) :
    linearForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coordVar q (ι l) ω) a := rfl

theorem linearIndependentGtFinsupp {R : Type} [CommRing R] (g : stableGL R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem isUnitEqFinsupp {R : Type} [CommRing R] [Nontrivial R] {g g' : stableGL R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linearIndependentGtFinsupp g s)
  let b' := (Module.Basis.span (linearIndependentGtFinsupp g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem submoduleIdentity_89 (hg : stableGL.ActsBelow g d) : Submodule.span (ZMod (p ^ (j + 1))) (column g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (column (1 : stableGLModPow p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (column (1 : stableGLModPow p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (column g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (VectorModPow p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem evalIdentityLinearMapGt {a : VectorModPow p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (column g '' s)) :
    IsDeterminedBy (linearForm _ ι a) fun ω (l : s) => vEqZero ι g l ω := fun ω ω' e => by
  rw [evalIdentity_11, evalIdentity_11]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem zModGt_6 {R : Type} [CommRing R] [Fintype R] {E : σ → MixedSampleSpace → R} (hE : IsUniformLocal fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : IsUniformLocal fun ω α => natDegreeNeEval (M α) E ω :=
  hE.comp (cardEqFintypeCardCardSubtype M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem coordGt_2 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → MixedSampleSpace → R} (hE : IsUniformLocal fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : IsUniformLocal (pairVariables (E a) (E b)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure SmoothSmoothBijContDiffOnData (x : PrimePowerFiltrationRule W (j + 1)) (m : ℝ) : Prop where
  eqvRefl : IsCenteredEquivariant x
  flat : Le x x
  succHG : Le x (entropyFiltration W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, IsUniformLocal E → x (fun ω => β * E ω) = x E
  mass : ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : PrimePowerFiltrationRule W (j + 1)) (g : stableGLModPow p j) (s : Finset ℕ) : W.M.F := boxSum s fun l => x (vEqZero ι g l)

variable {x y : PrimePowerFiltrationRule W (j + 1)} {m : ℝ}
theorem matrixZModEqMul_2 (hx : Eqv x) (g' : stableGLModPow p j) : stableGLToRenaming _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, spanIdentity_2]
  exact spanIdentity fun l _ => by rw [hx _ _ (memSingletonSelfSubgroupZMod ι g l), locEqMul]
theorem rangeImageRange (hx : Eqv x) (hg : stableGL.ActsBelow g d) : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (isClosedInProof _).1.spanInProof fun l hl =>
    (hx.aevalEqU (memSingletonSelfSubgroupZMod ι g l)).renamingZIdentity (dependsOnRangeImage ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem leSucc {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) :
    SmoothSmoothBijContDiffOnData (G.up (j + 1)) (j * windowMass η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.matrixGtIndicatorBase h j.le_succ
  ⟨a, b, c, d, e⟩

theorem isFiniteMeasureGtIndicatorIdentity (hx : IsCenteredEquivariant x) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y :=
  let ⟨one, ind⟩ := iffCardSubmoduleIndep.1 hE
  matrixConditionMembership ind fun α => ⟨hx.isCentered _ (one α), hx.eqv.aevalEqU (one α)⟩

theorem spanIdentity_76 (hx : SmoothSmoothBijContDiffOnData x m) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (boxSum Finset.univ fun α => x (natDegreeNeEval (M α) E)) = boxSum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (boxSum Finset.univ fun α => x (natDegreeNeEval (M α) E)) = boxSum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := isFiniteMeasureGtIndicatorIdentity hx.eqvRefl (zModGt_6 hE unit)
    obtain ⟨setInProof_5, hMemEqvRefl, mem', -⟩ := isFiniteMeasureGtIndicatorIdentity hx.eqvRefl (zModGt_6 hE unit')
    have row : natDegreeNeEval (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => natDegreeNeEval (M a) E ω + n • natDegreeNeEval (M b) E ω := by
      funext ω
      simp [natDegreeNeEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.spanIdentity_6 hab mem, hMemEqvRefl.spanIdentity_6 hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.valuationLeSize hx.eqvRefl.eqv hx.eqvRefl.eqv n (coordGt_2 (zModGt_6 hE unit) hab)]
    refine congrArg _ (spanIdentity fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (zModIsUnit ∅ P ⟨isUnit_one, spanIdentity fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [natDegreeNeEval, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (spanIdentity fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((iffCardSubmoduleIndep.1 (zModGt_6 hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [natDegreeNeEval, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem matrixConditionMembership_3 (hx : IsCenteredEquivariant x) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ l ∈ s, x (vEqZero ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y :=
  (isFiniteMeasureGtIndicatorIdentity hx (embeddingSubtypeGt ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem rowFlatEq (hx : SmoothSmoothBijContDiffOnData x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨logHeightLeLog p j⟩
  obtain ⟨i, M, hM, row⟩ := isUnitEqFinsupp e
  obtain ⟨𝒦, flat, mem, -⟩ := matrixConditionMembership_3 hx.eqvRefl ι g s
  obtain ⟨setInProof_5, hMemEqvRefl, mem', -⟩ := matrixConditionMembership_3 hx.eqvRefl ι g' s'
  have left : V ι x g s = boxSum Finset.univ fun α : s => x (vEqZero ι g α) :=
    flat.spanIdentity_28 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => conePairing z (x (vEqZero ι g l))).symm
  have right : V ι x g' s' = boxSum Finset.univ fun α : s => x (vEqZero ι g' (i α)) :=
    hMemEqvRefl.spanIdentity_28 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => conePairing z (x (vEqZero ι g' l))).symm.trans
        (i.sum_comp fun α => conePairing z (x (vEqZero ι g' α))).symm
  rw [left, right, ← spanIdentity_76 hx (embeddingSubtypeGt ι g s) hM]
  refine spanIdentity fun α _ => congrArg x (funext fun ω => ?_)
  rw [vEqZero, column, row, evalIdentity_11, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem rangeIdentity_22 (hx : SmoothSmoothBijContDiffOnData x m) (hg : stableGL.ActsBelow g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  rowFlatEq hx (submoduleIdentity_89 hg).symm

theorem matrixCondition_16 (hx : IsCenteredEquivariant x) : IsPolarToInvariants (V ι x g s) :=
  let ⟨_, flat, mem, topInProof_2⟩ := matrixConditionMembership_3 hx ι g s
  topInProof_2 _ (flat.spanMembership mem)
theorem spanMem (hx : Eqv x) : V ι x g s ∈ finrankIdentityLowRange W ι g :=
  evalIffSmul_3.spanInProof fun l _ => zMembership_6 (hx.aevalEqU (memSingletonSelfSubgroupZMod ι g l))

theorem matrixIdentity_223 (hx : IsCenteredEquivariant x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : IsFixedByStabilizer (vEqZero ι g i) u) :
    conePairing (V ι x g s) u = conePairing (x (vEqZero ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := matrixConditionMembership_3 hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (vEqZero ι g i) := by
    rw [boxMidIdentityEq, V, V, ← spanIdentity_4 (u := fun l => x (vEqZero ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => vEqZero ι g l ω) (vEqZero ι g i) :=
    (indepGt_10 ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : IsFixedByStabilizer (fun ω (l : s.erase i) => vEqZero ι g l ω) (V ι x g (s.erase i)) :=
    (submoduleMatrixIsClosed _).1.spanInProof fun l hl => (hx.eqv.aevalEqU (memSingletonSelfSubgroupZMod ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (distIdentity_2 ind (x' := 0) (matrixCondition_16 hx) (fun _ _ => (matrixEqZero_2 _).le) (by simpa using matrixCondition_16 hx) fix
    (submoduleMatrixIsClosed _).1.zero (hx.eqv.aevalEqU (memSingletonSelfSubgroupZMod ι g i)) hu).2.1
  rw [split, ← xIdentity u, this, matrixEqZero, zero_add, xIdentity]

theorem matrixEqSum_2 (hx : SmoothSmoothBijContDiffOnData x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    conePairing (V ι x g s) (AddSubmonoidIsFormCondition W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(sumGt ι g β).lowIdentity _ (spanMem hx.eqvRefl.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(coordSubgroupZMod ι g l).top, matrixIdentity_223 hx.eqvRefl (hβ hl) (submoduleMatrix_3 (memSingletonSelfSubgroupZMod ι g l).1), matrixIdentity,
    hx.mass _ (memSingletonSelfSubgroupZMod ι g l)]

theorem finsuppIdentity_46 : AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (entropyFiltration W) g s := by
  refine (sumGt ι g _).isomorphicImpl (CharZeroCondition_2.spanInProof evalIffSmul_3 fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := sumGt (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [finsuppIdentity_15, one_smul] at this

theorem spanIdentity_45 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) {A B : ℕ → MixedSampleSpace → ZMod (p ^ (j + 1))}
    (h : IsUniformLocal (pairVariables (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (boxSum s fun l => x (A l)) ⊞₂ (boxSum s fun l => y (B l)) = boxSum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : IsUniformLocal fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (uniqueApplySymmApply (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := iffCardSubmoduleIndep.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := matrixConditionMembership ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.isCentered _ (one (.inl l)), hx.eqv.aevalEqU (one (.inl l))⟩, ⟨hy.isCentered _ (one (.inr l)), hy.eqv.aevalEqU (one (.inr l))⟩])
  exact (flat.spanIdentity_5 (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem rangeIdentity_37 (hx : SmoothSmoothBijContDiffOnData x m) {τ : mixedRenamingGroup} (hτ : RenamingBothCondition (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V evenEmbedding x 1 (Finset.range d) ⊞₂ entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) =
      V submoduleSubfieldZMod_4 x 1 (Finset.range d) ⊞₂ entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  have one : stableGL.ActsBelow (1 : stableGLModPow p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, vEqZero ι (1 : stableGLModPow p j) l = coordVar _ (ι l) := finsuppEqCoord
  have valuationSubringInProof_122 := submoduleHA (coordGt_4 (logHeightLeLog p j) (Finset.range d))
  have existsMatrixFull : τ • V evenEmbedding x 1 (Finset.range d) =
      boxSum (Finset.range d) fun l => x fun ω => coordVar _ (submoduleSubfieldZMod_4 l) ω + coordVar _ (evenEmbedding l) ω := by
    rw [V, spanIdentity_2]
    refine spanIdentity fun l hl => ?_
    rw [hx.eqvRefl.eqv _ _ (memSingletonSelfSubgroupZMod evenEmbedding 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [existsMatrixFull, ← (rangeEqSubmoduleSize one).1, finsuppIdentity_46, V, V]
  simp only [co]
  rw [spanIdentity_45 (A := fun l => coordVar _ (submoduleSubfieldZMod_4 l)) hx.eqvRefl submoduleInProof_64 valuationSubringInProof_122,
    spanIdentity_45 (A := fun l ω => coordVar _ (submoduleSubfieldZMod_4 l) ω + coordVar _ (evenEmbedding l) ω) hx.eqvRefl submoduleInProof_64 (updateGt valuationSubringInProof_122)]
  refine spanIdentity fun l _ => hx.succHG _ _ ?_
  exact coordGt_2 (coordGt (logHeightLeLog p j) ⟨![submoduleSubfieldZMod_4 l, evenEmbedding l], by simp [Function.Injective, Fin.forall_fin_two,
    bothNe, (bothNe l l).symm]⟩) (zero_ne_one' (Fin 2))

end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
