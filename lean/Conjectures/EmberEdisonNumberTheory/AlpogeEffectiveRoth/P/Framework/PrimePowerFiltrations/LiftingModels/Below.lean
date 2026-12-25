module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.SpanRangeSubgroupZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem Submodule

section tagInProof_12
variable {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subSubmoduleSystemGt (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    subInProof_85 t (fun i => if c i then x i else y i) α =
      subInProof_85 (fun k i => if c i then t k i else 0) x α ⊔ subInProof_85 (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, SubmoduleSystem.Sub.columnImage (fun _ : κ => (0 : K)) U = ⊥ := fun U => SubmoduleSystem.Sub.matrixEqBot U
  simp only [subInProof_85, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem appCone_2 (ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), rank (M := N) (ψ.app ι S) = rank S) {a b : N.F} (o : L2Filtration.IsOpposite a b)
    (ha : mapFiltration ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i) (k : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b (y i))
    (k' : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x' i) ∧ L2Filtration.PairingsCancelOnSteps a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : rank (subInProof_85 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      rank (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : L2Filtration.IsOpposite a (mapFiltration ψ (hψ Unit) b) := by simpa only [ha] using (coneIff ψ (hψ Unit)).2 o
  have existsMatrixFull : ∀ {z}, L2Filtration.PairingsCancelOnSteps a b z → L2Filtration.PairingsCancelOnSteps a (mapFiltration ψ (hψ Unit) b) (mapFiltration ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using FiniteMassSubmoduleSystem.coneInProof_4 ψ (hψ Unit) o hz
  rw [← hψ κ (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α), appMatrix_2 ψ (hψ Unit)]
  simp only [apply_ite (mapFiltration ψ (hψ Unit)), FiniteMassSubmoduleSystem.coneIdentity, hx, hy, subSubmoduleSystemGt]
  exact submoduleSystemSub_7 o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ existsMatrixFull (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ existsMatrixFull (k i).2⟩)
    _ _ α α
end tagInProof_12

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem subalgebraInProof_33 {R : Type} [CommRing R] {g : stableGL R} {d d' : ℕ} (h : stableGL.ActsBelow g d) (hd : d ≤ d') : stableGL.ActsBelow g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | hgeImpl
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i hgeImpl]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem toLinearMapBound {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) : (coordSubspace p d).map g.1.toLinearMap ≤ coordSubspace p d := by
  nth_rw 1 [coordSubspace]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact supportIff_3.2 (h.2 i (by simpa using hi))
theorem toLinearMapIdentity_5 {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) (h' : stableGL.ActsBelow g⁻¹ d) :
    (coordSubspace p d).map g.1.toLinearMap = coordSubspace p d :=
  le_antisymm (toLinearMapBound h) fun v hvImpl => ⟨_, toLinearMapBound h' (mem_map_of_mem hvImpl), g.1.apply_symm_apply v⟩

theorem spanIdentity_32 (d d' : FpSpace p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : FpSpace p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : FpSpace p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.intermediateFieldGt (d₀ : ℕ) : Tag p → Submodule (ZMod p) (FpSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ coordSubspace p d₀
def Tag.BelowInProof (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ coordSubspace p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.tagAtTop : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.BelowInProof d₀
  | .inl d => vMembership_8 d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.BelowInProof.coordLeWithZero {d₀ : ℕ} : ∀ {τ : Tag p}, τ.BelowInProof d₀ → τ.intermediateFieldGt d₀ ≤ coordSubspace p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.moveEqToLinearMap {d₀ : ℕ} {g : eventuallyFixingGL p} (hg : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀) :
    ∀ τ : Tag p, (τ.move g).intermediateFieldGt d₀ = (τ.intermediateFieldGt d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.intermediateFieldGt, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.intermediateFieldGt, Tag.intermediateFieldGt, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)) [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l)
  (hG : IsGoodRule D η l j G)
include h hG

theorem moveSubgroupZModEq {d₀ : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d₀) {g' : FpSpace p ≃ₗ[ZMod p] FpSpace p}
    (lift : ∀ a, g' (reduceModP a) = reduceModP (g.1 a)) {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d₀)
    (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (e : finrankZModSubmodule = BsImpl.map g'.toLinearMap) :
    T.b.smul g (lowOnePoint T BsImpl) = lowOnePoint T finrankZModSubmodule ∧ T.b.smul g (existsIsUnitFactorial T d₀ BsImpl) = existsIsUnitFactorial T d₀ finrankZModSubmodule := by
  have move : ∀ d, d₀ ≤ d → (stableGLAction W j).smul g (subspaceFiltration G BsImpl d) = subspaceFiltration G finrankZModSubmodule d := fun d hd => by
    rw [subgroupZModEqMatrixZMod]
    refine matrixZModEqOnePoint h hG (hB.trans (finsuppSupportedMonoLe hd)) (subalgebraInProof_33 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [existsIsUnitFactorial, T.stepEq, move d₀ le_rfl, existsIsUnitFactorial]⟩
  rw [lowOnePoint, T.act_low g _ (rangeRenamingOnePoint h hG hB), lowOnePoint,
    T.lowIdentity_2 (rangeRenamingOnePoint h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem belowEqIsLeft {d₀ : ℕ} : ∀ {τ : Tag p}, τ.BelowInProof d₀ →
    Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d})) (fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) τ =
      if τ.isLeft then lowOnePoint T (τ.intermediateFieldGt d₀) else existsIsUnitFactorial T d₀ (τ.intermediateFieldGt d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => linearMapIdentity_3 T h hG φ.2 hφ

theorem matrixConditionGtFinsuppSingle : MatrixCondition_17 (Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d})) fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : stableGL (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((stableGL.atTopSubgroup g₀).and (stableGL.atTopSubgroup g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.tagAtTop (a i)).and (Tag.tagAtTop (Tag.move g (a i))))).exists
  obtain ⟨grpOver, -, hEqInProof_34, lift⟩ := subgroupIdentity (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have leRfl_3 : ∀ v, g.1 (reduceModP v) = reduceModP (g₁.1 v) := fun v => by rw [← hEqInProof_34, e]
  have mapA : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀ := toLinearMapIdentity_5 in₁ in₂
  have move := fun i => moveSubgroupZModEq T h hG hg₁ leRfl_3 (below i).1.coordLeWithZero (below i).2.coordLeWithZero (Tag.moveEqToLinearMap mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => belowEqIsLeft T h hG (below i).1, fun i => belowEqIsLeft T h hG (below i).2, left]
  exact appCone_2 (T.b.hom g₁) (T.b.rank_hom_app g₁) (leRfl_11 T h hG d₀)
    (moveSubgroupZModEq T h hG hg₁ leRfl_3 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨eventuallyGeAtTopMono T h hG (below i).1.coordLeWithZero, leRflEventuallyGeAtTop T h hG (below i).1.coordLeWithZero⟩)
    (fun i => ⟨eventuallyGeAtTopMono T h hG (below i).2.coordLeWithZero, leRflEventuallyGeAtTop T h hG (below i).2.coordLeWithZero⟩) _ t α

theorem spanZMod {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    L2Filtration.IsOpposite (lowOnePoint T (span (ZMod p) {d})) (T.embed.mapFiltration (hyperplaneFiltration D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((vMembership_8 d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [linearMapIdentity_3 T h hG hφ h₂]
  refine elimLam T h hG hB inf_le_right ?_ (linearMapIdentity_4 hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem spanGtFinsuppSingle : SubfieldMatrixConditionElimTagData (fun d => lowOnePoint T (span (ZMod p) {d})) fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ) := by
  have e₀ := eventuallyGtAtTopMono (p := p) 0
  have e₁ := eventuallyGtAtTopMono (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → coordFunctional p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → coordFunctional p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ coordSubspace p 2 := finsuppSingleMemSupportedMem (by omega)
  have m₁ : e p 1 ∈ coordSubspace p 2 := finsuppSingleMemSupportedMem (by omega)
  have line : ∀ {v}, v ∈ coordSubspace p 2 → span (ZMod p) {v} ≤ coordSubspace p 2 := (span_singleton_le_iff_mem _ _).2
  have finSuccEquivGtScalarColumnImage : ∀ {v : FpSpace p}, coordFunctional p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} hvImpl => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at hvImpl)).2 fun hm => hvImpl ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [coordFunctional, e]
  have hFinsuppLapplyIdentity_3 := finSuccEquivGtScalarColumnImage (v := e p 0) (by simp [coordFunctional, e])
  have sup : ∀ {φ : FpDual p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ coordSubspace p 2 ⊔ LinearMap.ker (coordFunctional p 1) ⊓ coordSubspace p 2 = coordSubspace p 2 := fun hφ => by
    rw [sup_comm]
    exact linearMapIdentity_4 inf_le_right (v := e p 0) ⟨by simp [coordFunctional, e], m₀⟩ hφ
  have hSupIdentity_5 := sup (φ := coordFunctional p 0) (by simp [coordFunctional, e])
  have hMatrixEqZero := matrixEqZero_38 T h hG (line m₀) (line m₁) hFinsuppLapplyIdentity_3
  refine ⟨by simpa using botEqZero_3 T h hG, matrixConditionGtFinsuppSingle T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    valueEqZero_153 T h hG (line m₀), spanZMod T h hG e₀ (by simp [coordFunctional, e]), hMatrixEqZero, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [linearMapIdentity_3 T h hG hφ hd, linearMapIdentity_3 T h hG ((iffNeEqSmulEqZero hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [hMatrixEqZero, zero_add] using
      (spanZMod T h hG e₁ (d := e p 1) (by simp [coordFunctional, e])).matrixNonpos (lowOnePoint T (span (ZMod p) {e p 0}))
  · rw [linearMapIdentity_3 T h hG e₁ s₁]
    exact matrixNonneg_7 T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [coordFunctional, e], m₀⟩) inf_le_right
  · rw [linearMapIdentity_3 T h hG e₀ s₀, linearMapIdentity_3 T h hG e₁ s₁]
    exact matrixIdentity_156 T h hG inf_le_right inf_le_right hSupIdentity_5
  · rw [hBSupLeEq T h hG (line (add_mem m₀ m₁)) (line m₁) (finSuccEquivGtScalarColumnImage (by simp [coordFunctional, e])),
      hBSupLeEq T h hG (line m₀) (line m₁) hFinsuppLapplyIdentity_3, spanIdentity_32]
  · rw [linearMapIdentity_3 T h hG e₀ s₀, linearMapIdentity_3 T h hG e₁ s₁, linearMapIdentity_3 T h hG addIdentityZMod (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], onePointIdentity_11 T h hG inf_le_right inf_le_right,
      onePointIdentity_11 T h hG inf_le_right inf_le_right, hSupIdentity_5, sup (by simp [coordFunctional, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
