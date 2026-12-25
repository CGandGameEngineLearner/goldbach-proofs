module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.ExistsSubalgebraAlgebraicIndependent
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MemInjInjectiveUnpairData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 PairwiseDisjointMemSigmaTheory
set_option warn.classDefReducibility false
universe u

section AddSubmonoidIsFormCondition_4
variable (P : RepresentedGaussianModel) {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) (β : κ → ℝ)
include hf hvImpl

private theorem normPlus {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {a b : κ → PartitionPath MixedAlphabetIndex}
    (ha : ∀ i, (a i).IsFiltrationOn I) (hb : ∀ i, (b i).IsFiltrationOn I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).IsFinitelySupportedFiltration := fun i => ⟨I, ha i⟩
  have hHSIdentity_5 : ∀ i, ((a i).add (b i)).IsFinitelySupportedFiltration := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, distIdentity_4, (P.rep.addEqRange aevalIffImpMap P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.coordLeWithZero aevalIffImpMap P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨hHSIdentity_5, hvImpl⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.subLeNorm aevalIffImpMap P.model (hHSIdentity_5 i) (plus i)
  · refine (hf.coordLeWithZero aevalIffImpMap P.model ⟨v, a, β⟩ _ ⟨plus, hvImpl⟩ hHSIdentity_5).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.subLeNorm aevalIffImpMap P.model (plus i) (hHSIdentity_5 i)

private theorem matrixNorm {m : ℕ} {I : Fin m → Finset MixedAlphabetIndex} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : MvPolynomialDenCondition I A) (𝓖 : MvPolynomialDenCondition I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → PartitionPath MixedAlphabetIndex} (hx : ∀ i j, (x i j).IsFiltrationOn (I j))
    (total : ∀ i, (𝓕.matrixInProof_44 𝓕.s (x i)).norm = (𝓖.matrixInProof_44 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.matrixInProof_44 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.matrixInProof_44 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.matrixInProof_44 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, supportEqAlgebraMap, hg⟩ := 𝓕.moveIdentity_8 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.matrixBiUnion (hx i) ht
  have hcovInProof := fun i => 𝓖.matrixBiUnion (hx i) mem
  have off := fun i => 𝓕.matrixBiUnion (hx i) (Finset.sdiff_subset (t := t))
  have hSdiffSubsetIdentity := fun i => 𝓖.matrixBiUnion (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.matrixInProof_44 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.matrixInProof_44 t (x i), β⟩ := by
    simpa only [FilteredColumnSystem.mapLabels, fun i => hg (x i) (hx i)] using
      hf.bGt.move ⟨v, fun i => 𝓕.matrixInProof_44 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, hvImpl⟩ supportEqAlgebraMap
  have sumMemSubmodule_2 : ∀ i, (𝓖.matrixInProof_44 (𝓖.s \ t.image e) (x i)).norm = (𝓕.matrixInProof_44 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.matrixIdentity_290 ht, 𝓖.matrixIdentity_290 mem] at sq
    rw [PartitionPath.normIdentity_10 (on i) (off i) (𝓕.disjointBiUnion ht),
      PartitionPath.normIdentity_10 (hcovInProof i) (hSdiffSubsetIdentity i) (𝓖.disjointBiUnion mem), ← hg (x i) (hx i),
      PartitionPath.IsFinitelySupportedFiltration.moveEqNorm ⟨_, on i⟩ supportEqAlgebraMap, add_right_inj] at sq
    exact (sq_eq_sq₀ (PartitionPath.normNonneg _) (PartitionPath.normNonneg _)).1 sq.symm
  have left := normPlus P hf hvImpl β (𝓕.disjointBiUnion ht) on off
  have right := normPlus P hf hvImpl β (𝓖.disjointBiUnion mem) hcovInProof hSdiffSubsetIdentity
  simp only [← 𝓕.matrixIdentity_290 ht, ← 𝓖.matrixIdentity_290 mem, matched, sumMemSubmodule_2] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.matrixInProof_44 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.matrixInProof_44 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.matrixInProof_44 𝓖.s (x i), β⟩)]

omit hf hvImpl in
private theorem matrixLeNorm {m : ℕ} {W : PosMoveAddData} (c : BlockCopies m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → PartitionPath MixedAlphabetIndex} (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    ((existsSubalgebraAlgebraicIndependent W c).matrixInProof_44 ((existsSubalgebraAlgebraicIndependent W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have sumMemSubmodule_2 : ((existsSubalgebraAlgebraicIndependent W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [existsSubalgebraAlgebraicIndependent]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(existsSubalgebraAlgebraicIndependent W c).matrixEqNorm_2 hx Finset.sdiff_subset, sumMemSubmodule_2, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [existsSubalgebraAlgebraicIndependent, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem matrixOfFn {m : ℕ} {W : PosMoveAddData} (c : BlockCopies m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, MemInjInjectiveUnpairData W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → PartitionPath MixedAlphabetIndex}
    (hx : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    |f ⟨v, fun i => W.matrixInProof_44 (c.pow (x i)), β⟩ - f ⟨v, fun i => W.matrixInProof_44 (PartitionPath.listSum (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := matrixNorm P hf hvImpl β (existsSubalgebraAlgebraicIndependent W c) (subInProof_9 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [matrixIdentity_338 W c (hx _), matrixIdentity_354 W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact matrixLeNorm c hδ (fun j => (h j).sumMemSubmodule_2) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← matrixIdentity_338 W c (hx i), ← matrixIdentity_354 W c (hx i), W.matrixEqNorm (c.ofFnInProof (hx i)).1,
      W.matrixEqNorm (c.ofFnInProof (hx i)).2, c.normEqOfFn (hx i)]
end AddSubmonoidIsFormCondition_4

private theorem diffLim (P : RepresentedGaussianModel) {f f' : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ),
      s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration → Tendsto (fun i => f (s.mapLabels (matrixNeNatAbs i).matrixInProof_44)) l (𝓝 (f' s))) : MatrixOfFnCondition f' := by
  intro m c ρ κ _ _ _ v x β hvImpl hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.ofFnInProof (hx i)).1, hvImpl⟩).sub
    (lim ⟨v, fun i => PartitionPath.listSum (List.ofFn (x i)), β⟩ ⟨fun i => (c.ofFnInProof (hx i)).2, hvImpl⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => atTopInProof_8 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => matrixOfFn P hf hvImpl β c hδ.le h hx
  have hTendstoGtSub : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hTendstoGtSub (eventually_mem_nhdsWithin.mono small)))

theorem existsUltrafilterFilter : ∃ W : ℕ → PosMoveAddData, PosMoveAddData.AtTopMeasureCondition W ∧ ∀ (P : RepresentedGaussianModel) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.IsAdmissibleTendstoCondition W 𝒰 J Δ → MatrixOfFnCondition J ∧ ∀ ℓ, ℓ.Prime → MatrixOfFnCondition (Δ ℓ) :=
  ⟨matrixNeNatAbs, filterUpwardsPowPos, fun P _ _ _ h𝒰 lim => ⟨diffLim P P.model.comapAlgebraMap h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => diffLim P (P.model.letIBGt hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end ArithmeticProofFramework
