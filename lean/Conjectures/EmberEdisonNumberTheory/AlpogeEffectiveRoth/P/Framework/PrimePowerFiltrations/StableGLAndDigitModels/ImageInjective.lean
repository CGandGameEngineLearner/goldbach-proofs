module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MvPolynomialEqAeval

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
abbrev imageInjective (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex := s.image fun l => coordIndex q (ι l)
theorem injectiveGt_2 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => coordIndex q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjointImageInjective {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (imageInjective q ι s) (imageInjective q ι t) :=
  (Finset.disjoint_image (injectiveGt_2 q ι)).2 h
theorem dependsOnImageInjective {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (linearForm q ι a) (imageInjective q ι s : Set MixedAlphabetIndex) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [coordVar, coordVar, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem submoduleSize_2 {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) : IsDeterminedBy Z (submoduleSize I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) := fun _ _ e => funext fun n => e n n.2
theorem topEqSubmoduleSize_2 (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).top W = entropyFiltration W (submoduleSize I) := rfl
theorem oneSmulSubringEq (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).existsCharZeroIsAlgClosed W = negCoordinateFiltration W I := one_smul _ _
theorem subringIff_3 {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y ↔ RenamingDisjointCondition I y := by
  rw [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul, inv_one, one_smul]
theorem submoduleSizeIdentity_7 {γ : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (h : Renaming γ.1 I) :
    γ • entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize I) ∧ γ • negCoordinateFiltration W I = negCoordinateFiltration W I := by
  refine ⟨?_, (FamElimInrDepNilData.subIdentityBackEq (B := ⟨γ, I⟩) (B' := .cardLeMul I) h.valuationBoundIdentity.2).trans (oneSmulSubringEq I)⟩
  rw [← FamElimInrDepNilData.topEqSubmoduleSize ⟨γ, I⟩, FamElimInrDepNilData.top, FamElimInrDepNilData.existsArithmeticAbelianHeights, h.valuationBoundIdentity.1]
  rfl

theorem matrixZModIdentity_21 {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {a : VectorModPow p j} (ha : IsUniformLocal (linearForm _ ι a)) :
    stableGLToRenaming _ ι g • x (linearForm _ ι a) = x (linearForm _ ι (g.1 a)) := by rw [hx _ _ ha, matrixZModIdentity_2 ι (logHeightLeLog p j)]
theorem finrankIdentity_8 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (linearForm _ ι (column g l)) := by
  rw [← matrixZModIdentity_2 ι (logHeightLeLog p j), finsuppEqCoord]
  exact ((iffCardSubmoduleIndep.1 (coordGt (logHeightLeLog p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).locInProof _
theorem topEqFinrankIdentity_2 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod ι g l).top W = entropyFiltration W (linearForm _ ι (column g l)) := by
  rw [← matrixZModIdentity_21 eqvSubmodule ι g (a := basisVec l) (finrankIdentity_8 ι 1 l), finsuppEqCoord, ← (coordInProof (logHeightLeLog p j) (ι l)).top,
    ← (FamElimInrDepNilData.moveEqTop _ _).1, FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul, mul_one, matrixZModSubgroupZMod]
theorem submoduleSizeEqSpan_2 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    entropyFiltration W (submoduleSize (imageInjective q ι s)) = boxSum s fun l => entropyFiltration W (submoduleSize {coordIndex q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      entropyFiltration W (submoduleSize (imageInjective q ι t.toFinset)) = (t.map fun l => entropyFiltration W (submoduleSize {coordIndex q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (leAntisymmSetoidBoundEq (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (valueEqZero_20 ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, imageInjective, Finset.image_union, submoduleSizeIdentity_2 (disjointImageInjective (by simpa using ha)),
        ih ht, imageInjective, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem matrixZModEqSpan (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) :
    stableGLToRenaming _ ι g • entropyFiltration W (submoduleSize (imageInjective (p ^ (j + 1)) ι s)) = boxSum s fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  rw [submoduleSizeEqSpan_2, spanIdentity_2]
  exact spanIdentity fun l _ => ((matrixZModSubgroupZMod ι g l).topEqSubmoduleSize.symm).trans (topEqFinrankIdentity_2 ι g l)
theorem submoduleSizeEqSpan (ι : ℕ ↪ ℕ) {g : stableGLModPow p j} {d : ℕ} (hg : stableGL.ActsBelow g d) :
    entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) ι d)) = boxSum (Finset.range d) fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  rw [← matrixZModEqSpan, ← (submoduleSizeIdentity_7 (renamingMatrixZMod ι (logHeightLeLog p j) hg)).1]
  rfl
theorem spanIdentity_50 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    AddSubmonoidIsFormCondition W ι g β = boxSum s fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [AddSubmonoidIsFormCondition, supp]
  exact spanIdentity fun l hl => by simp [subMembership, hβ, hl, topEqFinrankIdentity_2, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem indRangeIdentity {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {x : W.M.F} (hx : IsPolarToInvariants x ∧ IsFixedByStabilizer E x) :
    SubmoduleTopMatrixConditionFixData E x (entropyFiltration W E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  refine ⟨hx.1, matrixCondition hE.1, ?_, hx.2, submoduleMatrix_3 hE.1⟩
  simpa [hB.top] using (matrixCondition_5 B.topInProof ⟨B.topInProof_2.1, B.subringTop.1.monoSubsetUnionLeft⟩ ⟨B.topInProof_2.2, B.subringTop.2.monoSubsetUnionLeft⟩ hx.1
    (FamElimInrDepNilData.topInProof_3 (hx.2.on hB.ge)) 1).1

variable {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : MixedSampleSpace → ZMod (p ^ (j + 1))}
include h hG
theorem matrixConditionIfCongr (hL : IsUniformLocal L) : SubmoduleTopMatrixConditionFixData L (mvPolynomialEqAeval G c L) (mvPolynomialEqAeval G c' L) := by
  have detEqUniv : IsPolarToInvariants (lowDigitExtension G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.matrixIdentity_57 h hL).2.2 1 1
  refine ⟨(elimMemRange h hG hL).1, (elimMemRange h hG hL).1, ?_, (elimMemRange h hG hL).2, (elimMemRange h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show mvPolynomialEqAeval G c' L = mvPolynomialEqAeval G c L from if_congr e.symm rfl rfl]
    exact (addIdentitySmul (elimMemRange h hG hL).1 (elimMemRange h hG hL).2).box
  · by_cases hc : c
    · rwa [iteEqLeftIteEqRightEq G hc, addIdentity_53 G (by tauto)]
    · rwa [addIdentity_53 G hc, iteEqLeftIteEqRightEq G (by tauto), boxMidIdentityEq]
theorem logIdentity_10 (hL : IsUniformLocal L) : conePairing (mvPolynomialEqAeval G c L) (mvPolynomialEqAeval G c' L) = j * windowMass η + if c ∧ c' then Real.log p else 0 := by
  have detEqUniv := (hG.matrixIdentity_57 h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [mvPolynomialEqAeval, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [matrixEqPow, (hG.matrixEqLog h hL).2, add_comm]
  · rw [detEqUniv, add_zero]
  · rw [matrixIdentity, detEqUniv, add_zero]
  · rw [matrixEqPow, hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ)), add_zero]
theorem matrixEqLog_2 (hL : IsUniformLocal L) : conePairing (mvPolynomialEqAeval G c L) (entropyFiltration W L) = j * windowMass η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [mvPolynomialEqAeval, hc, ite_true, ite_false]
  · rw [matrixIdentity, (hG.matrixEqLog h hL).1, add_comm]
  · rw [matrixIdentity, (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem rangeEqCard_3 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem matrixConditionGtSubmoduleZMod (g : stableGLModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (column g i).support ⊆ t) : IsPolarToInvariants (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) :=
  ⟨(matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g s) fun i _ => matrixConditionIfCongr (c' := True) h hG (submoduleZModFinrankIdentity_3 g i)).1,
    (submoduleMatrixIsClosed _).1.spanInProof fun i hi =>
      (elimMemRange h hG (submoduleZModFinrankIdentity_3 g i)).2.mono (submoduleSize_2 (dependsOnImageInjective evenEmbedding (ht i hi)))⟩
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ}
include h hG
theorem SupportSingleSubsetIsDenseTheory.rangeRenamingEqEmpty {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) : coordBoxSum G d = adaptedBoxSum G g ∅ d :=
  rowHaEq h hG (emptySubsetSubgroup hg) (emptySubsetSubgroup (submoduleEqElim d))
theorem onePointEqRangeRenaming : subspaceFiltration G ⊥ d = coordBoxSum G d := (onePointIdentity_3 h hG (emptySubsetSubgroup (submoduleEqElim d))).trans rfl
theorem onePointIdentity_6 (hB : BsImpl ≤ coordSubspace p d) : subspaceFiltration G BsImpl (d + 1) = subspaceFiltration G BsImpl d ⊞₂ G.up (j + 1) (evenForm (basisVec d)) := by
  obtain ⟨g, s, ha⟩ := spanIdentity_27 (j := j) hB
  rw [onePointIdentity_3 h hG ha, onePointIdentity_3 h hG (ha.mono d.le_succ), spanIdentity_24, Finset.range_add_one,
    (submoduleZModGt_2 h hG g _ _).insertUpdate Finset.notMem_range_self, boxMidIdentityEq,
    addIdentity_53 G fun hd => Finset.notMem_range_self (ha.2.1 hd), column, ha.1.1 d le_rfl, spanIdentity_24]
theorem matrixNonneg_2 (hB : BsImpl ≤ coordSubspace p d) :
    IsPolarToInvariants (subspaceFiltration G BsImpl d) ∧ IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) (subspaceFiltration G BsImpl d) ∧ ∀ u, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (subspaceFiltration G BsImpl d) u := by
  obtain ⟨g, s, ha⟩ := spanIdentity_27 (j := j) hB
  have basic := matrixConditionGtSubmoduleZMod h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [onePointIdentity_3 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [matrixIdentity]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (matrixBound_2 u _ _)
  rw [matrixIdentity]
  exact matrixNonneg (exactsAddIdentity (c := i ∈ s) h hG) (iioLePow h hG id) (submoduleZModFinrankIdentity_3 g i) hu
theorem matrixZModEqOnePoint (hB : BsImpl ≤ coordSubspace p d) {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) (hB' : ∀ a, reduceModP a ∈ BsImpl ↔ reduceModP (g.1 a) ∈ finrankZModSubmodule) :
    stableGLToRenaming _ evenEmbedding g • subspaceFiltration G BsImpl d = subspaceFiltration G finrankZModSubmodule d := by
  obtain ⟨k, s, ha⟩ := spanIdentity_27 (j := j) hB
  rw [onePointIdentity_3 h hG ha, onePointIdentity_3 h hG (ha.move hg hB'), spanIdentity_24, spanIdentity_2]
  exact spanIdentity fun i _ => matrixZModIdentity_21 (exactsAddIdentity h hG).eqv evenEmbedding g (submoduleZModFinrankIdentity_3 k i)
theorem matrixEqFinrank (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) : conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d) =
    d * (j * windowMass η) + Module.finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) * Real.log p ∧
    subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d ⊞₂ subspaceFiltration G (BsImpl ⊓ finrankZModSubmodule) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := existsSubgroupZMod (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g (Finset.range d))
    fun i _ => matrixConditionIfCongr (c := i ∈ t) (c' := i ∈ t') h hG (submoduleZModFinrankIdentity_3 g i)
  rw [onePointIdentity_3 h hG a, onePointIdentity_3 h hG a', onePointIdentity_3 h hG sup, onePointIdentity_3 h hG inf, spanIdentity_24, spanIdentity_24, spanIdentity_24, spanIdentity_24, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrankEqCard_2, ← rangeEqCard_3 inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, spanIdentity fun i _ => ?_⟩
  · simp only [logIdentity_10 h hG (submoduleZModFinrankIdentity_3 g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [mvPolynomialEqAeval, hi, hi', boxMidIdentityEq]
theorem SupportSingleSubsetIsDenseTheory.matrixIdentity_212 (hB : BsImpl ≤ coordSubspace p d) : conePairing (subspaceFiltration G BsImpl d) (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) =
    conePairing (subspaceFiltration G BsImpl d) (Vf G d) := by
  rw [Vf, (matrixEqFinrank h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := spanIdentity_27 (j := j) hB
  rw [onePointIdentity_3 h hG a, submoduleSizeEqSpan evenEmbedding a.1, spanIdentity_24, a.finrankEqCard_2, ← rangeEqCard_3 a.2.1,
    (matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g (Finset.range d))
      fun i _ => indRangeIdentity (submoduleZModFinrankIdentity_3 g i) (elimMemRange h hG (submoduleZModFinrankIdentity_3 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => matrixEqLog_2 h hG (submoduleZModFinrankIdentity_3 g i)
theorem matrixEqMul_3 (hB : BsImpl ≤ coordSubspace p d) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    conePairing (subspaceFiltration G BsImpl d) (G.up (j + 1) (evenForm a)) = j * windowMass η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finrankIdentityEqA_2 hB ha sumBound
  rw [onePointIdentity_3 h hG ad, spanIdentity_24, ← addIdentity_53 G not_false, (matrixIdentity_102 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g _)
    (fun i _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g i)) (Finset.mem_range.2 hi) (matrixConditionIfCongr h hG (submoduleZModFinrankIdentity_3 g i))).1,
    logIdentity_10 h hG (submoduleZModFinrankIdentity_3 g i)]
  simp
theorem SupportSingleSubsetIsDenseTheory.matrixEqMul_36 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    conePairing (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) (G.up (j + 1) (evenForm a)) = j * windowMass η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finrankIdentityEqA_2 (BsImpl := ⊥) bot_le ha sumBound
  have u := submoduleZModFinrankIdentity_3 g
  rw [submoduleSizeEqSpan evenEmbedding ad.1, ← addIdentity_53 G not_false, (matrixIdentity_102 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g _)
    (fun i _ => ⟨matrixCondition (u i).1, submoduleMatrix_3 (u i).1⟩) (Finset.mem_range.2 hi) (indRangeIdentity (u i) (elimMemRange h hG (u i))).symm).1,
    matrixIdentity, matrixEqLog_2 h hG (u i)]
  simp
theorem submoduleZModEqOnePoint {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    lowDigitExtension G (evenForm a) ⊞₂ coordBoxSum G d = subspaceFiltration G (Submodule.span (ZMod p) {reduceModP a}) d ⊞₂ G.up (j + 1) (evenForm a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := finrankIdentityEqA_2 (BsImpl := ⊥) bot_le ha sumBound
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (matrixIdentity_102 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g _)
    (fun i _ => elimMemRange (c := i ∈ t) h hG (submoduleZModFinrankIdentity_3 g i)) (Finset.mem_range.2 hi)
    (matrixConditionIfCongr (c' := c) h hG (submoduleZModFinrankIdentity_3 g i))).2
  rw [onePointIdentity_3 h hG (submoduleSpanInProof_3 ad.1 hi), rangeRenamingEqEmpty h hG ad.1, boxMidIdentityEq, ← iteEqLeftIteEqRightEq G trivial, ← addIdentity_53 G not_false,
    spanIdentity_24, spanIdentity_24, prod, prod]
  refine spanIdentity fun i' _ => ?_
  by_cases e : i' = i <;> simp [mvPolynomialEqAeval, e, boxMidIdentityEq]

end ArithmeticProofFramework.ResidueGeometry
