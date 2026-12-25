module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ImageInjective

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j d : ℕ}

namespace SupportSingleSubsetIsDenseTheory
theorem rangeImageMemImageNe (q l l' : ℕ) : coordIndex q (evenEmbedding l) ≠ coordIndex q (submoduleSubfieldZMod_4 l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem rangeImageNotMem {q : ℕ} (l : ℕ) : coordIndex q (submoduleSubfieldZMod_4 l) ∉ coordIndices q evenEmbedding d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  rangeImageMemImageNe q l' l e
omit [Fact p.Prime] in
theorem shiftIdentity_8 {σ : mixedRenamingGroup} (hσ : RenamingRangeImageCondition p j d σ) {a : VectorModPow p j} (ha : a.support ⊆ Finset.range d) :
    moveVar σ (evenForm a) = (fun ω => evenForm a ω + linearForm _ submoduleSubfieldZMod_4 a ω) ∧ moveVar σ (linearForm _ submoduleSubfieldZMod_4 a) = linearForm _ submoduleSubfieldZMod_4 a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem indepRangeImage {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (evenForm (basisVec a : VectorModPow p j)) (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) :=
  indepInProof (dependsOnImageInjective evenEmbedding (s := {a}) Finsupp.support_single_subset) (dependsOnSubmoduleSize _)
    (disjointImageInjective (by simpa using ha))
theorem supportIdentity_15 (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}
omit h hG in
theorem comapBoundSubgroup {β : ℕ →₀ ℝ} {u : W.M.F} (hu : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) u)
    (hσ : ∀ σ, RenamingRangeImageCondition p j d σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) : RangeImageTopCondition d g β u :=
  ⟨⟨_, hu, rangeImageNotMem⟩, hu.comapBound, hσ⟩
include h hG
theorem finsuppEqMatrix (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    RangeImageTopCondition d g (Finsupp.single i 1) (mvPolynomialEqAeval G c (evenForm (column g i))) ∧
      conePairing (coordBoxSum G d) (mvPolynomialEqAeval G c (evenForm (column g i))) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single i 1)) := by
  have theta : ∀ ι, AddSubmonoidIsFormCondition W ι g (Finsupp.single i 1) = entropyFiltration W (linearForm _ ι (column g i)) := fun ι => by
    rw [spanIdentity_50 ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], spanIdentity_8]
  have u := submoduleZModFinrankIdentity_3 g i
  have u' := finrankIdentity_8 submoduleSubfieldZMod_4 g i
  have dep := fun ι => dependsOnRangeImage ι (hg.2 i hi)
  refine ⟨comapBoundSubgroup ((elimMemRange h hG u).2.renamingZIdentity (dep evenEmbedding)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (evenForm (column g i)) (linearForm _ submoduleSubfieldZMod_4 (column g i)) := indepInProof (dep evenEmbedding) (dep submoduleSubfieldZMod_4)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact rangeImageNotMem l')
    rw [theta, isometrySmulLipschitzWithEq, (exactsAddIdentity h hG).eqv σ _ u, locIdentity σ u'.1, (shiftIdentity_8 hσ (hg.2 i hi)).1,
      (shiftIdentity_8 hσ (hg.2 i hi)).2]
    exact exactsAddIdentity_2 h hG _ _ (indepIff.2 ⟨u, u', ind⟩)
  · have prod := fun y => matrixIdentity_102 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g (Finset.range d))
      (fun i _ => elimMemRange (c := i ∈ (∅ : Finset ℕ)) h hG (submoduleZModFinrankIdentity_3 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, rangeRenamingEqEmpty h hG hg, spanIdentity_24, (prod _ (matrixConditionIfCongr h hG u)).1, (prod _ (indRangeIdentity u (elimMemRange h hG u))).1,
      logIdentity_10 h hG u, matrixEqLog_2 h hG u]
    simp
theorem spanEqMatrix (hg : stableGL.ActsBelow g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : RangeImageTopCondition d g β (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) ∧
      conePairing (coordBoxSum G d) (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [spanIdentity_50 evenEmbedding g hβ, spanEqZero, spanEqZero]
    refine ⟨comapBoundSubgroup (isClosedInProof _).1.zero fun σ _ => ?_, rfl⟩
    rw [spanIdentity_50 submoduleSubfieldZMod_4 g hβ, spanEqZero, boxEqTop, valueEqZero_4]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := supportIdentity_15 s
    have hs' := (Finset.subset_insert a s).trans hs
    have sumBound := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := finsuppEqMatrix h hG hg (Finset.mem_range.1 sumBound) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := offPar h hG hg (Finsupp.support_single_subset.trans (by simpa using sumBound)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(submoduleZModGt_2 h hG g _ c).insertUpdate ha, e]
    exact ⟨this.1, this.2.1⟩
theorem onePointEqMatrix {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    RangeImageTopCondition d' g β (subspaceFiltration G BsImpl d) ∧ conePairing (coordBoxSum G d') (subspaceFiltration G BsImpl d) = conePairing (coordBoxSum G d') (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  obtain ⟨k, s, ha⟩ := spanIdentity_27 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, AddSubmonoidIsFormCondition W ι g β = AddSubmonoidIsFormCondition W ι k β := fun ι => by
    rw [spanIdentity_50 ι g hβ', spanIdentity_50 ι k hβ', ← submoduleSizeEqSpan ι hg, ← submoduleSizeEqSpan ι ha.1]
  rw [onePointIdentity_3 h hG ha, RangeImageTopCondition, theta, theta]
  exact spanEqMatrix h hG (subalgebraInProof_33 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)}
include h hG
theorem onePointEqMatrix_2 (hB : BsImpl ≤ coordSubspace p d) {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    RangeImageTopCondition d g β (subspaceFiltration G BsImpl d) ∧ conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) :=
  onePointEqMatrix h hG hB hg hβ le_rfl
theorem matrixIdentity_129 (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) :
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d) = conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d) := by
  obtain ⟨β, supp, hβ⟩ := supportIdentity_15 (Finset.range d)
  obtain ⟨p₁, i₁⟩ := onePointEqMatrix_2 h hG hB (submoduleEqElim d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := onePointEqMatrix_2 h hG hB' (submoduleEqElim d) β (by simpa using hβ)
  exact (offPar h hG (submoduleEqElim d) supp supp p₁ p₂ i₁ i₂).2.2

theorem rangeRenamingOnePoint {d₀ : ℕ} (hB : BsImpl ≤ coordSubspace p d₀) : UnifSqIntegrableDiff (coordBoxSum G) (subspaceFiltration G BsImpl) := by
  refine eventuallyLeConstMono (y := subspaceFiltration G BsImpl d₀) (y' := coordBoxSum G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (finsuppSupportedMonoLe hd)
    have mem := elimMemRange (c := False) h hG (submoduleZModFinrankIdentity_3 1 d)
    rw [addIdentity_53 G not_false] at mem
    have zero : ∀ y : W.M.F, IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) y → conePairing (G.up (j + 1) (evenForm (basisVec d))) y = 0 :=
      fun y => matrixEqZero_3 (indepRangeImage Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (matrixNonneg_2 h hG hd').2.1
    have f₂ := (matrixNonneg_2 h hG (bot_le (a := coordSubspace p d))).2.1
    rw [← ih, ← onePointEqRangeRenaming h hG, ← onePointEqRangeRenaming h hG, onePointIdentity_6 h hG hd', onePointIdentity_6 h hG bot_le]
    refine measureIdentity_17 _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((submoduleMatrixIsClosed _).1.box _ f₁ _ f₂), add_zero]
theorem rangeRenamingGtRange (g : stableGLModPow p j) (i : ℕ) : UnifSqIntegrableDiff (coordBoxSum G) fun d => columnBoxSum G g ((Finset.range d).erase i) := by
  refine eventuallyLeConstMono (y := 0) (y' := G.up (j + 1) (evenForm (column g i))) ?_
  filter_upwards [stableGL.atTopSubgroup g, eventually_gt_atTop i] with d hg hi
  rw [rangeRenamingEqEmpty h hG hg, spanIdentity_24, (submoduleZModGt_2 h hG g _ _).erase (Finset.mem_range.2 hi),
    ← measureIdentity_17 (columnBoxSum G g ((Finset.range d).erase i)) 0 _ (by simp), xIdentity]
  rfl

end ArithmeticProofFramework.ResidueGeometry
