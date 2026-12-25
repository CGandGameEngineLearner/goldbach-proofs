module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.SubmoduleZModEqMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
private def spanSubmoduleZMod_2 (D : PrimeDigitModel W) (η l : ℝ) (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (boxSum t (fun a => mvPolynomialEqAeval G (a ≠ i) (evenForm (column g a))) ⊞₂ boxSum t fun a => offWindowHighDigits D η l j (evenForm (column 1 a))) ⊞₂
    negCoordinateFiltration W (imageInjective (p ^ (j + 1)) evenEmbedding t)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem submoduleMatrixGtSubmoduleZMod (hg : ∀ a, (column g a).support ⊆ {a, i}) (hi : i ∈ t) :
    IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum t fun a => mvPolynomialEqAeval G (a ≠ i) (evenForm (column g a))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum t fun a => offWindowHighDigits D η l j (evenForm (column 1 a))) :=
  ⟨(matrixConditionGtSubmoduleZMod h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (matrixConditionGtSubmoduleZMod_2 h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem imageInjective_2 (hg : ∀ a, (column g a).support ⊆ {a, i}) (hi : i ∈ t) :
    RenamingDisjointCondition (imageInjective (p ^ (j + 1)) evenEmbedding t) (spanSubmoduleZMod_2 D η l G g i t) :=
  have cone := (isClosedInProof (X := W.M.F) (imageInjective (p ^ (j + 1)) evenEmbedding t)).1
  cone.box _ (cone.box _ ((submoduleMatrixGtSubmoduleZMod h hG hg hi).1.renamingZIdentity (dependsOnSubmoduleSize _)) _
    ((submoduleMatrixGtSubmoduleZMod h hG hg hi).2.renamingZIdentity (dependsOnSubmoduleSize _))) _ (oneSmulSubringEq (W := W) _ ▸ subringIff_3.1 (FamElimInrDepNilData.subringTop _).2)
private theorem insertIdentity_5 (hg : ∀ a, (column g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : column g a = basisVec a) : spanSubmoduleZMod_2 D η l G g i (insert a t) = spanSubmoduleZMod_2 D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := submoduleMatrixGtSubmoduleZMod h hG hg hi
  have u : IsUniformLocal (evenForm (basisVec a : VectorModPow p j)) := submoduleZModFinrankIdentity_3 1 a
  have hRangeIdentity_9 := topMatrixCondition h hG u
  have flat : FixCondition (insert a t) fun a => offWindowHighDigits D η l j (evenForm (column 1 a)) :=
    flatMem (Z := fun a => evenForm (column 1 a)) (linearIndependentZMod 1 _) fun a _ => detMemS h hG (submoduleZModFinrankIdentity_3 1 a)
  have top : entropyFiltration W (evenForm (basisVec a : VectorModPow p j)) = entropyFiltration W (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding {a})) := by
    rw [submoduleSizeEqSpan_2, spanIdentity_8, evenForm, finsuppEqCoord, ← (coordInProof (logHeightLeLog p j) _).top, topEqSubmoduleSize_2]
  have names : imageInjective (p ^ (j + 1)) evenEmbedding (insert a t) = imageInjective (p ^ (j + 1)) evenEmbedding t ∪ imageInjective (p ^ (j + 1)) evenEmbedding {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have hBoxIdentity := (((submoduleMatrixIsClosed _).1.box _ f₁ _ f₂).renamingZIdentity (dependsOnSubmoduleSize _)).mono (names.ge.trans' Finset.subset_union_left)
  have hLamIdentity_9 := ((submoduleMatrix_3 (W := W) ⟨_, dependsOnSubmoduleSize _⟩).renamingZIdentity (dependsOnSubmoduleSize _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [spanSubmoduleZMod_2, spanSubmoduleZMod_2, (submoduleZModGt_2 h hG g _ (· ≠ i)).insertUpdate ha, flat.insertUpdate ha,
    iteEqLeftIteEqRightEq G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show column (1 : stableGLModPow p j) a = basisVec a from rfl,
    (distIdentity_2 (indepRangeImage ha) hRangeIdentity_9.topInProof_2 hRangeIdentity_9.matrixCondition_13 hRangeIdentity_9.box hRangeIdentity_9.fix hRangeIdentity_9.fix' f₁ f₂).2.2, hG.indIndepEq h u, top,
    boxMidIdentityEq (entropyFiltration W _), ← elimSubmoduleSizeEq hBoxIdentity hLamIdentity_9, names, ← unionIdentity (disjointImageInjective (by simpa using ha))]
private theorem unionEqRightClearEq (hg : ∀ a, (column g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, column g a = basisVec a)
    {t' : Finset ℕ} (ht : t ⊆ t') : spanSubmoduleZMod_2 D η l G g i t' = spanSubmoduleZMod_2 D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [insertIdentity_5 h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem existsSubgroupZModFinsupp_2 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∃ (g : stableGLModPow p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ column g i = basisVec i ∧ (∀ a, (column g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → hyperplaneFiltrationAt D η l G 1 φ d = spanSubmoduleZMod_2 D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := existsSubgroupZModFinsupp (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : subspaceFiltration G (LinearMap.ker φ ⊓ coordSubspace p d) d = boxSum (Finset.range d) fun a => mvPolynomialEqAeval G (a ≠ i) (evenForm (column g a)) :=
    (onePointIdentity_3 h hG (ad d sub)).trans (spanIdentity fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := submoduleMatrixGtSubmoduleZMod h hG supp (sub hi)
  rw [← unionEqRightClearEq h hG supp hi off sub, hyperplaneFiltrationAt, z, hyperplaneCorrection, spanSubmoduleZMod_2]
  exact elimSubmoduleSizeEq (f₁.renamingZIdentity (dependsOnSubmoduleSize _)) (f₂.renamingZIdentity (dependsOnSubmoduleSize _))
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {d : ℕ}
include h hG
variable {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ)
include hφ
theorem finsuppSingleIdentity (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : hyperplaneFiltration D η l G φ = hyperplaneFiltrationAt D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := existsSubgroupZModFinsupp_2 h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [hyperplaneFiltration, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem matrixConditionEqImage : IsPolarToInvariants (hyperplaneFiltration D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    RenamingDisjointCondition (s.image fun i => coordIndex (p ^ (j + 1)) (evenEmbedding i)) (hyperplaneFiltration D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [finsuppSingleIdentity h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨topInProof, topInProof_2, on, comapBound, -⟩ := supportSubsetRange h hG (submoduleEqElim d)
    simpa [hyperplaneFiltrationAt] using (matrixCondition_5 topInProof ⟨(matrixNonneg_2 h hG le_rfl).1, _, rangeImageOnePoint h hG le_rfl⟩ ⟨topInProof_2, _, on⟩
      (matrixNonneg_2 h hG inf_le_right).1 (comapBound (LinearMap.ker φ ⊓ coordSubspace p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := existsSubgroupZModFinsupp_2 h hG hφ
    rw [e d hd]
    exact (imageInjective_2 h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem matrixEqZero_35 : ∀ᶠ d in atTop, conePairing (coordBoxSum G d) (hyperplaneFiltration D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨topInProof, -, -, comapBound, -⟩ := supportSubsetRange h hG (submoduleEqElim d)
  have par : ∀ BsImpl ≤ coordSubspace p d, RadialMetricAction.IdealIndRenameBindData (hyperplaneCorrection D η l 1 d) (Vf G d) (subspaceFiltration G BsImpl d) := fun BsImpl hB =>
    RadialMetricAction.IdealIndRenameBindData.symm ((topInProof.sEqStep _).1 (comapBound BsImpl d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [finsuppSingleIdentity h hG hφ fun i hi => hd₀ i (hd.trans hi), hyperplaneFiltrationAt, ← onePointEqRangeRenaming h hG,
    RadialMetricAction.IdealIndRenameBindData.matrixBound ((boxMidIdentityEq _ _).trans topInProof) (par _ inf_le_right) bot, (matrixEqFinrank h hG bot_le inf_le_right).1]
  rw [RadialMetricAction.IdealIndRenameBindData, Vf, (matrixEqFinrank h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem finsuppSingleEqSubmoduleZMod (i : ℕ) : hyperplaneFiltration D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evenForm (basisVec i)) ⊞₂ (offWindowHighDigits D η l j (evenForm (basisVec i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) := by
  have val : ∀ a, (Finsupp.lapply i : FpDual p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have signIdentity : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : FpDual p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : IsNonzeroFinitelySupported p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, signIdentity⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := existsSubgroupZModFinsupp_2 h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := submoduleMatrixGtSubmoduleZMod h hG supp hi
  rw [finsuppSingleIdentity h hG hφ signIdentity, e _ signIdentity, spanSubmoduleZMod_2, ← elimSubmoduleSizeEq (f₁.renamingZIdentity (dependsOnSubmoduleSize _)) (f₂.renamingZIdentity (dependsOnSubmoduleSize _)),
    spanIdentity_8, spanIdentity_8, addIdentity_53 G (by simp), self, imageInjective, Finset.image_singleton, FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod, map_one,
    one_smul]
  rfl

end ArithmeticProofFramework.ResidueGeometry
