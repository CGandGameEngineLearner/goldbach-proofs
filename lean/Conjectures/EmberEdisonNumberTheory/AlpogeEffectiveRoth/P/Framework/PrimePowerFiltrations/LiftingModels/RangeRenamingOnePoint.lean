module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace IsDenseAtTopTheory

theorem locEqCoord_2 (g : stableGLModPow p j) (i : ℕ) :
    moveVar (stableGLToRenaming _ evenEmbedding g)⁻¹ (evenForm (column g i)) = coordVar (p ^ (j + 1)) (evenEmbedding i) := by
  rw [← map_inv, matrixZModIdentity_2 evenEmbedding powBoundInProof_21, ← finsuppEqCoord]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem submoduleZModFinrankIdentity_6 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) := submoduleZMod_15 (zModNeZero g i)

theorem subringInProof_62 {g : stableGLModPow p j} {i : ℕ} {y : W.M.F} (hy : IsFixedByStabilizer (evenForm (column g i)) y) : (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 y :=
  hy.on (le_of_eq (submoduleZModFinrankIdentity_2 g i).symm)

theorem imageIff_2 {q i : ℕ} {s : Finset ℕ} : coordIndex q (evenEmbedding i) ∈ s.image (fun l => coordIndex q (evenEmbedding l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => coordIndex q (evenEmbedding l)) fun _ _ e => evenEmbedding.injective (congrArg Prod.snd e)

theorem iffDisjointDisjointRight {q n i : ℕ} : coordIndex q (evenEmbedding i) ∈ coordIndices q evenEmbedding n ↔ i < n := imageIff_2.trans Finset.mem_range

theorem rangeImage_3 {g : stableGLModPow p j} {i n : ℕ} (hg : stableGL.ActsBelow g n) (hi : i < n) {y : W.M.F}
    (hy : (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 y) : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding n) y := by
  have := (RenamingDisjointCondition.mono hy (Finset.singleton_subset_iff.2 (iffDisjointDisjointRight.2 hi))).renaming (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg)
  rwa [matrixZModSubgroupZMod, smul_inv_smul] at this

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem depDependsOn {g : stableGLModPow p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : IsFixedByStabilizer (fun ω α => evenForm (column g (ι α)) ω) y) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  have dep : DependsOn (moveVar (stableGLToRenaming _ evenEmbedding g)⁻¹ fun ω α => evenForm (column g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => coordIndex (p ^ (j + 1)) (evenEmbedding l) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (locEqCoord_2 g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coordVar, coordVar, e _ (Finset.mem_coe.2 (imageIff_2.2 (by simp)))]
  refine ((hy.smul _).renamingZIdentity dep).existsMvPolynomialAeval ?_
  rw [matrixZModSubgroupZMod, Finset.disjoint_singleton_left, imageIff_2]
  simpa using hι

theorem monoInProof_12 {g : stableGLModPow p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : IsFixedByStabilizer (evenForm (column g l)) y) :
    (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y :=
  depDependsOn (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem monoSetoid {g : stableGLModPow p j} {i : ℕ} (hg : ∀ l < i, column g l = basisVec l) {y : W.M.F}
    (hy : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding i)) y) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  refine depDependsOn (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => coordVar (p ^ (j + 1)) (evenEmbedding l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, evenForm, finsuppEqCoord] at this
  rw [rangeImageGtCoord evenEmbedding powBoundInProof_21 i] at this
  exact this

theorem fixMatrixZMod {g : stableGLModPow p j} {i n : ℕ} (hg : stableGL.ActsBelow g n) (hi : i < n) {I : Finset MixedAlphabetIndex}
    (hI : Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding n) I) {y : W.M.F} (hy : RenamingDisjointCondition I y) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  have fix : (stableGLToRenaming _ evenEmbedding g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg) hI.symm).symm
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, matrixZModSubgroupZMod, fix]
  exact hy.existsMvPolynomialAeval (hI.mono_left (Finset.singleton_subset_iff.2 (iffDisjointDisjointRight.2 hi)))

theorem matrixIdentity_362 {B : FamElimInrDepNilData} {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hu : B.subalgebraMvPolynomial W u) :
    conePairing (x ⊞₂ y) u = conePairing y u := by
  have cone : SmulBoxSpanDisjointUnionRightData (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, RadialMetricAction.valueEqZero_3 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (addIdentity_5 a b x).symm⟩⟩
  have := distIdentity_23 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (subringIsClosed B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem isFiniteMeasureGtIndicatorIdentity (g : stableGLModPow p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (evenForm (column g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 (submoduleZModGt g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem spanIdentity_59 (g : stableGLModPow p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (evenForm (column g l)) (x l)) : boxSum s x = x i ⊞₂ boxSum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := isFiniteMeasureGtIndicatorIdentity g s hx
  rw [← spanIdentity_4 h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem spanIdentity {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : boxSum s x = boxSum s y := by
  rw [boxSum, boxSum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem existsDisjointRangeImage {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {φ : FpDual p}
    (hφ : IsNonzeroFinitelySupported p φ) {n : ℕ} (hn : FinsuppSingleCondition_2 p n φ) :
    ∃ I, Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding n) I ∧ RenamingDisjointCondition I (hyperplaneFiltration D η l G φ) := by
  obtain ⟨m, hm⟩ := (AtTopSubgroupZModCondition.finsuppEqZero_2 hφ).exists
  refine ⟨_, ?_, (matrixConditionEqImage h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [iffDisjointDisjointRight, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG

theorem eqvReflSubmoduleMatrix : IsCenteredEquivariant (G.up (j + 1)) := (hG.matrixGtIndicatorBase h j.le_succ).1

theorem matrixConditionSubmoduleZMod {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    IsPolarToInvariants (G.up (j + 1) (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (G.up (j + 1) (evenForm a)) :=
  ⟨(eqvReflSubmoduleMatrix h hG).isCentered _ (submoduleZMod_15 ha), (eqvReflSubmoduleMatrix h hG).eqv.aevalEqU (submoduleZMod_15 ha)⟩

theorem matrixConditionSubmoduleZMod_2 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : IsPolarToInvariants (lowDigitExtension G (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (lowDigitExtension G (evenForm a)) :=
  ⟨(hG.eqvReflInd h).isCentered _ (submoduleZMod_15 ha), (hG.eqvReflInd h).eqv.aevalEqU (submoduleZMod_15 ha)⟩

theorem matrixConditionSubmoduleZMod_3 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : IsPolarToInvariants (offWindowHighDigits D η l j (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (offWindowHighDigits D η l j (evenForm a)) :=
  ⟨(hG.subalgebraMatrixMatrix h).isCentered _ (submoduleZMod_15 ha), (hG.subalgebraMatrixMatrix h).eqv.aevalEqU (submoduleZMod_15 ha)⟩

theorem powEqMul_5 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : radius (G.up (j + 1) (evenForm a)) ^ 2 = j * windowMass η :=
  hG.powEqFinrank h ((submoduleZMod_15 ha).comp (polynomialIdentityZMod j.le_succ))

theorem eraseInProof (g : stableGLModPow p j) (i : ℕ) (s : Finset ℕ) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W (columnBoxSum G g (s.erase i)) :=
  (matrixZModSubgroupZMod evenEmbedding g i).isClosedInProof_4.1.spanInProof fun k hk =>
    monoInProof_12 (Finset.ne_of_mem_erase hk) (matrixConditionSubmoduleZMod h hG (zModNeZero g k)).2

theorem rangeRenamingEqSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) : ∀ᶠ n in atTop,
    coordBoxSum G n = G.up (j + 1) (evenForm (column g i)) ⊞₂ columnBoxSum G g ((Finset.range n).erase i) := by
  filter_upwards [subgroupZModEqRangeRenaming h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact spanIdentity_59 g (Finset.mem_range.2 hi) fun k => matrixConditionSubmoduleZMod h hG (zModNeZero g k)

theorem onePointEqSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) : ∀ᶠ n in atTop, subspaceFiltration G (Submodule.span (ZMod p) {reduceModP (column g i)}) n =
    lowDigitExtension G (evenForm (column g i)) ⊞₂ columnBoxSum G g ((Finset.range n).erase i) := by
  filter_upwards [stableGL.atTopSubgroup g, eventually_gt_atTop i] with n hn hi
  rw [onePointIdentity_3 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, adaptedBoxSum,
    spanIdentity_59 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), columnBoxSum]
  · exact congrArg _ (spanIdentity fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [matrixConditionSubmoduleZMod_2 h hG (zModNeZero g k), matrixConditionSubmoduleZMod h hG (zModNeZero g k)]

theorem matrixIdentity_132 {g : stableGLModPow p j} {i : ℕ} {u : W.M.F} (hu : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W u) : ∀ᶠ n in atTop,
    conePairing (subspaceFiltration G (Submodule.span (ZMod p) {reduceModP (column g i)}) n) u = conePairing (coordBoxSum G n) u ∧
    conePairing (columnBoxSum G g ((Finset.range n).erase i)) u = conePairing (coordBoxSum G n) u := by
  filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i, onePointEqSubmoduleZMod h hG g i] with n hV hz
  have hf := matrixConditionSubmoduleZMod_2 h hG (zModNeZero g i)
  have hG' := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  rw [hV, hz, matrixIdentity_362 hf.1 (subringInProof_62 hf.2) (eraseInProof h hG g i _) hu,
    matrixIdentity_362 hG'.1 (subringInProof_62 hG'.2) (eraseInProof h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem matrixEqMul_41 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (hle : Le x (entropyFiltration W))
    (hip : ∀ L, IsUniformLocal L → conePairing (x L) (G.up (j + 1) L) = j * windowMass η) : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (x (evenForm a)) = j * windowMass η := by
  obtain ⟨g, rfl⟩ := finrankIdentityEqA ha
  filter_upwards [finsuppSingle_4 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    matrixEqSum_5 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem matrixEqMul_7 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (lowDigitExtension G (evenForm a)) = j * windowMass η :=
  matrixEqMul_41 h hG ha (hG.eqvReflInd h).eqv (hG.eqvReflEqv h) fun _ hL => (hG.matrixIdentity_57 h hL).1

theorem matrixEqMul_20 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (entropyFiltration W (evenForm a)) = j * windowMass η :=
  matrixEqMul_41 h hG ha eqvSubmodule submoduleInProof_68 (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1

theorem matrixEqMul_8 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (G.up (j + 1) (evenForm a)) = j * windowMass η :=
  (supportSubsetRange_2 a).mono fun n hn => by rw [← onePointEqRangeRenaming h hG, matrixEqMul_3 h hG bot_le ha hn]

theorem matrixEqMul_4 (n : ℕ) : conePairing (coordBoxSum G n) (coordBoxSum G n) = n * (j * windowMass η) := by
  rw [← onePointEqRangeRenaming h hG, (matrixEqFinrank h hG bot_le bot_le).1]
  simp

theorem rangeRenamingEqMul {BsImpl : Submodule (ZMod p) (FpSpace p)} {n : ℕ} (hB : BsImpl ≤ coordSubspace p n) :
    conePairing (coordBoxSum G n) (subspaceFiltration G BsImpl n) = n * (j * windowMass η) := by
  rw [← onePointEqRangeRenaming h hG, (matrixEqFinrank h hG bot_le hB).1]
  simp

theorem onePointEqLog {d : FpSpace p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ coordSubspace p n) :
    radius (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * windowMass η) + Real.log p := by
  rw [← matrixEqPow, (matrixEqFinrank h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem rangeRenamingOnePoint_2 (d : FpSpace p) : UnifSqIntegrableDiff (coordBoxSum G) (subspaceFiltration G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (submoduleBound_6 d).exists
  rangeRenamingOnePoint h hG hn

end IsDenseAtTopTheory

end ArithmeticProofFramework.ResidueGeometry
