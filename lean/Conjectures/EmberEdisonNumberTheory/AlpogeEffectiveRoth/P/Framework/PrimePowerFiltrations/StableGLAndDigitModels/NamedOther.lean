module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixSubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def mvPolynomialDvdAeval (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : stableGLModPow p j :=
  let t : VectorModPow p j →ₗ[ZMod (p ^ (j + 1))] VectorModPow p j :=
    (Finsupp.lapply a).smulRight (basisVec b) + (Finsupp.lapply c).smulRight (basisVec d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem submoduleSubfieldIdentity {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : VectorModPow p j) :
    (mvPolynomialDvdAeval p j h).1 x = x + (x a • basisVec b + x c • basisVec d) := rfl
def finsuppDomLCongr (p j a b : ℕ) : stableGLModPow p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem equivIdentity (a b l : ℕ) : (finsuppDomLCongr p j a b).1 (basisVec l) = basisVec (Equiv.swap a b l) := by simp [finsuppDomLCongr]

def subgroupZMod_7 (p j i : ℕ) : stableGLModPow p j := mvPolynomialDvdAeval p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def subgroupZMod_12 (p j i : ℕ) : stableGLModPow p j := mvPolynomialDvdAeval p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def subgroupZMod_13 (p j i : ℕ) : stableGLModPow p j := finsuppDomLCongr p j 0 (2 * i + 2) * finsuppDomLCongr p j 1 (2 * i + 3)

theorem finrankIdentityIdentity (g h : stableGLModPow p j) (l : ℕ) : column (g * h) l = g.1 (column h l) := rfl
theorem finrankIdentityEqSubmoduleSubfield (i : ℕ) : column (subgroupZMod_7 p j i) (2 * i + 2) = basisVec 0 + basisVec (2 * i + 2) ∧
    column (subgroupZMod_7 p j i) (2 * i + 3) = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → column (subgroupZMod_7 p j i) l = basisVec l :=
  ⟨by rw [add_comm (basisVec 0)]; simp [subgroupZMod_7, submoduleSubfieldIdentity], by rw [add_comm (basisVec 1)]; simp [subgroupZMod_7, submoduleSubfieldIdentity], fun l h h' => by
    simp [subgroupZMod_7, submoduleSubfieldIdentity, h.symm, h'.symm]⟩
theorem finrankIdentityEqSubmoduleSubfield_3 (i : ℕ) : column (subgroupZMod_12 p j i) 0 = basisVec 0 + basisVec (2 * i + 2) ∧ column (subgroupZMod_12 p j i) 1 = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → column (subgroupZMod_12 p j i) l = basisVec l :=
  ⟨by simp [subgroupZMod_12, submoduleSubfieldIdentity], by simp [subgroupZMod_12, submoduleSubfieldIdentity], fun l h h' => by
    simp [subgroupZMod_12, submoduleSubfieldIdentity, h.symm, h'.symm]⟩
theorem finrankIdentityEqSubmoduleSubfield_2 (i : ℕ) : column (subgroupZMod_13 p j i) 0 = basisVec (2 * i + 2) ∧ column (subgroupZMod_13 p j i) 1 = basisVec (2 * i + 3) ∧
    column (subgroupZMod_13 p j i) (2 * i + 2) = basisVec 0 ∧ column (subgroupZMod_13 p j i) (2 * i + 3) = basisVec 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → column (subgroupZMod_13 p j i) l = basisVec l := by
  simp +contextual [subgroupZMod_13, finrankIdentityIdentity, equivIdentity, Equiv.swap_apply_def]
end Frames

theorem locEqSubmoduleZMod (g : stableGLModPow p j) (a : VectorModPow p j) : moveVar (stableGLToRenaming _ evenEmbedding g) (evenForm a) = evenForm (g.1 a) := matrixZModIdentity_2 evenEmbedding (powBoundInProof_21 p j) g a
def matrixZModSubgroupZMod_2 (g : stableGLModPow p j) (a b : ℕ) : FamElimInrDepNilData := ⟨stableGLToRenaming _ evenEmbedding g, flatInProof p j a b⟩
theorem submoduleZModFinrankIdentity_5 (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) : (matrixZModSubgroupZMod_2 g a b).Is (pairVariables (evenForm (column g a)) (evenForm (column g b))) := by
  rw [FamElimInrDepNilData.Is, ← locEqSubmoduleZMod, ← locEqSubmoduleZMod]
  exact (setoidEqElimInr (stableGLToRenaming _ evenEmbedding g) (submoduleZMod_9 p j a b)).trans (congrArg _ (generalPositionSubmoduleZMod h).is)
theorem matrixZModTopIdentityEq (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) :
    (matrixZModSubgroupZMod_2 g a b).existsCharZeroIsAlgClosed W = (matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W ⊞₂ (matrixZModSubgroupZMod evenEmbedding g b).existsCharZeroIsAlgClosed W :=
  (arithmeticCondition_8 (stableGLToRenaming _ evenEmbedding g) (by simpa [iffInjectivePrime] using h)).topIdentity.2.1
theorem submoduleZModFinrankIdentity (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) : IsUniformLocal (pairVariables (evenForm (column g a)) (evenForm (column g b))) := by
  rw [← locEqSubmoduleZMod, ← locEqSubmoduleZMod]
  exact (generalPositionSubmoduleZMod h).valuationIdentity_2.locInProof _

theorem subgroupZModEqSubmoduleZMod (i : ℕ) : (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).existsCharZeroIsAlgClosed W = submoduleZMod_24 W j (2 * i + 2) (2 * i + 3) := by
  have supportEqAlgebraMap : Renaming (stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i)).1 (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) := by
    refine (renamingGt evenEmbedding (powBoundInProof_21 p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (finrankIdentityEqSubmoduleSubfield i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (basisVec 0 : VectorModPow p j)) (g₂ := basisVec (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (basisVec 1 : VectorModPow p j)) (g₂ := basisVec (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (finrankIdentityEqSubmoduleSubfield i).1] at s₁
    rw [← (finrankIdentityEqSubmoduleSubfield i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [flatInProof]
    · simp [flatInProof]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [flatInProof, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [flatInProof, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (arithmeticCondition_8 (stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i))
    (disjointInProof_3 (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).topIdentity (W := W)
  rw [matrixZModSubgroupZMod_2, s.2.2, ← matrixZModSubgroupZMod_2, (submoduleZModFinrankIdentity_5 _ (by omega)).top,
    FamElimInrDepNilData.subIdentityBackEq (B := ⟨_, _⟩) (B' := FamElimInrDepNilData.cardLeMul _) supportEqAlgebraMap.valuationBoundIdentity.2,
    oneSmulDisjointEq, (finrankIdentityEqSubmoduleSubfield i).1, (finrankIdentityEqSubmoduleSubfield i).2.1, evenForm, evenForm, formEqSym, formEqSym]
  rfl
theorem subgroupZModSubmoduleZMod (i : ℕ) : (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).Is (submoduleZMod_9 p j 0 1) := by
  have := submoduleZModFinrankIdentity_5 (subgroupZMod_7 p j i) zero_ne_one
  rwa [(finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega), (finrankIdentityEqSubmoduleSubfield i).2.2 1 (by omega) (by omega)] at this

theorem coordIff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : MixedSampleSpace) : coordVar q l x = coordVar q l y ↔ x (coordIndex q l) = y (coordIndex q l) := by
  have : Setoid.ker (coordVar q l) x y ↔ coordinatePartition {coordIndex q l} x y := by rw [coordInProof hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem subgroupPowBoundEq {g : stableGLModPow p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : column g m = basisVec 0) (h₁ : column g m' = basisVec 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → column g l = basisVec l) : (matrixZModSubgroupZMod_2 g 0 1).evalEqFderiv = outsidePartition (flatInProof p j m m') := by
  obtain ⟨d, hd⟩ := (stableGL.atTopSubgroup g).exists
  have supportEqAlgebraMap := (renamingMatrixZMod evenEmbedding (powBoundInProof_21 p j) hd).fderivIdentity
  ext x y
  have named : ∀ l l', column g l = basisVec l' → ((stableGLToRenaming _ evenEmbedding g).1.symm x (oneLeMulOfOneLeOfOneLe_2 p j l) = (stableGLToRenaming _ evenEmbedding g).1.symm y (oneLeMulOfOneLeOfOneLe_2 p j l) ↔
      x (oneLeMulOfOneLeOfOneLe_2 p j l') = y (oneLeMulOfOneLeOfOneLe_2 p j l')) := fun l l' e => by
    rw [← coordIff (powBoundInProof_21 p j), ← coordIff (powBoundInProof_21 p j), ← submoduleZModEqCoord, ← submoduleZModEqCoord]
    have := locEqSubmoduleZMod g (basisVec l)
    rw [show g.1 (basisVec l) = basisVec l' from e] at this
    rw [submoduleZMod_6, submoduleZMod_6, ← this]
    rfl
  have other : ∀ n, (∀ l, oneLeMulOfOneLeOfOneLe_2 p j l ≠ n) → ∀ z, (stableGLToRenaming _ evenEmbedding g).1.symm z n = z n := fun n hn z =>
    congrFun (supportEqAlgebraMap.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have signIdentity : ∀ a b n, (∀ l, oneLeMulOfOneLeOfOneLe_2 p j l ≠ n) → n ∉ flatInProof p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, oneLeMulOfOneLeOfOneLe_2 p j l ∉ flatInProof p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [flatInProof, iffInjectivePrime]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, oneLeMulOfOneLeOfOneLe_2 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, signIdentity 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, oneLeMulOfOneLeOfOneLe_2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, signIdentity m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, oneLeMulOfOneLeOfOneLe_2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem atTopIdentity (I : Finset MixedAlphabetIndex) : ∃ m, ∀ i ≥ m, Disjoint (flatInProof p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → oneLeMulOfOneLeOfOneLe_2 p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [flatInProof, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem finsuppIdentity_8 (g : stableGLModPow p j) (a : ℕ) (θ : ℝ≥0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [AddSubmonoidIsFormCondition, boxSum]
  · rw [AddSubmonoidIsFormCondition, Finsupp.support_single _ (by simpa using h), spanIdentity_9 (Finset.mem_singleton_self a) (by simp)]
    simp [subMembership, Real.toNNReal_of_nonpos]

def finsuppSingle_6 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem finsuppSingleIdentity_2 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : finsuppSingle_6 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [finsuppSingle_6, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem finsuppSingleEqFinsupp {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : finsuppSingle_6 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev submoduleAddSubmonoid (g : stableGLModPow p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (column g '' s)
omit [Fact p.Prime] in
theorem coePairImagePairEq {g g' : stableGLModPow p j} {a b a' b' : ℕ} (h : column g a = column g' a') (h' : column g b = column g' b') :
    submoduleAddSubmonoid g {a, b} = submoduleAddSubmonoid g' {a', b'} := by simp only [submoduleAddSubmonoid, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem aevalIdentityIffValuationBound (g : stableGLModPow p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : column g l ∈ submoduleAddSubmonoid g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem rangeEqAeval {g g' : stableGLModPow p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, column g l ∈ submoduleAddSubmonoid g' s') (h' : ∀ l ∈ s', column g' l ∈ submoduleAddSubmonoid g s) :
    submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def prodMapInProof (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | AtTopMatrixCondition G g (finsuppSingle_6 s ϱ) x}

theorem prodMapInProof.uMembership {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ prodMapInProof G g s ϱ) : x ∈ subInProof_15 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem xMembership_3 {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : AtTopMatrixCondition G g β x) : x ∈ subInProof_15 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {g g' : stableGLModPow p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem finsuppSingle_5 (e : submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s') (hx : AtTopMatrixCondition G g (finsuppSingle_6 s ϱ) x) : AtTopMatrixCondition G g' (finsuppSingle_6 s' ϱ) x :=
  hx.congr h hG (onesFinsuppEq h hG g g' s s' e ϱ _ _ (finsuppSingleIdentity_2 s ϱ) (finsuppSingleIdentity_2 s' ϱ))
theorem prodMapInProof.aevalIdentity_2 (e : submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s') (hx : x ∈ prodMapInProof G g s ϱ) : x ∈ prodMapInProof G g' s' ϱ :=
  closure_mono (fun _ hx => finsuppSingle_5 h hG e hx) hx
theorem prodMapInProof.move (hx : x ∈ prodMapInProof G g s ϱ) (g' : stableGLModPow p j) : stableGLToRenaming _ evenEmbedding g' • x ∈ prodMapInProof G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (stableGLToRenaming _ evenEmbedding g')).continuous hx fun _ hx => hx.move h hG g'
theorem prodMapInProof.box (hd : Disjoint s s') (hx : x ∈ prodMapInProof G g s ϱ) (hy : y ∈ prodMapInProof G g s' ϱ) : x ⊞₂ y ∈ prodMapInProof G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuousGt hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, finsuppSingle_6, Finset.sum_union hd]
    exact hx.box h hG hy

end ArithmeticProofFramework.ResidueGeometry.LevelLift
