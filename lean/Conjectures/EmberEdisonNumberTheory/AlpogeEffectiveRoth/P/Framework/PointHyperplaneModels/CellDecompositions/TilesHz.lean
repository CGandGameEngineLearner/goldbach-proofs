module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.IdemMemInterIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def zMemRange (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def grImpl (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.zMemRange f Z n
def finrankIdentityLowRange (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ analyticAtIdentity Z, F.p {k | h k = m} w ∈ analyticAtIdentity Z

variable {F}
theorem InlCondition.polynomialIdentity_2 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem InlCondition.stepIdentity_8 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem InlCondition.subInProof_27 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (Z : M.Sub Unit) : c.subInProof_27 Unit Z = F.grImpl f Z := by
  refine iSup_congr fun n => ?_
  rw [uIdentity, uIdentity, uIdentity, hc.polynomialIdentity_2, hc.stepIdentity_8, ← Int.cast_one, ← Int.cast_add, hc.polynomialIdentity_2]
  rfl
theorem InlCondition.eq {c c' : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (hc' : F.InlCondition c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨L2Filtration.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), L2Filtration.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem monotoneSub (f : I → ℤ) : Monotone (F.grImpl f) := by
  obtain ⟨c, hc⟩ := F.existsSupportMonomialInlCondition f
  simpa only [← funext hc.subInProof_27] using c.monotoneInProof_13 Unit
theorem subSubBoundEq (f : I → ℤ) (Z : M.Sub Unit) : val (F.grImpl f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.existsSupportMonomialInlCondition f
  exact hc.subInProof_27 Z ▸ c.topIntMatrixEq Unit Z
theorem subBoundSubLe (f : I → ℤ) (Y Z : M.Sub Unit) : RealValuedLattice.rankDistance (F.grImpl f Y) (F.grImpl f Z) ≤ RealValuedLattice.rankDistance Y Z :=
  RealValuedLattice.subBound_4 (F.monotoneSub f) (F.subSubBoundEq f) Y Z

theorem stepLeMul {c c' : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (hc' : F.InlCondition c' g) (hB : ∀ k ∉ B, f k = g k) (X : SaturatedFamily M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : RealValuedLattice.rankDistance (X.subInProof_12 γ c) (X.subInProof_12 γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, LowOrbitRangeActionData (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.interIdentityUnionIdentity Bᶜ C
  refine SaturatedFamily.stepLeMul hγ X c c' (F.isComplInProof B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← interIdentity_2]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem mulBoundInProof_238 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    RealValuedLattice.rankDistance (F.grImpl f Z) (F.grImpl g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.existsSupportMonomialInlCondition f
  obtain ⟨c', hc'⟩ := F.existsSupportMonomialInlCondition g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [SaturatedFamily.constIdentity_5 one, hc.subInProof_27, hc'.subInProof_27] using F.stepLeMul hc hc' hB (SaturatedFamily.const Z) one

variable {F}
theorem matrixLogMemV_2 {n : ℤ} {y : M.W} :
    y ∈ analyticAtIdentity (F.zMemRange f Z n) ↔ ∃ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, hvImpl, e⟩ := addIff_6.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.stepIff.1 hy'
    rw [← h₁, ← e, map_add, valueEqZero_53 hvImpl (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact stepIffInterIdentityEq hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨addIff_6.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (stepIffInterIdentityMem hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, stepIffInterIdentityMem hz' fun k _ h => le_of_eq h⟩
    have := F.addIdentity_164 Set.univ {k | f k = n} z
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem iffInjIsLocalHom {n : ℤ} {z : M.W} (hz : z ∈ analyticAtIdentity Z) (hz' : z ∈ analyticAtIdentity (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ analyticAtIdentity (F.grImpl f Z) := hALe (le_iSup (F.zMemRange f Z) n) (matrixLogMemV_2.2 ⟨z, hz, hz', rfl⟩)
theorem supIdentity_15 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.grImpl f Z = s.sup (F.zMemRange f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.zMemRange f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine uLeV fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := matrixLogMemV_2.1 hy
    rw [valueEqZero_53 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem tBound_8 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : analyticAtIdentity (F.grImpl f Z) ≤ T := by
  rw [supIdentity_15 (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine supLeT fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := matrixLogMemV_2.1 hy
  exact H n z hz hz'
theorem tBound_4 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ analyticAtIdentity T) : F.grImpl f Z ≤ T :=
  uLeV fun _ hw => tBound_8 H hw
theorem tBound_13 {T : M.Sub Unit} (hZImpl : F.finrankIdentityLowRange h Z) (H : ∀ k₀, ∀ z ∈ analyticAtIdentity Z,
    z ∈ analyticAtIdentity (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ analyticAtIdentity T) : F.grImpl f Z ≤ T := by
  refine tBound_4 fun n z hz hz' => ?_
  rw [← F.univIdentity_11 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← interIdentity]
    exact H k₀ _ (hZImpl _ z hz) (stepIffInterIdentityMem hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [valueEqZero_53 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem tBoundComap (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.finrankIdentityLowRange f (F.grImpl (-f) Z) := by
  intro m w hw
  refine tBound_8 (T := (analyticAtIdentity (F.grImpl (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [wIdentity_16 (F.zModMembership _ z) (B := {k | f k = m}) (by tiles)]
    exact iffInjIsLocalHom hz hz'
  · rw [valueEqZero_53 (F.zModMembership _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem tBoundSubEq (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (A : Set I) : F.grImpl f (F.E A) = F.E A :=
  RealValuedLattice.aEqB_3 (tBound_4 fun _ _ hz _ => stepIffInterIdentityMem hz fun _ hk _ => hk) (F.subSubBoundEq f _).ge
theorem leAntisymmLeInfLe (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.grImpl f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.subSubBoundEq f (Z ⊓ _)]
  congr 1
  refine le_antisymm (uLeV fun w hw => ?_)
    (le_inf (F.monotoneSub f inf_le_left) ((F.monotoneSub f inf_le_right).trans (F.tBoundSubEq f _).le))
  rw [← F.stepIff.1 hw.2]
  refine tBound_8 (T := (analyticAtIdentity (F.grImpl f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [wIdentity_16 (F.zModMembership _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact iffInjIsLocalHom ⟨hz, hALe (stepIffWIdentityLe fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [valueEqZero_53 (F.zModMembership _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem tBoundHzEq (hZImpl : F.finrankIdentityLowRange h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.grImpl f Z = F.grImpl g Z := by
  refine RealValuedLattice.aEqB_3 (tBound_13 hZImpl fun k₀ z hz hz' => ?_) (by rw [subSubBoundEq, subSubBoundEq])
  rw [stepIffInterIdentityEq hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  have hle : {k | f k₀ ≤ f k ∧ h k = h k₀} ⊆ {k | g k₀ ≤ g k} :=
    fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
      show g k₀ ≤ g k from (H k₀ k hk.2.symm).1 hk.1
  exact iffInjIsLocalHom hz (hALe (stepIffWIdentityLe hle) hz')
theorem tBoundHzEq_2 (hY : F.finrankIdentityLowRange h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.grImpl g (F.grImpl f Y) = F.grImpl g Y := by
  refine (RealValuedLattice.aEqB_3 (tBound_13 hY fun k₀ z hz hz' => ?_) (by rw [subSubBoundEq, subSubBoundEq, subSubBoundEq])).symm
  have hle : {k | g k₀ ≤ g k ∧ h k = h k₀} ⊆ {k | f k₀ ≤ f k} :=
    fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) =>
      show f k₀ ≤ f k from H k₀ k hk.2.symm hk.1
  have h₁ : F.p {k | f k = f k₀} z ∈ analyticAtIdentity (F.grImpl f Y) :=
    iffInjIsLocalHom hz (hALe (stepIffWIdentityLe hle) hz')
  have h₂ := iffInjIsLocalHom (f := g) (n := g k₀) h₁ (stepIffInterIdentityMem hz' fun k hk _ => hk.1)
  rwa [interIdentity, stepIffInterIdentityEq hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem mulBoundInProof_95 (hY : F.finrankIdentityLowRange h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    RealValuedLattice.rankDistance (F.grImpl g (F.grImpl f Y)) (F.grImpl g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← tBoundHzEq_2 hY ref]
  refine (F.subBoundSubLe g _ _).trans (F.mulBoundInProof_238 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end SubalgebraEndIdemSupportIdentityData_3

def subCard (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem maxLeLog (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : subCard x s Z ≤ s.card * M.mass := by
  rw [subCard]
  simpa using Finset.sum_le_card_nsmul s _ M.mass fun n _ => RealValuedLattice.strictMonotoneLe (le_top (a := Z ⊓ x n))
theorem subCardLeCard (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    subCard x s Y - subCard x s Z ≤ s.card * RealValuedLattice.rankDistance Y Z := by
  rw [subCard, subCard, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (RealValuedLattice.rankDistance Y Z) fun n _ =>
    ((le_abs_self _).trans (RealValuedLattice.subBound _ _)).trans (RealValuedLattice.relIdentityAddLeAddLe Y Z (x n))

namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem leInfMonotoneSubLe (A : Set I) : F.grImpl g (Z ⊓ F.E A) ≤ F.grImpl g Z ⊓ F.E A :=
  le_inf (F.monotoneSub g inf_le_left) ((F.monotoneSub g inf_le_right).trans (F.tBoundSubEq g A).le)
theorem subCardBound (A : ℤ → Set I) : subCard (fun n => F.E (A n)) s Z ≤ subCard (fun n => F.E (A n)) s (F.grImpl g Z) :=
  Finset.sum_le_sum fun n _ => (F.subSubBoundEq g _).ge.trans (RealValuedLattice.strictMonotoneLe (F.leInfMonotoneSubLe g Z (A n)))
theorem subCardIdentity : subCard (fun n => F.E {k | n ≤ f k}) s (F.grImpl f Z) = subCard (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.leAntisymmLeInfLe f Z n
theorem isComplComplOfPredLe (n : ℤ) : (F.grImpl g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.grImpl g (F.zMemRange f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.isComplInProof {k | n < f k}
  have hU : F.grImpl g (S ⊓ Q) ≤ Q := (F.leInfMonotoneSubLe g S _).trans inf_le_right
  have errInProof_14 : P ≤ F.grImpl g S := (F.tBoundSubEq g _).ge.trans (F.monotoneSub g le_sup_right)
  have valSup : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := RealValuedLattice.val_sup_add_val_inf U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, CompleteRankLattice.val_bot, add_zero] at this
  have e : F.grImpl g (S ⊓ Q) ⊔ P = F.grImpl g S := by
    refine RealValuedLattice.aEqB_3 (sup_le (F.monotoneSub g inf_le_left) errInProof_14) (le_of_eq ?_)
    rw [valSup _ hU, subSubBoundEq, subSubBoundEq, ← valSup _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.grImpl g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.monotoneSub g le_sup_left) errInProof_14)
    _ = F.grImpl g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem subCardBound_3 (hs : ∀ k, f k ∈ s) : RealValuedLattice.rankDistance (F.grImpl f (F.grImpl g Z)) (F.grImpl g (F.grImpl f Z)) ≤
    2 * (subCard (fun n => F.E {k | n ≤ f k}) s (F.grImpl g Z) - subCard (fun n => F.E {k | n ≤ f k}) s Z) := by
  have hvImpl : val (F.grImpl f (F.grImpl g Z)) = val (F.grImpl g (F.grImpl f Z)) := by simp only [subSubBoundEq]
  have h₁ := RealValuedLattice.subEqRel (F.grImpl f (F.grImpl g Z)) (F.grImpl g (F.grImpl f Z))
  rw [RealValuedLattice.relIdentity_2, show RealValuedLattice.rel (F.grImpl g (F.grImpl f Z)) _ = RealValuedLattice.rel _ (F.grImpl g (F.grImpl f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [supIdentity_15 (f := f) (Z := F.grImpl g Z) hs, subCard, subCard, ← Finset.sum_sub_distrib]
  refine (RealValuedLattice.relBound_42 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (RealValuedLattice.relBound _ ((F.isComplComplOfPredLe f g Z n).trans (F.monotoneSub g (le_iSup (F.zMemRange f Z) n)))).trans ?_
  refine ((RealValuedLattice.relBound_7 _ _ _).trans (RealValuedLattice.relLeENNReal _ _ _)).trans (le_of_eq ?_)
  rw [RealValuedLattice.rel, inf_eq_right.2 (F.leInfMonotoneSubLe g Z _), subSubBoundEq]
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
