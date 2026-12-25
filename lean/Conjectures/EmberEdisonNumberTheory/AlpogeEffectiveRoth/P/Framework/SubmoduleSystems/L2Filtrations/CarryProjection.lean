module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def SupportMonomialCondition (p : M.W →ₗ[K] M.W) (c c' : TopIntSmulSubData M) : Prop :=
  (∀ m, ∀ w ∈ (mulEqDiagonal c.z m).analyticAtIdentity, p w ∈ (mulEqDiagonal c'.z m).analyticAtIdentity) ∧ ∀ m, ∀ w ∈ (mulEqDiagonal c.z' m).analyticAtIdentity, p w ∈ (mulEqDiagonal c'.z' m).analyticAtIdentity

theorem SupportMonomialCondition.swap {p : M.W →ₗ[K] M.W} {c c' : TopIntSmulSubData M} (h : SupportMonomialCondition p c c') : SupportMonomialCondition p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.analyticAtIdentity ↔ p w = 0) (sumMemSubmodule_2 : ∀ w, w - p w ∈ B.analyticAtIdentity)
  {c c' : TopIntSmulSubData M} (h : SupportMonomialCondition p c c') (h' : SupportMonomialCondition p c' c')

include ker h' in
private theorem bIdentity_44 : c'.subInProof_27 Unit B = B := by
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ (c'.topIntMatrixEq _ B).ge
  rw [addIdentity_96]
  refine iSup_le fun m => uLeV fun w hw => (ker w).2 (valueEqZero_134 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := subIff_16.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker sumMemSubmodule_2 h h' in
private theorem iSupLeSubAddCancelLe {V : M.Sub Unit} (hV : B ≤ V) : c.subInProof_27 Unit V ≤ c'.subInProof_27 Unit V := by
  rw [addIdentity_96 c]
  refine iSup_le fun m => uLeV fun w hw => ?_
  obtain ⟨v, hvImpl, ht⟩ := subIff_16.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (hALe ((bIdentity_44 ker h').ge.trans (c'.monotoneInProof_13 _ hV)) (sumMemSubmodule_2 w)) ?_
  rw [addIdentity_96]
  refine hALe (le_iSup (fun m => ((V ⊓ mulEqDiagonal c'.z m) ⊔ mulEqDiagonal c'.z (m + 1)) ⊓ mulEqDiagonal c'.z' (-m)) m) (iffIffAddIff.2
    ⟨subIff_16.2 ⟨p v, iffIffAddIff.2 ⟨?_, h.1 _ v hvImpl.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ hvImpl.1 (hALe hV (sumMemSubmodule_2 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem leadBound_3 {E : M.Sub (Fin n)} (hE : E ≤ subInProof (mulEqDiagonal c.z) n N) (hEImpl : E ≤ subInProof (mulEqDiagonal c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := uLeV fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (leadIff hE).1 hw
  refine subIff_16.2 ⟨_, (leadIff hEImpl).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [supportMonomial_16, supportMonomial_16, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (valueEqZero_134 (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (subMemAdd (primeLePow.1 (hEImpl hx) i)))
      (h.1 _ _ (subMemAdd (primeLePow.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (stepIdentityCastNegMem c _ _)) (h'.2 _ _ (stepIdentityCastNegMem c' _ _))

include sumMemSubmodule_2 h in
private theorem iteratedPreimage_5 (m : ℤ) :
    FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z m) - FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z (m + 1)) ≤
      FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z m ⊓ B) - FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z (m + 1) ⊓ B) := by
  have anti : mulEqDiagonal c'.z (m + 1) ≤ mulEqDiagonal c'.z m := antitoneInProof_2 _ (by omega)
  have h₁ : mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z m ≤ mulEqDiagonal c.z (m + 1) ⊓ (mulEqDiagonal c'.z (m + 1) ⊔ mulEqDiagonal c'.z m ⊓ B) :=
    le_inf inf_le_left (uLeV fun w hw => subIff_16.2 ⟨p w, h.1 _ w hw.1,
      iffIffAddIff.2 ⟨Submodule.sub_mem _ hw.2 (hALe anti (h.1 _ w hw.1)), sumMemSubmodule_2 w⟩⟩)
  have h₂ := RealValuedLattice.subLeAdd (L := M.Sub Unit) (mulEqDiagonal c.z (m + 1))
    (le_sup_left : mulEqDiagonal c'.z (m + 1) ≤ mulEqDiagonal c'.z (m + 1) ⊔ mulEqDiagonal c'.z m ⊓ B)
  have h₃ := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (mulEqDiagonal c'.z (m + 1)) (mulEqDiagonal c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [FiniteMassSubmoduleSystem.subCardEq] at h₂
  linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h₁]

include sumMemSubmodule_2 h in
private theorem supportMonomial_37 : FiniteMassSubmoduleSystem.rank (M := M) (subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) n N ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) -
    FiniteMassSubmoduleSystem.rank (subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) n (N + 1)) ≤ FiniteMassSubmoduleSystem.rank B := by
  let F : ℕ → ℝ := fun i => FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z (N + 1 - i) ⊓ B)
  have addLeMultiplicative : ∑ i : Fin n, (F (i + 1) - F i) ≤ FiniteMassSubmoduleSystem.rank B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [FiniteMassSubmoduleSystem.valueNonneg_5 (M := M) (mulEqDiagonal c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_right : mulEqDiagonal c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ addLeMultiplicative
  rw [subInProof, subInProof, subInProof, submoduleSystemSubGt, sumIdentity_7, sumIdentity_7, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : mulEqDiagonal c.z (N - i + 1) ≤ mulEqDiagonal c.z (N - i) := antitoneInProof_2 _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact iteratedPreimage_5 sumMemSubmodule_2 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)

include hg sumMemSubmodule_2 h in
private theorem leadBound_2 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.rank - FiniteMassSubmoduleSystem.rank (lead c (n + 1) N (freeAlgebraLePow 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) g (n + 1) N)) ≤ FiniteMassSubmoduleSystem.rank B := by
  have full := addIdentity_153 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) hg (N := N) (n := n)
    (by rw [botIdentity_6 c.int (by omega), bot_inf_eq]) (by rw [topIdentity_8 c.int h₁, topIdentity_8 c'.int h₁', inf_idem])
  have le : subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) (n + 1) (N + 1) ≤
      subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) (n + 1) N ⊓ subInProof (mulEqDiagonal c.z) (n + 1) (N + 1) :=
    le_inf (addBound_64 ((antitoneInProof_2 _).inf (antitoneInProof_2 _)) _ _) (supportMonomialLe fun _ => inf_le_left)
  have evalBoundInProof := RealValuedLattice.subLeAdd (L := M.Sub (Fin (n + 1))) (𝔟.supportMemIdeal g (n + 1)) le
  rw [leadEqSub ((infLeRightLe _ _).trans (supportMonomialLe fun _ => inf_le_left)), freeAlgebraLePow, inf_assoc]
  simp only [FiniteMassSubmoduleSystem.subCardEq, freeAlgebraLePow] at evalBoundInProof full
  linarith [supportMonomial_37 (n := n + 1) (N := N) sumMemSubmodule_2 h]

include hg ker sumMemSubmodule_2 h h' in
private theorem relLeMul : RealValuedLattice.rel (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c') ≤ 2 * FiniteMassSubmoduleSystem.rank B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := freeAlgebraLePow 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) g (n + 1) N
  have hE : E ≤ freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (n + 1) N := inf_le_inf_left _ (supportMonomialLe fun _ => inf_le_left)
  have hEImpl : E ≤ freeAlgebraLePow 𝔟 (mulEqDiagonal c'.z) g (n + 1) N := inf_le_inf_left _ (supportMonomialLe fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ detLogIff 𝔟 g c := (leadBound hE).trans (leadIdentity_2 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ detLogIff 𝔟 g c' ⊔ B :=
    (leadBound_3 ker h h' (hE.trans (infLeRightLe _ _)) (hEImpl.trans (infLeRightLe _ _))).trans
      (sup_le_sup_right ((leadBound hEImpl).trans (leadIdentity_2 𝔟 hg h₀' (by omega)).le) _)
  have first : RealValuedLattice.rel (𝔟.subInProof_12 g c) ((swap c).subInProof_27 Unit (lead c (n + 1) N E)) ≤ FiniteMassSubmoduleSystem.rank B := by
    rw [RealValuedLattice.rel, swapIdentity, inf_eq_right.2 ((swap c).monotoneInProof_13 _ hS), FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq,
      TopIntSmulSubData.topIntMatrixEq, TopIntSmulSubData.topIntMatrixEq, addIdentityBotIdentityEq 𝔟 hg]
    exact leadBound_2 sumMemSubmodule_2 h hg 𝔟 h₀ h₁ h₁'
  have second : RealValuedLattice.rel ((swap c).subInProof_27 Unit (lead c (n + 1) N E)) (𝔟.subInProof_12 g c') ≤ FiniteMassSubmoduleSystem.rank B := by
    refine (RealValuedLattice.relBound_3 (((swap c).monotoneInProof_13 _ hS').trans
      (iSupLeSubAddCancelLe ker sumMemSubmodule_2 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [RealValuedLattice.rel, swapIdentity, inf_eq_right.2 ((swap c').monotoneInProof_13 _ le_sup_left), FiniteMassSubmoduleSystem.subCardEq,
      FiniteMassSubmoduleSystem.subCardEq, TopIntSmulSubData.topIntMatrixEq, TopIntSmulSubData.topIntMatrixEq]
    linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (detLogIff 𝔟 g c') B, FiniteMassSubmoduleSystem.valueNonneg_5 (M := M) (detLogIff 𝔟 g c' ⊓ B)]
  linarith [RealValuedLattice.relBound_2 (𝔟.subInProof_12 g c) ((swap c).subInProof_27 Unit (lead c (n + 1) N E)) (𝔟.subInProof_12 g c')]
end Projection

theorem stepLeMul {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c c' : TopIntSmulSubData M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    RealValuedLattice.rankDistance (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c') ≤ 4 * FiniteMassSubmoduleSystem.rank B := by
  have compl : IsCompl A.analyticAtIdentity B.analyticAtIdentity :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => subIff_11.1 (hALe hAB.inf_eq_bot.le (iffIffAddIff.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (addIff_6.1 (hALe hAB.sup_eq_top.ge trivial))⟩
  let p := A.analyticAtIdentity.projection B.analyticAtIdentity compl
  have ker : ∀ w, w ∈ B.analyticAtIdentity ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have sumMemSubmodule_2 : ∀ w, w - p w ∈ B.analyticAtIdentity := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.analyticAtIdentity, p w ∈ S'.analyticAtIdentity := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := addIff_6.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (hALe e.le ha).1
  have h₁ : SupportMonomialCondition p c c' :=
    ⟨fun m => carry (hs m _ (by simp [mulEqDiagonal])) (he m).1, fun m => carry (hs m _ (by simp [mulEqDiagonal])) (he m).2⟩
  have h₂ : SupportMonomialCondition p c' c :=
    ⟨fun m => carry (hs m _ (by simp [mulEqDiagonal])) (he m).1.symm, fun m => carry (hs m _ (by simp [mulEqDiagonal])) (he m).2.symm⟩
  have h₃ : SupportMonomialCondition p c c := ⟨fun m => carry (hs m _ (by simp [mulEqDiagonal])) rfl, fun m => carry (hs m _ (by simp [mulEqDiagonal])) rfl⟩
  have h₄ : SupportMonomialCondition p c' c' := ⟨fun m => carry (hs m _ (by simp [mulEqDiagonal])) rfl, fun m => carry (hs m _ (by simp [mulEqDiagonal])) rfl⟩
  rw [RealValuedLattice.relIdentity_2]
  linarith [relLeMul ker sumMemSubmodule_2 h₁ h₄ hg 𝔟, relLeMul ker sumMemSubmodule_2 h₂ h₃ hg 𝔟]

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
