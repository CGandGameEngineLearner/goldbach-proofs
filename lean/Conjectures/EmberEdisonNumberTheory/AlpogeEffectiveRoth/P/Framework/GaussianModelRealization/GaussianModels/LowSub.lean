module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submoduleSystemSub_26 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    rank (M := M) (SubmoduleSystem.Sub.pi X) = ∑ j, rank (X j) := by
  classical
  have key : ∀ s : Finset J, rank (M := M) (SubmoduleSystem.Sub.pi fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, rank (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, rank_eq_rank_map_add_rank_inf_ker (selImpl R fun i => (i, j))]
      congr 2
      · refine aEqB fun y => ?_
        simp only [selIff, submoduleSystemIff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine aEqB fun x => ?_
        simp only [iffIff, submoduleSystemIff, comapSubmoduleIff_2, subIff_3]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, subIff_3] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem comapSubmoduleSel_2 (e : κ ≃ ι) (X : M.Sub κ) : rank (M := M) (X.comap (selImpl R e)) = rank X := by
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R e)]
  have h₁ : (X.comap (selImpl R e)).map (selImpl R e) = X := aEqB fun y => by
    simp only [selIff, comapSubmoduleIff_2]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap (selImpl R e) ⊓ SubmoduleSystem.Sub.comap (selImpl R e) ⊥ = ⊥ := bot_unique fun x hx => subIff_3.2 <| by
    have : x ∘ e = 0 := subIff_3.1 (comapSubmoduleIff_2.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, rank_bot, add_zero]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.succ)
theorem lowBound_8 (j : Fin C.n) : C.low ι j ≤ C.up ι j := spanBound_2 (C.anti j.castSucc_lt_succ.le)

def oneLeValuation (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem lowBound_4 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.oneLeValuation j S := le_sup_right
theorem supLeInfLeRightLe (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j S ≤ C.up ι j := sup_le inf_le_right (C.lowBound_8 j)
theorem cellBound (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.oneLeValuation j S ≤ C.oneLeValuation j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem sIdentity_28 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.oneLeValuation j S = S := by
  rw [oneLeValuation, inf_eq_left.2 h', sup_eq_left.2 h]
theorem sIdentityLowBoundEq (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j (C.oneLeValuation j S) = C.oneLeValuation j S :=
  C.sIdentity_28 (C.lowBound_4 j S) (C.supLeInfLeRightLe j S)
theorem infEqRightSupEqLeftEq {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.oneLeValuation j S = C.up ι j := by
  rw [oneLeValuation, inf_eq_right.2 h, sup_eq_left.2 (C.lowBound_8 j)]
theorem lowIdentity_14 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.oneLeValuation j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem cellEqFIff (j : Fin C.n) (S : M.Sub ι) :
    rank (C.oneLeValuation j S) - rank (C.low ι j) = rank (S ⊓ C.up ι j) - rank (S ⊓ C.low ι j) := by
  have := rank_sup_add_rank_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.lowBound_8 j)] at this
  rw [oneLeValuation]; linarith

abbrev supportLeUniv : Type u := (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1
def idealInclusion (ι : Type) : (ι → C.supportLeUniv) →ₗ[R] (ι → C.grImpl.W) :=
  LinearMap.compLeft ((SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def detEqFromCols (ι : Type) (j : Fin C.n) : (ι → C.supportLeUniv) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surjectiveComap : Function.Surjective (C.idealInclusion ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem rangeIdentityIdealInclusionMem (x : ι → C.supportLeUniv) (j : Fin C.n) : C.detEqFromCols ι j x ∈ (C.up ι j).1 :=
  aevalMemSubmodule_3.2 fun i => submoduleSystemIff.1 (x i).2 j
theorem rangeIdentity (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.detEqFromCols ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, submoduleSystemIff.2 fun j => aevalMemSubmodule_3.1 (hy j) i⟩, fun _ => rfl⟩
theorem idealInclusionIffLow (x x' : ι → C.supportLeUniv) :
    C.idealInclusion ι x = C.idealInclusion ι x' ↔ ∀ j, C.detEqFromCols ι j x - C.detEqFromCols ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, aevalMemSubmodule_3]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact submoduleSystemIff
omit [Fintype κ] in
theorem idealInclusionEqArithmeticAction (t : Matrix κ ι R) (x : ι → C.supportLeUniv) : C.idealInclusion κ (arithmeticAction C.supportLeUniv t x) = arithmeticAction C.grImpl.W t (C.idealInclusion ι x) := by
  funext k
  simp only [arithmeticActionEqSum]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem arithmeticActionIdentity_90 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.supportLeUniv) :
    C.detEqFromCols κ j (arithmeticAction C.supportLeUniv t x) = arithmeticAction M.W t (C.detEqFromCols ι j x) := by
  funext k
  simp [detEqFromCols, arithmeticActionEqSum]

def submoduleInProof_402 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.grImpl.W) :=
  (⨅ j, (C.oneLeValuation j (S j)).1.comap (C.detEqFromCols ι j)).map (C.idealInclusion ι)
theorem idealInclusionIff_2 (S : Fin C.n → M.Sub ι) (x : ι → C.supportLeUniv) :
    C.idealInclusion ι x ∈ C.submoduleInProof_402 S ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := by
  simp only [submoduleInProof_402, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.lowBound_4 j (S j) ((C.idealInclusionIffLow x' x).1 e j))
def comapDistinct (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem submoduleSystemIdentity_45 (S : Fin C.n → M.Sub ι) : SubmoduleSystem.submoduleInProof_129 _ _ (C.submoduleInProof_402 S) =
    ((SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (S j)).comap (selImpl R (C.comapDistinct ι))).1 := by
  ext x
  rw [comapSubmoduleIff_2, submoduleSystemIff]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.idealInclusionIff_2 S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      submoduleSystemIff.2 fun j => aevalMemSubmodule_3.1 (C.supLeInfLeRightLe j _ (hx j)) i
    exact ⟨h, (C.idealInclusionIff_2 S fun i => ⟨_, h i⟩).2 hx⟩
theorem submoduleMembership_80 (S : Fin C.n → M.Sub ι) : C.submoduleInProof_402 S ∈ C.grImpl.D ι := by
  change SubmoduleSystem.submoduleInProof_129 _ _ (C.submoduleInProof_402 S) ∈ M.D _
  rw [submoduleSystemIdentity_45]
  exact Subtype.property _
def framePre (S : Fin C.n → M.Sub ι) : C.grImpl.Sub ι := ⟨C.submoduleInProof_402 S, C.submoduleMembership_80 S⟩
theorem framePreIffMul {S : Fin C.n → M.Sub ι} {x : ι → C.supportLeUniv} :
    C.idealInclusion ι x ∈ (C.framePre S).1 ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := C.idealInclusionIff_2 S x
theorem aLeB_21 {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 → C.idealInclusion ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surjectiveComap z
  exact h x hz
theorem gIdentity_6 {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 ↔ C.idealInclusion ι x ∈ B.1) : A = B :=
  le_antisymm (C.aLeB_21 fun x => (h x).1) (C.aLeB_21 fun x => (h x).2)

theorem framePreBound {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) ≤ C.oneLeValuation j (S' j)) :
    C.framePre S ≤ C.framePre S' := C.aLeB_21 fun _ hx => C.framePreIffMul.2 fun j => h j (C.framePreIffMul.1 hx j)
theorem framePreIdentity_9 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) = C.oneLeValuation j (S' j)) :
    C.framePre S = C.framePre S' := le_antisymm (C.framePreBound fun j => (h j).le) (C.framePreBound fun j => (h j).ge)
theorem framePreIdentity_7 (S : Fin C.n → M.Sub ι) : C.framePre (fun j => C.oneLeValuation j (S j)) = C.framePre S :=
  C.framePreIdentity_9 fun j => C.sIdentityLowBoundEq j _
theorem framePreEqTop {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.framePre S = ⊤ :=
  top_unique (C.aLeB_21 fun x _ => C.framePreIffMul.2 fun j => C.infEqRightSupEqLeftEq (h j) ▸ C.rangeIdentityIdealInclusionMem x j)
theorem framePreEqBot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.framePre S = ⊥ :=
  bot_unique (C.aLeB_21 fun x hx => subIff_3.2 <| by
    rw [← (C.idealInclusion ι).map_zero, idealInclusionIffLow]
    intro j
    simpa [C.lowIdentity_14 (h j)] using C.framePreIffMul.1 hx j)

theorem framePreIdentity_2 (S : M.Sub ι) : C.subInProof_32 ι S = C.framePre fun _ => S := C.gIdentity_6 fun x => by
  have h := (C.submoduleSystemIff_2 ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [framePreIffMul]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem framePreLow (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (C.oneLeValuation j (S j)) - rank (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨SubmoduleSystem.submoduleInProof_129 _ _ (C.framePre T).1, (C.framePre T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (T j)).comap (selImpl R (C.comapDistinct ι)) := fun T => Subtype.ext (C.submoduleSystemIdentity_45 T)
  rw [rank, ← C.framePreEqBot (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨SubmoduleSystem.submoduleInProof_129 _ _ (C.framePre S).1, (C.framePre S).2⟩
    ⟨SubmoduleSystem.submoduleInProof_129 _ _ (C.framePre (C.low ι)).1, (C.framePre (C.low ι)).2⟩).toReal = _
  simp only [e, C.lowIdentity_14 le_rfl]
  rw [relEqSub (monotoneSetoid _ (subBound_5 fun j => C.lowBound_4 j _)), comapSubmoduleSel_2, comapSubmoduleSel_2,
    submoduleSystemSub_26, submoduleSystemSub_26, Finset.sum_sub_distrib]

theorem framePreIdentity (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊓ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j) := C.gIdentity_6 fun x => by
  have e : ∀ j, C.oneLeValuation j (C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j)) = C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j) := fun j =>
    C.sIdentity_28 (le_inf (C.lowBound_4 _ _) (C.lowBound_4 _ _)) (inf_le_left.trans (C.supLeInfLeRightLe _ _))
  simp only [iffIff, framePreIffMul, e, forall_and]

theorem framePreIdentity_5 (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊔ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j) := by
  have e : ∀ j, C.oneLeValuation j (C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j)) = C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j) := fun j =>
    C.sIdentity_28 ((C.lowBound_4 _ _).trans le_sup_left) (sup_le (C.supLeInfLeRightLe _ _) (C.supLeInfLeRightLe _ _))
  refine le_antisymm (sup_le (C.framePreBound fun j => (e j).symm ▸ le_sup_left)
    (C.framePreBound fun j => (e j).symm ▸ le_sup_right)) (C.aLeB_21 fun x hx => ?_)
  simp only [framePreIffMul, e, addIff_3] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.rangeIdentity y fun j => C.supLeInfLeRightLe j _ (hy j)
  refine addIff_3.2 ⟨C.idealInclusion ι y', C.framePreIffMul.2 fun j => hy' j ▸ hy j, C.idealInclusion ι (x - y'), C.framePreIffMul.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem framePreIdentity_6 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.framePre S).map t = C.framePre fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.oneLeValuation j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [oneLeValuation, inf_eq_left.2 ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t _))]
  refine le_antisymm (comapSubmoduleIff.2 (C.aLeB_21 fun x hx => ?_)) (C.aLeB_21 fun x hx => ?_)
  · rw [submoduleSystemIffArithmeticAction, ← idealInclusionEqArithmeticAction, framePreIffMul]
    intro j
    have : (C.oneLeValuation j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [oneLeValuation, SubmoduleSystem.Sub.subDirectSumSubmodules]
      exact sup_le_sup_left (arithmeticActionSumMemLe t _) _
    rw [arithmeticActionIdentity_90, e]
    exact this ⟨_, C.framePreIffMul.1 hx j, rfl⟩
  · simp only [framePreIffMul, e, addIff_3, specIffTop] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.rangeIdentity w fun j => (hw j).2
    refine ⟨C.idealInclusion ι w', C.framePreIffMul.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.oneLeValuation j (S j)) (hw j), ?_⟩
    rw [← idealInclusionEqArithmeticAction, eq_comm, idealInclusionIffLow]
    intro j
    rw [arithmeticActionIdentity_90, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem framePreIdentity_8 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.framePre S).comap t = C.framePre fun j => (C.oneLeValuation j (S j)).comap t := C.gIdentity_6 fun x => by
  rw [submoduleSystemIffArithmeticAction, ← idealInclusionEqArithmeticAction, framePreIffMul, framePreIffMul]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.oneLeValuation j (S j)).comap t := comapSubmoduleIff.1 ((arithmeticActionSumMemLe t _).trans (C.lowBound_4 j _))
  have e : C.oneLeValuation j ((C.oneLeValuation j (S j)).comap t) = (C.oneLeValuation j (S j)).comap t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.lowBound_8 j))
  rw [arithmeticActionIdentity_90, e]
  exact ⟨fun h => ⟨h, C.rangeIdentityIdealInclusionMem x j⟩, fun h => h.1⟩

theorem directSumSubmodulesIdentity_24 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.oneLeValuation j (S.directSum T) = (C.oneLeValuation j S).directSum (C.oneLeValuation j T) := by
  simp only [oneLeValuation, up, low, directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_3, directSumSubmodulesIdentity_5]

def mapLeCellBound : LaxHom M C.grImpl where
  app ι _ := C.subInProof_32 ι
  rank_app ι _ := (C.submoduleSystemIff_2 ι).choose_spec.1
  app_top ι _ := (C.submoduleSystemIff_2 ι).choose_spec.2.1
  map_le t A := by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_6]
    exact C.framePreBound fun j => C.cellBound j (monoIdentity t inf_le_left)
  le_comap t B := by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_8]
    refine C.framePreBound fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (comapSubmoduleIff.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((monoIdentity t inf_le_left).trans (comapSubmoduleLeB t B))
      ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t _)))
  app_directSum A B := C.gIdentity_6 fun x => by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_2, directSumSubmodulesIffInl, framePreIffMul]
    simp only [directSumSubmodulesIdentity_24, directSumSubmodulesIffInl, forall_and]
    exact and_congr (C.framePreIffMul (x := fun i => x (.inl i))).symm (C.framePreIffMul (x := fun i => x (.inr i))).symm

theorem botLe (S : M.Sub ι) : rank (M := C.grImpl) (C.subInProof_32 ι S) = rank S := (C.submoduleSystemIff_2 ι).choose_spec.1 S
theorem topIdentity_26 : C.subInProof_32 ι ⊤ = ⊤ := (C.submoduleSystemIff_2 ι).choose_spec.2.1
theorem botIdentity_25 : C.subInProof_32 ι ⊥ = ⊥ := by rw [framePreIdentity_2]; exact C.framePreEqBot fun _ => bot_le
theorem topIdentityBotLeEq : C.grImpl.mass = M.mass := by rw [mass, ← topIdentity_26, botLe, mass]

end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
