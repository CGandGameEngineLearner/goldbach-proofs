module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
namespace SupportSingleSubsetIsDenseTheory

section Flat
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def FixCondition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
theorem spanIdentity_8 (a : σ) (u : σ → X) : boxSum {a} u = u a := by simp [boxSum]
theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem FixCondition.mono (h : FixCondition s u) (ht : t ⊆ s) : FixCondition t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem FixCondition.insertUpdate [DecidableEq σ] {a : σ} (h : FixCondition (insert a s) u) (ha : a ∉ s) :
    boxSum (insert a s) u = u a ⊞₂ boxSum s u := h.elim fun _ h => spanIdentity_4 h.1 ha h.2
theorem FixCondition.erase [DecidableEq σ] {a : σ} (h : FixCondition s u) (ha : a ∈ s) :
    boxSum s u = u a ⊞₂ boxSum (s.erase a) u := by
  rw [← FixCondition.insertUpdate (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem FixCondition.spanIdentity_39 [DecidableEq σ] {a b : σ} (h : FixCondition s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    boxSum s u = (u a ⊞₂ u b) ⊞₂ boxSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.elimInProof (mem a ha) (mem b hb) (SmulBoxSpanDisjointUnionRightData.spanInProof ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem FixCondition.map {s : Finset τ} (e : τ ↪ σ) (h : FixCondition (s.map e) u) : boxSum (s.map e) u = boxSum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, spanEqZero, spanEqZero]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [spanIdentity_4 flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      spanIdentity_4 (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem FixCondition.coe (h : FixCondition s u) : boxSum s u = boxSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact FixCondition.map _ (e.symm ▸ h)
theorem spanIdentity_9 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : boxSum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), xIdentity,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | hNeInProof
      · rw [List.map_cons, List.foldr_cons, zero l hb, boxEqTop, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right hNeInProof, xIdentity, ih hl (by simpa [hNeInProof.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : GaussianGeometry K} {σ Γ : Type} {Z : σ → MixedSampleSpace → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem matrixCondition_3 : IsPolarToInvariants (0 : W.M.F) := fun p _ => (matrixEqZero_2 p).le
structure SubmoduleTopMatrixConditionFixData (E : MixedSampleSpace → Γ) (x x' : W.M.F) : Prop where
  topInProof_2 : IsPolarToInvariants x
  matrixCondition_13 : IsPolarToInvariants x'
  box : IsPolarToInvariants (x ⊞₂ x')
  fix : IsFixedByStabilizer E x
  fix' : IsFixedByStabilizer E x'
theorem SubmoduleTopMatrixConditionFixData.symm {E : MixedSampleSpace → Γ} {x x' : W.M.F} (h : SubmoduleTopMatrixConditionFixData E x x') : SubmoduleTopMatrixConditionFixData E x' x :=
  ⟨h.matrixCondition_13, h.topInProof_2, boxMidIdentityEq x x' ▸ h.box, h.fix', h.fix⟩
theorem matrixConditionSubmodule {E : MixedSampleSpace → Γ} {x : W.M.F} (h : IsPolarToInvariants x) (hx : IsFixedByStabilizer E x) : SubmoduleTopMatrixConditionFixData E x 0 :=
  ⟨h, matrixCondition_3, by rwa [boxEqTop], hx, (submoduleMatrixIsClosed E).1.zero⟩
theorem addIdentitySmul {E : MixedSampleSpace → Γ} {x : W.M.F} (h : IsPolarToInvariants x) (hx : IsFixedByStabilizer E x) : SubmoduleTopMatrixConditionFixData E x x :=
  ⟨h, h, by simpa [← addIdentity_5] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem flatMem (hZImpl : MutuallyIndependent fun i : s => Z i) (hx : ∀ i ∈ s, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer (Z i) (x i)) : FixCondition s x :=
  let ⟨𝒦, flat, mem, _⟩ := matrixConditionMembership hZImpl (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem matrixConditionEqMatrix_2 (hZImpl : MutuallyIndependent fun i : s => Z i) (hx : ∀ i ∈ s, SubmoduleTopMatrixConditionFixData (Z i) (x i) (x' i)) :
    IsPolarToInvariants (boxSum s x) ∧ conePairing (boxSum s x) (boxSum s x') = ∑ i ∈ s, conePairing (x i) (x' i) ∧
      boxSum s x ⊞₂ boxSum s x' = boxSum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.productSubmodules hZImpl.1
  obtain ⟨E, -, ind⟩ := isRatLeSqrt Unit loc
  have flat := fun i : s => smulBoxIdentityGe (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, IsPolarToInvariants y ∧ IsFixedByStabilizer (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨isClosedMatrixCondition n n' n'' (fun p hp => ⟨n.matrixEqZero_10 (f.monoSubsetUnionLeft (hZImpl.1 i)) hp, n'.matrixEqZero_10 (f'.monoSubsetUnionLeft (hZImpl.1 i)) hp⟩) a b,
      (submoduleMatrixIsClosed _).1.box _ ((submoduleMatrixIsClosed _).1.smul a _ f) _ ((submoduleMatrixIsClosed _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := matrixConditionEqDist hZImpl ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (submoduleMatrixIsClosed E).1.zero (submoduleMatrixIsClosed E).1.zero
  rw [(flatMem hZImpl fun i hi => ⟨(hx i hi).topInProof_2, (hx i hi).fix⟩).coe,
    (flatMem hZImpl fun i hi => ⟨(hx i hi).matrixCondition_13, (hx i hi).fix'⟩).coe,
    (flatMem hZImpl (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (submoduleMatrixIsClosed _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem matrixIdentity_102 [DecidableEq σ] (hZImpl : MutuallyIndependent fun i : s => Z i) (hx : ∀ i ∈ s, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : SubmoduleTopMatrixConditionFixData (Z a) (x a) y) : conePairing (boxSum s x) y = conePairing (x a) y ∧
      boxSum s x ⊞₂ y = boxSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := matrixConditionEqMatrix_2 hZImpl (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, matrixConditionSubmodule (hx i hi).1 (hx i hi).2]
  rw [spanIdentity_9 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (spanIdentity fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, matrixEqZero], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], boxEqTop _]

end SupportSingleSubsetIsDenseTheory
end ArithmeticProofFramework.ResidueGeometry
