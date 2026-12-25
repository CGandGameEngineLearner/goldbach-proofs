module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.StrictSupLeSupRightTheory
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem xLeY_3 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toMeasuredSubmoduleSystem.relBound_3 (hX n) Y).trans (T.toMeasuredSubmoduleSystem.relBound _ (hY n))

theorem tendstoGtRel_19 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toMeasuredSubmoduleSystem.relLeENNReal _ _ _

theorem tendstoBound_16 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem tendstoBound_18 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem relDistinct_4 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.subInProof φ S) (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  LatticeSystem.relDistinct (N := T.toLatticeSystem) ⟨_, hSMem φ hS⟩ ⟨_, hSMem_2 φ⟩

theorem addIdentity_608 (n : ℕ) (S : T.Sub ι) : T.subInProof (n + 1 : ℕ) S ⊔ T.scale n (T.o.pow ι) = T.subInProof n S :=
  supAssocSupEqRightEq_2 (Nat.cast_le.2 n.le_succ) S

theorem tendstoBound_22 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.subInProof n S ≤ T.subInProof n (A k)) ∧ Tendsto (fun k => T.rel (T.subInProof n (A k)) (T.subInProof n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendstoBound_16 (A := fun k => T.subInProof n (A k))
    (fun k => hSMem n (hA k)) (fun k k' h => supLeSupRightLe n (anti h)) (relDistinct_4 n (hA 0))
    fun k => T.toMeasuredSubmoduleSystem.relBound _ (leSupRightLe_4 n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (xLeY_3 (tendstoGtRel_19 (lim (n + 1)) _) (fun k => (le n k).trans (addIdentity_608 n _).ge) fun _ => le_rfl)
    (xLeY_3 (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (addIdentity_608 n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subInProof n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem tendstoBound_25 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.subInProof n (A k) ≤ T.subInProof n S) ∧ Tendsto (fun k => T.rel (T.subInProof n S) (T.subInProof n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendstoBound_18 (A := fun k => T.subInProof n (A k))
    (fun k => hSMem n (hA k)) (fun k k' h => supLeSupRightLe n (mono h)) (relDistinct_4 n hU)
    fun k => (T.toMeasuredSubmoduleSystem.relBound_3 (supLeSupRightLe n (hAU k)) _).trans
      (T.toMeasuredSubmoduleSystem.relBound _ (leSupRightLe_4 n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (xLeY_3 (lim n) (fun _ => le_rfl)
      fun k => (addIdentity_608 n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (xLeY_3 (tendstoGtRel_19 (lim (n + 1)) _) (fun _ => le_rfl) fun k => (addIdentity_608 n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subInProof n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem sIdentity_39 {s : Set (T.Sub ι)} (h : T.SubCondition_4 s S) : T.subInProof_56 s = S := by
  have ex : ∃ S, T.SubCondition_4 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subInProof_56, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem sIdentity_25 {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) : T.subInProof_81 s = S := by
  have ex : ∃ S, T.SubSubConditionCondition s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subInProof_81, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem subConditionGtRel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.SubCondition_4 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendstoBound_22 (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => sBound hS (hA t) fun n => ?_,
    fun B hB le => sBound hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (isAdmissibleReflLe n S).trans (((h n).1 ⌈t⌉₊).trans (supLeSupRightLe n (anti (Nat.le_ceil t))))
  · exact xLeY_3 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (isAdmissibleReflLe n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toMeasuredSubmoduleSystem.relBound_3 ((anti (Nat.floor_le ht)).trans (isAdmissibleReflLe _ _)) _).trans
      (T.toMeasuredSubmoduleSystem.relBound _ (shiftMonotoneLe (Nat.le_ceil φ) S))

theorem rangeGtRel_3 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.SubSubConditionCondition (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendstoBound_25 (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => sBound (hA t) hS fun n => ?_,
    fun B hB le => sBound hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (isAdmissibleReflLe n _)).trans ((h n).1 ⌈t⌉₊)
  · exact xLeY_3 (h n).2 (fun _ => isAdmissibleReflLe n S) fun k => supLeSupRightLe n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toMeasuredSubmoduleSystem.relBound_3 (isAdmissibleReflLe _ S) _).trans (T.toMeasuredSubmoduleSystem.relBound _
      ((shiftMonotoneLe (Nat.le_ceil φ) _).trans (supLeSupRightLe φ (mono (Nat.floor_le zero_le)))))

theorem relDistinct_3 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (hSMem 0 hS)).1 (T.toMeasuredSubmoduleSystem.relBound_3 (isAdmissibleReflLe 0 S) _)

theorem sMembership_11 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := tendstoBound_16 (A := fun n => T.subInProof n S) (fun n => hSMem n hS)
    (fun n n' hn => shiftMonotoneLe (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (hSMem (0 : ℕ) hS)).1, h⟩)
    fun n => (T.relBound_2 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toMeasuredSubmoduleSystem.relBound _ (isAdmissibleReflLe n S)) _)
  rwa [le_antisymm (xLeY_3 lim (fun n => isAdmissibleReflLe n S) fun _ => le_rfl) (sBound (T.L_le_C ι hB) hS le)]

end ArithmeticProofFramework.StrictSupLeSupRightTheory
