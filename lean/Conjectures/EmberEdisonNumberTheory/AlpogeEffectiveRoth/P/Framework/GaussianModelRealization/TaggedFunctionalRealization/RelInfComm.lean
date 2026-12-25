module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι]

theorem relBound_9 (A A' B B' : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.relBound_2 _ (A' ⊔ B) _).trans (add_le_add (M.relLeENNReal _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.relLeENNReal _ _ _

theorem relBound_15 (A A' B B' : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.relBound_2 _ (A' ⊓ B) _).trans (add_le_add (M.relBound_7 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.relBound_7 _ _ _

theorem relBound_11 {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.relBound_3 hA B).trans (M.relBound A' hB)

theorem relBound_48 {P P' Q X : M.toSubmoduleSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have hZImpl : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.relBound_3 le_sup_left P').trans
    ((M.relBound_2 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf]
    exact (M.relBound_3 hZImpl _).trans (M.relLeENNReal _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.relIdentity_7, inf_comm]

theorem sLeRel {P : ℝ → M.toSubmoduleSystem.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.relBound _ (hP (ht n))))

def CondSuccCondition {α : Type} (l : Filter α) (A B : α → M.toSubmoduleSystem.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace CondSuccCondition
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubmoduleSystem.Sub ι}

theorem tendstoOfTendstoOfTendstoOfLeOfLe {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.CondSuccCondition l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem lamInProof_2 (h : ∀ᶠ x in l, A x ≤ B x) : M.CondSuccCondition l A B :=
  tendstoOfTendstoOfTendstoOfLeOfLe tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.CondSuccCondition l A B) (h' : M.CondSuccCondition l B C) : M.CondSuccCondition l A C :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBound_2 _ _ _)

theorem mono (h : M.CondSuccCondition l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.CondSuccCondition l A B :=
  ((lamInProof_2 hA).trans h).trans (lamInProof_2 hB)

theorem submoduleEqTop (h : M.CondSuccCondition l A A') (h' : M.CondSuccCondition l B B') : M.CondSuccCondition l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBound_9 _ _ _ _)

theorem degreeOfLeN (h : M.CondSuccCondition l A A') (h' : M.CondSuccCondition l B B') : M.CondSuccCondition l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relBound_15 _ _ _ _)

theorem degBoundInProof (h : M.CondSuccCondition l A C) (h' : M.CondSuccCondition l B C) : M.CondSuccCondition l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.submoduleEqTop h'

theorem infIdemGt (h : M.CondSuccCondition l A B) (h' : M.CondSuccCondition l A C) : M.CondSuccCondition l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.degreeOfLeN h'

theorem supGt {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleSystem.Sub ι} (h : ∀ j ∈ s, M.CondSuccCondition l (F j) C) :
    M.CondSuccCondition l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lamInProof_2 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).degBoundInProof (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem infGt {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleSystem.Sub ι} (h : ∀ j ∈ s, M.CondSuccCondition l A (F j)) :
    M.CondSuccCondition l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lamInProof_2 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).infIdemGt (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem relIff_2 [l.NeBot] {X Y : M.toSubmoduleSystem.Sub ι} (h : M.CondSuccCondition l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end CondSuccCondition
end MeasuredSubmoduleSystem

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubmoduleSystem.Sub ι}

theorem aLeB_3 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem eRealLeDeg {α : Type} {l : Filter α} [l.NeBot] (h : M.toMeasuredSubmoduleSystem.CondSuccCondition l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.relIff_2
end CompleteMeasuredSubmoduleSystem

end ArithmeticProofFramework
