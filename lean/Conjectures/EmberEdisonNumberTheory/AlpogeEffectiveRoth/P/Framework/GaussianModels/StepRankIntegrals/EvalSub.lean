module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.HSInf

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem submoduleInProof_72.subEqEval_3 (f : A → B) (w : submoduleInProof_72 R A ι) :
    ∃ w' : submoduleInProof_72 R B ι, ∀ (M : SubmoduleSystem.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.comap t) (hw M U)⟩

private theorem submoduleInProof_72.subIdentity_174 (w : submoduleInProof_72 R A ι) (κ : Type) [Fintype κ] : ∃ w' : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.pi fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : submoduleInProof_72 R A (ι × κ), ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).comap (selImpl R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(submoduleInProof_72.bot Unit).comap 0, fun _ _ => comapSubmoduleEqTop _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (selImpl R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [subEqUniv] using key Finset.univ

private theorem submoduleInProof_72.subEqEval_4 (w : submoduleInProof_72 R A ι) (w' : submoduleInProof_72 R A κ) : ∃ p : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).rectProd (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := submoduleInProof_72.subIdentity_174.{u} w κ
  obtain ⟨b, hb⟩ := submoduleInProof_72.subIdentity_174.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [rectProd, ← ha, ← hb]
  rfl

theorem submoduleInProof_72.evalMembership_9 {I : Type*} {l : Filter I} {M : I → SubmoduleSystem.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : submoduleInProof_72 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteMassSubmoduleSystem.evalSubInProof {I : Type*} {l : Filter I} [l.NeBot] {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι), Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (w.eval V))))
    {𝒱 subInProof_60 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) (c' : ∀ i, SubmoduleSystem.ClosedImpl (subInProof_60 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (subInProof_60 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ subInProof_60 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p => V a) ι S) (hT : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteMassSubmoduleSystem.rank (M := N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨w, rfl⟩ := (SubmoduleSystem.submoduleSystemIffSubmodule _ _).1 hS
  obtain ⟨w', rfl⟩ := (SubmoduleSystem.submoduleSystemIffSubmodule _ _).1 hT
  obtain ⟨s, hs⟩ := submoduleInProof_72.subEqEval_3.{u} Subtype.val w
  obtain ⟨t, ht⟩ := submoduleInProof_72.subEqEval_3.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := submoduleInProof_72.subEqEval_4.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [submoduleInProof_72.evalMembership_9 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    submoduleInProof_72.evalMembership_9 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end ArithmeticProofFramework
