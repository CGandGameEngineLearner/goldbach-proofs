module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.IntegralSubmoduleSystems.IntegralModelReduction.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace submoduleInProof_72
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqInf {J : Type} (s : Finset J) (w : J → submoduleInProof_72 R A ι) :
    ∃ w' : submoduleInProof_72 R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(submoduleInProof_72.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem subEqSubmoduleSystem_2 (w : submoduleInProof_72 R A ι) (κ : Type) [Fintype κ] : ∃ w' : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = SubmoduleSystem.Sub.pi fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := subEqInf.{u} Finset.univ fun j : κ => w.comap (selImpl R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, SubmoduleSystem.Sub.subEqUniv]; rfl⟩

theorem subEqEval (w : submoduleInProof_72 R A ι) (w' : submoduleInProof_72 R A κ) : ∃ v : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).rectProd (w'.eval U) := by
  obtain ⟨p, e⟩ := w.subEqSubmoduleSystem_2.{u} κ
  obtain ⟨p', e'⟩ := w'.subEqSubmoduleSystem_2.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [SubmoduleSystem.Sub.rectProd, ← e, ← e']
    rfl⟩
end submoduleInProof_72

variable {N : Type} [CoordinateAlphabet N] {K : Type} [Field K] {Q : PartitionPath N → Prop}

theorem existsSubmoduleEval {M : FiniteMassSubmoduleSystem.{u} K} {F : PartitionPath N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F A) ι S) : ∃ w : submoduleInProof_72 K ({x // Q x} × ℝ) ι, w.eval (subInProof_62 Q F) = S ∧
      ∀ (M' : FiniteMassSubmoduleSystem.{u} K) (F' : PartitionPath N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.IsFiltrationOn A → (F' x).step a ∈ 𝒰) → SubmoduleSystem.GeneratedBy 𝒰 ι (w.eval (subInProof_62 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end ArithmeticProofFramework
