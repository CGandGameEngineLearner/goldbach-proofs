import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Fixed
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Dense
open HFD.Cyclic
namespace CPR
set_option maxHeartbeats 400000 in
theorem recover (A Ω : Type) [Group A] (D : Subgroup A) (J : ℕ → Subgroup A)
    (pt : ℕ → Ω → A) (reps : ℕ → A → Finset A) (shell : ℕ → Finset A)
    (hr : ∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D)
    (h : A → ℂ) (hn : h ≠ 0) (hD : ∀ a∈D, T a h = h)
    (hir : ∀ g∈Z h, g ≠ 0 → Z g = Z h)
    (hf : ∀ t, FiniteDimensional ℂ (fixed (Z h) (J t)) ∧
      Module.finrank ℂ (fixed (Z h) (J t)) ≤ (shell t).card)
    (hbase : ∃ t, J t ≤ D) :
    let avg := fun (t : ℕ) (x g : A) => ∑ a∈reps t g, h (x*a*g)
    (∀ t, ∀ x g : Fin ((shell t).card + 1) → A,
        (Matrix.of fun i j => avg t (x i) (g j)).det = 0) ∧
    ∃ (m : ℕ → ℕ) (b : ∀ t, Fin (m t) → A) (z : ∀ t, Ω → Fin (m t) → ℂ),
      ∀ t i x g, (∑ j, z t i j * avg t (x*b t j) g) = avg t (pt t i) g * h x := by
  classical
  intro avg
  let V t := fixed (Z h) (J t)
  haveI inst (t) : FiniteDimensional ℂ (V t) := (hf t).1
  let v (t : ℕ) (g : A) (x : A) := avg t x g
  have hm (t : ℕ) (g : A) : v t g ∈ V t := by
    change v t g ∈ Z h ∧ ∀ a∈J t, T a (v t g) = v t g
    constructor
    · have eq : v t g = ∑ a∈reps t g, T a (T g h) := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [eq]
      exact Submodule.sum_mem _ fun a _ => stable h _ (stable h _ (memZ h) g) a
    · intro a ha
      funext x
      exact HFD.avgFixed D (J t) h g (reps t g) (fun b hb => congrFun (hD b hb))
        (hr t g) x ⟨a,ha⟩
  refine ⟨fun t => det (V t) _ (hf t).2 (v t) (hm t), ?_⟩
  obtain ⟨u,hu⟩ := hbase
  have le (t) : V t ≤ Z h := by
    intro g hg
    exact (show g ∈ Z h ∧ ∀ a∈J t, T a g = g from hg).1
  choose m b z hz using fun t => dense A (Z h) (V t) h (memZ h) (le t) (stable h) hir hn D hD
    (V u) (fun g hg hfix => ⟨hg,fun a ha => hfix a (hu ha)⟩)
  exact ⟨m,b,fun t i => z t (pt t i),fun t i x g => hz t (pt t i) x (v t g) (hm t g)⟩
end CPR