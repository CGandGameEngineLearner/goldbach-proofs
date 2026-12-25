import Mathlib

theorem Conjectures.MolsTen.OrthogonalPairNormalization : ∀ n : ℕ, ∀ X Y : Fin n → Fin n → Fin n, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∀ r₀ : Fin n, ∃ X' Y' : Fin n → Fin n → Fin n, ((∀ r c₁ c₂, X' r c₁ = X' r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X' r₁ c = X' r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y' r c₁ = Y' r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y' r₁ c = Y' r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X' r₁ c₁ = X' r₂ c₂ → Y' r₁ c₁ = Y' r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) ∧ (∀ c, X' r₀ c = c) ∧ (∀ c, Y' r₀ c = c) := by
  intro n X Y h r₀
  have : Nonempty (Fin n) := ⟨r₀⟩
  obtain ⟨hXr, hXc, hYr, hYc, hXY⟩ := h
  have hXbij : Function.Bijective (X r₀) :=
    Finite.injective_iff_bijective.mp (fun a b hab => hXr r₀ a b hab)
  set p : Fin n → Fin n := Function.invFun (X r₀) with hpdef
  have hpR : ∀ c, X r₀ (p c) = c := fun c =>
    Function.rightInverse_invFun hXbij.2 c
  have hpinj : Function.Injective p := by
    intro a b hab
    have := congrArg (X r₀) hab
    rwa [hpR a, hpR b] at this
  have hYinj : Function.Injective (fun c => Y r₀ (p c)) := by
    intro a b hab
    exact hpinj (hYr r₀ (p a) (p b) hab)
  have hYbij : Function.Bijective (fun c => Y r₀ (p c)) :=
    Finite.injective_iff_bijective.mp hYinj
  set q : Fin n → Fin n := Function.invFun (fun c => Y r₀ (p c)) with hqdef
  have hqL : ∀ c, q (Y r₀ (p c)) = c := fun c =>
    Function.leftInverse_invFun hYinj c
  have hqR : ∀ u, Y r₀ (p (q u)) = u := fun u =>
    Function.rightInverse_invFun hYbij.2 u
  have hqinj : Function.Injective q := by
    intro a b hab
    have := congrArg (fun t => Y r₀ (p t)) hab
    rwa [hqR a, hqR b] at this
  refine ⟨fun r c => X r (p c), fun r c => q (Y r (p c)), ⟨?_, ?_, ?_, ?_, ?_⟩, hpR, hqL⟩
  · intro r c₁ c₂ hcc
    exact hpinj (hXr r (p c₁) (p c₂) hcc)
  · intro r₁ r₂ c hrr
    exact hXc r₁ r₂ (p c) hrr
  · intro r c₁ c₂ hcc
    exact hpinj (hYr r (p c₁) (p c₂) (hqinj hcc))
  · intro r₁ r₂ c hrr
    exact hYc r₁ r₂ (p c) (hqinj hrr)
  · intro r₁ c₁ r₂ c₂ hxx hyy
    obtain ⟨hr, hc⟩ := hXY r₁ (p c₁) r₂ (p c₂) hxx (hqinj hyy)
    exact ⟨hr, hpinj hc⟩
