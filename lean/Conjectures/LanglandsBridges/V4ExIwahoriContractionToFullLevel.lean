import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.Basic
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.Bridge
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.Cyclic
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.Hit
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.Corner

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (B K I : Subgroup G) (χ : B →* ℂˣ) (a : B)
      (V Y : Submodule ℂ (G → ℂ)),
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let fixed := fun (J : Subgroup G) (f : G → ℂ) => ∀ j ∈ J, tr j f = f
    let stable := fun U : Submodule ℂ (G → ℂ) => ∀ g : G, ∀ f ∈ U, tr g f ∈ U
    let op := fun (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) (f : G → ℂ) =>
      ∑ i, c i • tr (g i) f
    let simpleCorner := ∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y → Z ≠ ⊥ →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) → Z = Y
    let simpleInd := ∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U → U = V
    I ≤ K → IsOpen (I : Set G) → IsCompact (I : Set G) →
    IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val) →
    (∀ b : B, b.val ∈ K → χ b = 1) →
    (∀ L : Subgroup G, L ≤ K → IsOpen (L : Set G) →
      ∃ n : ℕ, ∀ i : I, ∃ b : B, ∃ l : L, χ b = 1 ∧
        a.val ^ n * i.val * (a.val ^ n)⁻¹ = b.val * l.val) →
    (∀ f, f ∈ V ↔ ((∀ b : B, ∀ x, f (b.val * x) = (χ b : ℂ) * f x) ∧
      ∃ L : Subgroup G, IsOpen (L : Set G) ∧ fixed L f)) →
    (∀ f, f ∈ Y ↔ f ∈ V ∧ fixed I f) →
    (∃ e ∈ Y, (∀ b : B, ∀ i : I, e (b.val * i.val) = (χ b : ℂ)) ∧
      (∀ x, e x ≠ 0 → ∃ b : B, ∃ i : I, x = b.val * i.val) ∧
      Submodule.span ℂ (Set.range fun g => tr g e) = V) ∧
    (∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U →
      ∃ f ∈ U, f ∈ Y ∧ f 1 = 1) ∧
    (∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) →
      Submodule.span ℂ {u | ∃ g : G, ∃ f ∈ Z, u = tr g f} ⊓ Y = Z) ∧
    (simpleCorner ↔ simpleInd) ∧
    (simpleCorner → ∃ f ∈ V, fixed K f ∧ f 1 = 1 ∧
      ∀ U W : Submodule ℂ (G → ℂ), W < U → U ≤ V → stable U → stable W →
        f ∈ U ∧ f ∉ W)) := by
  classical
  intro G _ _ _ _ B K I χ a V Y tr fixed stable op simpleCorner simpleInd hIK hIo hIc hKo hKc hBK hχ hco hV hY
  obtain ⟨hst, hfix⟩ := IW.basic G B K I χ a V Y hIK hIo hIc hKo hKc hBK hχ hco hV hY
  have he := IW.cyclic G B K I χ a V Y hIK hIo hIc hKo hKc hBK hχ hco hV hY hst
  have hh := IW.hit G B K I χ a V Y hIK hIo hIc hKo hKc hBK hχ hco hV hY
  have hc := IW.corner I V Y hIo hIc hst hY
  exact ⟨he, hh, hc, IW.bridge G B K I χ a V Y hIK hIo hIc hKo hKc hBK hχ hco hV hY hst hfix he hh hc⟩
