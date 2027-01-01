import Mathlib

theorem IW.bridge : (by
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
    stable V → (∃ f ∈ V, fixed K f ∧ f 1 = 1) →
    (∃ e ∈ Y, (∀ b : B, ∀ i : I, e (b.val * i.val) = (χ b : ℂ)) ∧
      (∀ x, e x ≠ 0 → ∃ b : B, ∃ i : I, x = b.val * i.val) ∧
      Submodule.span ℂ (Set.range fun g => tr g e) = V) →
    (∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U →
      ∃ f ∈ U, f ∈ Y ∧ f 1 = 1) →
    (∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) →
      Submodule.span ℂ {u | ∃ g : G, ∃ f ∈ Z, u = tr g f} ⊓ Y = Z) →
    (simpleCorner ↔ simpleInd) ∧
    (simpleCorner → ∃ f ∈ V, fixed K f ∧ f 1 = 1 ∧
      ∀ U W : Submodule ℂ (G → ℂ), W < U → U ≤ V → stable U → stable W →
        f ∈ U ∧ f ∉ W)) := by
  classical
  intro G _ _ _ _ B K I χ a V Y tr fixed stable op simpleCorner simpleInd hIK hIo hIc hKo hKc hBK hχ hco hV hY hst hfix he hit corner
  have yv : Y ≤ V := fun f hf => ((hY f).mp hf).1
  have forward (hsc : simpleCorner) : simpleInd := by
    intro U huv hu hus
    obtain ⟨f,hfu,hfy,h1⟩ := hit U huv hu hus
    have hn : U ⊓ Y ≠ ⊥ := by
      intro eq
      have z : f ∈ U ⊓ Y := ⟨hfu,hfy⟩
      rw [eq, Submodule.mem_bot] at z
      exact zero_ne_one ((congrFun z 1).symm.trans h1 : (0:ℂ) = 1)
    have hz : U ⊓ Y = Y := by
      apply hsc _ inf_le_right hn
      intro n g c hy f hf
      exact ⟨U.sum_mem fun i _ => U.smul_mem _ (hus _ f hf.1), hy f hf.2⟩
    obtain ⟨e,hey,_,_,hgen⟩ := he
    have heu : e ∈ U := (show e ∈ U ⊓ Y by rw [hz]; exact hey).1
    refine le_antisymm huv ?_
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hus g e heu
  refine ⟨⟨forward,?_⟩,?_⟩
  · intro hsi Z hzy hz hop
    let S := {u | ∃ g : G, ∃ f ∈ Z, u = tr g f}
    let U := Submodule.span ℂ S
    have hU : U ≤ V := by
      apply Submodule.span_le.mpr
      rintro u ⟨g,f,hf,rfl⟩
      exact hst g f (yv (hzy hf))
    have hn : U ≠ ⊥ := by
      intro e
      have h : Z ≤ U := by
        intro f hf
        exact Submodule.subset_span (show f ∈ S from ⟨1,f,hf,by simp [tr]⟩)
      exact hz (bot_unique (e ▸ h))
    have hs : stable U := by
      intro g f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z,y,hy,rfl⟩ := hx
        exact Submodule.subset_span (show tr g (tr z y) ∈ S from ⟨g*z,y,hy,by funext t; simp [tr,mul_assoc]⟩)
      | zero => exact U.zero_mem
      | add x y hx hy ih jh => exact U.add_mem ih jh
      | smul t x hx ih => exact U.smul_mem t ih
    have eq : U = V := hsi U hU hn hs
    have e : U ⊓ Y = Z := corner Z hzy hop
    rw [eq, inf_eq_right.mpr yv] at e
    exact e.symm
  · intro hsc
    obtain ⟨f,hf,hk,h1⟩ := hfix
    refine ⟨f,hf,hk,h1,?_⟩
    intro U W hwu huv hus hws
    have eu := forward hsc U huv (ne_bot_of_gt hwu) hus
    have ew : W = ⊥ := by
      by_contra hw
      exact hwu.ne ((forward hsc W (hwu.le.trans huv) hw hws).trans eu.symm)
    rw [eu,ew, Submodule.mem_bot]
    exact ⟨hf, fun e => zero_ne_one ((congrFun e 1).symm.trans h1 : (0:ℂ) = 1)⟩
