import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Bound
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Iwa
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Dom
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Twist
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Total
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Zero

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ)
      (n : ℕ) (ψ : F → ℂˣ) (ζ : Fˣ →* ℂˣ)
      (V : Type) [AddCommGroup V] [Module ℂ V],
    let G := (Matrix (Fin n) (Fin n) F)ˣ
    let K := fun k : G => ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ j : Fin n,
      if i.val + 1 = j.val then u.val i j else 0)
    let χ := fun g : G => ζ (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) F →* F) g)
    ∀ (π : Representation ℂ G V) (v : V),
    2 ≤ n →
    (∀ x : Fˣ, ∃! a : ℤ, ((x * ϖ ^ (-a) : Fˣ) : F) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Fˣ) : F) ∈ O) →
    (∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a) →
    (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, (∀ t ∈ O, ψ (x*t) = 1) ↔ x ∈ O) →
    Submodule.span ℂ (Set.range (fun g => π g v)) = ⊤ →
    (∀ k, K k → (χ k : ℂ) • π k v = v) →
    (∀ (a : Fin n → ℤ) (d : G), Antitone a →
      d.val = Matrix.diagonal (fun l => ((ϖ ^ a l : Fˣ) : F)) →
      ∃ (m : ℕ) (k : Fin m → G) (c : ℂ), 0 < m ∧ (∀ i, K (k i)) ∧
        (∃ i, k i = 1) ∧ (∑ i, (χ (k i * d) : ℂ) • π (k i * d) v) = c • v) →
    ∀ L : V →ₗ[ℂ] ℂ, (∀ u, N u → ∀ y, L (π u y) = (θ u : ℂ) * L y) →
      (L v = 0 ↔ L = 0)) := by
  classical
  intro F _ O ϖ n ψ ζ V _ _ G K N θ χ π v hn hun hv hadd hψ hspan hk hsum L hL
  constructor
  · intro hzero
    let W := fun g : G => (χ g : ℂ) * L (π g v)
    obtain ⟨hl,hr⟩ := TW.twist O ψ ζ π v L hk hL
    have hW : ∀ g, W g = 0 := by
      refine TW.detZero O ϖ ψ W hψ hl hr (TW.iwa O ϖ hun)
        (TW.dom O ϖ ψ hv hψ W hl hr) ?_ TW.score ?_
      · intro a ha
        obtain ⟨m,k,c,_,hk',hi,he⟩ := hsum a (TW.D ϖ a) ha rfl
        refine ⟨m,k,hk',hi,?_⟩
        have H := congrArg L he
        rw [map_sum, map_smul, hzero, smul_zero] at H
        simpa only [map_smul, smul_eq_mul, W] using H
      · intro a b ha hb u k l hu hk' hl' he
        obtain ⟨hbound,heq⟩ := TW.bound O ϖ hv a b ha u k l hu hk' hl' he
        by_cases e : b = a
        · exact Or.inr ⟨e,heq e⟩
        exact Or.inl (TW.decrease a b hb (TW.total O ϖ hv a b u k l hu hk' hl' he) hbound e)
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact (mul_eq_zero.mp (hW g)).resolve_left (χ g).ne_zero
  · intro he
    rw [he]
    rfl
