import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Arithmetic
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Coeff
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Field
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Descent
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Lift
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.PolyRep
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Cyclic
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanMap

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4AdmissibleWeilComposition : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let I := Fin n
    let M := Matrix I I k
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    let param := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      let stable := fun Y : Submodule k (I → k) =>
        ∀ g ∈ W, d g = 1 → ∀ x ∈ Y, (r g).val.val.mulVec x ∈ Y
      cocycle H d r ∧
      (∀ i j, ContinuousOn (fun g => (r g).val.val i j) geom) ∧
      (∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
        ∀ g ∈ W, ∀ i j, (r g).val.val i j ∈ A) ∧
      (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y')
    let jordan := fun (H : Subgroup Mˣ) (d : D) (g : Γ) (x u s : H) =>
      (u.val.val - 1)^n = 0 ∧ twistSS d g s.val.val ∧
      u.val.val * s.val.val = s.val.val * act d g u.val.val ∧ x = u*s
    ∀ (V : P → ValuationSubring B) (G H : Subgroup Mˣ) (σ τ : D)
      (f : G →* H) (a : Γ → H) (ρ : Γ → G),
    let U := {v : P | ∀ g ∈ (V v).inertiaSubgroup F,
      σ g.val = 1 ∧ τ g.val = 1 ∧ ρ g.val = 1}
    let T := {v ∈ U | ∀ g ∈ (V v).inertiaSubgroup F, a g.val = 1}
    let ψ := fun g => f (ρ g) * a g
    0 < n → p ≠ l → (∀ v, (V v).comap (algebraMap F B) = v.val) →
    closed G → closed H → action G σ → action H τ →
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle H τ a →
    (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
    (∀ g ∈ W, twistSS τ g (a g).val.val) →
    (∀ g ∈ W, ∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    param G σ ρ → Uᶜ.Finite →
    Tᶜ.Finite ∧ Set.Finite (a '' geom) ∧ param H τ ψ ∧
    (∀ v ∈ T, ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1 ∧ ψ g.val = 1) ∧
    ∀ g ∈ W,
      (∃ u s, jordan G σ g (ρ g) u s) ∧
      ∀ u s, jordan G σ g (ρ g) u s →
        jordan H τ g (ψ g) (f u) (f s * a g) ∧
        ∀ x y : G, y.val.val = x.val.val * s.val.val * act σ g x.val.inv →
          (f y * a g).val.val = (f x).val.val * (f s * a g).val.val *
            act τ g (f x).val.inv) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle param jordan V G H σ τ f a ρ U T ψ hn hpl hV hG hH hσ hτ hf ha hc hss he hρ hU
  obtain ⟨hT,hfin,hψ,hcont,hgood,hconj⟩ :=
    AC.arithmetic p l n F k ι V G H σ τ f a ρ hn hpl hV hG hH hσ hτ hf ha hc hss he hρ hU
  have hcoef := AC.coeffComp p l n F k ι G H σ f a ρ hf hρ.1 hρ.2.2.1
    (AC.coeffA p l n F k ι H τ a ha hfin)
  refine ⟨hT,hfin,⟨hψ,hcont,hcoef,?_⟩,hgood,?_⟩
  · apply AC.descend p l n F k ι G H σ τ f a ρ hf ha hρ hψ
    · intro N q hN hd hq
      exact AC.crA p l n F k ι H τ a N q hN hd hq hfin hss
    · intro N r q b hr hq hp
      exact AC.crLift ι r q b hr hq hp AC.crPoly
  · intro g hg
    refine ⟨AC.jordanExists p l n F k ι G σ hG hσ g (ρ g),?_⟩
    intro u s hj
    exact ⟨AC.jordanMap p l n F k ι G H σ τ f a hσ hf g (hss g hg) (he g hg) (ρ g) u s hj,
      fun x y hy => hconj g hg x y s hy⟩
