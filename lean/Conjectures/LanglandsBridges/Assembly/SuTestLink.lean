import Conjectures.LanglandsBridges.Assembly.Compat.V4SuInertPrincipalSphericalSums
import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection

open Conjectures.LanglandsBridges
namespace LiuSuLink
/-- v4 §9.9 Step 2: simultaneous use of the actual Iwasawa, finite coset
sum and Whittaker detection tasks, for a spherical cyclic section. -/
theorem inertSpherical : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (n : ℕ) (ξ : Multiplicative (Fin n → ℤ) →* ℂˣ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let model := fun f : G → ℂ => (∀ g, ¬ U g → f g = 0) ∧
      ∀ (a : Fin n → ℤ) (d u k : G), diag a d → N u → K k →
        f (u * d * k) = (ξ (Multiplicative.ofAdd a) : ℂ)
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O) →
    (∃ R : Finset E, ∀ y ∈ O, ∃ r ∈ R, r ∈ O ∧ (y - r) / ϖ.val ∈ O) →
    ∀ (ψ : E → ℂˣ) (L : (G → ℂ) →ₗ[ℂ] ℂ),
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ j : Fin n,
      if i.val + 1 = j.val then u.val i j else 0)
    (∀ x y, ψ (x + y) = ψ x * ψ y) →
    (∀ x : E, σ x = x → ((∀ t ∈ O, σ t = t → ψ (x*t) = 1) ↔ x ∈ O)) →
    ∃ f, model f ∧ f 1 = 1 ∧ (∀ k, K k → tr k f = f) ∧
      ((∀ u g, N u → U g → L (tr (u * g) f) = (θ u : ℂ) * L (tr g f)) →
       (L f = 0 ↔ ∀ g : G, U g → L (tr g f) = 0))) := by
  classical
  intro E _ O σ ϖ n ξ G J U K N diag tr model hn hs ho hp hc hv hx hr ψ L θ add conductor
  obtain ⟨⟨f,hf,_⟩,sums⟩ := Assembly.Compat.V4SuInertPrincipalSphericalSums E O σ ϖ n ξ hn hs ho hp hc hv hx hr
  obtain ⟨one,fixed,cosets⟩ := sums f hf
  refine ⟨f,hf,one,fixed,?_⟩
  intro covariance
  have iw := (Assembly.Compat.V4SuInertIntegralIwasawaDescent E O σ ϖ n hn hs ho hp hc hv hx).2.1
  let W := fun g => L (tr g f)
  have law (u g k : G) (hu : N u) (hg : U g) (hk : K k) : W (u*g*k) = (θ u : ℂ) * W g := by
    have eq : tr (u*g*k) f = tr (u*g) (tr k f) := by funext x; simp [tr,mul_assoc]
    unfold W
    have hfix : tr k f = f := fixed k hk
    rw [eq,hfix,covariance u g hu hg]
  have result := (V4SuInertWhittakerRootDetection E O σ ϖ ψ n hn hs ho hp hc hv add conductor).2 iw W law
  have h := result (by
    intro a d hd _
    have ud : U d := by
      rw [show d = V4SuCompatTW.D ϖ a from Units.ext hd.2]
      exact V4SuCompatInert.U_diag hp hd.1
    obtain ⟨m,k,hm,hk,hi,_,_,sum⟩ := cosets d ud
    refine ⟨m,k,∑ i, f (k i * d),hm,hk,hi,?_⟩
    intro x _
    let shift : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
      { toFun := tr x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    let eval : (G → ℂ) →ₗ[ℂ] ℂ := L.comp shift
    have e := congrArg eval sum
    rw [map_sum,map_smul] at e
    simpa only [eval,shift,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,tr,W,mul_assoc,smul_eq_mul] using e)
  simpa [W,tr] using h.2

#print axioms inertSpherical
end LiuSuLink
