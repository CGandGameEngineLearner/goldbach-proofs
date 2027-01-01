import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.RootAlg
import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.RootBand
import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.Conj
import Conjectures.LanglandsBridges.V4SuInertWhittakerRootDetection.Int
namespace SU
theorem root : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (ψ : E → ℂˣ) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ j : Fin n,
      if i.val + 1 = j.val then u.val i j else 0)
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x y, ψ (x + y) = ψ x * ψ y) →
    (∀ x : E, σ x = x → ((∀ t ∈ O, σ t = t → ψ (x*t) = 1) ↔ x ∈ O)) →
    (∀ (a : Fin n → ℤ) (d : G), diag a d → ¬ Antitone a →
      ∃ u : G, N u ∧ θ u ≠ 1 ∧ K (d⁻¹ * u * d))) := by
  classical
  intro E _ O σ ϖ ψ n G J U K N θ diag _ hs hO hϖ hc hv _ hψ a d hd ha
  obtain ⟨hr,hd⟩ := hd
  obtain ⟨c,hc,htrace⟩ := hc
  obtain ⟨i,j,hij,hlt⟩ := getNext a ha
  let b : E := ((ϖ ^ (-1:ℤ) : Eˣ) : E)
  have hb : σ b = b := by
    simp only [b,Units.val_zpow_eq_zpow_val,map_zpow₀,hϖ]
  have ht : ¬ ∀ t ∈ O, σ t = t → ψ (b*t) = 1 := by
    intro h
    have hh := (hv (-1)).mp ((hψ b hb).mp h)
    omega
  push Not at ht
  obtain ⟨t,ht,hts,hne⟩ := ht
  let x := b*t*c
  have hx : σ x = b*t*σ c := by simp only [x,map_mul,hb,hts]
  let A := pair σ i j x
  obtain ⟨u,hu,hui,hun⟩ := make σ c htrace A J (cube σ i j hij x)
    (skew σ hs J (fun _ _ => rfl) i j hij x)
  obtain ⟨htri,hdiag,hsum⟩ := band i j hij x (σ x) c A u.val rfl hu
  refine ⟨u,⟨hun,htri,hdiag⟩,?_,?_⟩
  · unfold θ
    have hxy : x + σ x = b*t := by
      rw [hx,show x = b*t*c from rfl,← mul_add,htrace,mul_one]
    rw [hsum,hxy]
    exact hne
  have hJ : ∀ p q, J p q ≠ 0 → p.val+q.val+1=n := by
    intro p q hp
    by_contra hh
    apply hp
    simp [J,hh]
  apply SU.conj O σ ϖ hϖ hv a d hr hd u J hJ hun
  rw [hu,hui]
  apply weighted O ϖ a A c (σ c) hc (hO c hc)
  have hsingle (p q : Fin n) (h : a p < a q) (z : E) (hz : z ∈ O) (r s : Fin n) :
      ((ϖ ^ (a s - a r) : Eˣ) : E) * Matrix.single p q (b*t*z) r s ∈ O := by
    rw [Matrix.single_apply]
    split_ifs with h'
    · obtain ⟨rfl,rfl⟩ := h'
      unfold b
      rw [← mul_assoc,← mul_assoc,← Units.val_mul,← zpow_add]
      exact mul_mem (mul_mem ((hv (a q - a p + (-1))).mpr (by omega)) ht) hz
    · rw [mul_zero]
      exact O.zero_mem
  intro r s
  rw [show A = Matrix.single i j x + Matrix.single j.rev i.rev (σ x) from rfl,
    Matrix.add_apply,mul_add,hx]
  exact add_mem (hsingle i j hlt c hc r s)
    (hsingle j.rev i.rev (by rw [hr,hr]; omega) (σ c) (hO c hc) r s)
end SU
