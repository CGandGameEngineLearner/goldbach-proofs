import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Common
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Weil
namespace AC

set_option maxHeartbeats 400000 in
theorem descend : (by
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
    ∀ (G H : Subgroup Mˣ) (σ τ : D) (f : G →* H) (a : Γ → H) (ρ : Γ → G),
    let ψ := fun g => f (ρ g) * a g
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle H τ a → param G σ ρ → cocycle H τ ψ →
    (∀ (N : Subgroup Γ) (q : N →* Mˣ), (∀ g ∈ N, g ∈ W) → (∀ g ∈ N, τ g = 1) →
       (∀ g : N, q g = (a g.val).val) → cr q) →
    (∀ (N : Subgroup Γ) (r q b : N →* Mˣ), cr r → cr q →
      (∀ i j, ∃ P : I → MvPolynomial (Bool × I × I) k, ∀ g : N,
        (b g).val i j = ∑ z, MvPolynomial.eval (coord (r g)) (P z) * (q g).val z j) → cr b) →
    let stable := fun Y : Submodule k (I → k) =>
      ∀ g ∈ W, τ g = 1 → ∀ x ∈ Y, (ψ g).val.val.mulVec x ∈ Y
    ∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle param jordan G H σ τ f a ρ ψ hf ha hρ hψ hA hp stable
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  obtain ⟨A,hAeq⟩ := weilGroup p F
  have hA' (g : Γ) : g ∈ A ↔ g ∈ W := by
    change g ∈ (A : Set Γ) ↔ _
    rw [hAeq]
  have mul (L : Subgroup Mˣ) (d : D) (u : Γ → L) (hu : cocycle L d u)
      (g : Γ) (hg : g ∈ A ⊓ d.ker) (h : Γ) (hh : h ∈ A ⊓ d.ker) :
      (u (g*h)).val = (u g).val * (u h).val := by
    apply Units.ext
    rw [hu g ((hA' g).mp hg.1) h ((hA' h).mp hh.1),Units.val_mul]
    have hd : d g = 1 := hg.2
    have hact : act d g (u h).val.val = (u h).val.val := by
      dsimp only [act]
      rw [map_inv,hd,inv_one]
      rfl
    rw [hact]
  have hR : onSub (fun g => (ρ g).val) (A ⊓ σ.ker) := by
    simpa only [onSub,Subgroup.mem_inf,MonoidHom.mem_ker,hA',and_imp] using hρ.2.2.2
  let N := A ⊓ σ.ker ⊓ τ.ker
  let r : N →* Mˣ := MonoidHom.mk' (fun g : N => (ρ g.val).val)
    (fun g h => mul G σ ρ hρ.1 _ g.property.1 _ h.property.1)
  have inc (g : N) : g.val ∈ A ⊓ τ.ker := ⟨g.property.1.1,g.property.2⟩
  let q : N →* Mˣ := MonoidHom.mk' (fun g : N => (a g.val).val)
    (fun g h => mul H τ a ha _ (inc g) _ (inc h))
  let b : N →* Mˣ := MonoidHom.mk' (fun g : N => (ψ g.val).val)
    (fun g h => mul H τ ψ hψ _ (inc g) _ (inc h))
  have hr : cr r := (subCr (fun g => (ρ g).val) N r (fun _ => rfl)).mp
    ((common _ _ τ (mul G σ ρ hρ.1)).mp hR)
  have hq : cr q := hA N q (fun g hg => (hA' g).mp hg.1.1) (fun _ hg => hg.2) (fun _ => rfl)
  have hb : cr b := by
    apply hp N r q b hr hq
    choose Q hQ using hf
    intro i j
    refine ⟨Q i,?_⟩
    intro g
    change ((f (ρ g.val)).val.val * (a g.val).val.val) i j = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [hQ i z]
    rfl
  have hB : onSub (fun g => (ψ g).val) (A ⊓ τ.ker) := by
    apply (common _ _ σ (mul H τ ψ hψ)).mpr
    rw [inf_right_comm]
    exact (subCr (fun g => (ψ g).val) N b (fun _ => rfl)).mpr hb
  simpa only [stable,onSub,Subgroup.mem_inf,MonoidHom.mem_ker,hA',and_imp] using hB

end AC
