import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanPower
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanPart
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Diagonal

open FDJordan
namespace AC

set_option maxHeartbeats 400000 in

theorem jordanExists : (by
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
    ∀ (G : Subgroup Mˣ) (σ : D), closed G → action G σ → ∀ (g : Γ) (x : G),
      ∃ u s, jordan G σ g x u s) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle param jordan G σ hc ha g x
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  let m := orderOf (σ g)
  have hm : 0 < m := orderOf_pos _
  have hd : σ (g^m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  have hcl : ∀ y : Mˣ, (∀ f, (∀ z ∈ G, valueP z f = 0) → valueP y f = 0) → y ∈ G := by
    have ev (z : Mˣ) (f : MvPolynomial (Bool × I × I) k) :
        valueP z f = MvPolynomial.eval (coord z) f := by
      unfold valueP
      have e : (fun i : Bool × I × I => (if i.1 then z else z⁻¹).val i.2.1 i.2.2) = coord z := by
        funext i
        cases i with
        | mk b i => cases b <;> rfl
      rw [e]
    intro y hy
    apply hc
    intro f hf
    rw [← ev]
    exact hy f (fun z hz => (ev z f).trans (hf z hz))
  have hpw : (x.val * perm k σ g)^m ∈ G := by
    have hh (L : List ℕ) : ∃ y ∈ G, y.val = (L.map fun i => act σ (g^i) x.val.val).prod := by
      induction L with
      | nil => exact ⟨1,G.one_mem,rfl⟩
      | cons i L ih =>
        obtain ⟨y,hy,ey⟩ := ih
        obtain ⟨z,hz,ez⟩ := ha.2 (g^i) x.val x.property
        refine ⟨z*y,G.mul_mem hz hy,?_⟩
        rw [Units.val_mul,ez,ey,List.map_cons,List.prod_cons]
    obtain ⟨y,hy,ey⟩ := hh (List.range m)
    have e : y = (x.val * perm k σ g)^m := Units.ext (ey.trans (rangePower σ g x.val m hd))
    exact e ▸ hy
  obtain ⟨a,b,hab,he,hsa,hnb,hb⟩ := unipotentPart G hcl _ m hm hpw
  let u : G := ⟨b,hb⟩
  let s : G := u⁻¹ * x
  have es : s.val * perm k σ g = a := by
    change b⁻¹ * x.val * perm k σ g = a
    rw [mul_assoc,he,hab.eq,inv_mul_cancel_left]
  refine ⟨u,s,nilpow hnb,⟨m,hm,hd,?_⟩,?_,by simp [s]⟩
  · change ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val *
      ((List.range m).map fun i => act σ (g^i) s.val.val).prod * b.inv) i j = 0
    apply (diag_iff _).mpr
    rw [show ((List.range m).map fun i => act σ (g^i) s.val.val).prod =
        ((s.val * perm k σ g)^m).val from rangePower σ g s.val m hd,es]
    exact ssnat a hsa m
  · have e : b * s.val = s.val * (perm k σ g * b * (perm k σ g)⁻¹) := by
      rw [← mul_assoc,← mul_assoc,es,hab.eq,← es,mul_assoc b,mul_inv_cancel_right]
    have ee := congrArg Units.val e
    simp only [Units.val_mul] at ee
    exact ee.trans (congrArg (s.val.val * ·) (permAct σ g b.val))

end AC
