import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Jordan
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.PolynomialParts
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.GroupPowers
open FDJordan
namespace AC

set_option maxHeartbeats 400000 in
theorem jordanMap : (by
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
    ∀ (G H : Subgroup Mˣ) (σ τ : D) (f : G →* H) (a : Γ → H),
    action G σ →
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    ∀ g : Γ, twistSS τ g (a g).val.val →
    (∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    ∀ x u s : G, jordan G σ g x u s →
      jordan H τ g (f x * a g) (f u) (f s * a g)) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle param jordan G H σ τ f a hσ hf g ha he x u s hj
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  obtain ⟨hsemi,huni⟩ := polynomialParts G H f hf
  obtain ⟨hu,hs,hc,hx⟩ := hj
  refine ⟨huni _ hu, ?_, ?_, by rw [hx,map_mul,mul_assoc]⟩
  · obtain ⟨d,hd,hσd,hds⟩ := hs
    obtain ⟨e,he',hτe,hes⟩ := ha
    let R := perm k σ g
    let S := perm k τ g
    let Q := (a g).val * S
    have step (t : G) : ∃ y : G, y.val = R*t.val*R⁻¹ ∧ (f y).val * Q = Q * (f t).val := by
      obtain ⟨z,hz,ez⟩ := hσ.2 g t.val t.property
      let y : G := ⟨z,hz⟩
      refine ⟨y,Units.ext (ez.trans (permAct σ g _).symm),Units.ext ?_⟩
      change (f y).val.val * ((a g).val.val * S.val) = (a g).val.val * S.val * (f t).val.val
      have eq : act τ g (f t).val.val = S.val * (f t).val.val * S.inv := (permAct τ g _).symm
      rw [← mul_assoc, he _ _ ez,eq,mul_assoc,mul_assoc _ S.inv,S.inv_val,mul_one,mul_assoc]
    have hr : R^(d*e) = 1 := by
      rw [pow_mul, show R^d = 1 from by
        dsimp [R]; rw [← map_pow, perm,MonoidHom.comp_apply,hσd,map_one], one_pow]
    have hτ : τ (g^(d*e)) = 1 := by
      rw [Nat.mul_comm,pow_mul,map_pow,hτe,one_pow]
    obtain ⟨t,ht,hprod,hcomm⟩ := groupPowers G H f R Q step s (d*e) hr
    have htss : Module.End.IsSemisimple t.val.val.toLin' := by
      rw [ht,pow_mul]
      apply ssnat
      rw [← rangePower σ g s.val d hσd]
      exact (diag_iff _).mp hds
    have hqss : Module.End.IsSemisimple (Q^(d*e)).val.toLin' := by
      rw [Nat.mul_comm,pow_mul]
      apply ssnat
      rw [← rangePower τ g (a g).val e hτe]
      exact (diag_iff _).mp hes
    refine ⟨d*e,Nat.mul_pos hd he',hτ,?_⟩
    apply (diag_iff _).mpr
    rw [show ((List.range (d*e)).map fun i => act τ (g^i) (f s * a g).val.val).prod =
          (((f s * a g).val * S)^(d*e)).val from rangePower τ g (f s * a g).val _ hτ]
    change Module.End.IsSemisimple (((f s).val * (a g).val * S)^(d*e)).val.toLin'
    rw [mul_assoc, show (a g).val * S = Q from rfl, hprod]
    exact ss_mul _ _ (hcomm t) (hsemi t htss) hqss
  · obtain ⟨z,hz,ez⟩ := hσ.2 g u.val u.property
    let y : G := ⟨z,hz⟩
    have e : u*s = s*y := by
      apply Subtype.ext
      apply Units.ext
      change u.val.val*s.val.val = s.val.val*z.val
      rw [ez,hc]
    have h : f u * f s = f s * f y := by rw [← map_mul,← map_mul,e]
    have hh := congrArg (fun t : H => t.val.val) h
    change (f u).val.val * (f s).val.val = (f s).val.val * (f y).val.val at hh
    change (f u).val.val * ((f s).val.val * (a g).val.val) =
        ((f s).val.val * (a g).val.val) * act τ g (f u).val.val
    rw [← mul_assoc,hh,mul_assoc,he u y ez,mul_assoc]

end AC
