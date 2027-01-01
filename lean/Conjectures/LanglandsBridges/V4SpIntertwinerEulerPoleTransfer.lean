import Conjectures.LanglandsBridges.V4SpIntertwinerEulerPoleTransfer.Series
import Conjectures.LanglandsBridges.V4SpIntertwinerEulerPoleTransfer.Fixed
import Conjectures.LanglandsBridges.V4SpIntertwinerEulerPoleTransfer.Transfer
import Conjectures.LanglandsBridges.V4SpIntertwinerEulerPoleTransfer.Rational

open PowerSeries

theorem Conjectures.LanglandsBridges.V4SpIntertwinerEulerPoleTransfer : (by
  classical
  exact
    ∀ (q r h b c : ℕ) (Γ : Type) [Group Γ] (H : Subgroup Γ) (u : Γ)
      (ρ : Γ →* ((Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)))
      (e : Fin h → Fin r → ℂ) (eigen : Fin h → ℂ) (α : Fin b → ℂ) (β : Fin c → ℂ)
      (m : ℕ → ℕ) (a t : ∀ d : ℕ, Fin (m d) → Fin r → ℂ),
    let z := (q : ℂ)⁻¹
    let inv := Submodule.span ℂ {x : Fin r → ℂ | ∀ g, ρ g x = x}
    let X := (PowerSeries.X : PowerSeries ℂ)
    let gk := fun j : ℕ => ∏ d ∈ Finset.Icc 1 j, ∏ v : Fin (m d), ∏ i : Fin r,
      (1 - PowerSeries.C (t d v i * z ^ d) * X^d) *
        (1 - PowerSeries.C (t d v i) * X^d)⁻¹
    1 < q → 0 < r → (∀ i, ‖α i‖ < q) → (∀ i, ‖β i‖ < q) →
    (∀ i, ‖eigen i‖ = 1) → (∀ g : Γ, ∃ y ∈ H, ∃ l : ℤ, g = y*u^l) →
    LinearIndependent ℂ e → (∀ x, (∀ g ∈ H, ρ g x = x) ↔ x ∈ Submodule.span ℂ (Set.range e)) →
    (∀ j, ρ u (e j) = eigen j • e j) →
    (∀ d v i, ‖a d v i‖ = 1 ∧ ‖t d v i‖ = 1) →
    (∃ D : ℕ, ∀ d > D, ∀ v, ∃ p : Equiv.Perm (Fin r), ∀ i, t d v i = a d v (p i)) →
    (∀ n : ℕ, 0 < n →
      (∑ d ∈ Finset.Icc 1 n, if d ∣ n then
        (d : ℂ) * ∑ v : Fin (m d), ∑ i : Fin r, a d v i ^ (n/d) else 0) =
        (∑ i, α i ^ n) - (∑ i, β i ^ n) + ∑ i, ((q : ℂ) * eigen i) ^ n) →
    ∃ P Q : Polynomial ℂ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
      P.eval z ≠ 0 ∧ Q.rootMultiplicity z = Module.finrank ℂ inv ∧
      (∀ j, PowerSeries.coeff j ((Q : PowerSeries ℂ) * gk j) = P.coeff j) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ξ : W) (ℓ : Module.Dual ℂ W)
        (S : Type) [Fintype S] (vol : S → ℝ) (N D : Polynomial ℂ),
        let C := (∏ v, (vol v : ℂ)) * ℓ ξ
        ℓ ξ ≠ 0 → (∀ v, 0 < vol v) → D ≠ 0 →
        (∀ j, N.coeff j = C * PowerSeries.coeff j ((D : PowerSeries ℂ) * gk j)) →
        N ≠ 0 ∧ N * Q = Polynomial.C C * D * P ∧
        D.rootMultiplicity z = N.rootMultiplicity z + Module.finrank ℂ inv ∧
          (D.rootMultiplicity z ≤ N.rootMultiplicity z + 1 → Module.finrank ℂ inv ≤ 1)) := by
  classical
  intro q r h b c Γ _ H u ρ e eigen α β m a t z inv X gk hq hr ha hb he hc hl hh hu ht hd hs
  have hc' : Module.finrank ℂ inv = (Finset.univ.filter fun j => eigen j = 1).card :=
    IE.count H u ρ e eigen hc hl hh hu
  obtain ⟨P,Q,hP,hQ,hpz,hqz,hpz',hm,heq⟩ := IE.rational eigen α β a t hq ha hb he ht hd hs
  obtain ⟨U,hU,hcoeff⟩ := IE.series t z gk (IE.fac t (fun d v i => (ht d v i).2) z)
  let A := P * Q.comp (Polynomial.C z * Polynomial.X)
  let B := Q * P.comp (Polynomial.C z * Polynomial.X)
  have hA : A.coeff 0 = 1 := by
    unfold A
    rw [← Polynomial.coeff_coe,Polynomial.coe_mul,
      IE.rsP,coeff_zero_eq_constantCoeff_apply,map_mul,hP,one_mul,← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hQ]
  have hB : B.coeff 0 = 1 := by
    unfold B
    rw [← Polynomial.coeff_coe,Polynomial.coe_mul,
      IE.rsP,coeff_zero_eq_constantCoeff_apply,map_mul,hQ,one_mul,← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hP]
  have hBn : B ≠ 0 := by intro hz; rw [hz,Polynomial.coeff_zero] at hB;exact zero_ne_one hB
  have hav : A.eval z ≠ 0 := by
    unfold A
    rw [Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    exact mul_ne_zero hpz hqz
  have hroot : B.rootMultiplicity z = Module.finrank ℂ inv := by
    unfold B
    rw [Polynomial.rootMultiplicity_mul hBn,hm,hc',Polynomial.rootMultiplicity_eq_zero,add_zero]
    rw [Polynomial.IsRoot.def,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    exact hpz'
  have iden : (B : PowerSeries ℂ) * U = (A : PowerSeries ℂ) := by
    unfold A B
    rw [Polynomial.coe_mul,Polynomial.coe_mul,IE.rsP,IE.rsP,← heq,map_mul]
    conv_rhs => lhs;lhs; rw [← hU]
    ring
  refine ⟨A,B,hA,hB,hav,hroot,fun j => ?_,IE.transfer gk z U A B _ hcoeff hav hBn hroot iden⟩
  rw [hcoeff,iden,Polynomial.coeff_coe]
