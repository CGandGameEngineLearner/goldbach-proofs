-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.EulerProducts.GammaNonvanishing
import AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.CriticalLineReflection

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.G
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Proofs₂.SelbergMembership_one
abbrev pol (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - 1 - τ * I).prod
abbrev imaginaryAxisPolynomial (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - τ * I).prod

theorem dprod {ι : Type} (e : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ x, Differentiable ℂ (g x)) : Differentiable ℂ fun s => (e.map fun x => g x s).prod :=
  differentiableOn_univ.1 (nz_prod e g fun x _ => (h x).differentiableOn)
theorem pol_ne (T : Multiset ℝ) {s : ℂ} (h : s.re ≠ 1) : pol T s ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 z
  have := congrArg re e
  simp at this
  exact h (by linarith)
theorem imaginaryAxisPolynomial_ne_zero (T : Multiset ℝ) {s : ℂ} (h : s.re ≠ 0) : imaginaryAxisPolynomial T s ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 z
  exact h (by simpa using congrArg re e)
theorem pow_diff {N : ℝ} (h : 0 < N) : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (s / 2) :=
  (differentiable_id.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.2 h.ne'))
theorem pow_ne {N : ℝ} (h : 0 < N) (s : ℂ) : (N : ℂ) ^ s ≠ 0 := by simp [h.ne']
theorem eul_add (a b : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (a + b) x = eulerFactorPolynomial a x * eulerFactorPolynomial b x := by simp [eulerFactorPolynomial]
theorem eul_bd (c : Multiset ℂ) (h : ∀ z ∈ c, ‖z‖ ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : ‖(eulerFactorPolynomial c x)⁻¹ - 1‖ ≤ 4 ^ c.card * ‖x‖ := by
  induction c using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z c ih =>
    have i := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have x0 := norm_nonneg x
    have z1 : ‖z * x‖ ≤ ‖x‖ := by rw [norm_mul]; exact mul_le_of_le_one_left x0 (h z (Multiset.mem_cons_self _ _))
    have l : 1 / 2 ≤ ‖1 - z * x‖ := by have := norm_sub_norm_le 1 (z * x); rw [norm_one] at this; linarith
    have n : 1 - z * x ≠ 0 := norm_pos_iff.1 (by linarith)
    have e : (eulerFactorPolynomial (z ::ₘ c) x)⁻¹ - 1 = ((eulerFactorPolynomial c x)⁻¹ - 1 + z * x) / (1 - z * x) := by
      rw [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, ← eulerFactorPolynomial, mul_inv]
      generalize (eulerFactorPolynomial c x)⁻¹ = y
      field_simp; ring
    have o : (1 : ℝ) ≤ 4 ^ c.card := one_le_pow₀ (by norm_num)
    rw [e, norm_div, div_le_iff₀ (by linarith), Multiset.card_cons, pow_succ]
    have := norm_add_le ((eulerFactorPolynomial c x)⁻¹ - 1) (z * x)
    have w : 0 ≤ 4 ^ c.card * ‖x‖ := by positivity
    nlinarith

end GeneralLinearForms.Link.G
