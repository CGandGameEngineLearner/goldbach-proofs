-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.UnitaryRepresentations
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.FunctionalEquation
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftsDetermineCharacter
import GaussianModel.FiniteCovers.Assembly.LinearQuotients
import GaussianModel.QuaternionForms.Ramification.LocalFields.Inertia

open Filter Complex
open GaussianFoundations GaussianFoundations.Integers QuaternionForms LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Maass.Further.Relation (HasOrder)

theorem IsLogDerivTerms.zero : IsLogDerivTerms 0 :=
  ⟨0, 0, 1, 0, by simp, by simp, fun _ => analyticAt_const.meromorphicAt, fun _ _ _ => .zero analyticAt_const one_ne_zero, fun _ _ => by simp [eulerFactorPolynomial]⟩

theorem IsLogDerivTerms.add {b c : Nat.Primes → ℕ+ → ℂ} (hb : IsLogDerivTerms b) (hc : IsLogDerivTerms c) : IsLogDerivTerms (b + c) := by
  obtain ⟨A, B, L, T, h1, h2, h3, h4, h5⟩ := hb
  obtain ⟨A', B', L', T', k1, k2, k3, k4, k5⟩ := hc
  refine ⟨A + A', B + B', L * L', max T T', fun p z hz => ?_, fun p j => ?_, h3.mul k3,
    fun s hs hT => (h4 s hs (max_lt_iff.1 hT).1).mul (k4 s hs (max_lt_iff.1 hT).2), fun s hs => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm] at hz
    exact (Multiset.mem_add.1 hz).elim (h1 p z) (k1 p z)
  · simp only [Pi.add_apply, h2, k2, LanglandsGroupStatements.FunctorialLifts₂.ps, Multiset.map_add, Multiset.sum_add]; ring
  · simpa only [Pi.add_apply, Pi.mul_apply, eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add, mul_div_mul_comm] using (h5 s hs).mul (k5 s hs)

theorem IsLogDerivTerms.twist {b : Nat.Primes → ℕ+ → ℂ} (hb : IsLogDerivTerms b) (β : ℝ) : IsLogDerivTerms fun p j => (((p : ℕ) : ℂ) ^ (β * I)) ^ (j : ℕ) * b p j := by
  obtain ⟨A, B, L, T, h1, h2, h3, h4, h5⟩ := hb
  have an (s : ℂ) : AnalyticAt ℂ (fun z => z - β * I) s := by fun_prop
  refine ⟨fun p => (A p).map (((p : ℕ) : ℂ) ^ (β * I) * ·), fun p => (B p).map (((p : ℕ) : ℂ) ^ (β * I) * ·), L ∘ fun z => z - β * I, T + |β|,
    fun p z hz => ?_, fun p j => ?_, fun s => (h3 _).comp_analyticAt (an s), fun s hs hT => ⟨(h3 _).comp_analyticAt (an s), ?_⟩, fun s hs => ?_⟩
  · rw [← Multiset.map_add] at hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have n : ‖((p : ℕ) : ℂ) ^ (β * I)‖ = 1 := by simp [norm_natCast_cpow_of_pos p.2.pos]
    exact ⟨mul_ne_zero (norm_ne_zero_iff.1 (n ▸ one_ne_zero)) (h1 p w hw).1, by rw [norm_mul, n, one_mul]; exact (h1 p w hw).2⟩
  · simp only [h2, LanglandsGroupStatements.FunctorialLifts₂.ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, mul_sub]
  · rw [meromorphicOrderAt_comp_of_deriv_ne_zero (an s) (by simp)]
    refine (h4 _ (by simpa using hs) ?_).2
    have := abs_sub_abs_le_abs_sub s.im β
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]; linarith
  · have e (p : Nat.Primes) (a : Multiset ℂ) : eulerFactorPolynomial (a.map (((p : ℕ) : ℂ) ^ (β * I) * ·)) (((p : ℕ) : ℂ) ^ (-s)) = eulerFactorPolynomial a (((p : ℕ) : ℂ) ^ (-(s - β * I))) := by
      rw [neg_sub, sub_eq_add_neg, cpow_add _ _ (by exact_mod_cast p.2.ne_zero)]
      simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, mul_assoc, mul_left_comm]
    simpa only [e, Function.comp] using h5 (s - β * I) (by simpa using hs)

set_option maxHeartbeats 450000 in
theorem IsLogDerivTerms.equation {μ : Multiset ℂ} {M : Nat.Primes → ℂ → ℂ} {r : ℕ} {A B : Nat.Primes → Multiset ℂ} (hμ : ∀ m ∈ μ, 0 ≤ m.re)
    (h : HasEquation (fun s => (μ.map fun m => Gammaℝ (s + m)).prod) M r) (h1 : ∀ p, ∀ z ∈ A p + B p, z ≠ 0 ∧ ‖z‖ ≤ 1)
    (h2 : ∀ (p : Nat.Primes) (s : ℂ), 0 < s.re → M p s = eulerFactorPolynomial (B p) (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial (A p) (((p : ℕ) : ℂ) ^ (-s))) :
    IsLogDerivTerms fun p j => ps j (A p) - ps j (B p) := by
  obtain ⟨Q, -, Ξ, hQ, -, dΞ, zΞ, -, e⟩ := h
  have Q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have dG : Differentiable ℂ fun s => (μ.map fun m => Gammaℝ (s + m)).prod⁻¹ := by
    clear hμ e
    induction μ using Multiset.induction_on with
    | empty => simp
    | cons m μ ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
      exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)).mul ih
  have G0 (s : ℂ) (hs : ∀ m ∈ μ, Gammaℝ (s + m) ≠ 0) : (μ.map fun m => Gammaℝ (s + m)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h => let ⟨m, hm, z⟩ := Multiset.mem_map.1 h; hs m hm z
  have a1 (s : ℂ) := (dΞ.mul dG).analyticAt s
  have a2 (s : ℂ) : AnalyticAt ℂ (fun s => (s * (s - 1)) ^ r * (Q : ℂ) ^ s) s :=
    (Differentiable.mul (by fun_prop) (differentiable_id.const_cpow (.inl Q0))).analyticAt s
  have n2 {s : ℂ} (s0 : s ≠ 0) (s1 : s ≠ 1) : (s * (s - 1)) ^ r * (Q : ℂ) ^ s ≠ 0 := by simp [s0, sub_eq_zero, s1, Q0]
  obtain ⟨T, hT⟩ := (μ.finite_toSet.image fun m => |m.im|).bddAbove
  refine ⟨A, B, _, max T 0, h1, fun _ _ => rfl, fun s => (a1 s).meromorphicAt.div (a2 s).meromorphicAt, fun s hs l => ?_, fun s hs => ?_⟩
  · obtain ⟨l, l0⟩ := max_lt_iff.1 l
    have n := n2 (s := s) (by rintro rfl; simp at l0) (by rintro rfl; simp at l0)
    refine .zero ((a1 s).div (a2 s) n) ?_
    simp only [Pi.div_apply, Pi.mul_apply]
    refine div_ne_zero (mul_ne_zero (mt (zΞ s) hs) (inv_ne_zero (G0 s fun m hm z => ?_))) n
    obtain ⟨k, z⟩ := Gammaℝ_eq_zero_iff.1 z
    have z : s.im = -m.im := by simpa [add_eq_zero_iff_eq_neg] using congrArg im z
    rw [z, abs_neg] at l
    exact l.not_ge (hT ⟨m, hm, rfl⟩)
  · obtain ⟨P, hP, e⟩ := e s hs
    have n := n2 (s := s) (by rintro rfl; norm_num at hs) (by rintro rfl; simp at hs)
    have g := G0 s fun m hm => Gammaℝ_ne_zero_of_re_pos (by have := hμ m hm; rw [add_re]; linarith)
    convert hP using 1
    · exact funext fun p => (h2 p s (by linarith)).symm
    · simp only [Pi.div_apply, Pi.mul_apply, e]
      rw [div_eq_iff n, mul_inv_eq_iff_eq_mul₀ g]; ring

section
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
theorem Slices.smul (X : Slices G) {j : ℕ+} {φ ψ : C(G, ℂ)} {c : ℂ} (h : ∀ u ∈ X.T j, φ u = c * ψ u) : X.E j φ = c * X.E j ψ := by
  simpa [sub_eq_zero] using X.zero j (φ - c • ψ) fun u hu => by simp [h u hu]

def Slices.map (X : Slices G) (f : G →ₜ* H) : Slices H where
  T k := f '' X.T k
  E k := (X.E k).comp (ContinuousMap.compRightAlgHom ℂ ℂ (f : C(G, H))).toLinearMap
  pow := by rintro k m _ ⟨g, hg, rfl⟩; exact ⟨_, X.pow k m g hg, map_pow f g m⟩
  zero k φ h := X.zero k _ fun g hg => h _ ⟨g, hg, rfl⟩
  faith := by rintro k φ h _ ⟨g, hg, rfl⟩; exact X.faith k (φ.comp f) h g hg
end

end GeneralLinearForms.Local
