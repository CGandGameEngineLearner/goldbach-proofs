-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Classes.Invariance.NumericalRing
import GaussianModel.MaassForms.Classes.Invariance.LinearFunctionals

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η ρ : 𝓕.Cl}
  {c : 𝓕.Chow} {i j : ι} {X : ∀ n, Sys (Ω n)}

variable (𝓕) in
def off (i : ι) : Submodule ℝ 𝓕.Cl := .span ℝ {ξ | Nef ξ ∧ 𝓕.degree i ξ = 0}

variable (𝓕) in
def chowOff (i : ι) : Subalgebra ℝ 𝓕.Chow := Algebra.adjoin ℝ (Cl.toChow '' 𝓕.off i)

theorem Nef.mem_off (h : Nef ξ) (z : 𝓕.degree i ξ = 0) : ξ ∈ 𝓕.off i := Submodule.subset_span ⟨h, z⟩

variable [Nonempty ι]

theorem cls_mem_off (z : 𝓕.deg X i = 0) : 𝓕.cls X ∈ 𝓕.off i := by
  by_cases x : 𝓕.Rational X
  exacts [(Nef.cls X).mem_off ((degree_cls x i).trans z), cls_of_not x ▸ zero_mem _]

theorem num_ruling_sq (i) : 𝓕.num (𝓕.ruling i) ^ 2 = 0 := by
  simpa using (num_eq_iff (c := (𝓕.ruling i : 𝓕.Chow) ^ (2 : ℕ)) (c' := 0)).2 (by simp [inter_ruling_sq])

theorem inter_sum_ruling_pow (s : Finset ι) (a : ι → ℝ) (c : 𝓕.Chow) :
    𝓕.inter (c * (∑ j ∈ s, a j • (𝓕.ruling j : 𝓕.Chow)) ^ s.card) = s.card.factorial * (∏ j ∈ s, a j) * 𝓕.inter (c * ∏ j ∈ s, (𝓕.ruling j : 𝓕.Chow)) := by
  simp [← number_num, Invariance.sum_pow_card, smul_pow, num_ruling_sq, Finset.prod_smul, mul_assoc]

theorem vol_sum_rulings (a : ι → ℝ) : 𝓕.vol (∑ j, a j • 𝓕.ruling j) = ∏ j, a j := by
  have := 𝓕.inter_sum_ruling_pow .univ a 1
  simp [inter_prod_ruling] at this
  simp [vol, this, Nat.factorial_ne_zero]

private theorem polarise (h : c ∈ 𝓕.chowOff i) (L : 𝓕.Chow →ₗ[ℝ] ℝ) (ρ : 𝓕.Cl)
    (z : ∀ ξ, Nef ξ → 𝓕.degree i ξ = 0 → ∀ m : ℕ, L (((ρ + ξ : 𝓕.Cl) : 𝓕.Chow) ^ m) = 0) : L c = 0 := by
  let K := {ξ | Nef ξ ∧ 𝓕.degree i ξ = 0}
  refine Invariance.polarise (B := (fun ξ => ((ρ + ξ : 𝓕.Cl) : 𝓕.Chow)) '' K) (D := SymmetricAlgebra.ι ℝ _ '' K) ⟨_, 0, by simp [K], rfl⟩ ?_ ?_ L
    (Set.forall_mem_image.2 fun ξ k => z ξ k.1 k.2)
  · rintro _ ⟨ξ, a, rfl⟩ _ ⟨η, b, rfl⟩ t p
    exact ⟨ξ + t • η, ⟨a.1.add (b.1.smul p), by simp [a.2, b.2]⟩, by simp [Cl.toChow, add_assoc]⟩
  · rwa [← Algebra.adjoin_span, Submodule.span_image]

end Maass.Varieties
