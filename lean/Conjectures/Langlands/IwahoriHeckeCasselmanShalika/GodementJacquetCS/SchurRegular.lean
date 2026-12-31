
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurCharacter
import Mathlib.Algebra.MvPolynomial.CommRing


/-!
# Regularity on the entire Satake torus

The confluent character is a symmetric Laurent polynomial. We show that
a single integral polynomial in the elementary characters and the inverse
determinant works for *all* specializations, including repeated parameters.
Nonnegative shapes require no inverse determinant.
-/

noncomputable section
open Finset MvPolynomial
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ}

/-- Representability simultaneously at all points of the Satake torus. -/
def represented {R : Type*} [CommRing R] (ρ : (Fin n → ℂ) → R →+* ℂ)
    (μ : Fin n → ℤ) : Prop :=
  ∃ P : R, ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) → ρ z P = χ z μ

section Evaluation

variable {R : Type*} [CommRing R] (ρ : (Fin n → ℂ) → R →+* ℂ)

theorem represented_zero : represented ρ 0 := by
  exact ⟨1, fun _ hz => (map_one _).trans (χ_zero hz).symm⟩

theorem represented_off (μ : Fin n → ℤ) (h : ¬Antitone μ) : represented ρ μ := by
  exact ⟨0, fun _ hz => (map_zero _).trans (χ_off hz μ h).symm⟩

theorem represented_step (E : ℕ → R) (hE : ∀ z k, ρ z (E k) = e z k)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hP : represented ρ μ)
    (S : Finset (Fin n)) (_ : S.Nonempty)
    (hs : ∀ T : Finset (Fin n), T.card = S.card → T ≠ S →
      represented ρ (fun i => μ i + if i ∈ T then 1 else 0)) :
    represented ρ (fun i => μ i + if i ∈ S then 1 else 0) := by
  obtain ⟨P, hp⟩ := hP
  let U := (univ : Finset (Fin n)).powersetCard S.card
  let v (T : Finset (Fin n)) := fun i => μ i + if i ∈ T then 1 else 0
  have hS : S ∈ U := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hall (T : Finset (Fin n)) : ∃ p : R, T ∈ U.erase S →
      ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) → ρ z p = χ z (v T) := by
    by_cases h : T ∈ U.erase S
    · obtain ⟨hne, ht⟩ := mem_erase.mp h
      obtain ⟨p, hm⟩ := hs T (mem_powersetCard.mp ht).2 hne
      exact ⟨p, fun _ => hm⟩
    · exact ⟨0, fun ht => (h ht).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp hall
  refine ⟨E S.card * P - ∑ T ∈ U.erase S, f T, fun z hz => ?_⟩
  have hs' : (∑ T ∈ U.erase S, ρ z (f T)) = ∑ T ∈ U.erase S, χ z (v T) :=
    sum_congr rfl fun T ht => hf T ht z hz
  rw [map_sub, map_mul, hE, hp z hz, map_sum, hs', ← pieri hz μ hμ S.card]
  exact (eq_sub_iff_add_eq.mpr (add_sum_erase U (fun T => χ z (v T)) hS)).symm

theorem represented_central (D : R) (hD : ∀ z, ρ z D = (e z n)⁻¹)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hP : represented ρ (fun i => μ i + 1)) :
    represented ρ μ := by
  obtain ⟨P, hp⟩ := hP
  refine ⟨D * P, fun z hz => ?_⟩
  have htop := pieri hz μ hμ n
  have hu : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp only [hu, sum_singleton, mem_univ, ite_true] at htop
  rw [map_mul, hp z hz, hD, htop, inv_mul_cancel_left₀ (e_ne hz)]

end Evaluation

/-- Honest polynomiality for partitions. -/
theorem χ_polynomial (μ : Fin n → ℤ) (hμ : ∀ i, 0 ≤ μ i) :
    ∃ P : MvPolynomial ℕ ℤ, ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      eval₂Hom (Int.castRingHom ℂ) (e z) P = χ z μ := by
  let ρ (z : Fin n → ℂ) := eval₂Hom (Int.castRingHom ℂ) (e z)
  exact column_induction (represented ρ) (represented_zero ρ) (represented_off ρ)
    (represented_step ρ X (fun z k => eval₂Hom_X' _ _ _)) μ hμ

/-- `none` indexes the inverse determinant and `some r` indexes eᵣ. -/
def elementary (z : Fin n → ℂ) : Option ℕ → ℂ
  | none => (e z n)⁻¹
  | some r => e z r

theorem χ_laurent (μ : Fin n → ℤ) :
    ∃ P : MvPolynomial (Option ℕ) ℤ, ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      eval₂Hom (Int.castRingHom ℂ) (elementary z) P = χ z μ := by
  let ρ (z : Fin n → ℂ) := eval₂Hom (Int.castRingHom ℂ) (elementary z)
  exact coweight_induction (represented ρ) (represented_zero ρ) (represented_off ρ)
    (represented_central ρ (X none) (fun z => eval₂Hom_X' _ _ _))
    (represented_step ρ (fun r => X (some r)) (fun z k => eval₂Hom_X' _ _ _)) μ

theorem e_perm (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    e (z ∘ σ) r = e z r := by
  unfold e
  conv_rhs => rw [subset_rename σ]
  simp only [prod_map, Equiv.toEmbedding_apply, Function.comp_apply]

/-- In particular the choice of column labels in the perturbation leaves
no trace in the specialized character. -/
theorem χ_perm {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (σ : Equiv.Perm (Fin n))
    (μ : Fin n → ℤ) : χ (z ∘ σ) μ = χ z μ := by
  obtain ⟨P, hp⟩ := χ_laurent μ
  have h : elementary (z ∘ σ) = elementary z := by
    funext i
    cases i <;> simp [elementary, e_perm]
  rw [← hp z hz, ← hp (z ∘ σ) (fun i => hz (σ i)), h]

end LanglandsAutomorphic.GodementJacquetCS.CS
