import Lib.CM.Colmez.HodgeDualPair
import Lib.CM.Colmez.DegreeTransport

/-!
# Lemma 2.1 of Yuan–Zhang for heights: the scalars of a Hodge dual pair cancel

The Faltings height in a chart is minus the Arakelov degree of the Lie lattice for the hermitian
family of the period matrices `P σ` and the scalars `κ σ` (`κ σ ^ g = π ^ g / covol Λ_σ`).

* `deg_ofPeriods_kappa`: the degree of a full lattice for `(P, κ)` is its degree for `(P, 1)`
  minus `(g / 2) · (Σ_σ log κ σ) / [K : ℚ]`.
* `faltingsHeightInChart_add_of_kappa_mul_eq_one`: if `κ σ · κ' σ = 1` at every embedding — which
  holds for a Hodge dual pair, `kappa_mul_kappa_eq_one` — then the sum of the two heights is the
  sum of the two heights computed with the period matrices alone, that is, with the metric of the
  Hodge pairing on `ω(A) ⊗ ω(A')` and no scalar.

See `erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md`, (L2.1-h).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The degree as a function of the scalars.** -/
theorem deg_ofPeriods_kappa (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG)
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K E v → r = Fintype.card ι) :
    deg (HermFam.ofPeriods P hP κ hκ) E =
      deg (HermFam.ofPeriods P hP (fun _ ↦ 1) (fun _ ↦ one_pos)) E -
        (Fintype.card ι : ℝ) / 2 * (∑ σ : K →+* ℂ, Real.log (κ σ)) / finrank ℚ K := by
  obtain ⟨v, hv⟩ := exists_isFrame E hE
  have hr := hfull v hv
  let e : Fin (latRank K E) ≃ ι := (finCongr hr).trans (Fintype.equivFin ι).symm
  rw [arakelovDegree_eq_degreeOfFamily _ hE hv, arakelovDegree_eq_degreeOfFamily _ hE hv]
  unfold degreeOfFamily
  have key (σ : K →+* ℂ) : Real.log ((HermFam.ofPeriods P hP κ hκ).gram σ v).det.re =
      Fintype.card ι * Real.log (κ σ) +
        Real.log ((HermFam.ofPeriods P hP (fun _ ↦ 1) (fun _ ↦ one_pos)).gram σ v).det.re := by
    have h1 := gram_det_ofPeriods P hP κ hκ σ v e
    have h2 := gram_det_ofPeriods P hP (fun _ ↦ 1) (fun _ ↦ one_pos) σ v e
    have hpos := (HermFam.ofPeriods P hP (fun _ ↦ 1) (fun _ ↦ one_pos)).ds_gram_det_re_pos σ hv.2.1
    have h3 : ((HermFam.ofPeriods P hP κ hκ).gram σ v).det = ((κ σ ^ Fintype.card ι : ℝ) : ℂ) *
        ((HermFam.ofPeriods P hP (fun _ ↦ 1) (fun _ ↦ one_pos)).gram σ v).det := by
      rw [h1, h2]
      push_cast
      ring
    rw [h3, Complex.re_ofReal_mul, Real.log_mul (pow_pos (hκ σ) _).ne' hpos.ne', Real.log_pow]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable (A : Over (Spec (of (𝓞 K)))) [AddObj A] {V : A.left.Opens} (z : ι → Γ(A.left, V))
  (A' : Over (Spec (of (𝓞 K)))) [AddObj A'] {V' : A'.left.Opens} (z' : ι → Γ(A'.left, V'))

/-- **Lemma 2.1 for heights.** If the scalars of the period data of `(A, z)` and `(A', z')`
satisfy `κ σ * κ' σ = 1` at every embedding (a Hodge dual pair: `kappa_mul_kappa_eq_one`), the
sum of the two heights in the charts is the sum of the heights computed with the period matrices
alone. -/
theorem faltingsHeightInChart_add_of_kappa_mul_eq_one
    (P P' : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0) (hP' : ∀ σ, (P' σ).det ≠ 0)
    (κ κ' : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ)
    (hκκ : ∀ σ, κ σ * κ' σ = 1)
    (hE : (lieLattice A z).FG)
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K (lieLattice A z) v → r = Fintype.card ι)
    (hE' : (lieLattice A' z').FG)
    (hfull' : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K (lieLattice A' z') v →
      r = Fintype.card ι) :
    faltingsHeightInChart A z P hP κ hκ + faltingsHeightInChart A' z' P' hP' κ' hκ' =
      faltingsHeightInChart A z P hP (fun _ ↦ 1) (fun _ ↦ one_pos) +
        faltingsHeightInChart A' z' P' hP' (fun _ ↦ 1) (fun _ ↦ one_pos) := by
  unfold faltingsHeightInChart
  rw [deg_ofPeriods_kappa P hP κ hκ hE hfull, deg_ofPeriods_kappa P' hP' κ' hκ' hE' hfull']
  have hsum : ∑ σ : K →+* ℂ, Real.log (κ σ) + ∑ σ : K →+* ℂ, Real.log (κ' σ) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [← Real.log_mul (hκ σ).ne' (hκ' σ).ne', hκκ σ, Real.log_one]
  have h2 : ∑ σ : K →+* ℂ, Real.log (κ' σ) = -∑ σ : K →+* ℂ, Real.log (κ σ) := by
    linarith
  rw [h2]
  ring

end New.Arakelov
