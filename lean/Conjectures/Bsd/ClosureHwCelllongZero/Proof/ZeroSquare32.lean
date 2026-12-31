import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Tensor31

/- Zero-side positivity for separated autocorrelations.
No summability of the full squared Fourier amplitude is assumed. -/
noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Finset Filter Real
open scoped ComplexConjugate

variable {α ι κ : Type*}

/-- Each i is a whole cell. Its several style intervals may be added inside F. -/
def cross (b : Finset α) (F : α → ℝ → ℂ) (γ : ℝ) :=
  ∑ p ∈ b.offDiag, (F p.1 γ * conj (F p.2 γ)).re

def diag (b : Finset α) (F : α → ℝ → ℂ) (γ : ℝ) :=
  ∑ i ∈ b, ‖F i γ‖^2

lemma split_square (b : Finset α) (F : α → ℝ → ℂ) (γ : ℝ) :
    diag b F γ + cross b F γ =
      (∑ i ∈ b, (F i γ).re)^2 + (∑ i ∈ b, (F i γ).im)^2 := by
  classical
  let H (i j : α) := (F i γ * conj (F j γ)).re
  have h : (∑ i ∈ b, ∑ j ∈ b, H i j) =
      (∑ i ∈ b, H i i) + ∑ p ∈ b.offDiag, H p.1 p.2 := by
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  have hd (i : α) : ‖F i γ‖^2 = H i i := by
    simp only [H, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold diag cross
  simp_rw [hd]
  change (∑ i ∈ b, H i i) + (∑ p ∈ b.offDiag, H p.1 p.2) = _
  rw [← h, sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [H,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem discard (b : Finset α) (F : α → ℝ → ℂ) (z : ℝ → ℕ) {L D : ℝ}
    (hz : HasSum (fun γ => (z γ:ℝ) * cross b F γ) L)
    (hd : ∀ t : Finset ℝ, ∑ γ ∈ t, (z γ:ℝ) * diag b F γ ≤ D) : -D ≤ L := by
  apply ge_of_tendsto hz
  refine Eventually.of_forall fun t => ?_
  have pos : 0 ≤ ∑ γ ∈ t, (z γ:ℝ) * (diag b F γ + cross b F γ) := by
    apply sum_nonneg
    intro γ _
    rw [split_square]
    positivity
  simp only [mul_add, sum_add_distrib] at pos
  linarith only [pos,hd t]

/-- The right hand side may include the archimedean integral and finitely many
missing or modified local factors. The diagonal is charged only once per cell. -/
theorem bound (b : Finset α) (F : α → ℝ → ℂ) (z : ℝ → ℕ)
    {L E D B : ℝ} (hz : HasSum (fun γ => (z γ:ℝ) * cross b F γ) (E - L))
    (hd : ∀ t : Finset ℝ, ∑ γ ∈ t, (z γ:ℝ) * diag b F γ ≤ D)
    (fee : E + D ≤ B) : L ≤ B := by
  linarith only [discard b F z hz hd,fee]

theorem sum_cells (b : Finset α) (F : α → ℝ → ℂ) (z : ℝ → ℕ)
    (D : α → ℝ) (hd : ∀ i ∈ b, ∀ t : Finset ℝ, ∑ γ ∈ t, (z γ:ℝ) * ‖F i γ‖^2 ≤ D i)
    (t : Finset ℝ) :
    (∑ γ ∈ t, (z γ:ℝ) * diag b F γ) ≤ ∑ i ∈ b, D i := by
  simp only [diag,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i hi => hd i hi t

/-- A common entry point for the Hermite/Walsh tensor estimate.
The vertex set κ need not coincide with the cell set α. -/
theorem quadratic (s : Finset ι) (v θ : ι → ℝ) (l r : ι → κ)
    (fee : (κ → ℝ) → ℝ) (b : Finset α)
    (data : ∀ n : ℕ, Odd n → ∀ f : κ → ℝ,
      ∃ (F : α → ℝ → ℂ) (z : ℝ → ℕ) (E D : ℝ),
        HasSum (fun γ => (z γ:ℝ) * cross b F γ)
          (E - ∑ i ∈ s, v i * (f (l i) * f (r i)) * tr n (θ i)) ∧
        (∀ t : Finset ℝ, ∑ γ ∈ t, (z γ:ℝ) * diag b F γ ≤ D) ∧
        E + D ≤ fee f * ((n:ℝ)+1)^3) :
    Tensor.GeneralQuadratic s v θ l r fee := by
  intro n hn f
  obtain ⟨F,z,E,D,hz,hd,hfee⟩ := data n hn f
  exact bound b F z hz hd hfee

end FlipHarm.Conductor.ZeroSquare
end
