
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.RootNumber


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

/-- Inverse additive character. The measure and conductor stay fixed. -/
def opposite : Datum F := { D with
  ψ := -D.ψ
  trivial := fun x hx => D.trivial (-x) ((D.B 0).neg_mem hx)
  conductor := by
    obtain ⟨x,hx,he⟩ := D.conductor
    exact ⟨-x, (D.B _).neg_mem hx, by simpa [AddChar.neg_apply] using he⟩ }

/-- The Euler-normalized integral, defined even when the original integral has a pole. -/
def reduced (χ : F →*₀ ℂ) (f : F → ℂ) (u : ℂ) : ℂ :=
  ∑' k : ℤ, (χ D.p * u) ^ k * (D.coeff χ f k - D.coeff χ f (k-1))

variable {χ : F →*₀ ℂ} {u : ℂ}

theorem gamma_inverse_psi (χ : F →*₀ ℂ) (hu : u ≠ 0)
    (h : 1 - χ D.p * u ≠ 0) (h' : 1 - dual χ D.p * D.starParam u ≠ 0) :
    D.gamma₀ χ u * D.opposite.gamma₀ (dual χ) (D.starParam u) = 1 :=
  D.gamma_reflection χ hu h h'

variable [T2Space F] [IsTopologicalRing F] [BorelSpace F]

theorem reduced_eq (hχ : Unramified D χ) (hf : Test f) (hu : u ≠ 0)
    (h : 1 - χ D.p * u ≠ 0) :
    D.reduced χ f u = D.zeta χ f u / D.L χ u := by
  rw [L, ite_eq_left hχ, div_inv_eq_mul, mul_comm]
  exact ((D.unram_tail hχ hf).difference_sum
    (mul_ne_zero ((map_ne_zero χ).mpr D.hp) hu) h).tsum_eq

theorem reduced_finite (hχ : Unramified D χ) (hf : Test f) :
    ∃ s : Finset ℤ, ∀ u : ℂ, D.reduced χ f u =
      ∑ k ∈ s, (χ D.p * u) ^ k * (D.coeff χ f k - D.coeff χ f (k-1)) := by
  obtain ⟨⟨l,hl⟩, ⟨r,hr⟩⟩ := D.unram_tail hχ hf
  refine ⟨Finset.Icc l r, fun u => tsum_eq_sum (fun k hk => ?_)⟩
  rw [Finset.mem_Icc] at hk
  by_cases he : k < l
  · simp [hl k he, hl (k-1) (by omega)]
  · simp [hr k (by omega), hr (k-1) (by omega)]

/-- Functional equation after removal of the Euler factors, including the
two exceptional nonzero parameters. -/
theorem reduced_FE (hχ : Unramified D χ) (hf : Test f) (u : ℂ) :
    D.reduced (dual χ) (D.FT f) (D.starParam u) = D.reduced χ f u := by
  rw [reduced, reduced, ← (Equiv.neg ℤ).tsum_eq (fun k =>
    (χ D.p * u) ^ k * (D.coeff χ f k - D.coeff χ f (k-1)))]
  refine tsum_congr fun k => ?_
  rw [D.unram_diff hχ hf, D.dual_coordinate, ← mul_assoc, Series.dual_power D.Q_ne]
  rfl

theorem epsilon_inverse_psi {c : ℤ} {R : Finset F} (hχ : Primitive D.B D.U χ c)
    (hr : Residues D.B D.U c R) (hu : u ≠ 0) :
    D.epsilon χ R c u * D.opposite.epsilon (dual χ) R c (D.starParam u) = 1 := by
  let z := D.p ^ (-c)
  have he : gauss R (dual χ) D.opposite.ψ z = gauss R (dual χ) D.ψ (-z) := by
    unfold gauss
    simp only [opposite, AddChar.neg_apply, mul_neg]
  have hneg : gauss R (dual χ) D.ψ (-z) = dual χ (-1) * gauss R (dual χ) D.ψ z := by
    simpa only [neg_one_mul] using hr.gauss_mul_unit (D.dual_primitive hχ)
      (fun _ hx => hx.1) (fun _ hx _ hy => D.mul_unit hx hy)
      (fun _ hx => D.inv_unit hx) (fun h => (D.unit_iff.mp h).1 rfl)
      D.mul_B D.trivial D.minus_unit (D.power (-c))
  change gauss R χ D.ψ z * (χ D.p * u) ^ c *
    (gauss R (dual χ) D.opposite.ψ z * (dual χ D.p * D.starParam u) ^ c) = 1
  have ht := mul_ne_zero ((map_ne_zero χ).mpr D.hp) hu
  rw [he, hneg, D.dual_coordinate, mul_mul_mul_comm, ← mul_zpow,
    mul_left_comm (χ D.p * u), mul_inv_cancel₀ ht, mul_one,
    mul_left_comm (gauss R χ D.ψ z), D.gauss_product hχ hr, mul_left_comm (dual χ (-1)),
    ← map_mul, neg_mul_neg, one_mul, map_one, mul_one, inv_zpow,
    mul_inv_cancel₀ (zpow_ne_zero _ D.Q_ne)]

end Datum

end LFInfra.TateFourier
