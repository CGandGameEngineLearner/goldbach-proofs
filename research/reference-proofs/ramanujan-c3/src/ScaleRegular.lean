import LineRegular
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

namespace Pair
variable (p : Pair T a)

theorem regular_flip (d : ℤ) : Family (fun t : Line K => p.ρ (flip (t 0 ^ d))) := by
  have hu : Family (fun t : Line K => p.ρ (up ((t 0 ^ d : Kˣ) : K))) := by
    intro i j
    obtain ⟨q,hq⟩ := p.pos.2.2.2.2.1 i j
    dsimp only at hq
    simp only [hq]
    exact polynomial_mem q (coord_mem K d)
  have hl : Family (fun t : Line K => p.ρ (low (-(((t 0 ^ d)⁻¹ : Kˣ) : K)))) := by
    intro i j
    obtain ⟨q,hq⟩ := p.neg.2.2.2.2.1 i j
    dsimp only at hq
    simp only [hq]
    apply polynomial_mem
    have h := coord_mem K (-d)
    simp only [_root_.zpow_neg] at h
    exact Submodule.neg_mem _ h
  simp only [flip_formula,map_mul]
  exact (hu.mul hl).mul hu

theorem regular_scale (d : ℤ) :
    Family (fun t : Line K => p.ρ (scale (t 0 ^ d))) := by
  have eq (z : Kˣ) : scale z = flip z * (flip 1)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,scale_flip,mul_one]
  simp only [eq,map_mul]
  exact (p.regular_flip d).mul (g := _) (h := fun _ => p.ρ ((flip 1)⁻¹)) (fun _ _ => const_mem _)

theorem scale_entries (i : MatrixSlot n) :
    (fun t : Line K => entriesInv (T.t (p.diagonal (t 0))) i) ∈ weightSpan K 1 := by
  have h (z : Kˣ) : (T.t (p.diagonal z))⁻¹ = T.t (p.diagonal (z⁻¹)) := by
    rw [← map_inv,show (p.diagonal z)⁻¹ = p.diagonal (z⁻¹) from by
      rw [inv_eq_iff_mul_eq_one,← p.diagonal_mul,mul_inv_cancel,p.diagonal_one]]
  rcases i with ⟨b,j,l⟩
  cases b
  · simp only [entriesInv,Bool.false_eq_true,ite_false,h]
    simp only [p.diagonal_spec]
    simpa only [_root_.zpow_neg_one] using p.regular_scale (-1) j l
  · simp only [entriesInv,ite_true,p.diagonal_spec]
    simpa only [zpow_one] using p.regular_scale 1 j l
end Pair
