
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierScalar
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteDVR
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerIwasawa
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SphericalProjector


/-! # One valuation ring and one maximal compact subgroup for both theorems -/
noncomputable section
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open Whittaker
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def integers (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] : Subring F :=
  { carrier := {x | ‖x‖ ≤ 1}, zero_mem' := by simp, one_mem' := by simp,
    neg_mem' := fun {a} ha => (norm_neg a).le.trans ha, add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb),
    mul_mem' := fun {a b} ha hb => (norm_mul a b).le.trans ((mul_le_of_le_one_left (norm_nonneg b) ha).trans hb) }

theorem mem_integers (x : F) : x ∈ integers F ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem same_K {n : ℕ} [MeasurableSpace F] (D : Data F n) :
    D.K = compact (integers F) n := by
  ext g
  rw [D.mem_K, D.unit_iff, D.unit_iff]
  rfl

namespace Uniformizer
variable (U : Uniformizer F)

theorem valued : Whittaker.discrete (integers F) U.π := by
  intro a ha
  obtain ⟨j, hj⟩ := U.discrete a ha
  have h : ‖a / U.π ^ j‖ = 1 := by
    rw [norm_div, hj, norm_zpow, div_self (zpow_ne_zero _ U.norm_pos.ne')]
  refine ⟨j, a / U.π ^ j, (div_mul_cancel₀ _ (zpow_ne_zero _
    (norm_pos_iff.mp U.norm_pos))).symm, h.le, ?_⟩
  rw [mem_integers, norm_inv, h, inv_one]

theorem digits : Residues (integers F) U.π U.rep := by
  have he (a : F) : U.π⁻¹ * a ∈ integers F ↔ ‖a‖ ≤ ‖U.π‖ := by
    rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ U.norm_pos, mul_one]
  refine ⟨U.norm_lt.le, ?_, ?_, U.integral, ?_, ?_⟩
  · rw [mem_integers, norm_inv]
    exact (one_lt_inv₀ U.norm_pos).mpr U.norm_lt |>.not_ge
  · intro x _ hx
    rw [mem_integers]
    by_contra h
    have h' := U.min_radius (lt_of_not_ge h)
    rw [norm_inv, norm_inv] at h'
    have hp := U.norm_pos.trans (lt_of_not_ge (mt (he x).mpr hx))
    exact hx ((he _).mpr ((inv_le_inv₀ U.norm_pos hp).mp h'))
  · intro x hx
    obtain ⟨i, hi, _⟩ := U.residues x hx
    exact ⟨i, (he _).mpr hi⟩
  · intro i j h
    exact (U.residues (U.rep i) (U.integral i)).unique
      (by simp) ((he _).mp h)

def dvr : GJ.DVR F where
  O := integers F
  π := U.π
  π_ne := norm_pos_iff.mp U.norm_pos
  q := U.q
  lift := U.rep
  res := U.digits
  factor := by
    intro a ha
    obtain ⟨k,x,h,hx,hx'⟩ := U.valued a ha
    exact ⟨k,x,h.trans (mul_comm _ _),hx,hx'⟩

end Uniformizer
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
