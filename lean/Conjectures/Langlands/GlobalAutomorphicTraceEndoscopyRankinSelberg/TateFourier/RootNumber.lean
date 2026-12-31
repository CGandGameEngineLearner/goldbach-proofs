
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LocalGamma
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.MultiplicativeHaar


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

variable {χ : F →*₀ ℂ} {c : ℤ} {R : Finset F}

omit [TopologicalSpace F] [MeasurableSpace F] in
/-- A nonzero complex number with only finitely many powers has norm one. -/
theorem norm_of_powers {z : ℂ} (hz : z ≠ 0) (S : Finset ℂ) (h : ∀ n : ℕ, z ^ n ∈ S) :
    ‖z‖ = 1 := by
  obtain ⟨n,m,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨z ^ n, h n⟩ : S))
  have he' : ‖z‖ ^ n = ‖z‖ ^ m := by
    rw [← norm_pow, ← norm_pow]
    exact congrArg norm (congrArg Subtype.val he)
  rcases lt_trichotomy ‖z‖ 1 with hlt|h1|hgt
  · exact (hne ((pow_right_strictAnti₀ (norm_pos_iff.mpr hz) hlt).injective he')).elim
  · exact h1
  · exact (hne ((pow_right_strictMono₀ hgt).injective he')).elim

theorem unit_norm (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    {x : F} (hx : x ∈ D.U) : ‖χ x‖ = 1 := by
  refine norm_of_powers ((map_ne_zero χ).mpr (D.unit_iff.mp hx).1) (R.image χ) fun n => ?_
  have hu : x ^ n ∈ D.U := by
    induction n with
    | zero => rw [pow_zero]; exact D.one_unit
    | succ n ih => rw [pow_succ]; exact D.mul_unit ih hx
  obtain ⟨a,ha,he⟩ := hr.cover _ hu
  exact Finset.mem_image.mpr ⟨a, ha, (hχ.congr _ hu _ (hr.unit _ ha) he).symm.trans
    (map_pow _ _ _)⟩

theorem minus_unit : (-1 : F) ∈ D.U := by
  change (-1 : F) ∈ D.B 0 ∧ (-1 : F) ∉ D.B (0+1)
  rw [AddSubgroup.neg_mem_iff, AddSubgroup.neg_mem_iff]
  exact D.one_unit

variable [IsTopologicalRing F]

theorem psi_norm (x : F) : ‖D.ψ x‖ = 1 := by
  obtain ⟨s,hs⟩ := exists_residues (B := D.B) (c := 0) (D.compact (D.v x)) (D.opened 0)
  have hn : D.ψ x ≠ 0 := by
    intro h
    have he := D.ψ.map_add_eq_mul x (-x)
    rw [add_neg_cancel, D.ψ.map_zero_eq_one, h, zero_mul] at he
    exact one_ne_zero he
  refine norm_of_powers hn (s.image D.ψ) fun n => ?_
  obtain ⟨a,ha,he⟩ := hs.cover _ ((D.B (D.v x)).nsmul_mem (D.mem.mpr (.inr le_rfl)) n)
  refine Finset.mem_image.mpr ⟨a,ha,?_⟩
  rw [← AddChar.map_nsmul_eq_pow]
  exact (show D.ψ (n • x) = D.ψ a by
    calc
      _ = D.ψ (n • x - a + a) := by rw [sub_add_cancel]
      _ = _ := by rw [D.ψ.map_add_eq_mul, D.trivial _ he, one_mul]).symm

theorem conj_gauss (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) :
    starRingEnd ℂ (gauss R χ D.ψ (D.p ^ (-c))) =
      dual χ (-1) * gauss R (dual χ) D.ψ (D.p ^ (-c)) := by
  rw [← hr.gauss_mul_unit (D.dual_primitive hχ) (fun _ hx => hx.1)
    (fun _ hx _ hy => D.mul_unit hx hy) (fun _ hx => D.inv_unit hx)
    (fun h => (D.unit_iff.mp h).1 rfl) D.mul_B D.trivial D.minus_unit (D.power _)]
  rw [gauss, gauss, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_inv₀, ← Complex.inv_eq_conj (D.unit_norm hχ hr (hr.unit _ ha)),
    ← Complex.inv_eq_conj (D.psi_norm _), dual_apply, neg_one_mul, mul_neg,
    AddChar.map_neg_eq_inv]

variable [T2Space F] [BorelSpace F]

theorem gauss_norm_sq (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) :
    ‖gauss R χ D.ψ (D.p ^ (-c))‖ ^ 2 = (D.q : ℝ) ^ c := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, D.conj_gauss hχ hr, mul_left_comm,
    D.gauss_product hχ hr, mul_left_comm, ← map_mul, neg_mul_neg, one_mul, map_one, mul_one,
    Complex.ofReal_zpow, Complex.ofReal_natCast]
  rfl

theorem norm_rootNumber (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) :
    ‖D.rootNumber χ R c‖ = 1 := by
  have hq : 0 < (D.q : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans D.hq)
  have hh := congrArg Real.sqrt (D.gauss_norm_sq hχ hr)
  have he : (D.q : ℝ) ^ c = (Real.sqrt D.q ^ c) ^ 2 := by
    calc
      _ = (Real.sqrt D.q ^ 2) ^ c := by rw [Real.sq_sqrt hq.le]
      _ = _ := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [Real.sqrt_sq (norm_nonneg _), he,
    Real.sqrt_sq (zpow_nonneg (Real.sqrt_nonneg _) _)] at hh
  rw [rootNumber, norm_div, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hh]
  exact div_self (zpow_ne_zero _ (Real.sqrt_pos.mpr hq).ne')

/-- The finite sum does not depend on the section of the residue units. -/
theorem gauss_independent (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    {S : Finset F} (hs : Residues D.B D.U c S) :
    gauss R χ D.ψ (D.p ^ (-c)) = gauss S χ D.ψ (D.p ^ (-c)) := by
  have h := congrFun ((D.FT_wave hχ hr (-c)).symm.trans (D.FT_wave hχ hs (-c))) 1
  rw [show - -c-c = 0 by omega, Pi.smul_apply, Pi.smul_apply, D.wave_at _ D.one_unit] at h
  simpa using h

end Datum

end LFInfra.TateFourier
