import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Level

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Error.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open WeierstrassCurve RamanujanPetersson
namespace OgpMobiusProof

/-! The discarded parameters are bounded in number independently of the extension. -/
noncomputable section
namespace OGP.Geo
open Polynomial WeierstrassCurve RamanujanPetersson RamanujanPeterssonGeneral
  Dw Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {M : ℕ} {Z : Pencil} {a : ℤ}
  (g : Models Z a (cover M) (exclude M) fibre disc)

theorem lost_count (R : ℤ[X]) (e : R ≠ 0) (b : R.leadingCoeff.natAbs < ringChar F) :
    (univ.filter (fun s : F => atS s R = 0)).card ≤ R.natDegree := by
  have v : (R.leadingCoeff:F) ≠ 0 := by
    have t := cast_nat F (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr e)) b
    rcases Int.natAbs_eq R.leadingCoeff with k|k
    · rw [k,Int.cast_natCast]; exact t
    rw [k,Int.cast_neg,Int.cast_natCast]; exact neg_ne_zero.mpr t
  have nz : R.map (Int.castRingHom F) ≠ 0 := by
    intro h
    apply v
    have t := congrArg (fun P : F[X] => P.coeff R.natDegree) h
    simpa only [coeff_map,coeff_natDegree,Int.coe_castRingHom,coeff_zero] using t
  apply le_trans _ (natDegree_map_le (f:=Int.castRingHom F))
  apply card_le_degree_of_subset_roots
  intro s hs
  rw [mem_roots nz,IsRoot.def,eval_map]
  exact (mem_filter.mp hs).2

theorem hasse (s : F) (e : 3 < ringChar F) (u : (curve s).Δ ≠ 0) :
    |(traceFrob (curve s):ℝ)| ≤ 2*Real.sqrt (Fintype.card F) := by
  haveI := elliptic u
  have a : (2:F) ≠ 0 := by simpa using cast_nat F (by decide : 0 < 2) (by omega)
  have b : (3:F) ≠ 0 := by simpa using cast_nat F (by decide : 0 < 3) e
  have d : (traceFrob (curve s):ℝ)^2 ≤ 4*(Fintype.card F:ℝ) := by
    exact_mod_cast traceFrob_sq_le a b (curve s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact d

theorem each_bound (M w : ℕ) (s : F) (e : 3 < ringChar F) :
    |(markWeight M s:ℝ) * (traceFrob (curve s):ℝ)^w| ≤
      (M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w := by
  unfold markWeight
  split
  · rename_i h
    rw [Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
    exact mul_le_mul (by exact_mod_cast marked_le M s)
      (pow_le_pow_left₀ (abs_nonneg _) (hasse s e h) _) (by positivity) (by positivity)
  simp only [Int.cast_zero,zero_mul,abs_zero]
  positivity

include g in
theorem exact_value (w : ℕ) (s : F) (e : 2 < ringChar F) (h : atS s Z.R ≠ 0) :
    Z.value w s = markWeight M (s+a) * traceFrob (curve (s+a))^w := by
  obtain ⟨r,t,u⟩ := good_at g e h
  rw [Pencil.value,ite_eq_right h,t,u,markWeight,ite_eq_left r]

include g in
theorem count_error (w : ℕ) (e : 3 < ringChar F) (b : Z.R.leadingCoeff.natAbs < ringChar F) :
    |(Z.count w F:ℝ) - (integral F M (·^w):ℝ)| ≤
      (Z.R.natDegree:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  let u (s : F) := markWeight M s * traceFrob (curve s)^w
  have y : integral F M (·^w) = ∑ s : F, u (s+a) := (Equiv.sum_comp (Equiv.addRight (a:F)) u).symm
  let T := univ.filter fun s : F => atS s Z.R = 0
  let v (s : F) := (Z.value w s:ℝ) - (u (s+a):ℝ)
  rw [y,Pencil.count,Int.cast_sum,Int.cast_sum,← sum_sub_distrib]
  change |∑ s, v s| ≤ _
  rw [← sum_subset (show T ⊆ univ from subset_univ _) (f:=v) (by
    intro s _ t
    have h : atS s Z.R ≠ 0 := fun h => t (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold v u
    rw [exact_value g w s (by omega) h,sub_self])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) ?_).trans ?_
  · intro s hs
    have z := (mem_filter.mp hs).2
    rw [show v s = -((markWeight M (s+a):ℝ) * (traceFrob (curve (s+a)):ℝ)^w) by
      simp [v,u,Pencil.value,z],abs_neg]
    exact each_bound M w _ e
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lost_count Z.R Z.nz b) (by positivity)
end OGP.Geo
