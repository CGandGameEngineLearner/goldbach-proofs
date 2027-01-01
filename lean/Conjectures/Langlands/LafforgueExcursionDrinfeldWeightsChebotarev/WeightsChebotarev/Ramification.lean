
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.ChebotarevDensity
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.EulerProduct



/-! Bounding the omitted local traces by the geometric size of the branch
locus. A closed point of degree d costs d, even if defined by one prime. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable {P : Type*} {d q g B : ℕ} {T : Table G I} {X : Places G P}
  {A : Euler T X} {D : Constants G d}

structure Branch (T : Table G I) (J : Type*) where
  deg : J → ℕ
  pos : ∀ v, 0 < deg v
  rank : I → J → ℕ
  inertia : ∀ i v, rank i v ≤ T.dim i
  root : ∀ i v, Fin (rank i v) → ℂ
  bounded : ∀ i v j, ‖root i v j‖ ≤ 1

namespace Branch
variable {J : Type*} [Fintype J] (S : Branch T J)
def geometricSize : ℕ := ∑ v, S.deg v
def correction (i : I) : Series :=
  ∏ v : J, ∏ j, eulerFactor (S.root i v j) (S.pos v)
def cost (i : I) := T.dim i * S.geometricSize

omit [Fintype I] in
theorem bound (i : I) {n : ℕ} (hn : 0 < n) :
    ‖ghost (S.correction i) n‖ ≤ S.cost i := by
  rw [correction, ghost_prod, cost, geometricSize, mul_sum, Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun v _ => ?_
  rw [ghost_prod,Nat.cast_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (S.rank i v), (S.deg v : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [euler_ghost _ _ hn]
      split
      · rw [norm_mul,Complex.norm_natCast,norm_pow]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg _) (S.bounded i v j))
      simp
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.inertia i v) (by positivity)

theorem total : (∑ i, T.dim i * S.cost i) = Fintype.card G * S.geometricSize := by
  have hh := T.regular 1
  simp only [T.identity, ↓reduceIte] at hh
  have e : (∑ i, T.dim i * T.dim i) = Fintype.card G := by exact_mod_cast hh
  simp only [cost, ← mul_assoc, ← sum_mul,e]

end Branch

namespace Weil
variable (H : Weil A D q g B)
include H in
theorem geometricError (hd : d = 1) (c : I) {n : ℕ} (hn : 0 < n) :
    |(X.piC T c n : ℝ) - (T.size c : ℝ) / Fintype.card G * (q : ℝ)^n / n| ≤
      (2*g+(B : ℝ)+2) * Q q n / n +
      (T.size c : ℝ) / Fintype.card G * (Q q n / n) *
        (2 * budget g B * Fintype.card G / T.size c) := by
  have hc : (T.size c : ℝ) ≠ 0 := by exact_mod_cast (T.size_pos c).ne'
  have hg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := H.effective c hn
  rw [D.geometric T hd] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_right (H.prime_powers c n) hn'.le).trans ?_
  apply le_of_eq
  field_simp

include H in
theorem thresholdByBranch {J : Type*} [Fintype J] (S : Branch T J)
    (hS : H.cost = S.cost) (c : I) {n : ℕ} (hc : D.compatible T c n)
    (hn : threshold q (Fintype.card G) g (Fintype.card G * S.geometricSize) ≤ n) :
    1 ≤ X.piC T c n := by
  let H' : Weil A D q g (Fintype.card G * S.geometricSize) :=
    { H with ramification := by rw [hS, S.total] }
  exact H'.positive c hc hn

end Weil
end LanglandsGaloisGeo.WeightsChebotarev.Artin
