import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Window
open Filter

set_option maxHeartbeats 1300000 in
theorem Conjectures.Bsd.RcBalletMegaAccountScenario : (
Conjectures.Bsd.RcBalletMega.Targets.AssemblyAccountOfScenario
) := by
  intro inst I _ _ A θ r K D c G R χ P hr hS hM hacc hK hχ
  have raw := PictureAccountHyp.account_raw (R := R) (χ := χ) P hr hS hM hacc hK hχ
  let w := width^2*c - P.S.X⁻¹/4
  let f := fun i j : I => R.stripMass ⟨2, Nat.prime_two⟩ (Set.Icc (P.C i).x (P.C j).x)
  have hs (i j : I) :
      (if i = j then 0 else f i j + (P.C i).m * (P.C j).m * w) =
      (if i = j then 0 else f i j) + (P.C i).m * (P.C j).m * w -
      (if i = j then (P.C i).m ^ 2 * w else 0) := by
    by_cases h : i = j
    · subst j; simp [sq]
    · simp [h]
  have hx := P.S.big
  have hx' : 0 < P.S.X := zero_lt_one.trans_le hx
  have hq : 0 ≤ P.Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd : 1 ≤ (P.d.N : ℝ) * P.S.X ^ 10 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast P.d.pos) (one_le_pow₀ hx)
  have hdiag := mul_le_mul_of_nonneg_right hS.diagonal hq
  have hq' := mul_le_mul_of_nonneg_right hd hq
  have hinv : P.S.X⁻¹ ≤ 1 := by simpa using (one_div_le_one_div_of_le zero_lt_one hx)
  have h₁ := mul_le_mul_of_nonneg_right hinv hq
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg width) hS.target_nonneg) hq
  have hc : P.S.X/100 * (P.M^2 / P.S.X^4) ≤ P.S.X⁻¹/4 * P.M^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hx) (sq_nonneg P.M),
      sq_nonneg P.M]
  have spend : P.S.X / 100 * P.reserve - P.S.X⁻¹/4 * P.M^2 - P.Q * w ≤ D * P.Q := by
    unfold Picture.reserve
    dsimp [w]
    linarith only [hc,hdiag,hq',h₁,h₂,hq]
  have hm : ∑ i, ∑ j, (P.C i).m * (P.C j).m * w = P.M ^ 2 * w := by
    simp only [Picture.M,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  unfold Picture.offDiagScore
  change (∑ i, ∑ j, if i = j then 0 else f i j + (P.C i).m * (P.C j).m * w) ≤ _
  simp only [hs,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,hm]
  rw [← Finset.sum_mul]
  change (∑ i, ∑ j, if i = j then 0 else f i j) + P.M ^ 2 * w - P.Q * w ≤ _
  dsimp [w,f]
  dsimp [w] at spend
  linarith only [raw,spend]
