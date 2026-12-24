import Mathlib.NumberTheory.Chebyshev
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Goldbach.GrhProgressionError

-- Private conditional GRH core; Main adapter is separate.
-- Existing PNT vocabulary: Part62 blob 2410fde93649245377fa5f2ffd1a853722f7c160.
-- GRH progression error: blob 84924eca844543e0b3ab351ec1d831034b1e1de1.
-- Pinned Chebyshev source: blob e04524b48d396688cd1992d29e322fb6d0a247c2.
noncomputable section
namespace DotTwoBSDRootAssembly

private theorem w_eq_theta (x : ℝ) :
    OAI.NumberTheory.RankCircuits.PNT.W x = Chebyshev.theta (Real.exp x) := by
  classical
  rw [OAI.NumberTheory.RankCircuits.PNT.W_eq_sum, Chebyshev.theta_eq_sum_primesLE]
  have hlog (p : Nat.Primes) :
      OAI.NumberTheory.RankCircuits.PNT.logp p ≤ x ↔ p.val ≤ Nat.floor (Real.exp x) := by
    change Real.log (p.val : ℝ) ≤ x ↔ p.val ≤ Nat.floor (Real.exp x)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (Real.exp_pos x).le]
  refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(hlog p).mp (OAI.NumberTheory.RankCircuits.PNT.mem_primesLE.mp hp), p.property⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨p,hpr⟩,OAI.NumberTheory.RankCircuits.PNT.mem_primesLE.mpr ((hlog ⟨p,hpr⟩).mpr hle),rfl⟩
  · intro p hp
    rfl

private theorem psi_est (hg : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError hg
  refine ⟨C,hC,fun X hX => ?_⟩
  have hsum : Finset.sum (Finset.range (X+1)) (fun k => ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (X : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have h₁ := h 1 1 X (by decide) (by decide) hX
  simpa [Nat.mod_one, Nat.totient_one, hsum] using h₁

theorem pntEffective_of_grh
    (hg : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    OAI.NumberTheory.RankCircuits.PNT.Effective := by
  unfold OAI.NumberTheory.RankCircuits.PNT.Effective
  obtain ⟨C,hC,hpsi⟩ := psi_est hg
  refine ⟨C+3,by linarith,fun x hx => ?_⟩
  rw [w_eq_theta, Chebyshev.theta_eq_theta_coe_floor]
  let X : ℕ := Nat.floor (Real.exp x)
  change |Chebyshev.theta (X : ℝ) - Real.exp x| ≤ (C+3)*Real.exp (x/2)*(1+x)^2
  have hXle : (X : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hXlt : Real.exp x < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hE : (1 : ℝ) ≤ Real.exp (x/2) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (x/2) := Real.exp_le_exp.mpr (by linarith)
  have hP : (1 : ℝ) ≤ (1+x)^2 := by nlinarith [sq_nonneg x]
  have hUnit : (1 : ℝ) ≤ Real.exp (x/2)*(1+x)^2 :=
    one_le_mul_of_one_le_of_one_le hE hP
  by_cases hX : 2 ≤ X
  · have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hXpos : (0 : ℝ) < X := by linarith
    have hsq : (Real.exp (x/2))^2 = Real.exp x := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hsqrt : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hsqrtX : Real.sqrt (X : ℝ) ≤ Real.exp (x/2) := by
      rw [← hsqrt]
      exact Real.sqrt_le_sqrt hXle
    have hlogX : Real.log (X : ℝ) ≤ x := (Real.log_le_iff_le_exp hXpos).mpr hXle
    have hlogXnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXone
    have hlogXpoly : Real.log (X : ℝ) ≤ (1+x)^2 := hlogX.trans (by nlinarith [sq_nonneg x])
    have hlog : Real.log (2*(X : ℝ)) ≤ 1+x := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlognn : 0 ≤ Real.log (2*(X : ℝ)) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2*(X : ℝ))^2 ≤ (1+x)^2 := pow_le_pow_left₀ hlognn hlog 2
    have ha : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤ C*Real.exp (x/2)*(1+x)^2 :=
      (hpsi X hX).trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX hC.le) hlog2 (by positivity) (by positivity))
    have hb : |Chebyshev.theta (X : ℝ) - Chebyshev.psi (X : ℝ)| ≤ 2*Real.exp (x/2)*(1+x)^2 := by
      rw [abs_sub_comm]
      exact (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hXone).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX (by norm_num)) hlogXpoly hlogXnn (by positivity))
    have hc : |(X : ℝ)-Real.exp x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXle)]
      linarith
    calc
      _ = |(Chebyshev.theta (X : ℝ)-Chebyshev.psi (X : ℝ)) +
        (Chebyshev.psi (X : ℝ)-(X : ℝ)) + ((X : ℝ)-Real.exp x)| := by congr 1; ring
      _ ≤ |Chebyshev.theta (X : ℝ)-Chebyshev.psi (X : ℝ)| +
        |Chebyshev.psi (X : ℝ)-(X : ℝ)| + |(X : ℝ)-Real.exp x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2*Real.exp (x/2)*(1+x)^2 + C*Real.exp (x/2)*(1+x)^2 +
        Real.exp (x/2)*(1+x)^2 := add_le_add (add_le_add hb ha) (hc.trans hUnit)
      _ = _ := by ring
  · have hX₂ : (X : ℝ) < 2 := by exact_mod_cast (show X < 2 by omega)
    have hX₂' : (X : ℝ)+1 ≤ 2 := by exact_mod_cast (show X+1 ≤ 2 by omega)
    rw [Chebyshev.theta_eq_zero_of_lt_two hX₂, zero_sub, abs_neg, abs_of_pos (Real.exp_pos x)]
    calc
      Real.exp x ≤ 2 := hXlt.le.trans hX₂'
      _ ≤ C+3 := by linarith
      _ = (C+3)*1 := by ring
      _ ≤ (C+3)*(Real.exp (x/2)*(1+x)^2) := mul_le_mul_of_nonneg_left hUnit (by linarith)
      _ = _ := by ring

end DotTwoBSDRootAssembly
