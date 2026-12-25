import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Goldbach.GrhProgressionError
import New.Main

noncomputable section

namespace Farm13Pnt

private theorem w_eq_theta (x : ℝ) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.W x = Chebyshev.theta (Real.exp x) := by
  classical
  set X : ℕ := Nat.floor (Real.exp x)
  have hlog (p : Nat.Primes) :
      Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.logp p ≤ x ↔ p.val ≤ X := by
    change Real.log (p.val : ℝ) ≤ x ↔ p.val ≤ Nat.floor (Real.exp x)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (Real.exp_pos x).le]
  let emb : {n // n ∈ Nat.primesLE X} → Nat.Primes :=
    fun n => ⟨n.val, (Nat.mem_primesLE.mp n.property).2⟩
  have emb_inj : Function.Injective emb := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : Nat.Primes => z.val) h)
  let s : Finset Nat.Primes := (Nat.primesLE X).attach.map ⟨emb, emb_inj⟩
  have hmem (p : Nat.Primes) : p ∈ s ↔ p.val ≤ X := by
    constructor
    · intro hp
      simp only [s, Finset.mem_map, Finset.mem_attach] at hp
      obtain ⟨n, -, hnp⟩ := hp
      rw [← hnp]
      exact (Nat.mem_primesLE.mp n.property).1
    · intro hp
      simp only [s, Finset.mem_map, Finset.mem_attach]
      refine ⟨⟨p.val, Nat.mem_primesLE.mpr ⟨hp, p.property⟩⟩, trivial, ?_⟩
      rfl
  have hzero : ∀ p ∉ s, (if Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.logp p ≤ x then
      Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.logp p else 0) = 0 := by
    intro p hp
    rw [if_neg]
    intro hle
    exact hp ((hmem p).mpr ((hlog p).mp hle))
  have hW : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.W x =
      ∑ p ∈ s, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.logp p := by
    unfold Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.W
    rw [tsum_eq_sum (s := s) hzero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [if_pos]
    exact (hlog p).mpr ((hmem p).mp hp)
  have hsum_s : ∑ p ∈ s, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.logp p =
      ∑ n ∈ Nat.primesLE X, Real.log (n : ℝ) := by
    refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(hmem p).mp hp, p.property⟩
    · intro p _ q _ h
      exact Subtype.ext h
    · intro n hn
      have hn' := Nat.mem_primesLE.mp hn
      refine ⟨⟨n, hn'.2⟩, ?_, rfl⟩
      exact (hmem ⟨n, hn'.2⟩).mpr hn'.1
    · intro p hp
      rfl
  have htheta : Chebyshev.theta (Real.exp x) =
      ∑ n ∈ Nat.primesLE X, Real.log (n : ℝ) := by
    simpa [X] using Chebyshev.theta_eq_sum_primesLE (Real.exp x)
  rw [hW, hsum_s, ← htheta]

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
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.Effective := by
  unfold Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.Effective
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

end Farm13Pnt
theorem Conjectures.Bsd.ShaAvInitP269PntEffective :
    (Conjectures.Bsd.ShaAvInitialBaseV1.BlockPntEffective) := by
  unfold Conjectures.Bsd.ShaAvInitialBaseV1.BlockPntEffective
  exact Farm13Pnt.pntEffective_of_grh (New.zeros_on_line New.grh)

end
