import Conjectures.Bsd.ClosureDotPort02.NSAStrongSatCore
import Conjectures.Bsd.ClosureDotPort02.NSASlowBase

/- SPDX-License-Identifier: Apache-2.0
   Actual continuum intersection for the slow and swell filters, adapted
   from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   EllipticRank/Down/Swell 11898e02eca84089544e0ced56ae6b98156130b5,
   lines 14–68. Use the actual fresh-coordinate bounded-natural
   saturation and the explicit accepted horizon count. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel GermKit Growth Transfer

private theorem rootCount_ge_idx {n : ℕ} (hn : 100 ≤ n) : n ≤ rootCount n := by
  apply le_rootCount
  have hnat : n^(n+1) ≤ 2^(n*(n+1)) := by
    calc
      n^(n+1) ≤ (2^n)^(n+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (Nat.pow_mul _ _ _).symm
  let D : ℕ := 2^(2^(n^(510000000+1)))
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpN : n^4 ≤ 2^(n^(510000000+1)) :=
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 4 ≤ 510000000+1)).trans
      Nat.lt_two_pow_self.le
  have hp : (n : ℝ)^4 ≤ ((2^(n^(510000000+1)) : ℕ) : ℝ) := by exact_mod_cast hpN
  have hs100 : (100 : ℝ)^2 ≤ (n : ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) hnR 2
  have hfactor : (2 : ℝ) ≤ (57/100000 : ℝ) * (n : ℝ)^2 := by linarith
  have hpoly : ((n*(n+1) : ℕ) : ℝ) ≤ (57/100000 : ℝ) *
      ((2^(n^(510000000+1)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      (n : ℝ)*((n : ℝ)+1) ≤ 2*(n : ℝ)^2 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (by linarith : 0 ≤ (n : ℝ)-1)]
      _ ≤ ((57/100000 : ℝ)*(n : ℝ)^2)*(n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hfactor (sq_nonneg (n : ℝ))
      _ = (57/100000 : ℝ)*(n : ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hlog : Real.log (D : ℝ) =
      ((2^(n^(510000000+1)) : ℕ) : ℝ) * Real.log 2 := by
    simp only [D,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have harg : (((n*(n+1) : ℕ):ℝ) * Real.log 2) ≤
      (57/100000 : ℝ) * Real.log (D : ℝ) := by
    rw [hlog]
    calc
      _ ≤ ((57/100000 : ℝ)*((2^(n^(510000000+1)) : ℕ):ℝ))*Real.log 2 :=
        mul_le_mul_of_nonneg_right hpoly (Real.log_nonneg (by norm_num))
      _ = _ := by ring
  have hinner : (2 : ℝ)^(n*(n+1)) ≤ Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ)) := by
    calc
      _ = Real.exp (((n*(n+1) : ℕ):ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr harg
  have houter : (2 : ℝ)^(n*(n+1)) ≤
      Real.exp (Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ))) :=
    hinner.trans ((le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num)).trans (Real.add_one_le_exp _))
  have hceil : Real.exp (Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ))) ≤
      (horizonCount n : ℝ) := by
    unfold horizonCount D
    exact Nat.le_ceil _
  have hc : 2^(n*(n+1)) ≤ horizonCount n := by exact_mod_cast houter.trans hceil
  exact hnat.trans (hc.trans (le_max_right ..))

theorem tinyHorizon_std_lt (m : ℕ) : tinyNatBelow (std m) := by
  apply (represented₂_full (fun a b : ℕ => a < b)
    (rep_std .first m) tinyHorizon_rep).mpr
  refine (ShelfModel.idx_ge (fun _ => max 100 (m+1))).mono ?_
  intro w h
  have hn : 100 ≤ w.idx := (le_max_left ..).trans h
  have hm : m < w.idx := Nat.lt_of_succ_le ((le_max_right ..).trans h)
  exact hm.trans_le (rootCount_ge_idx hn)

private def gapAt (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹
private def gap (n : Hy ℕ) : Hy ℝ := Lift.map gapAt n

private theorem gapAt_std (n : ℕ) : std (gapAt n) = ((2 : Hy ℝ)^n)⁻¹ := by
  change (supportedStdHom ℝ) (((2 : ℝ)^n)⁻¹) = _
  rw [map_inv₀,map_pow,map_ofNat]

private theorem gap_std (n : ℕ) : gap (std n) = std (gapAt n) :=
  Rep.unique (Lift.rep_map gapAt (rep_std .first n)) (rep_std .first _)

private theorem gap_pos (x : Hy ℕ) : 0 < gap x := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy x
  exact ((rep_field_zero j).field_lt (Lift.rep_map gapAt ha)).mpr
    (Filter.Eventually.of_forall (fun i => by unfold gapAt; positivity))

private def gapConstraint (c : Hy ℝ) (n : ℕ) : Hy (Set ℕ) :=
  Lift.map (fun t : ℝ => {i | t ≤ gapAt i ∧ gapAt i < gapAt n}) c

private theorem gapConstraint_iff (c : Hy ℝ) (n : ℕ) (x : Hy ℕ) :
    satNatMem (gapConstraint c n) x ↔ c ≤ gap x ∧ gap x < std (gapAt n) := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy c x
  have hp := Lift.rep_map (fun t : ℝ => {i | t ≤ gapAt i ∧ gapAt i < gapAt n}) ha
  have hg := Lift.rep_map gapAt hb
  calc
    satNatMem (gapConstraint c n) x ↔ ∀ᶠ i in base j,
        a i ≤ gapAt (b i) ∧ gapAt (b i) < gapAt n :=
      truth_rep (Lift.rep_map₂ (fun i (p : Set ℕ) => i ∈ p) hb hp)
    _ ↔ c ≤ gap x ∧ gap x < std (gapAt n) := by
      rw [eventually_and]
      exact and_congr (Rep.field_le ha hg).symm
        (Rep.field_lt hg (rep_std j (gapAt n))).symm

/-- The actual continuum-indexed intersection property of the swell
    filter, via finite satisfiability at the genuine small horizon. -/
theorem swell_many {P : Hy ℝ → Requests → Prop}
    (h : ∀ k, ∀ᶠ q in Swell, P q k) :
    ∀ᶠ q in Swell, ∀ k, P q k := by
  classical
  change ∀ k, ∀ᶠ x in Slow, P (x⁻¹) k at h
  choose c tiny enough using fun k => eventually_slow_iff.mp (h k)
  let T (k : Requests) := gapConstraint (c k) (k 0)
  obtain ⟨x,_,hx⟩ := strong_sat_nat T (by
    intro a
    let n := a.sup (· 0) + 1
    refine ⟨std n,tinyHorizon_std_lt n,?_⟩
    intro k hk
    apply (gapConstraint_iff (c k) (k 0) (std n)).mpr
    rw [gap_std]
    refine ⟨?_,?_⟩
    · rw [gapAt_std]
      exact (le_abs_self _).trans ((much_two_one_iff_band (c k)).mp (tiny k) n).le
    · apply (Rep.field_lt (rep_std .first (gapAt n)) (rep_std .first (gapAt (k 0)))).mpr
      refine Filter.Eventually.of_forall fun _ => ?_
      unfold gapAt
      apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_of_le (Finset.le_sup (f := (· 0)) hk)))
  have hAll (k : Requests) := (gapConstraint_iff (c k) (k 0) x).mp (hx k)
  have hsmall : Growth.Much 2 (gap x) 1 := by
    apply (much_two_one_iff_band _).mpr
    intro n
    rw [abs_of_pos (gap_pos x),← gapAt_std]
    exact (hAll (fun _ => n)).2
  apply via_slow
  refine eventually_slow_iff.mpr ⟨gap x,hsmall,fun ε p t e k => ?_⟩
  exact enough k ε p t ((hAll k).1.trans e)

end OAI.NumberTheory.RankCircuits.NSA
