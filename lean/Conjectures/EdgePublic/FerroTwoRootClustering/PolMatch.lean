import Conjectures.EdgePublic.FerroTwoRootClustering.PolResult
import Conjectures.EdgePublic.FerroTwoRootClustering.Seams
import Conjectures.EdgePublic.FerroTwoRootClustering.VaryLift

noncomputable section
namespace FTOD.Two
open Filter Matrix Axis Equiv Finset
open scoped Topology Classical
variable {r l : ℕ} {β m : ℝ}

def phase {r l : ℕ} (h : r ≤ l) (β m : ℝ) (q : ℕ) {J : Type} [Fintype J]
    (e : Press.Pairs r J) :=
  thermal l β (pol (boxSites r l) m q * lift h (Press.matchingSum e)) / V r

theorem pol_lift (h : r ≤ l) (m : ℝ) (q : ℕ) :
    ∃ A, pol (boxSites r l) m q = lift h A := by
  let z := (V r : ℝ)⁻¹ • spinM (X r)
  refine ⟨if m = 0 then 1 else z^(2*q) * (z + m • (1 : SpinOp (X r)))^2, ?_⟩
  simp only [pol,az,boxSites_card h,apply_ite (lift h),map_one,map_mul,map_add,
    map_smul,map_pow,z,lift_spinM]

theorem pol_lift_comm (h : r ≤ l) {A : SpinOp (X r)} (ha : Commute (spinM (X r)) A)
    (m : ℝ) (q : ℕ) : Commute (pol (boxSites r l) m q) (lift h A) := by
  apply pol_comm
  rw [← lift_spinM h]
  exact ha.map (lift h)

theorem pol_lift_heat (h : r ≤ l) (β m : ℝ) (q : ℕ) :
    Commute (pol (boxSites r l) m q) (lift h (spinH r β)) :=
  pol_lift_comm h (spinH_commute _ _).symm m q

theorem pol_lift_match (h : r ≤ l) (m : ℝ) (q : ℕ) {J : Type} [Fintype J]
    (e : Press.Pairs r J) :
    Commute (pol (boxSites r l) m q) (lift h (Press.matchingSum e)) :=
  pol_lift_comm h (Commute.sum_right _ _ _ fun j _ => (spin_commute (Press.pairSwap e j)).symm) m q

private def err (B : Finset (X l)) (β m : ℝ) (q : ℕ) (i j : X l) :=
  thermal l β (pol B m q * Patch.trans i j) - fee m q * thermal l β (Patch.trans i j)

private lemma uniform_mark (s : Scale) (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j, |err (s.block n) β m q i j| < ε := by
  have hx (n : ℕ) : ∃ i j, (∀ a b, |err (s.block n) β m q a b| < ε) ∨
      ε ≤ |err (s.block n) β m q i j| := by
    by_cases h : ∀ a b, |err (s.block n) β m q a b| < ε
    · exact ⟨0,0,.inl h⟩
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    exact ⟨i,j,.inr hij⟩
  choose i j hi using hx
  have ht : Tendsto (fun n => err (s.block n) β m q (i n) (j n)) atTop (𝓝 0) :=
    pol_mark s hb hg hs q i j
  filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  exact (hi n).resolve_right (not_le.mpr hn)

private def bondSum {J : Type} [Fintype J] (β : ℝ)
    (e : Press.Pairs r J) (l : ℕ) :=
  ∑ j : J, thermal l β (Patch.trans (coord (e (j,false))) (coord (e (j,true))))

private theorem average_mark (h : r ≤ l) (β m : ℝ) (q : ℕ)
    {J : Type} [Fintype J] (e : Press.Pairs r J) {ε : ℝ}
    (he : ∀ i j, |err (boxSites r l) β m q i j| < ε) :
    |phase h β m q e - fee m q * bondSum β e l / V r| ≤ ε/2 := by
  rw [phase,bondSum,Press.matchingSum,map_sum,mul_sum,thermal_sum,Finset.mul_sum,
    ← sub_div,← sum_sub_distrib,abs_div,Nat.abs_cast,div_le_iff₀ (volume_pos r)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, ε := by
      refine sum_le_sum fun j _ => ?_
      rw [Press.pairSwap,lift_swap]
      exact (he _ _).le
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,← pair_card e]; ring

private theorem average_seam (s : Scale) (hb : 0 < β) (x : Z)
    {J : ℕ → Type} [∀ n, Fintype (J n)] (e : ∀ n, Press.Pairs (s.r n) (J n))
    (hj : ∀ n, Joins x (s.r n) (e n)) :
    Tendsto (fun n => bondSum β (e n) (s.l n) / V (s.r n) -
      Root.bond (s.l n) β 0 (md (s.l n) x) / 2) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := slow_all x
  have hv : Tendsto (fun n => (s.r n : ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun n => show (s.r n : ℝ) ≤ _ from le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 3)) (tendsto_natCast_atTop_atTop.comp s.grows)
  refine squeeze_zero_norm (fun n => ?_) (hv.const_div_atTop (2*(C:ℝ)))
  let b := Root.bond (s.l n) β 0 (md (s.l n) x)
  have hp := volume_pos (s.r n)
  rw [Real.norm_eq_abs,show b/2 = ((V (s.r n):ℝ)/2*b)/V (s.r n) by field_simp,
    ← sub_div,abs_div,Nat.abs_cast]
  have h := broken_shift (l:=s.l n) (hj n) hb
  have hc : ((broken (s.r n) (s.l n) x).card:ℝ) ≤ (C:ℝ)*((s.r n:ℝ)+3)^2 := by
    exact_mod_cast hC (s.r n) (s.l n)
  refine (div_le_div_of_nonneg_right (h.trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) hp.le).trans_eq ?_
  simp only [V,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem pol_match (s : Scale) (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) (x : Z) {J : ℕ → Type} [∀ n, Fintype (J n)]
    (e : ∀ n, Press.Pairs (s.r n) (J n)) (hj : ∀ n, Joins x (s.r n) (e n)) :
    Tendsto (fun n => phase (s.le n) β m q (e n) -
      fee m q * Root.bond (s.l n) β 0 (md (s.l n) x) / 2) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => phase (s.le n) β m q (e n) -
      fee m q * bondSum β (e n) (s.l n) / V (s.r n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [uniform_mark s hb hg hs q he] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (average_mark (s.le n) β m q (e n) hn).trans_lt (half_lt_self he)
  have h₂ := h₁.add ((average_seam s hb x e hj).const_mul (fee m q))
  rw [mul_zero,zero_add] at h₂
  refine h₂.congr fun n => ?_
  ring

end FTOD.Two
