import Conjectures.ArxivProblems.HoweRigidTwo.Budgets

/-! Compatibility with the prime supply. Each menu is finite, so the
extra fixed costs of the two moments can be paid simultaneously. -/

open Filter RigidTwo.BoxDyadic RigidTwo.NumberBase RigidTwo.NumberFloor
open RigidTwo.NumberScalars RigidTwo.NumberOuter
namespace RigidTwo.JointBudget
open JointData JointBase JointGrid JointItem MomentScale

variable {s d r m : ℕ} (o : Base s d r)
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)

def Room (o : Base s d r) (m i : ℕ) : Prop :=
  longCost (9*s+3) (2*i+2) ≤ W s m ∧ longCost (9*s+3) (2*i+2)*k o m ≤ rho o m

theorem eventual {J : ℕ} (a : CutoffMenu.Menu J) :
    ∀ᶠ m : ℕ in atTop, ∀ i, Room o m (a.n i) := by
  rw [Filter.eventually_all]
  intro i
  let z := longCost (9*s+3) (2*a.n i+2)
  filter_upwards [JointGrowth.lower o z, eventually_ge_atTop z, eventually_ge_atTop 1]
    with m h h' hm
  exact ⟨h'.trans (JointGrowth.floor o hm).2.2.1,h⟩

private theorem energy_bound {E j t : ℕ} (hj : 1 ≤ j) (he : E ≤ j) :
    (E:ℝ)^2*((t:ℝ)/(j:ℝ)^512) ≤ t := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := zero_lt_one.trans_le hj'
  have hu : (E:ℝ)^2 ≤ (j:ℝ)^512 :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr he) 2).trans
      (pow_le_pow_right₀ hj' (by decide))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

include u in
theorem energy {i e : ℕ} (h : Entry o m i e) :
    (e:ℝ)^2*(JointPlan.make o u i).ε ≤ x.t := by
  have hw : 0 < W s m := lt_of_lt_of_le (by decide) u.smalls.hw
  exact energy_bound (j := 2^Pbit o m) (Nat.one_le_pow _ _ (by decide))
    (h.he.trans ((Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans (JointData.bounds o u).2.1))

theorem large (hm : 0 < m) : 2 < 2^(64*rho o m) := by
  have := (weights o hm).2.2.1
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < 64*rho o m by omega)

include u in
private theorem grow : 8*(X s m+1) ≤ W s m^(9*s+3) := by
  have hh := JointHeight.bounds o u.smalls.hm
  refine (Nat.mul_le_mul_left 8 (JointData.bounds o u).1).trans ?_
  rw [show (8:ℕ) = 2^3 by decide,← pow_add,W,← pow_mul,mul_comm _ (9*s+3),add_mul]
  have := hh.1
  have := hh.2.1
  exact Nat.pow_le_pow_right (by decide) (by omega)

include u in
private theorem digit : SieveDyadic.bits (v o m)+1 ≤ 2^k o m := by
  have hv := u.smalls.hv
  have hv' : 0 < v o m := by omega
  have h := Nat.pow_le_pow_right hv' (by decide : 7 ≤ 8)
  have hw : SieveDyadic.bits (v o m) ≤ win o m := by
    unfold win SieveDyadic.bits
    exact (show v o m^8+2*v o m^7 ≤ 3*v o m^8 by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  exact ((Nat.succ_le_succ hw).trans u.more.hw).trans
    (Nat.pow_le_pow_right (by decide) (JointGrowth.floor o u.smalls.hm).2.2.2.2.1)

include u in
set_option maxHeartbeats 950000 in
theorem fits {i L c : ℕ} (hv : 4*4410000 ≤ v o m) (hb : Room o m i)
    (hc : CleanNeeds.Bounds x (v o m) (amb o) (2^(64*rho o m)) L
      (2^(v o m^8-i*order o m)+2^(v o m^8-i*order o m)) c) :
    Symbols.Budget (X s m+1) x.t (SieveDyadic.hi (v o m)) (2^(64*rho o m)) (4*4410000)
      (CleanNeeds.ceiling x * SieveBridge.index L c x.K)
      (2^(v o m^8-i*order o m)+2^(v o m^8-i*order o m)) := by
  have hm := u.smalls.hm
  obtain ⟨_,hs,_,_,hvk,ho⟩ := JointGrowth.floor o hm
  have he := (JointHeight.bounds o hm).1
  have hk := (JointData.bounds o u).2.2.2.2
  have hm' : freq o m + 1 ≤ k o m :=
    (Nat.le_mul_of_pos_left _ o.hc).trans_eq (weights o hm).2.2.2.1.symm
  have ht : order o m ≤ k o m := by unfold freq at hm'; omega
  have hr : 1609 ≤ r := by have := o.hP; have := o.large; omega
  have hρ : rho o m ≤ SieveDyadic.bits (v o m) := by
    rw [SieveDyadic.bits,(exacts o m).1]
    omega
  have hv' : 0 < v o m := by omega
  rw [u.shape.t]
  exact MomentScale.budget u.smalls.hw rfl he (by omega) u.smalls.hbig hr (grow o u)
    (Nat.mul_le_mul_left i ht) (ho.trans ht) (twists hv' hc.size) hρ (digit o u)
    (hv.trans hvk) hb.1 hb.2

end RigidTwo.JointBudget
