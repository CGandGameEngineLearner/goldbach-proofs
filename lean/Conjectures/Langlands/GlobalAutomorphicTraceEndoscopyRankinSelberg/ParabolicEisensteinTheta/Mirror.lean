
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped Classical Topology
open Filter
namespace Lines

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def diff (p : ℂ) (B : ℤ → ℂ) (n : ℤ) := B n - (1+p)*B (n-1) + p*B (n-2)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def num (p : ℂ) (B : ℤ → ℂ) (u : ℂ) := ∑' n : ℤ, diff p B n * u^n

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem translate {u : ℤ → ℂ} {t y : ℂ} (ht : t ≠ 0)
    (h : HasSum (fun n => u n * t ^ n) y) (d : ℤ) :
    HasSum (fun n => u (n+d) * t ^ n) (y * t ^ (-d)) := by
  refine (((Equiv.addRight d).hasSum_iff.mpr h).mul_right (t ^ (-d))).congr_fun fun n => ?_
  simp only [Function.comp_apply,Equiv.coe_addRight,mul_assoc,← zpow_add₀ ht,add_neg_cancel_right]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Two different sequences are needed when the diagonal translate
is not self-dual. -/
structure Mirror (B B' : ℤ → ℂ) (p a h : ℂ) (k l : ℤ) : Prop where
  nz : p ≠ 0
  low : ∀ m, m < l → B m = 0
  other : ∀ m, m < l → B' m = 0
  reflect : ∀ m, B m = a*p^m*(B' (k-m)+h)-h

namespace Mirror
variable {B B' : ℤ → ℂ} {p a h : ℂ} {k l : ℤ} (r : Mirror B B' p a h k l)
include r
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem symmetry (n : ℤ) : diff p B n = a*p^(n-1)*diff p B' (k+2-n) := by
  have e := r.reflect n
  have d := r.reflect (n-1)
  have c := r.reflect (n-2)
  rw [show n = n-2+2 by omega] at e
  rw [zpow_add₀ r.nz,zpow_ofNat,show n-2+2 = n by omega] at e
  rw [show n-1 = n-2+1 by omega,zpow_add₀ r.nz,zpow_one,show n-2+1 = n-1 by omega] at d
  rw [diff,diff,show k+2-n-1 = k-(n-1) by omega,show k+2-n-2 = k-n by omega,
    show k+2-n = k-(n-2) by omega,e,d,c,
    show p^(n-1) = p^(n-2)*p by rw [← zpow_add_one₀ r.nz]; congr 1; omega]
  ring
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem below (n : ℤ) (hn : n < l) : diff p B n = 0 := by
  rw [diff,r.low n hn,r.low _ (by omega),r.low _ (by omega)]; ring
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem outside (n : ℤ) (hn : n ∉ Finset.Icc l (k+2-l)) : diff p B n = 0 := by
  rw [Finset.mem_Icc] at hn
  by_cases e : n < l
  · exact r.below n e
  rw [r.symmetry,diff,r.other _ (by omega),r.other _ (by omega),r.other _ (by omega),mul_zero]; ring
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem finite (u : ℂ) : num p B u = ∑ n ∈ Finset.Icc l (k+2-l), diff p B n * u^n :=
  (hasSum_sum_of_ne_finset_zero fun n hn => by rw [r.outside n hn,zero_mul]).tsum_eq
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sum (u : ℂ) : HasSum (fun n : ℤ => diff p B n * u^n) (num p B u) := by
  rw [r.finite]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [r.outside n hn,zero_mul]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem analytic (u : ℂ) (hu : u ≠ 0) : AnalyticAt ℂ (num p B) u := by
  rw [show num p B = _ from funext r.finite]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_id.zpow (n := i) hu)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem reciprocity {b : ℂ} (s : Mirror B' B p b h k l) {u : ℂ} (hu : u ≠ 0) :
    num p B u = a*p^(k+1)*u^(k+2)*num p B' (u⁻¹/p) := by
  have s := ((Equiv.subLeft (k+2)).hasSum_iff.mpr (s.sum (u⁻¹/p))).mul_left (a*p^(k+1)*u^(k+2))
  refine (r.sum u).unique (s.congr_fun fun n => ?_)
  simp only [Function.comp_apply,show (Equiv.subLeft (k+2)) n = k+2-n from rfl]
  rw [r.symmetry n,div_zpow,inv_zpow,← zpow_neg,div_eq_mul_inv,← zpow_neg,
    show p^(n-1) = p^(k+1)*p^(-(k+2-n)) by rw [← zpow_add₀ r.nz]; congr 1; omega,
    show u^n = u^(k+2)*u^(-(k+2-n)) by rw [← zpow_add₀ hu]; congr 1; omega]
  ring
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem value {u y : ℂ} (hu : u ≠ 0) (s : HasSum (fun n => B n*u^n) y) :
    num p B u = y*(1-u)*(1-p*u) := by
  have e := (s.sub ((translate hu s (-1)).mul_left (1+p))).add ((translate hu s (-2)).mul_left p)
  simp only [neg_neg,zpow_ofNat] at e
  refine Eq.trans ((r.sum u).unique (e.congr_fun fun n => by simp only [diff,sub_eq_add_neg]; ring)) ?_
  ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem top : num p B p⁻¹ = h*a*(1-p⁻¹) := by
  let N := (k+4-2*l).toNat
  let f := fun i : ℕ => (B (l+i-1)-B (l+i-2))*p^(-(l+i-1))
  let j := fun i : ℕ => l+(i:ℤ)
  have hi : Function.Injective j := fun _ _ e => by unfold j at e; omega
  have s := (hi.hasSum_iff (f := fun n => diff p B n * p⁻¹^n) (by
    intro n hn
    rw [r.below n (by by_contra! h; exact hn ⟨(n-l).toNat,by unfold j; omega⟩),zero_mul])).mpr
      (r.sum p⁻¹)
  have t : HasSum (fun i : ℕ => diff p B (j i)*p⁻¹^(j i))
      (∑ i ∈ Finset.range N, diff p B (j i)*p⁻¹^(j i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [Finset.mem_range] at hi
      rw [r.outside _ (by rw [Finset.mem_Icc]; unfold j; unfold N at hi; omega),zero_mul]
  have e (i : ℕ) : diff p B (j i)*p⁻¹^(j i) = f (i+1)-f i := by
    simp only [diff,j,f,Nat.cast_add,Nat.cast_one,inv_zpow,← zpow_neg,
      show l+(i+1:ℤ)-1 = l+i by omega,show l+(i+1:ℤ)-2 = l+i-1 by omega,
      show -(l+(i:ℤ)-1) = -(l+(i:ℤ))+1 by omega,zpow_add_one₀ r.nz]
    ring
  rw [s.unique t]
  simp_rw [e,Finset.sum_range_sub]
  let m := l+(N:ℤ)-1
  have b (n : ℤ) (hn : k-n < l) : B n = a*p^n*h-h := by rw [r.reflect,r.other _ hn,zero_add]
  have z : f 0 = 0 := by simp [f,r.low (l-1) (by omega),r.low (l-2) (by omega)]
  rw [z,sub_zero]
  unfold f
  rw [show l+(N:ℤ)-2 = m-1 by unfold m; omega]
  change (B m-B (m-1))*p^(-m) = _
  rw [b m (by unfold m N; omega),b (m-1) (by unfold m N; omega),zpow_sub₀ r.nz m 1,zpow_one,
    zpow_neg]
  have := zpow_ne_zero m r.nz
  have := r.nz
  field_simp
  ring
end Mirror

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem Mirror.summable {B B' : ℤ → ℂ} {p a h : ℂ} {k l : ℤ} (r : Mirror B B' p a h k l)
    {u : ℂ} (hp : ‖p*u‖ < 1) (hu : ‖u‖ < 1) :
    Summable (fun m : ℤ => B m*u^m) := by
  apply Summable.of_nat_of_neg_add_one
  · have t := ((summable_geometric_of_norm_lt_one hp).mul_left (a * h)).sub
      ((summable_geometric_of_norm_lt_one hu).mul_left h)
    refine (summable_congr_atTop ?_).mpr t
    filter_upwards [eventually_ge_atTop (k-l+1).toNat] with m hm
    rw [r.reflect,r.other _ (by omega),zero_add,zpow_natCast,zpow_natCast,mul_pow]
    ring
  apply summable_of_ne_finset_zero (s := Finset.range (-l).toNat)
  intro m hm
  rw [Finset.mem_range] at hm
  rw [r.low _ (by omega),zero_mul]

end Lines

end LFInfra.ParabolicEisensteinTheta
end
