import Mathlib
import Conjectures.Bsd.ClosureStage3AxisFoundation

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof

open Filter CategoryTheory
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC03 (RP NF Abs)
open Curve
open scoped Classical

variable (E : Curve) (gs : GaugeSpec E) (k : ℕ)

def divisor : (E.X KB).Fn :=
  (scale E gs k)⁻¹ • (E.sx KB ^ k)

lemma divisor_mem : divisor E gs k ∈ ((2*k) • E.theta KB).sects := by
  have h := Line.pow_mem (E.sx_mem KB) k
  rw [← mul_nsmul] at h
  exact Submodule.smul_of_tower_mem _ (scale E gs k)⁻¹ h

lemma head_mem (p : Pole (4*k)) :
    L.head E gs k p ∈ ((2*k) • E.theta KB).sects := by
  rw [L.head]
  split
  · rename_i hp
    have h := Line.mul_mem (Line.mul_mem
      (Line.pow_mem (E.sx_mem KB) (xp p - k))
      (Line.pow_mem (E.sy_mem KB) (yp p)))
      (Line.pow_mem (E.sz_mem KB) (4*k-p.val))
    rw [← mul_nsmul, ← mul_nsmul, ← add_nsmul, ← add_nsmul] at h
    have e : 2 * (xp p - k) + 3 * yp p + (4*k-p.val) = 2*k := by
      have := xp_yp p.ne_one
      have := p.le
      omega
    rw [e] at h
    exact Submodule.smul_of_tower_mem _ (scale E gs k) h
  · exact zero_mem _

lemma trunc_mem (s : (E.X KB).Fn) :
    truncateX E gs k s ∈ ((2*k) • E.theta KB).sects :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_of_tower_mem _ (coeff E k s p) (head_mem E gs k p)

lemma head_mul (p : Pole (4*k)) (hp : k ≤ xp p) :
    L.head E gs k p * divisor E gs k = E.mono KB p := by
  have hn : scale E gs k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (gs.normScale_pos .E).ne')
  rw [L.head, if_pos hp, divisor, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hn, one_smul, Curve.mono]
  let x := E.sx KB
  have e : x ^ (xp p-k) * x ^ k = x ^ xp p := by
    rw [← pow_add, Nat.sub_add_cancel hp]
  change x ^ (xp p-k) * _ * _ * x ^ k = x ^ xp p * _ * _
  rw [mul_right_comm _ _ (x ^ k), mul_right_comm _ _ (x ^ k), e]

lemma head_apply (p : Pole (4*k)) {R : LR KB} (x : E.X KB R) (h : x.z ^ k = 0) :
    E.mono KB p x = L.head E gs k p x * divisor E gs k x := by
  by_cases hp : k ≤ xp p
  · rw [← Fn.mul_apply, head_mul E gs k p hp]
  have hdeg : k ≤ 4*k-p.val := by
    have := xp_yp p.ne_one
    have := yp_le p.val
    omega
  rw [Curve.mono_apply, pow_eq_zero_of_le hdeg h, mul_zero,
    L.head, if_neg hp, Fn.zero_apply, zero_mul]

lemma trunc_apply (s : (E.X KB).Fn) (hs : s ∈ ((4*k) • E.theta KB).sects)
    {R : LR KB} (x : E.X KB R) (h : x.z ^ k = 0) :
    s x = truncateX E gs k s x * divisor E gs k x := by
  have e : s = ∑ p, coeff E k s p • E.mono KB p := by
    simp only [coeff, dif_pos hs]
    exact (E.mono_expansion KB hs).choose_spec
  calc
    s x = (∑ p, coeff E k s p • E.mono KB p) x := congrArg (Fn.eval x) e
    _ = _ := by
      rw [truncateX, Fn.sum_apply, Fn.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fn.smul_apply, Fn.smul_apply, head_apply E gs k p x h, smul_mul_assoc]

lemma line_diag (i n : ℕ) :
    E.width kbI color (n • HMat.diagId {i}) = n • E.axisLine KB color i := by
  rw [E.width_nsmul kbI (HMat.Standard.diagId (g := True) (c := color) {i}),
    E.width_diagId_singleton]

lemma axis_line (i : ℕ) (hi : color i = .E) :
    E.axisLine KB color i = (E.theta KB).pull (Ec.projE E i) := by
  have aux (b : Color) (e : color i = b) :
      E.axisLine KB color i =
        ((b.curve E).theta KB).pull (E.axisAt KB b color i) := by
    subst b
    rw [E.axisAt_self] <;> rfl
  exact aux .E hi

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
end

