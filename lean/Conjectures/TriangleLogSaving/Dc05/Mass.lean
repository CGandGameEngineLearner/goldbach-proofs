import Conjectures.TriangleLogSaving.Dc05.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

def val (N : ℕ) (e : ℕ × ℕ) := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
def wt (N : ℕ) (S : Finset (ℕ × ℕ)) := ∑ e ∈ S, val N e

variable {Z N D : ℕ} {X V d δ : ℝ}

private theorem wt_eq (Z N : ℕ) (U V u v : ℝ) :
    wt N (pair Z N U V u v) = ∑ p ∈ box Z U u, log p * amount Z N p V v := by
  rw [wt,pair,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [amount,sum_filter,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [val,mul_ite,mul_zero]

def Kind (Z : ℕ) : Prop := ∀ U u : ℝ, 100 ≤ U → (Z:ℝ) ≤ U^4 → U ≤ u → u ≤ 2*U → u ≤ Z →
    |(∑ p ∈ box Z U u, log p) - (u-U)| ≤ U/(log Z)^12

private theorem est {s L U V : ℝ} {W A m : ℝ}
    (hs : 1 ≤ s) (hl : 100 ≤ L) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hw : |W-A| ≤ L * (U*V/L^12)) (ha : |A-m| ≤ U/L^12 * (s * V)) :
    |W-m| * L^11 ≤ 2*s*(U*V) := by
  have hp : 0 < L := by linarith
  have h : |W-m| ≤ L*(U*V/L^12)+U/L^12*(s*V) :=
    (abs_sub_le W A m).trans (add_le_add hw ha)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L^11)).trans ?_
  field_simp
  have he : L+s ≤ L*s*2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hu hv)]

theorem mass (hn : Nice Z N) (hk : Kind Z) (gs : 1 ≤ sg N) (gz : 100 ≤ log Z)
    (U V u v : ℝ) (hU : 100 ≤ U) (hV : 0 < V)
    (h1 : (Z:ℝ) ≤ U^4) (h2 : (Z:ℝ) ≤ V^4) (h3 : U ≤ u) (h4 : u ≤ 2*U)
    (h5 : V ≤ v) (h6 : v ≤ 2*V) (h7 : (Z:ℝ)/8 ≤ U*V) (h8 : u*v ≤ 2*(Z:ℝ)/3)
    (h9 : u ≤ Z) :
    |wt N (pair Z N U V u v) - sg N * ((u-U)*(v-V))| * (log Z)^11 ≤ 2*sg N*(U*V) := by
  have hh := hn U V u v (by linarith) hV h1 h2 h3 h4 h5 h6 h7 h8
  have ha := hk U u hU h1 h3 h4 h9
  have hs : 0 ≤ sg N := by linarith
  have hl : 0 ≤ log Z := by linarith
  have hv : 0 ≤ v-V := by linarith
  rw [wt_eq]
  apply est (A := (∑ p ∈ box Z U u, log p) * (sg N * (v-V))) gs gz (by linarith) hV.le
  · rw [sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hl)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hu := (mem_filter.mp hp).2.2.1
    have hd : 1 ≤ (p:ℝ) := by linarith
    rw [← mul_sub,abs_mul,abs_of_nonneg (log_nonneg hd)]
    exact mul_le_mul_of_nonneg_right
      (log_le_log (by linarith) (by linarith [(mem_filter.mp hp).2.2.2])) (abs_nonneg _)
  · rw [mul_left_comm (sg N),← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg hs hv)]
    exact mul_le_mul ha (mul_le_mul_of_nonneg_left (by linarith) hs) (by positivity)
      ((abs_nonneg _).trans ha)

end Wdg
