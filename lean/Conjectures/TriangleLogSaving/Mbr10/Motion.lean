import Conjectures.TriangleLogSaving.Mbr10.Polar

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical
noncomputable section
namespace MBR

open Clusters

def target (K : ℕ) := (K:ℝ)^3 * log (ht K)^2

theorem target_eq (K : ℕ) : target K = Kernel.scale K * ht K := by
  rw [target,Kernel.scale,ht]
  ring

theorem target_pos {K : ℕ} (hK : 2 ≤ K) : 0 < target K := by
  rw [target_eq]
  exact mul_pos (Kernel.scale_pos hK) (ht_pos (by omega))

theorem few_obs {B c : ℝ} (hb : 0 < B) (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, num B*ht K ≤ n →
      2*(Fintype.card (Axis K):ℝ) < c * Fintype.card (Channels n) := by
  have hp := num_pos hb
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/(c*num B)))] with K hk h
  intro n hn
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hc hp)).mp h) hk'
  rw [channel_card]
  unfold ht at hn
  linarith [axis_size K,mul_le_mul_of_nonneg_left hn hc.le]

variable {ι : Type} [DecidableEq ι] {K n : ℕ} {a B c ε : ℝ}
  {U D : Finset ι} {z : ι → ℝ} {x : ι → Act → ℝ}

theorem motion (ha : 0 < a) (ha' : a ≤ 1/1000) (hb : 0 < B) (hε : 0 < ε)
    (hK : 2 ≤ K) (ht' : 2 ≤ ht K) (h : Shield.Property (Kernel.gain a B) (Kernel.op B) c ε)
    (g : Groups (ht K) B (Kernel.width a) z D n) (hu : D ⊆ U)
    (hx : Kernel.Aligned (ht K) a z x D) (hc : Controlled K B U x)
    (hn : 2*(Fintype.card (Axis K):ℝ) < c * Fintype.card (Channels n)) (b : Bool) :
    ∃ v : Channels n → ℝ, (∀ i, |v i| ≤ 2) ∧ total U (costs K x) (vary g.rows b v) = 0 ∧
      ε*num B*target K ≤ |value U (Kernel.matrix (ht K) x) (vary g.rows b v)| := by
  let A := Kernel.matrix (ht K) x
  let M := blockMatrix A b g.rows (Kernel.scale K)
  let W (p : Channels n) := total U (costs K x) (basisShift g.rows b p)
  obtain ⟨v,hv,hw,he⟩ := Shield.direction h M W
    (Kernel.symmetric hK g hu x b) (Kernel.operator hK hb g hu hc b)
    (Kernel.frobenius ha ha' hK ht' hx g b) hn
  refine ⟨v,hv,(vary_total _ _ _).trans hw,?_⟩
  have hs := Kernel.scale_pos hK
  have hsub (j : Fin n) := (g.sub j).trans hu
  rw [value,vary_pair hsub b _ v v hs.ne',abs_mul,abs_of_pos hs,target_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hs.le)
  rw [channel_card]
  have hh := mul_le_mul_of_nonneg_left g.count (mul_pos hε hs).le
  linarith [mul_nonneg (mul_pos hε hs).le (Nat.cast_nonneg (α:=ℝ) n)]

theorem feasible_shift {p : Plan ι} {b : Bool} {ρ : ℝ} (g : Groups (ht K) B (Kernel.width a) z D n)
    (hp : Feasible K U z x p) (ha : Active D b ρ p)
    {v : Channels n → ℝ} (hv : ∀ i, |v i| ≤ 2)
    (he : total U (costs K x) (vary g.rows b v) = 0)
    {t : ℝ} (ht : |t| ≤ ρ/4) : Feasible K U z x (p + t • vary g.rows b v) := by
  refine ⟨vary_valid g hp.1 ha v hv ht,?_⟩
  rw [total_add,total_smul,he,smul_zero,add_zero,hp.2]

omit [DecidableEq ι] in
theorem one_side {A : Form ι} (hs : Symm A) (U : Finset ι) (p v : Plan ι) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : ℝ, |u| ≤ t ∧
      t^2 * |value U A v| ≤ |value U A (p+u • v) - value U A p| := by
  let F (r : ℝ) := value U A (p+r • v) - value U A p
  have he : F t + F (-t) = 2*(t^2*value U A v) := by
    unfold F
    rw [value_shift U hs,value_shift U hs]
    ring
  have ha := abs_add_le (F t) (F (-t))
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (sq_nonneg _)] at ha
  rcases le_total |F t| |F (-t)| with h|h
  · exact ⟨-t,by rw [abs_neg,abs_of_nonneg ht],show t^2 * |value U A v| ≤ |F (-t)| by linarith⟩
  · exact ⟨t,(abs_of_nonneg ht).le,show t^2 * |value U A v| ≤ |F t| by linarith⟩

theorem wide_values (ha : 0 < a) (ha' : a ≤ 1/1000) (hb : 0 < B) (hε : 0 < ε)
    (hK : 2 ≤ K) (ht' : 2 ≤ ht K) (h : Shield.Property (Kernel.gain a B) (Kernel.op B) c ε)
    (g : Groups (ht K) B (Kernel.width a) z D n) (hu : D ⊆ U)
    (hx : Kernel.Aligned (ht K) a z x D) (hc : Controlled K B U x)
    (hn : 2*(Fintype.card (Axis K):ℝ) < c * Fintype.card (Channels n))
    {p : Plan ι} {b : Bool} (hp : Feasible K U z x p) (hg : Active D b (allowance B/8) p) :
    ∃ q, Feasible K U z x q ∧ (allowance B/8/4)^2 * (ε*num B) * target K ≤
      |value U (Kernel.matrix (ht K) x) q - value U (Kernel.matrix (ht K) x) p| := by
  obtain ⟨v,hv,he,hl⟩ := motion ha ha' hb hε hK ht' h g hu hx hc hn b
  have := allowance_pos hb
  obtain ⟨t,ht,hm⟩ := one_side (kernel_symm (ht K) x) U p (vary g.rows b v)
    (by positivity : 0 ≤ allowance B/8/4)
  refine ⟨_,feasible_shift g hp hg hv he ht,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans hm

end MBR
end
