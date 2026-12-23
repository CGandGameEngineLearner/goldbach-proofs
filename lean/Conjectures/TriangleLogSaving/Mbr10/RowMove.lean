import Conjectures.TriangleLogSaving.Mbr10.Transfer

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace MBR

def moveRow (b : Bool) (x y : ℝ) (o : Act) :=
  x * (pure (some (b,true)) o - pure none o) + y * (pure (some (b,false)) o - pure none o)

theorem moveRow_sq (b : Bool) (x y : ℝ) :
    ∑ o, moveRow b x y o ^ 2 ≤ 3 * (x^2+y^2) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  cases b <;> simp [moveRow,pure] <;> nlinarith [sq_nonneg (x-y)]

theorem moveRow_sum (b : Bool) (x y : ℝ) : ∑ o, moveRow b x y o = 0 := by
  simp only [moveRow,←mul_sum,sum_add_distrib,sum_sub_distrib,(pure_law _).2]
  ring

theorem row_law {p : Act → ℝ} (hp : Law p) {b : Bool} {ρ : ℝ} (hc : ρ ≤ p none)
    (hb : ∀ j, ρ ≤ p (some (b,j))) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (a : ℝ) (ha : |a| ≤ ρ/4) : Law (fun o => p o + a*moveRow b x y o) := by
  constructor
  · intro o
    have hr : 0 ≤ ρ := by linarith [abs_nonneg a]
    have hh (t : ℝ) (ht : |t| ≤ 2) : |a*t| ≤ ρ/2 := by
      rw [abs_mul]
      linarith [mul_le_mul ha ht (abs_nonneg _) (by positivity)]
    have h1 := abs_le.mp (hh x hx)
    have h2 := abs_le.mp (hh y hy)
    rcases o with _|⟨c,j⟩
    · simp [moveRow,pure]
      linarith [h1.2,h2.2]
    by_cases h : c = b
    · subst c
      cases j <;> simp [moveRow,pure] <;> linarith [h1.1,h2.1,hb true,hb false]
    · simpa [moveRow,pure,h] using hp.1 (some (c,j))
  · rw [sum_add_distrib,←mul_sum,moveRow_sum,hp.2,mul_zero,add_zero]

variable {ι : Type} [DecidableEq ι] {n : ℕ} {T B δ : ℝ}
  {z : ι → ℝ} {D U : Finset ι}

open Clusters

theorem vary_in (g : Groups T B δ z D n) (u : Channels n → ℝ) (b : Bool)
    {i : ι} {j : Fin n} (hi : i ∈ g.rows j) (o : Act) :
    vary g.rows b u i o = moveRow b (u (j,true)) (u (j,false)) o := by
  rw [vary,Fintype.sum_prod_type,Finset.sum_apply,Finset.sum_apply]
  rw [sum_eq_single j]
  · simp only [Fintype.sum_bool,Pi.add_apply,Pi.smul_apply,smul_eq_mul,basisShift,
      transfer_mem hi,moveRow]
  · intro k _ hk
    have hn : i ∉ g.rows k := fun h => hk (g.unique k j i h hi)
    simp [basisShift,transfer_off hn]
  · simp

theorem vary_out (rows : Fin n → Finset ι) (u : Channels n → ℝ) (b : Bool)
    {i : ι} (hi : ∀ j, i ∉ rows j) (o : Act) : vary rows b u i o = 0 := by
  rw [vary,Finset.sum_apply,Finset.sum_apply]
  exact sum_eq_zero fun p _ => by simp [basisShift,transfer_off (hi p.1)]

theorem vary_valid (g : Groups T B δ z D n) {p : Plan ι} {ρ : ℝ} {b : Bool}
    (h : Valid U p) (ha : Active D b ρ p) (u : Channels n → ℝ) (hu : ∀ k, |u k| ≤ 2)
    {a : ℝ} (har : |a| ≤ ρ/4) : Valid U (p + a • vary g.rows b u) := by
  intro i hi
  by_cases hv : ∃ j, i ∈ g.rows j
  · obtain ⟨j,hj⟩ := hv
    have hh := ha i (g.sub j hj)
    have he : (p+a • vary g.rows b u) i = fun o =>
        p i o + a*moveRow b (u (j,true)) (u (j,false)) o := by
      funext o
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vary_in g u b hj]
    rw [he]
    exact row_law (h i hi) hh.1 hh.2 (hu _) (hu _) a har
  · push Not at hv
    have he : (p+a • vary g.rows b u) i = p i := by
      funext o
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vary_out _ _ _ hv,mul_zero,add_zero]
    rw [he]
    exact h i hi

theorem vary_cost (g : Groups T B δ z D n) (hu : D ⊆ U) (b : Bool) (u : Channels n → ℝ) :
    wtSq U (vary g.rows b u) ≤ 3*(B*log T)*sumSq u := by
  let w (j : Fin n) (i : ι) :=
    if i ∈ g.rows j then 3 * (u (j,true)^2 + u (j,false)^2) else 0
  have h (i : ι) : ∑ o, vary g.rows b u i o ^ 2 ≤ ∑ j, w j i := by
    by_cases hq : ∃ j, i ∈ g.rows j
    · obtain ⟨j,hj⟩ := hq
      have hwn (k : Fin n) (_ : k ∈ univ) : 0 ≤ w k i := by
        unfold w; split <;> positivity
      refine le_trans ?_ (single_le_sum hwn (mem_univ j))
      simp only [w,ite_eq_left hj,vary_in g u b hj]
      exact moveRow_sq _ _ _
    · push Not at hq
      simp [vary_out _ _ _ hq,w,hq]
  apply (sum_le_sum (s:=U) fun i _ => h i).trans
  rw [sum_comm,sumSq,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro j _
  have hsub := (g.sub j).trans hu
  unfold w
  rw [←sum_filter,show U.filter (fun i => i ∈ g.rows j) = g.rows j by
    ext; simp; exact fun hi => hsub hi,sum_const,nsmul_eq_mul,Fintype.sum_bool]
  linarith [mul_le_mul_of_nonneg_right (g.cap j)
    (show 0 ≤ u (j,true)^2 + u (j,false)^2 by positivity)]

end MBR
end
