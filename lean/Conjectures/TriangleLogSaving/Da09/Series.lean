import Conjectures.TriangleLogSaving.Da09.Cap
import Conjectures.TriangleLogSaving.Da09.Tone

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

variable {Y N K D H : ℕ} {h : ℝ} {P : ℕ → ℝ}

private theorem numer {L h s u Y : ℝ} (H : ℕ) (hL : 100 ≤ L)
    (hs : 1 ≤ s) (hh : 0 < h) (hy : 0 ≤ Y) (hu : u ≤ 3*L)
    (hk : 24*L^2 ≤ h^2*L^H) :
    u * (2*L*(Y/L^H)) ≤ s*h^2*Y/4 := by
  have h0 : 0 < L := by linarith
  have hx : u * (2*L) * 4 ≤ s*h^2*L^H := by
    have hz := mul_le_mul_of_nonneg_left hs (show 0 ≤ h^2*L^H by positivity)
    nlinarith
  rw [← mul_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)).mpr
  linarith only [mul_le_mul_of_nonneg_right hx hy]

theorem funds (g : Chain Y N K D h P) (hn : Fit Y N H) (hl : 100 ≤ log Y)
    (hk : (K:ℝ) ≤ log Y) (ha : 24*(log Y)^2 ≤ h^2*(log Y)^H)
    (h0 : h/2 ≤ freq Y h (P 0) Set.univ)
    (k : ℕ) (hb : (k:ℝ)*128*(log Y)^3 ≤ sg N*h^2*Y)
    (U : ℕ → Set ℕ) (hs : U 0 = Set.univ) (ht : U (2*K+1) = ∅) :
    k ≤ ∑ i ∈ range (2*K+1),
      ((net Y N h P i).filter (fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1))).card := by
  let f := fun i => sg N*h*Y*freq Y h (P i) (U i)
  let b := fun i => cost Y N h (P i) (P (i+1)) (U i) (U (i+1))
  have hu : (∑ i ∈ range (2*K+1), (f i - f (i+1))) ≤
      ∑ i ∈ range (2*K+1), ((b i:ℝ)*(32*(log Y)^3)+2*log Y*(Y/(log Y)^H)) := by
    exact sum_le_sum fun i hi => billCut g hn hl i (Nat.le_of_lt_succ (mem_range.mp hi)) _ _
  have hf : f (2*K+1) = 0 := by simp [f,ht,freq]
  rw [sum_range_sub',hf,sub_zero,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hu
  have hT := (tone N (by have := g.big; have := g.nearN; omega)).1
  have hu' : ((2*K+1:ℕ):ℝ) ≤ 3*log Y := by push_cast;linarith
  have hnum := numer H hl hT g.pos (Nat.cast_nonneg Y) hu' ha
  have hsize : sg N*h*Y*(h/2) ≤ f 0 := by
    unfold f
    rw [hs]
    exact mul_le_mul_of_nonneg_left h0
      (mul_nonneg (mul_nonneg (by linarith) g.pos.le) (Nat.cast_nonneg _))
  change k ≤ ∑ i ∈ range (2*K+1), b i
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  apply le_of_mul_le_mul_right _ (show 0 < (log Y)^3 by exact pow_pos (by linarith) _)
  linarith only [hu,hnum,hb,hsize]

end Lad
