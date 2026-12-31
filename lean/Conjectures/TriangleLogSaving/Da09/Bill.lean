import Conjectures.TriangleLogSaving.Da09.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

def amt (Y N p : ℕ) (V v : ℝ) :=
  ∑ q ∈ (box Y V v).filter (fun q => (N-p*q).Prime), log q * log (N-p*q : ℕ)

def Fit (Y N H : ℕ) : Prop :=
  ∀ U V u v : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
    U ≤ u → u ≤ 2*U → V ≤ v → v ≤ 2*V → (Y:ℝ)/8 ≤ U*V → u*v ≤ 2*(Y:ℝ)/3 →
    (∑ p ∈ box Y U u, |amt Y N p V v - sg N * (v-V)|) ≤ U*V/log Y^H

def wt (N : ℕ) (e : ℕ × ℕ) := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
def freq (Y : ℕ) (h U : ℝ) (S : Set ℕ) := (∑ p ∈ (band Y h U).filter (· ∈ S), log p)/U
def src (Y N : ℕ) (h U V : ℝ) (S : Set ℕ) :=
  ∑ e ∈ (arcs Y N h U V).filter (fun e => e.1 ∈ S), wt N e
def cost (Y N : ℕ) (h U V : ℝ) (S T : Set ℕ) :=
  ((arcs Y N h U V).filter (fun e => e.1 ∈ S ∧ e.2 ∉ T)).card
variable {Y N K D H : ℕ} {h U V : ℝ} {P : ℕ → ℝ}

theorem src_eq (Y N : ℕ) (h U V : ℝ) (S : Set ℕ) :
    src Y N h U V S = ∑ p ∈ (band Y h U).filter (· ∈ S),
      log p * amt Y N p V ((1+h)*V) := by
  rw [src,arcs,filter_filter,sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [amt,sum_filter,mul_sum]
  by_cases hp : p ∈ S
  · simp only [hp,and_true,↓reduceIte,band,wt,mul_ite,mul_zero]
  · simp [hp]

theorem bill (g : Fit Y N H) (hl : 1 ≤ log Y) (S : Set ℕ)
    (hh : 0 < h) (ht : h ≤ 1/100) (hu : 100 ≤ U) (hv : 100 ≤ V)
    (hyu : (Y:ℝ) ≤ U^4) (hyv : (Y:ℝ) ≤ V^4) (h1 : (Y:ℝ)/8 ≤ U*V)
    (h2 : ((1+h)*U)*((1+h)*V) ≤ 2*(Y:ℝ)/3) :
    |src Y N h U V S - sg N * h * (U*V) * freq Y h U S| ≤ log Y * (U*V / log Y^H) := by
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hn := g U V _ _ hU hV hyu hyv (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) h1 h2
  rw [src_eq,freq,show sg N * h * (U*V) * ((∑ p ∈ (band Y h U).filter (· ∈ S), log p) / U) =
    (∑ p ∈ (band Y h U).filter (· ∈ S), log p) * (sg N * ((1+h)*V-V)) by field_simp;ring,
    sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by linarith))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (· ∈ S) (band Y h U)) (fun _ _ _ => mul_nonneg (by linarith) (abs_nonneg _)))
  intro p hp
  obtain ⟨hdy,htp⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hdp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nonneg hdp)]
  exact mul_le_mul_of_nonneg_right (log_le_log (by linarith) (Nat.cast_le.mpr htp)) (abs_nonneg _)

end Lad
