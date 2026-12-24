import Conjectures.ArxivProblems.BalancedDenseHalf.AllFlags
import Conjectures.ArxivProblems.BalancedDenseHalf.Clique

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Flag
variable {m : ℕ}

def draw (X : Profile n) (F : (Fin m → Fin n) → ℝ) :=
  ∑ v : Fin m → Fin n, (∏ i, X (v i)) * F v

theorem draw_succ (X : Profile n) (F : (Fin (m+1) → Fin n) → ℝ) :
    draw X F = wt X (fun i => draw X (fun v : Fin m → Fin n =>
      F (Fin.cons (α := fun _ => Fin n) i v))) := by
  unfold draw
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)),Fintype.sum_prod_type]
  unfold wt
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem draw_zero (X : Profile n) (F : (Fin 0 → Fin n) → ℝ) :
    draw X F = F Fin.elim0 := by
  unfold draw
  rw [Fintype.sum_unique]
  have h : (default : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim _ _
  simp [h]

theorem draw_six (X : Profile n) (F : (Index → Fin n) → ℝ) :
    draw X F = wt X fun i => wt X fun j => wt X fun k => wt X fun l =>
      wt X fun y => wt X fun z => F ![i,j,k,l,y,z] := by
  simp only [Index,draw_succ,draw_zero]
  rfl

theorem draw_perm (X : Profile n) (F : (Fin m → Fin n) → ℝ) (σ : Equiv.Perm (Fin m)) :
    draw X (fun v => F (v ∘ σ)) = draw X F := by
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin n)))
  intro v
  change (∏ i, X (v i)) * F (v ∘ σ) = (∏ i, X (v (σ i))) * F (v ∘ σ)
  exact congrArg (fun z => z * F (v ∘ σ)) (Equiv.prod_comp σ (fun i => X (v i))).symm

theorem draw_sum (X : Profile n) (F H : (Fin m → Fin n) → ℝ) :
    draw X (fun v => F v+H v) = draw X F + draw X H := by
  simp only [draw,mul_add,Finset.sum_add_distrib]

theorem draw_diff (X : Profile n) (F H : (Fin m → Fin n) → ℝ) :
    draw X (fun v => F v-H v) = draw X F - draw X H := by
  simp only [draw,mul_sub,Finset.sum_sub_distrib]

theorem draw_factor (X : Profile n) (a : ℝ) (F : (Fin m → Fin n) → ℝ) :
    draw X (fun v => a*F v) = a*draw X F := by
  simp only [draw,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def sample (G : SimpleGraph (Fin n)) (v : Index → Fin n) : Net :=
  fun i j => decide (G.Adj (v i) (v j))

theorem sample_gain (ht : Tri G X) {v : Index → Fin n} (hv : ∀ i, 0 < X (v i)) :
    0 ≤ gain (sample G v) := by
  apply gain_nonneg
  · intro i j
    simp only [sample,G.adj_comm (v i) (v j)]
  intro i j k
  simp only [sample,decide_eq_true_eq]
  intro hij hjk hik
  exact (ht.neighbor (hv i)).free
    (show 0 < nb G X (v i) (v j) by simp [nb,hij,hv])
    (show 0 < nb G X (v i) (v k) by simp [nb,hik,hv]) hjk

theorem all_draws (hx : 0 ≤ X) (ht : Tri G X) :
    0 ≤ draw X (fun v => (gain (sample G v) : ℝ)) := by
  refine Finset.sum_nonneg fun v _ => ?_
  by_cases h : ∀ i, 0 < X (v i)
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hx _) (by change 0 ≤ (gain (sample G v) : ℝ); exact_mod_cast sample_gain ht h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hh : (∏ j, X (v j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (hi.antisymm (hx _))
  rw [hh,zero_mul]

theorem factor_perm (X : Profile n) (G : SimpleGraph (Fin n)) :
    draw X (fun v => (gain (sample G v) : ℝ)) =
      (Fintype.card (Equiv.Perm Index) : ℝ)*draw X (fun v => (value (sample G v) : ℝ)) := by
  simp only [gain_eq,Int.cast_sum]
  unfold draw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (σ : Equiv.Perm Index) :
      (∑ v : Index → Fin n, (∏ i, X (v i)) * (value (act (sample G v) σ) : ℝ)) =
        draw X (fun v => (value (sample G v) : ℝ)) :=
    draw_perm X (fun v => (value (sample G v) : ℝ)) σ
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [draw,Finset.mul_sum]

theorem value_average (hx : 0 ≤ X) (ht : Tri G X) :
    0 ≤ draw X (fun v => (value (sample G v) : ℝ)) := by
  have hh := all_draws hx ht
  rw [factor_perm] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

end Flag
end

end BDH
