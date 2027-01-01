import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarUpper

noncomputable section
namespace FTOD.Press.Sample
open Finset
open scoped ComplexConjugate Classical

variable {Ω J : Type} [Fintype Ω] [Fintype J]

def prob (t : ℝ) (ι : J → Option Bool) := ∏ j, mass t (ι j)

theorem prob_nn {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ι : J → Option Bool) : 0 ≤ prob t ι := by
  refine prod_nonneg fun j _ => ?_
  unfold mass
  cases ι j
  · exact sub_nonneg.mpr ht'
  · exact half_pos ht |>.le

def put (X Y χ : Ω → J → ℝ) (u : Ω) (j : J) : Slot :=
  ⟨X u j,Y u j,χ u j⟩

def value (A : Slot) (t α : ℝ) (z : ℂ) (i : Option Bool) :=
  A.step α i z * (Real.exp (-t*α*A.sum) : ℂ)

def localPlus (t α x : ℝ) (A B : Slot) :=
  Slot.same t α A B x * Real.exp (-t*α*A.sum) * Real.exp (-t*α*B.sum)

def localMix (t α : ℝ) (z : ℂ) (A B : Slot) :=
  Slot.mixed t α A B z * (Real.exp (-t*α*A.sum) : ℂ) * (Real.exp (-t*α*B.sum) : ℂ)

theorem localPlus_eq (A B : Slot) (t α x : ℝ) :
    (∑ i, (mass t i:ℂ) * (value A t α x i * value B t α (-(x:ℂ)) i)) =
    (localPlus t α x A B : ℂ) := by
  rw [localPlus,Complex.ofReal_mul,Complex.ofReal_mul,← Slot.same_eq,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold value
  ring

theorem localMix_eq (A B : Slot) (t α : ℝ) (z : ℂ) :
    (∑ i, (mass t i:ℂ) * (value A t α z i * conj (value B t α z i))) =
    localMix t α z A B := by
  rw [localMix,← Slot.mixed_eq,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [value,value,map_mul,Complex.conj_ofReal]
  ring

theorem localMix_norm (A B : Slot) (t α : ℝ) (z : ℂ) :
    ‖localMix t α z A B‖ =
    ‖Slot.mixed t α A B z‖ * Real.exp (-t*α*A.sum) * Real.exp (-t*α*B.sum) := by
  simp only [localMix,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem paired (w : Ω → ℝ) (t : ℝ) (P Q : Ω → J → Option Bool → ℂ) :
    (∑ ι : J → Option Bool, (prob t ι : ℂ) *
      ((∑ u, (w u:ℂ) * ∏ j, P u j (ι j)) * (∑ v, (w v:ℂ) * ∏ j, Q v j (ι j)))) =
    ∑ u, ∑ v, ((w u:ℂ)*(w v:ℂ)) * ∏ j,
      ∑ i, (mass t i:ℂ) * (P u j i * Q v j i) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,eq_comm,sum_comm,eq_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine sum_congr rfl fun ι _ => ?_
  simp only [prob, Complex.ofReal_prod, prod_mul_distrib]
  ring

theorem pair_plus (w : Ω → ℝ) (X Y χ : Ω → J → ℝ) (t α x : ℝ) :
    (∑ ι, (prob t ι:ℂ) * (row w X Y χ t α ι x * row w X Y χ t α ι (-(x:ℂ)))) =
      ((∑ u, ∑ v, w u*w v * ∏ j, localPlus t α x
        (put X Y χ u j) (put X Y χ v j) : ℝ) : ℂ) := by
  have he := paired w t (fun u j => value (put X Y χ u j) t α x)
    (fun v j => value (put X Y χ v j) t α (-(x:ℂ)))
  simp only [localPlus_eq] at he
  push_cast
  exact he

theorem pair_mix (w : Ω → ℝ) (X Y χ : Ω → J → ℝ) (t α : ℝ) (z : ℂ) :
    ((∑ ι, prob t ι * ‖row w X Y χ t α ι z‖^2 : ℝ) : ℂ) =
      ∑ u, ∑ v, ((w u:ℂ)*(w v:ℂ)) * ∏ j, localMix t α z
        (put X Y χ u j) (put X Y χ v j) := by
  have he := paired w t (fun u j => value (put X Y χ u j) t α z)
    (fun v j i => conj (value (put X Y χ v j) t α z i))
  simp only [localMix_eq] at he
  refine Eq.trans ?_ he
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun ι _ => ?_
  rw [Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  have hrow : row w X Y χ t α ι z = ∑ u, (w u:ℂ) * ∏ j, value (put X Y χ u j) t α z (ι j) :=
    rfl
  rw [hrow,map_sum]
  simp only [map_mul,map_prod,Complex.conj_ofReal]

theorem pair_mix_bound (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (t α : ℝ) (z : ℂ) :
    (∑ ι, prob t ι * ‖row w X Y χ t α ι z‖^2) ≤
    ∑ u, ∑ v, w u*w v * ∏ j, ‖localMix t α z (put X Y χ u j) (put X Y χ v j)‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,pair_mix]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _),norm_prod]

theorem row_entire (w : Ω → ℝ) (X Y χ : Ω → J → ℝ) (t α : ℝ)
    (ι : J → Option Bool) (z : ℂ) :
    AnalyticAt ℂ (row w X Y χ t α ι) z := by
  have hstep (u : Ω) (j : J) :
      AnalyticAt ℂ (fun s => pulse α (ι j) s (X u j) (Y u j) (χ u j)) z := by
    cases ι j <;> simp only [pulse] <;> fun_prop
  unfold row
  exact Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun j _ => (hstep u j).fun_mul analyticAt_const)

end FTOD.Press.Sample
