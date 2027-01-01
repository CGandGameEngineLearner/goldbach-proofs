import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutBase

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

section Slot

variable {A : Type} [Fintype A]

def tally (v : A → ℝ) (k : ℕ) (σ : Perm A) :=
  ∑ z, if Alive σ z k then v z else 0

def charged (v : A → ℝ) (k : ℕ) (σ : Perm A) :=
  weight 0 σ * Real.exp (-tally v k σ)

theorem charged_nonneg (v : A → ℝ) (k : ℕ) (σ : Perm A) :
    0 ≤ charged v k σ := (mul_pos (weight_pos _ _) (Real.exp_pos _)).le

theorem tally_const (a : ℝ) (k : ℕ) (σ : Perm (X l)) :
    tally (fun _ => a) k σ = a * cnt univ k σ := by
  simp only [tally,cnt,mul_sum,mul_ite,mul_one,mul_zero]

theorem charged_const (l : ℕ) (a : ℝ) (k : ℕ) :
    charged (fun _ : X l => a) k = marked univ (-a) k := by
  funext σ
  rw [charged,tally_const,← neg_mul]
  rfl

theorem tally_swap [DecidableEq A] (v : A → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ z, |v z| ≤ M) (k : ℕ) (σ : Perm A) (x y : A) :
    tally v k σ - tally v k (σ * swap x y) ≤ 2 * M * k := by
  let U := swapZone σ x y k
  rw [tally,tally,← sum_sub_distrib]
  calc
    _ ≤ ∑ z : A, if z ∈ U then M else 0 := by
      refine sum_le_sum fun z _ => ?_
      by_cases hu : z ∈ U
      · rw [ite_eq_left hu]
        split <;> split <;> linarith only [hm, (abs_le.mp (hv z)).1, (abs_le.mp (hv z)).2]
      have he : Alive σ z k ↔ Alive (σ * swap x y) z k := by
        by_contra hn
        exact hu (swapZone_mem σ x y z k hn)
      rw [he, sub_self, ite_eq_right hu]
    _ = U.card * M := by simp
    _ ≤ 2 * M * k := by
      have hc : (U.card : ℝ) ≤ 2 * k := by exact_mod_cast swapZone_card σ x y k
      exact (mul_le_mul_of_nonneg_right hc hm).trans_eq (by ring)

theorem charged_swap [DecidableEq A] (v : A → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ z, |v z| ≤ M) (k : ℕ) (σ ρ : Perm A) (x y : A) :
    charged v k (σ * swap x y * ρ) ≤ price M k * charged v k (σ * ρ) := by
  rw [swap_right_push]
  let u := ρ⁻¹ x
  let w := ρ⁻¹ y
  have he : Real.exp (-tally v k (σ * ρ * swap u w)) ≤
      Real.exp (2 * M * k) * Real.exp (-tally v k (σ * ρ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [tally_swap v hm hv k (σ * ρ) u w])
  unfold charged price
  refine (mul_le_mul (weight_swap_le 0 _ _ _) he (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (weight_pos 0 _).le)).trans_eq ?_
  ring

theorem charged_split {B C : Type} [Fintype B] [Fintype C]
    (e : A ⊕ B ≃ C) (v : C → ℝ) (k : ℕ) (σ : Perm A) (ρ : Perm B) :
    charged v k (e.permCongr (Equiv.sumCongr σ ρ)) =
      charged (fun x : A => v (e (.inl x))) k σ *
      charged (fun y : B => v (e (.inr y))) k ρ := by
  unfold charged tally
  rw [weight_permCongr,weight_sumCongr,← e.sum_comp, Fintype.sum_sum_type]
  simp only [alive_permCongr,alive_sum_inl,alive_sum_inr,neg_add,Real.exp_add]
  ring

end Slot

def Zval (β : ℝ) (k : ℕ) (v : X l → ℝ) : ℝ :=
  total l β (charged v k) / part l β 0

def lap (l : ℕ) (β a : ℝ) (k : ℕ) := Zval β k (fun _ : X l => a)

theorem Zval_eq (β : ℝ) (k : ℕ) (v : X l → ℝ) :
    Zval β k v = av l β (fun σ => Real.exp (-tally v k σ)) := rfl

theorem lap_eq (l : ℕ) (β a : ℝ) (k : ℕ) :
    lap l β a k = base l β a k / part l β 0 := by
  rw [lap,Zval,charged_const]; rfl

theorem lap_av (l : ℕ) (β a : ℝ) (k : ℕ) :
    lap l β a k = av l β (bias a k) := by
  rw [lap_eq]; rfl

theorem lap_pos (l : ℕ) (hb : 0 < β) (a : ℝ) (k : ℕ) :
    0 < lap l β a k := by
  rw [lap_eq]
  exact div_pos (base_pos _ hb _ _) (part_zero _ hb)

theorem lap_zero (l : ℕ) (hb : 0 < β) (k : ℕ) : lap l β 0 k = 1 := by
  rw [lap_av]
  refine (congrArg (av l β) (show bias 0 k = fun _ => (1 : ℝ) from ?_)).trans (av_one l hb)
  funext σ
  simp [bias]

theorem Zval_shift (β : ℝ) (k : ℕ) (v : X l → ℝ) (x : X l) :
    Zval β k v = Zval β k (fun y => v (y+x)) := by
  rw [Zval_eq,Zval_eq,av_shift l β x]
  refine congrArg (av l β) (funext fun σ => ?_)
  unfold tally
  apply congrArg (fun t : ℝ => Real.exp (-t))
  symm
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => ?_)
  rw [alive_shift]
  rfl

end FTOD.EndWindow
end
