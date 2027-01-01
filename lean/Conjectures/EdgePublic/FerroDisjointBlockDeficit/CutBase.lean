import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Window

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

def Concentrates (β : ℝ) (k : ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : ℕ) (d : ℝ), 0 < d ∧ ∀ r ≥ R, ∀ a : ℝ, 0 < a → a < d →
    ∀ N : ℕ, ∃ l ≥ N, r+3 ∣ l+3 ∧
      ∑ σ, law l β a k σ * (weight 0 σ * |cnt (boxSites r l) k σ / (V r : ℝ) - p|) ≤ ε

theorem cnt_nonneg (B : Finset (X l)) (k : ℕ) (σ : Perm (X l)) :
    0 ≤ cnt B k σ :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem cnt_le (B : Finset (X l)) (k : ℕ) (σ : Perm (X l)) :
    cnt B k σ ≤ B.card := by
  rw [cnt, sum_boole]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem cnt_slide (B : Finset (X l)) (k : ℕ) (σ : Perm (X l)) (x : X l) :
    cnt (Axis.slide B x) k (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹) = cnt B k σ := by
  simp only [cnt, Axis.slide, sum_map, coe_toEmbedding, alive_shift]

theorem cnt_shift (k : ℕ) (σ : Perm (X l)) (x : X l) :
    cnt univ k (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹) = cnt univ k σ := by
  have he : Axis.slide univ x = univ := by simp [Axis.slide]
  simpa only [he] using cnt_slide univ k σ x

theorem bias_pos (a : ℝ) (k : ℕ) (σ : Perm (X l)) : 0 < bias a k σ :=
  Real.exp_pos _

theorem base_pos (l : ℕ) (hb : 0 < β) (a : ℝ) (k : ℕ) :
    0 < base l β a k := by
  unfold base total
  refine lt_of_lt_of_le ?_ ((FSM.tot_summable (tau l) (β/2) (marked univ (-a) k)).le_tsum 0
    (fun n _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => marked_nonneg _ _ _ _)))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  exact sum_pos (fun p _ => mul_pos (weight_pos 0 _) (Real.exp_pos _)) univ_nonempty

theorem law_nonneg (l : ℕ) (hb : 0 < β) (a : ℝ) (k : ℕ) (σ : Perm (X l)) :
    0 ≤ law l β a k σ :=
  div_nonneg (mul_nonneg (FSM.ww_nonneg _ (by positivity) _) (bias_pos _ _ _).le)
    (base_pos l hb a k).le

theorem law_total (β a : ℝ) (k : ℕ) (f : Perm (X l) → ℝ) :
    ∑ σ, law l β a k σ * f σ =
      total l β (fun σ => bias a k σ * f σ) / base l β a k := by
  rw [total, FSM.tot_eq, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold law
  ring

theorem law_sum (l : ℕ) (hb : 0 < β) (a : ℝ) (k : ℕ) :
    ∑ σ, law l β a k σ * weight 0 σ = 1 := by
  rw [law_total]
  have he : (fun σ : Perm (X l) => bias a k σ * weight 0 σ) = marked univ (-a) k :=
    funext fun _ => mul_comm _ _
  rw [he]
  exact div_self (base_pos l hb a k).ne'

theorem law_shift (β a : ℝ) (k : ℕ) (x : X l) (f : Perm (X l) → ℝ) :
    ∑ σ, law l β a k σ * f σ =
    ∑ σ, law l β a k σ * f (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹) := by
  rw [law_total, law_total β a k (fun σ => f (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹))]
  let ρ : Perm (X l) := Equiv.addRight x
  let s := ρ.prodCongr (Equiv.refl (Fin 3))
  have hs : ∀ e, tau l (s e) = ρ * tau l e * ρ⁻¹ := by
    intro e
    have ht : FSM.tip (s e) = ρ (FSM.tip e) := by
      funext i
      simp only [FSM.tip, s, ρ, prodCongr_apply, Prod.map, Equiv.coe_addRight, refl_apply, Pi.add_apply]
      ring
    unfold tau FSM.tau
    rw [ht, show (s e).1 = ρ e.1 from rfl, Equiv.swap_apply_apply]
  apply congrArg (fun y => y / base l β a k)
  exact (FSM.tot_conj (tau l) ρ s hs (β/2) (fun σ => bias a k σ * f σ)).trans
    (congrArg (total l β) (funext fun σ => by simp only [ρ, bias, cnt_shift]))

theorem wt_shift (l : ℕ) (σ : Perm (X l)) (x : X l) :
    weight 0 (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹) = weight 0 σ := by
  rw [weight_zero, weight_zero, FSM.f0_conj]

theorem law_slide (β a : ℝ) (k : ℕ) (x : X l) (B : Finset (X l)) (f : ℝ → ℝ) :
    ∑ σ, law l β a k σ * (weight 0 σ * f (cnt (Axis.slide B x) k σ)) =
      ∑ σ, law l β a k σ * (weight 0 σ * f (cnt B k σ)) := by
  rw [law_shift β a k x (fun σ => weight 0 σ * f (cnt (Axis.slide B x) k σ))]
  simp only [wt_shift,cnt_slide]

end FTOD.EndWindow
end
