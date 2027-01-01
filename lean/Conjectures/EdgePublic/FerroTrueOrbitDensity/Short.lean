import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale

noncomputable section
namespace FTOD
open Finset Filter
open scoped Classical Topology

namespace ShortCycle
variable {A : Type} [Fintype A] [DecidableEq A]

def sign (σ : Equiv.Perm A) (k : ℕ) (u : A → Bool) (x : A) : ℝ :=
  if Alive σ x k then 0 else spinValue (u x)

def colors (σ : Equiv.Perm A) := univ.filter (fun u : A → Bool => u ∘ σ = u)

theorem colors_card (σ : Equiv.Perm A) : ((colors σ).card:ℝ) = weight 0 σ := by
  rw [weight_color]
  simp only [zero_mul,Real.exp_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem off_diag (σ : Equiv.Perm A) (k : ℕ) {x y : A}
    (he : FSM.orb σ y ≠ FSM.orb σ x) :
    ∑ u ∈ colors σ, sign σ k u x * sign σ k u y = 0 := by
  let F := fun u => sign σ k u x * sign σ k u y
  let f := SwapField.flip σ x
  have hf (u) (hu : u ∈ colors σ) : f u ∈ colors σ :=
    mem_filter.mpr ⟨mem_univ _,SwapField.flip_inv σ (mem_filter.mp hu).2 _⟩
  have hinv : (∑ u ∈ colors σ, F (f u)) = ∑ u ∈ colors σ, F u :=
    sum_nbij' f f hf hf (fun u _ => SwapField.flip_twice σ x u)
      (fun u _ => SwapField.flip_twice σ x u) (fun _ _ => rfl)
  have hneg (u) : F (f u) = -F u := by
    simp only [F,f,sign,SwapField.flip,ite_true,ite_eq_right he,spinValue_not]
    split_ifs <;> ring
  simp only [hneg,sum_neg_distrib] at hinv
  change ∑ u ∈ colors σ, F u = 0
  linarith only [hinv]

theorem pair_bound (σ : Equiv.Perm A) (k : ℕ) (x y : A) :
    (∑ u ∈ colors σ, sign σ k u x * sign σ k u y) ≤
      if y ∈ (range k).image (fun i => (σ^i) x) then weight 0 σ / 4 else 0 := by
  have h0 : 0 ≤ (if y ∈ (range k).image (fun i => (σ^i) x)
      then weight 0 σ / 4 else 0) := by
    have := weight_pos 0 σ
    split <;> positivity
  by_cases hx : Alive σ x k
  · simp only [sign,ite_eq_left hx,zero_mul,sum_const_zero]
    exact h0
  by_cases he : FSM.orb σ y = FSM.orb σ x
  · have hk : Function.minimalPeriod σ x ≤ k := by
      unfold Alive at hx
      push Not at hx
      obtain ⟨j,hj,hjk,hje⟩ := hx
      rw [Equiv.Perm.coe_pow] at hje
      exact (Function.IsPeriodicPt.minimalPeriod_le hj hje).trans hjk
    have hy : y ∈ (range k).image (fun i => (σ^i) x) := by
      obtain ⟨i,hi⟩ := (FSM.orbEq _ _ _).mp he.symm
      refine mem_image.mpr ⟨i % Function.minimalPeriod σ x,
        mem_range.mpr ((Nat.mod_lt _ (per_pos σ x)).trans_le hk), ?_⟩
      rw [Equiv.Perm.coe_pow,Function.iterate_mod_minimalPeriod_eq,hi]
    rw [ite_eq_left hy,← colors_card]
    calc
      _ ≤ ∑ _ ∈ colors σ, (1:ℝ)/4 := by
        refine sum_le_sum fun u hu => ?_
        have hu' := SwapField.agree σ (mem_filter.mp hu).2 he
        unfold sign
        rw [ite_eq_right hx,hu']
        split
        · norm_num
        · exact (spinValue_sq _).le
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  · rw [off_diag σ k he]
    exact h0

theorem row_bound (σ : Equiv.Perm A) (k : ℕ) (B : Finset A) (x : A) :
    (∑ y ∈ B, ∑ u ∈ colors σ, sign σ k u x * sign σ k u y) ≤
      (k:ℝ) * (weight 0 σ / 4) := by
  let T := (range k).image (fun i => (σ^i) x)
  refine (sum_le_sum fun y _ => pair_bound σ k x y).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (div_nonneg (weight_pos 0 σ).le (by norm_num))
  have hs : (B.filter (· ∈ T)) ⊆ T := fun _ h => (mem_filter.mp h).2
  exact (card_le_card hs).trans (card_image_le.trans (card_range k).le)

theorem sq_sum (σ : Equiv.Perm A) (k : ℕ) (B : Finset A) :
    (∑ u ∈ colors σ, (∑ x ∈ B, sign σ k u x)^2) ≤
      (B.card:ℝ) * ((k:ℝ) * (weight 0 σ / 4)) := by
  simp only [pow_two,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ B, (k:ℝ) * (weight 0 σ / 4) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact row_bound σ k B x
    _ = _ := by rw [sum_const,nsmul_eq_mul]
end ShortCycle

variable {l : ℕ} {β : ℝ}

theorem shortSpin_bound (B : Finset (X l)) (k : ℕ) (hb : 0 < β) :
    (∑ w, law l β w * shortSpin B k w ^ 2) ≤ (k:ℝ) / (4 * (B.card:ℝ)) := by
  rcases B.eq_empty_or_nonempty with e | hB
  · simp [e,shortSpin]
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  rw [sum_law,div_le_iff₀ (part_zero l hb),part,total,
    ← FSM.tot_mul]
  refine FSM.tot_mono _ (by positivity) fun σ => ?_
  rw [← sum_filter]
  change (∑ u ∈ ShortCycle.colors σ,
    ((∑ x ∈ B, ShortCycle.sign σ k u x) / (B.card:ℝ))^2) ≤ _
  simp only [div_pow,← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (ShortCycle.sq_sum σ k B) (sq_nonneg _)).trans_eq ?_
  field_simp

namespace Scale
variable (s : Scale)

theorem size_grows : Tendsto s.size atTop atTop := by
  refine tendsto_atTop_mono (f:=fun j => (s.r j : ℝ)) ?_
    (tendsto_natCast_atTop_atTop.comp s.grows)
  intro j
  rw [s.vol]
  exact Nat.cast_le.mpr ((Nat.le_add_right _ 3).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))

theorem short (hb : 0 < β) (k : ℕ) : s.Short β k := by
  have ht : Tendsto (fun j => (k:ℝ) / (4 * s.size j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (s.size_grows.const_mul_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => sum_nonneg fun w _ => mul_nonneg (law_nn hb w) (sq_nonneg _))
    (fun j => shortSpin_bound (s.block j) k hb)

end Scale
end FTOD
