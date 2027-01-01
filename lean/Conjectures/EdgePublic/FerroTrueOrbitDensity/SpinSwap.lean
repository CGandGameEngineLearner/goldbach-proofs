import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinBlock

noncomputable section
namespace FTOD
open Finset
open scoped Classical

variable {A : Type}

def spinField [Fintype A] (a : A → ℝ) (u : A → Bool) : ℝ := ∑ z, a z * spinValue (u z)

namespace SwapField

private theorem exp_pair {x y u v : ℝ} (he : x+y = u+v) (h : (u-x)*(v-x) ≤ 0) :
    Real.exp x + Real.exp y ≤ Real.exp u + Real.exp v := by
  have hp : (Real.exp u - Real.exp x) * (Real.exp v - Real.exp x) ≤ 0 := by
    simpa only [mul_nonpos_iff,sub_nonneg,sub_nonpos,Real.exp_le_exp] using h
  have hq : Real.exp u * Real.exp v = Real.exp x * Real.exp y := by
    rw [← Real.exp_add, ← Real.exp_add, he]
  apply le_of_mul_le_mul_left _ (Real.exp_pos x)
  linarith only [hp,hq]

variable (σ : Equiv.Perm A)

def flip (x : A) (u : A → Bool) : A → Bool :=
  fun z => if FSM.orb σ z = FSM.orb σ x then !(u z) else u z

theorem flip_twice (x : A) (u : A → Bool) : flip σ x (flip σ x u) = u := by
  funext z
  unfold flip
  split <;> simp

theorem flip_comm (x y : A) (u : A → Bool) :
    flip σ x (flip σ y u) = flip σ y (flip σ x u) := by
  funext z
  unfold flip
  split_ifs <;> rfl

theorem flip_inj (x : A) : Function.Injective (flip σ x) :=
  Function.LeftInverse.injective (show Function.LeftInverse (flip σ x) (flip σ x) from
    flip_twice σ x)

variable [Fintype A]

theorem flip_inv {u : A → Bool} (hu : u ∘ σ = u) (x : A) :
    flip σ x u ∘ σ = flip σ x u := by
  funext z
  have he : FSM.orb σ (σ z) = FSM.orb σ z := ((FSM.orbEq _ _ _).mpr ⟨1,rfl⟩).symm
  have h : u (σ z) = u z := congrFun hu z
  simp only [Function.comp_apply,flip,he,h]

theorem agree {u : A → Bool} (hu : u ∘ σ = u) {x y : A}
    (he : FSM.orb σ x = FSM.orb σ y) : u x = u y := by
  obtain ⟨i,rfl⟩ := (FSM.orbEq _ _ _).mp he
  clear he
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',show ∀ z, u (σ z) = u z from congrFun hu,ih]

def amount (a : A → ℝ) (x : A) :=
  ∑ z, if FSM.orb σ z = FSM.orb σ x then a z else 0

theorem amount_nn {a : A → ℝ} (ha : ∀ z, 0 ≤ a z) (x : A) : 0 ≤ amount σ a x :=
  sum_nonneg fun z _ => by split <;> simp [ha]

theorem flip_change (a : A → ℝ) {u : A → Bool} (hu : u ∘ σ = u) (x : A) :
    spinField a (flip σ x u) - spinField a u =
      amount σ a x * (-2 * spinValue (u x)) := by
  rw [spinField,spinField,amount,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : FSM.orb σ z = FSM.orb σ x
  · rw [flip,ite_eq_left he,ite_eq_left he,spinValue_not,agree σ hu he]
    ring
  · simp [flip,he]

theorem pair_bound (h : ℝ) (a : A → ℝ) (ha : ∀ z, 0 ≤ a z)
    {u : A → Bool} (hu : u ∘ σ = u) {x y : A} (he : u x ≠ u y) :
    Real.exp (h * spinField a u) +
        Real.exp (h * spinField a (flip σ x (flip σ y u))) ≤
      Real.exp (h * spinField a (flip σ x u)) +
        Real.exp (h * spinField a (flip σ y u)) := by
  have hn : FSM.orb σ x ≠ FSM.orb σ y := fun e => he (agree σ hu e)
  have hx := flip_change σ a hu x
  have hy := flip_change σ a hu y
  have hxy := flip_change σ a (flip_inv σ hu y) x
  have e : flip σ y u x = u x := by simp only [flip,ite_eq_right hn]
  rw [e] at hxy
  apply exp_pair
  · rw [← mul_add,← mul_add]
    exact congrArg (h * ·) (by linarith only [hx,hxy])
  · rw [← mul_sub, ← mul_sub, hx, hy]
    have hop : spinValue (u y) = -spinValue (u x) := by
      have hb : u y = !(u x) := by
        cases hh : u x <;> cases hk : u y <;> simp_all
      rw [hb,spinValue_not]
    rw [hop]
    calc
      _ = -(amount σ a x * amount σ a y * (h * (2 * spinValue (u x)))^2) := by ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (amount_nn σ ha x) (amount_nn σ ha y)) (sq_nonneg _))

end SwapField
end FTOD

end

noncomputable section
namespace FTOD
open Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

def fieldWeight (h : ℝ) (a : A → ℝ) (σ : Equiv.Perm A) : ℝ :=
  ∑ u : A → Bool, if u ∘ σ = u then Real.exp (h * spinField a u) else 0

theorem fieldWeight_one (h : ℝ) (σ : Equiv.Perm A) :
    fieldWeight h (fun _ => 1) σ = weight h σ := by
  rw [weight_color]
  simp only [fieldWeight,spinField,one_mul,spinSum]

namespace SwapField

theorem agree_bound (h : ℝ) (a : A → ℝ) (ha : ∀ z, 0 ≤ a z)
    (σ : Equiv.Perm A) (x y : A) :
    fieldWeight h a σ ≤ 2 *
      ∑ u ∈ (univ.filter (fun u : A → Bool => u ∘ σ = u)).filter
        (fun u => u x = u y), Real.exp (h * spinField a u) := by
  let S := univ.filter (fun u : A → Bool => u ∘ σ = u)
  let G := S.filter (fun u => u x = u y)
  let D := S.filter (fun u => ¬ u x = u y)
  let w := fun u => Real.exp (h * spinField a u)
  let V := fun u => flip σ x (flip σ y u)
  have hinv {u : A → Bool} (hu : u ∈ D) : u ∘ σ = u := (mem_filter.mp (mem_filter.mp hu).1).2
  have hne {u : A → Bool} (hu : u ∈ D) : FSM.orb σ x ≠ FSM.orb σ y :=
    fun e => (mem_filter.mp hu).2 (agree σ (hinv hu) e)
  have hdiff {u : A → Bool} (hu : u ∈ D) : Bool.not (u x) = u y := by
    have hh := (mem_filter.mp hu).2
    cases h1 : u x <;> cases h2 : u y <;> simp_all
  have hx (u) (hu : u ∈ D) : flip σ x u ∈ G := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flip_inv σ (hinv hu) x⟩,?_⟩
    simpa only [flip,ite_true,ite_eq_right (Ne.symm (hne hu))] using hdiff hu
  have hy (u) (hu : u ∈ D) : flip σ y u ∈ G := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flip_inv σ (hinv hu) y⟩,?_⟩
    simp only [flip,ite_true,ite_eq_right (hne hu)]
    rw [← hdiff hu,Bool.not_not]
  have hv (u) (hu : u ∈ D) : V u ∈ D := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      flip_inv σ (flip_inv σ (hinv hu) y) x⟩,?_⟩
    simp only [V,flip,ite_true,ite_eq_right (hne hu),ite_eq_right (Ne.symm (hne hu))]
    simpa using (mem_filter.mp hu).2
  have hinvV (u) : V (V u) = u := by
    unfold V
    rw [flip_comm σ y x, flip_twice, flip_twice]
  have hpair : (∑ u ∈ D, w (V u)) = ∑ u ∈ D, w u :=
    sum_nbij' V V hv hv (fun u _ => hinvV u) (fun u _ => hinvV u) (fun _ _ => rfl)
  have hcost (z : A) (hz : ∀ u ∈ D, flip σ z u ∈ G) :
      (∑ u ∈ D, w (flip σ z u)) ≤ ∑ u ∈ G, w u := by
    rw [← Finset.sum_image (flip_inj σ z).injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hz)
      (fun u _ _ => (Real.exp_pos _).le)
  have hbd : (∑ u ∈ D, w u) ≤ ∑ u ∈ G, w u := by
    have hh : (∑ u ∈ D, (w u + w (V u))) ≤ ∑ u ∈ D, (w (flip σ x u) + w (flip σ y u)) :=
      sum_le_sum fun u hu => pair_bound σ h a ha (hinv hu) (mem_filter.mp hu).2
    rw [sum_add_distrib,sum_add_distrib,hpair] at hh
    linarith only [hh,hcost x hx,hcost y hy]
  rw [fieldWeight,← sum_filter]
  change (∑ u ∈ S, w u) ≤ 2 * ∑ u ∈ G, w u
  have hs : (∑ u ∈ G, w u) + (∑ u ∈ D, w u) = ∑ u ∈ S, w u :=
    sum_filter_add_sum_filter_not S (fun u => u x = u y) w
  linarith only [hs,hbd]

end SwapField

theorem fieldWeight_le_swap (h : ℝ) (a : A → ℝ) (ha : ∀ z, 0 ≤ a z)
    (σ : Equiv.Perm A) (x y : A) :
    fieldWeight h a σ ≤ 2 * fieldWeight h a (σ * Equiv.swap x y) := by
  refine (SwapField.agree_bound h a ha σ x y).trans ?_
  rw [fieldWeight, ← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
  intro u hu
  obtain ⟨hu0,hxy⟩ := mem_filter.mp hu
  have hσ := (mem_filter.mp hu0).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change (u ∘ σ) ∘ Equiv.swap x y = u
  rw [hσ,spin_perm_same hxy]

theorem fieldWeight_swap_le (h : ℝ) (a : A → ℝ) (ha : ∀ z, 0 ≤ a z)
    (σ : Equiv.Perm A) (x y : A) :
    fieldWeight h a (σ * Equiv.swap x y) ≤ 2 * fieldWeight h a σ := by
  simpa only [Equiv.mul_swap_mul_self] using
    fieldWeight_le_swap h a ha (σ * Equiv.swap x y) x y

theorem weight_le_swap (h : ℝ) (σ : Equiv.Perm A) (x y : A) :
    weight h σ ≤ 2 * weight h (σ * Equiv.swap x y) := by
  simpa only [fieldWeight_one] using fieldWeight_le_swap h (fun _ => 1) (fun _ => zero_le_one) σ x y

theorem weight_swap_le (h : ℝ) (σ : Equiv.Perm A) (x y : A) :
    weight h (σ * Equiv.swap x y) ≤ 2 * weight h σ := by
  simpa only [fieldWeight_one] using fieldWeight_swap_le h (fun _ => 1) (fun _ => zero_le_one) σ x y

end FTOD

end

noncomputable section
namespace FTOD
open Function Equiv
open scoped Classical

variable {A B : Type}

theorem period_embedding {σ : Perm A} {ρ : Perm B} (i : A → B) (hi : Injective i)
    (hc : Semiconj i σ ρ) (x : A) : minimalPeriod ρ (i x) = minimalPeriod σ x := by
  apply Nat.dvd_antisymm
  · exact ((isPeriodicPt_minimalPeriod σ x).map hc).minimalPeriod_dvd
  · apply IsPeriodicPt.minimalPeriod_dvd
    apply hi
    rw [hc.iterate_right _ x,iterate_minimalPeriod]

theorem alive_embedding {σ : Perm A} {ρ : Perm B} (i : A → B) (hi : Injective i)
    (hc : Semiconj i σ ρ) (x : A) (k : ℕ) : Alive ρ (i x) k ↔ Alive σ x k := by
  have he (j : ℕ) : (ρ^j) (i x) = i x ↔ (σ^j) x = x := by
    rw [Perm.coe_pow,Perm.coe_pow,← hc.iterate_right j x,hi.eq_iff]
  simp only [Alive,ne_eq,he]

theorem alive_sum_inl (σ : Perm A) (ρ : Perm B) (x : A) (k : ℕ) :
    Alive (Equiv.sumCongr σ ρ) (Sum.inl x) k ↔ Alive σ x k :=
  alive_embedding Sum.inl Sum.inl_injective (fun _ => rfl) x k

theorem alive_sum_inr (σ : Perm A) (ρ : Perm B) (x : B) (k : ℕ) :
    Alive (Equiv.sumCongr σ ρ) (Sum.inr x) k ↔ Alive ρ x k :=
  alive_embedding Sum.inr Sum.inr_injective (fun _ => rfl) x k

theorem alive_permCongr (e : A ≃ B) (σ : Perm A) (x : A) (k : ℕ) :
    Alive (e.permCongr σ) (e x) k ↔ Alive σ x k :=
  alive_embedding e e.injective (fun z => by simp) x k

variable [Fintype A] [Fintype B]

theorem weight_sumCongr (h : ℝ) (σ : Perm A) (ρ : Perm B) :
    weight h (Equiv.sumCongr σ ρ) = weight h σ * weight h ρ := by
  have hl (x : A) :
      minimalPeriod (Equiv.sumCongr σ ρ) (Sum.inl x) = minimalPeriod σ x :=
    period_embedding Sum.inl Sum.inl_injective (fun _ => rfl) x
  have hr (x : B) :
      minimalPeriod (Equiv.sumCongr σ ρ) (Sum.inr x) = minimalPeriod ρ x :=
    period_embedding Sum.inr Sum.inr_injective (fun _ => rfl) x
  simp only [weight,Fintype.prod_sum_type,hl,hr]

theorem weight_permCongr (h : ℝ) (e : A ≃ B) (σ : Perm A) :
    weight h (e.permCongr σ) = weight h σ := by
  have hp (x : A) : minimalPeriod (e.permCongr σ) (e x) = minimalPeriod σ x :=
    period_embedding e e.injective (fun z => by simp) x
  rw [weight,← e.prod_comp]
  simp only [weight,hp]

end FTOD

end
