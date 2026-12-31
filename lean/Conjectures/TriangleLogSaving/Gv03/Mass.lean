import Conjectures.TriangleLogSaving.Gv03.Defs
import Conjectures.TriangleLogSaving.Gu03

-- Squarefree moment estimate adapted from our private GU06, following kamyururi's Gu01.
namespace CellP
open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section

private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma massBound (n : ℕ) (ht : 2 ≤ tau n) :
    2 ≤ boundP n ∧ Real.log (boundP n) ≤ tau n ∧ tau n ≤ Real.log ((boundP n:ℝ)+1) := by
  have h : 2 ≤ boundP n := by
    apply Nat.le_floor
    push_cast
    linarith [Real.add_one_le_exp (tau n)]
  refine ⟨h, ?_, ?_⟩
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact Nat.floor_le (Real.exp_pos _).le
  · apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact (Nat.lt_floor_add_one _).le

theorem mass (n : ℕ) (ht : 2 ≤ tau n) :
    rat (oddP (boundP n)) ≤ 2 / tau n := by
  obtain ⟨hy, _, hl⟩ := massBound n ht
  have h := hl.trans (CentralSelberg.harmonic_product (boundP n))
  have hm : 2 ∈ (boundP n).primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
  rw [prod_inv_distrib, ← mul_prod_erase _ _ hm] at h
  simp only [← one_div, Nat.cast_ofNat] at h
  change tau n ≤ 1 / ((1-1/2) * rat (oddP (boundP n))) at h
  have hr : 0 < rat (oddP (boundP n)) := by
    apply prod_pos
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).two_le
    linarith [one_div_le_one_div_of_le (by norm_num) hp2]
  rw [le_div_iff₀ (by exact mul_pos (by norm_num) hr : 0 < (1-1/2) * rat (oddP (boundP n)))] at h
  rw [le_div_iff₀ (by linarith : 0 < tau n)]
  linarith

theorem inflate (n k a : ℕ) (S : Finset ℕ) (ht : 2 ≤ tau n) (hs : S.card = k) :
    (∏ p ∈ oddP (boundP n), (1 + 2 * (((res a S p).card : ℝ) / ((p:ℝ)-1)))) ≤
      (12 * tau n)^(4*k) := by
  obtain ⟨hy, hl, _⟩ := massBound n ht
  have h2 (p) (hp : p ∈ oddP (boundP n)) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).two_le
  calc
    _ ≤ ∏ p ∈ oddP (boundP n), (1 + (p:ℝ)⁻¹)^(4*k) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hm : 0 < (p:ℝ)-1 := by linarith [h2 p hp]
        positivity
      intro p hp
      have hp' := h2 p hp
      have hm : 0 < (p:ℝ)-1 := by linarith
      have hpos : 0 < (p:ℝ) := by linarith
      have hc : ((res a S p).card:ℝ) ≤ k := by
        rw [← hs]
        exact_mod_cast (card_le_card (erase_subset _ _)).trans card_image_le
      refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ (p:ℝ)⁻¹ by
        linarith [inv_pos.mpr hpos]) (4*k))
      push_cast
      apply add_le_add_right
      calc
        _ ≤ 2 * ((k:ℝ) / ((p:ℝ)-1)) := by gcongr
        _ ≤ _ := by field_simp; nlinarith
    _ = (∏ p ∈ oddP (boundP n), (1 + (p:ℝ)⁻¹))^(4*k) := prod_pow ..
    _ ≤ (∏ p ∈ (boundP n).primesLE, (1 + (p:ℝ)⁻¹))^(4*k) := by
      apply pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      apply prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
      · intros; positivity
      · exact fun _ _ _ => le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      apply pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      exact (costSquarefree _ hy).trans (by linarith)

end
end CellP
