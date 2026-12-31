import Conjectures.TriangleLogSaving.Gw08.Price
import Conjectures.TriangleLogSaving.Gv03.Sieve

-- Our GV03 prime sieve, including the GRH theorem of Levent Alpöge with Claude.
-- The correction below extends our GU02 estimate after kamyururi's Gu01.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReflectP

open scoped Topology

open Bulk CellP

private lemma corr (p : ℕ) (hp : 3 ≤ p) (u : ℝ) (h0 : 0 ≤ u)
    (hu : u*(p-1) ≤ 4) (hb : 1/4 ≤ 1-u) :
    1 ≤ ((1+(p:ℝ)⁻¹)^4 * costCorr p^128)*(1-u) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hc : 1+128*((p:ℝ)⁻¹)^2 ≤ costCorr p^128 := by
    have c : 1 + ((p:ℝ)⁻¹)^2 ≤ costCorr p := by
      unfold costCorr
      rw [le_div_iff₀ (by nlinarith)]
      field_simp
      nlinarith
    have b := one_add_mul_le_pow (show -2 ≤ ((p:ℝ)⁻¹)^2 by nlinarith) 128
    norm_num only [Nat.cast_ofNat] at b
    exact b.trans (pow_le_pow_left₀ (by positivity) c _)
  have hx : u * p ≤ 6 := by linarith
  have h1 : u ≤ 6 * (p:ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hp0]; exact hx
  have h2 : u ≤ 4 * (p:ℝ)⁻¹ + u * (p:ℝ)⁻¹ := by
    rw [← add_mul, ← div_eq_mul_inv, le_div_iff₀ hp0]; linarith
  have h3 := one_add_mul_le_pow (show -2 ≤ (p:ℝ)⁻¹ by linarith [inv_pos.mpr hp0]) 4
  norm_num only [Nat.cast_ofNat] at h3
  calc
    1 ≤ (1+4*(p:ℝ)⁻¹+128*((p:ℝ)⁻¹)^2)*(1-u) := by
      nlinarith only [h2, mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hp0).le,
        mul_le_mul_of_nonneg_right hb (sq_nonneg ((p:ℝ)⁻¹)),sq_nonneg ((p:ℝ)⁻¹)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith only [mul_le_mul h3 hc (by positivity) (by positivity),show 0 ≤ ((p:ℝ)⁻¹)^3 by positivity]

private lemma loc (y : ℕ) (S : Finset ℕ) (hs : S.card ≤ 4)
    (h30 : ∀ i ∈ S, ∀ j ∈ S, i % 30 = j % 30) (p : ℕ) (hp : p ∈ oddP y) :
    1 ≤ ((1+(p:ℝ)⁻¹)^4 * costCorr p^128)*(1 - ((res 0 S p).card:ℝ) / ((p:ℝ)-1)) := by
  have hn := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primesLE hn.2
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have h : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hl : 0 < (p:ℝ)-1 := by linarith
  have h4 : ((res 0 S p).card:ℝ) ≤ 4 := by
    exact_mod_cast ((card_le_card (erase_subset _ _)).trans card_image_le).trans hs
  apply corr _ h3 _ (by positivity)
  · rwa [div_mul_cancel₀ _ hl.ne']
  rw [le_sub_comm, div_le_iff₀ hl]
  by_cases h7 : 7 ≤ p
  · linarith [show (7:ℝ) ≤ p by exact_mod_cast h7]
  have hd : p ∣ 30 := by
    interval_cases p <;> first | decide | exact (by norm_num at hpr)
  have h1 : (res 0 S p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_erase.mp hi).2
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_erase.mp hj).2
    simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (· % p) (h30 a ha b hb)
  linarith [show ((res 0 S p).card:ℝ) ≤ 1 by exact_mod_cast h1]

theorem bias : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ CellP.tau n →
  ∀ S : Finset ℕ, S.card ≤ 4 → (∀ i ∈ S, ∀ j ∈ S, i % 30 = j % 30) →
    1 ≤ C * CellP.tau n ^ 4 * CellP.mulP (CellP.oddP (CellP.boundP n)) 0 S := by
  refine ⟨12^4 * 2^128, by norm_num, ?_⟩
  intro n ht S hs h30
  let y := boundP n
  have hy : 2 ≤ y := Nat.le_floor (by push_cast;linarith [Real.add_one_le_exp (tau n)])
  have hl : Real.log y ≤ tau n := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast show 0 < y by omega)]
    exact Nat.floor_le (exp_pos _).le
  have hsub : oddP y ⊆ y.primesLE := erase_subset _ _
  have hc : (∏ p ∈ oddP y, costCorr p) ≤ 2 := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_).trans (costCorr_le _ hy)
    · exact fun p hp => zero_le_one.trans (costCorr_one _ (Nat.prime_of_mem_primesLE (hsub hp)).two_le)
    · exact fun p hp _ => costCorr_one _ (Nat.prime_of_mem_primesLE hp).two_le
  have hc0 : 0 ≤ ∏ p ∈ oddP y, costCorr p := prod_nonneg fun p hp =>
    zero_le_one.trans (costCorr_one _ (Nat.prime_of_mem_primesLE (hsub hp)).two_le)
  have hs' : (∏ p ∈ oddP y, (1+(p:ℝ)⁻¹)) ≤ 12 * tau n := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans ?_
    exact (costSquarefree _ hy).trans (by linarith)
  have hm := one_le_prod₀ (s := oddP y) (fun p hp => loc _ S hs h30 p hp)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow] at hm
  have h0 : 0 ≤ mulP (oddP y) 0 S := by
    unfold mulP
    refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
    have hpp := (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).two_le
    have hpos : 0 < (p:ℝ)-1 := by
      linarith [show (2:ℝ) ≤ p by exact_mod_cast hpp]
    rw [div_le_iff₀ hpos, one_mul]
    have hi : res 0 S p ⊆ (range p).erase (0 % p) := by
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨hne,mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    have hi' := card_le_card hi
    rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (by omega))),card_range] at hi'
    have hle : (res 0 S p).card + 1 ≤ p := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast hle
  have ht0 : 0 < tau n := by linarith
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ h0)
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hs' 4)
    (pow_le_pow_left₀ hc0 hc 128) (by positivity) (by positivity))
  exact le_of_eq (by ring)

end ReflectP
