import Conjectures.TriangleLogSaving.Gw09.Price
import Conjectures.TriangleLogSaving.Gw09.Tot
import Conjectures.TriangleLogSaving.Gv03.Sieve

-- Our earlier GW08 and GV03, GU02 after kamyururi's Gu01.
-- The sieve uses GRH from Levent Alpöge with Claude.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ExtraS

open scoped Topology

open Bulk CellP

private lemma corr (p : ℕ) (hp : 3 ≤ p) (u b : ℝ) (h0 : 0 ≤ u) (hb0 : 0 ≤ b)
    (hu : (u+b)*(p-1) ≤ 2) (hb : 1/4 ≤ 1-u) :
    1+b ≤ ((1+(p:ℝ)⁻¹)^2 * costCorr p^128)*(1-u) := by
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
  have hx : (u+b) * p ≤ 4 := by linarith only [hu, mul_nonneg (add_nonneg h0 hb0) (show 0 ≤ (p:ℝ)-3 by linarith only [h])]
  have h1 : u+b ≤ 4 * (p:ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hp0]; exact hx
  have h2 : u+b ≤ 2 * (p:ℝ)⁻¹ + (u+b) * (p:ℝ)⁻¹ := by
    rw [← add_mul, ← div_eq_mul_inv, le_div_iff₀ hp0]; linarith
  have h3 := one_add_mul_le_pow (show -2 ≤ (p:ℝ)⁻¹ by linarith [inv_pos.mpr hp0]) 2
  norm_num only [Nat.cast_ofNat] at h3
  calc
    1+b ≤ (1+2*(p:ℝ)⁻¹+128*((p:ℝ)⁻¹)^2)*(1-u) := by
      nlinarith only [h2, mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hp0).le,
        mul_le_mul_of_nonneg_right hb (sq_nonneg ((p:ℝ)⁻¹)),sq_nonneg ((p:ℝ)⁻¹),
        mul_nonneg hb0 (inv_pos.mpr hp0).le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith only [mul_le_mul h3 hc (by positivity) (by positivity),show 0 ≤ ((p:ℝ)⁻¹)^3 by positivity]

private lemma loc {n s : ℕ} (hs : Stage n s) (y p : ℕ) (hp : p ∈ oddP y) :
    (if p ∣ n then 1 + ((p:ℝ)-1)⁻¹ else 1) ≤
      ((1+(p:ℝ)⁻¹)^2 * costCorr p^128)*(1 - ((res 0 {n,n-s} p).card:ℝ) / ((p:ℝ)-1)) := by
  have hn := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primesLE hn.2
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have h : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hl : 0 < (p:ℝ)-1 := by linarith
  have h2 : ((res 0 {n,n-s} p).card:ℝ) ≤ 2 := by
    exact_mod_cast ((card_le_card (erase_subset _ _)).trans card_image_le).trans
      (show ({n,n-s} : Finset ℕ).card ≤ 2 by simpa using card_insert_le n ({n-s} : Finset ℕ))
  have hb : 1/4 ≤ 1 - ((res 0 {n,n-s} p).card:ℝ) / ((p:ℝ)-1) := by
    rw [le_sub_comm,div_le_iff₀ hl]
    by_cases h4 : 4 ≤ p
    · linarith [show (4:ℝ) ≤ p by exact_mod_cast h4]
    have hp3 : p = 3 := by omega
    subst p
    have hd : 3 ∣ s := dvd_trans (by decide : 3 ∣ 210) hs.sd
    have he : (n-s) % 3 = n % 3 := by have := hs.sh; omega
    have hh : (res 0 {n,n-s} 3).card ≤ 1 := by
      apply le_trans (card_le_card (erase_subset _ _))
      simp [he]
    linarith [show ((res 0 {n,n-s} 3).card:ℝ) ≤ 1 by exact_mod_cast hh]
  split_ifs with hd
  · apply corr _ h3 _ _ (by positivity) (by positivity) _ hb
    have hs' : res 0 {n,n-s} p ⊆ {(n-s) % p} := by
      intro a ha
      simp [res,Nat.mod_eq_zero_of_dvd hd] at ha
      simp [ha]
    have hh : ((res 0 {n,n-s} p).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hs').trans (card_singleton _).le
    rw [add_mul,div_mul_cancel₀ _ hl.ne',inv_mul_cancel₀ hl.ne']
    linarith
  · have hh := corr _ h3 _ 0 (by positivity) le_rfl (by rwa [add_zero,div_mul_cancel₀ _ hl.ne']) hb
    rwa [add_zero] at hh

theorem bias : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, Stage n s →
  adjust n ≤ C * CellP.tau n ^ 2 * CellP.mulP (CellP.oddP (CellP.boundP n)) 0 {n, n-s} := by
  refine ⟨4 * (12^2 * 2^128), by norm_num, ?_⟩
  have ht' : Tendsto CellP.tau atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [adjust_prod, ht'.eventually (eventually_ge_atTop 2)] with n hprod ht
  intro s hstage
  let S : Finset ℕ := {n,n-s}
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
  have hm := Finset.prod_le_prod₀ (s := oddP y)
    (fun p hp => show 0 ≤ (if p ∣ n then 1 + ((p:ℝ)-1)⁻¹ else 1) by
      have h3 : 3 ≤ p := by
        have hn := mem_erase.mp hp
        have := (Nat.prime_of_mem_primesLE hn.2).two_le
        omega
      have : 0 < (p:ℝ)-1 := by linarith [show (3:ℝ) ≤ p by exact_mod_cast h3]
      split_ifs <;> positivity)
    (fun p hp => loc hstage y p hp)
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
  apply hprod.trans
  rw [show 4 * (12^2 * 2^128) * tau n ^ 2 * mulP (oddP (boundP n)) 0 {n,n-s} =
      4 * (12^2 * 2^128 * tau n ^ 2 * mulP (oddP y) 0 S) by dsimp [S,y]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ h0)
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hs' 2)
    (pow_le_pow_left₀ hc0 hc 128) (by positivity) (by positivity))
  exact le_of_eq (by ring)

end ExtraS
