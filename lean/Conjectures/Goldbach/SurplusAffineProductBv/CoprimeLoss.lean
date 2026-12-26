import Conjectures.Goldbach.SurplusAffineProductBv.Grid
import Conjectures.Goldbach.SurplusAffineProductBv.Rectangle

/-!
A noncoprime pair has first prime dividing the modulus. Keeping all divisors in
this count and summing the resulting divisor weight costs only logarithms.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

private lemma d_bounds {d N : ℕ} (hd : d ∈ F N) :
    d ∈ Icc 1 N ∧ (d:ℝ) ≤ Real.sqrt N := by
  obtain ⟨hd,h,_⟩ := mem_filter.mp hd
  refine ⟨hd,h.trans ?_⟩
  unfold Y
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

private lemma coprime_row {d N : ℕ} {c : ℝ}
    (hn : 1 ≤ N) (hl : 2 ≤ L N) (hd : d ∈ F N) :
    |(hits (pairs N c) (fun x => x.Coprime d) - ((pairs N c).card:ℝ)) / (d.totient:ℝ)| ≤
      ((N:ℝ)/(N:ℝ)^((1:ℝ)/3)) * (((d.divisors.card:ℝ)^1)/(d.totient:ℝ)) := by
  let S := pairs N c
  let T := S.filter (fun z => (z.1*z.2).Coprime d)
  let X := (N:ℝ)/(N:ℝ)^((1:ℝ)/3)
  have hX : 0 ≤ X := by unfold X; positivity
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hdN,hd'⟩ := d_bounds hd
  have hd0 : 0 < d := (mem_Icc.mp hdN).1
  have hmiss : S \ T ⊆ d.divisors ×ˢ Icc 1 ⌊X⌋₊ := by
    rintro ⟨p,q⟩ hz
    obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
    have hbad : ¬ (p*q).Coprime d := fun h => hz' (mem_filter.mpr ⟨hz,h⟩)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hj
    obtain ⟨hpr,hpj⟩ := mem_filter.mp hp
    change bin N p = j at hpj
    subst j
    obtain ⟨hp1,hprime,_⟩ := memR hpr
    have hu : 0 < U N (bin N p) := Real.exp_pos _
    change q ∈ Q N ((N:ℝ) / U N (bin N p)) at hq
    obtain ⟨hqr,hqu,hqp,_⟩ := (q_iff hn (div_nonneg hn'.le hu.le)).mp hq
    have hqc : q.Coprime d := hqp.coprime_iff_not_dvd.mpr (fun h =>
      (not_lt_of_ge (Nat.le_of_dvd hd0 h)) (Nat.cast_lt.mp (hd'.trans_lt hqr)))
    have hpd : p ∣ d := by
      by_contra h
      exact hbad (Nat.coprime_mul_iff_left.mpr ⟨hprime.1.coprime_iff_not_dvd.mpr h,hqc⟩)
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hpd,hd0.ne'⟩,mem_Icc.mpr ⟨hqp.pos,Nat.le_floor ?_⟩⟩
    exact hqu.trans (div_le_div_of_nonneg_left hn'.le (by positivity)
      ((cube_lower hprime.2.1).trans (bin_bounds hl hp1.1).1))
  have hs : T ⊆ S := filter_subset _ _
  have he := card_le_card hmiss
  rw [card_product,Nat.card_Icc] at he
  have hc : ((S \ T).card:ℝ) ≤ (d.divisors.card:ℝ)*X := by
    rw [Nat.add_sub_cancel] at he
    exact (Nat.cast_le.mpr he).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hX) (Nat.cast_nonneg _))
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hc
  change |((T.card:ℝ) - S.card)/(d.totient:ℝ)| ≤ X * _
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ d.totient by positivity), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hs))), pow_one,← mul_div_assoc,
    mul_comm X]
  exact div_le_div_of_nonneg_right hc (by positivity)

private lemma loss_scale : ∀ᶠ N : ℕ in atTop,
    2 ≤ L N ∧ 2 * (1 + L N)^3 * (L N)^4 ≤ (N:ℝ)^((1:ℝ)/3) := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (isLittleO_log_rpow_rpow_atTop (7:ℝ) (show (0:ℝ) < 1/3 by norm_num)).bound
    (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [hlog.eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually hp]
    with N hl h
  refine ⟨hl,?_⟩
  change ‖L N ^ (7:ℝ)‖ ≤ _ * ‖(N:ℝ)^((1:ℝ)/3)‖ at h
  have hl0 : 0 ≤ L N := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat] at h
  calc
    _ ≤ 2 * (2 * L N)^3 * L N^4 := by gcongr; linarith
    _ = 16 * L N ^ 7 := by ring
    _ ≤ _ := by linarith

theorem coprime_loss {c : ℝ} (_hc : c < 1/2) : ∀ᶠ N : ℕ in atTop,
    ∑ d ∈ F N, |(hits (pairs N c) (fun x => x.Coprime d) - ((pairs N c).card:ℝ)) /
      (d.totient:ℝ)| ≤ (N:ℝ) / L N ^ 4 := by
  filter_upwards [loss_scale,eventually_ge_atTop (1:ℕ)] with N h hn
  obtain ⟨hl,hscale⟩ := h
  have hl0 : 0 < L N := by linarith
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  let X := (N:ℝ)/(N:ℝ)^((1:ℝ)/3)
  have hx : 0 ≤ X := by unfold X; positivity
  have hs : F N ⊆ Icc 1 N := fun _ hd => (d_bounds hd).1
  refine (sum_le_sum fun d hd => coprime_row hn hl hd).trans ?_
  rw [← mul_sum]
  have hb : ∑ d ∈ F N, (((d.divisors.card:ℝ)^1)/(d.totient:ℝ)) ≤ 2 * (1 + L N)^3 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (ExceptionalModuli.sum_divisors_pow_div_totient_le 1 N hn)
  refine (mul_le_mul_of_nonneg_left hb hx).trans ?_
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hscale hx).trans_eq (div_mul_cancel₀ _ (by positivity))

end SAPB
