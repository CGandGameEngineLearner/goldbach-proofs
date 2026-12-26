import Conjectures.Goldbach.SurplusAffineProductBv.Defs

open Finset Filter
open scoped Classical
noncomputable section
namespace SAPB.Model

def sigma (N : ℕ) : ℝ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
def mu (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def S (N : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ n.divisors, mu d * f d * max (Real.log (Y N/(d:ℝ))/L N) 0
def q (N : ℕ) (f : ℕ → ℝ) (d : ℕ) := mu d * f d * Real.log (Y N/(d:ℝ))
def E (N : ℕ) (f : ℕ → ℝ) := ∑ d ∈ F N, q N f d / (Nat.totient d:ℝ)

-- The telescoping estimate is adapted from
-- Conjectures.Goldbach.SurplusAffineTrim.
private lemma prod_one_sub_inv_sq_eq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) = ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hk1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      field_simp
      ring

private lemma twin_prime_tprod_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hden : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact hden
      linarith
    · norm_num
  have hf_le1 : ∀ p : ℕ, f p ≤ 1 := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · norm_num
  have hfin_ge_half : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let s1 := s.filter (fun p => p.Prime ∧ 2 < p)
    have heq_s1 : ∏ p ∈ s, f p = ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      dsimp only [s1, f]
      rw [Finset.prod_filter]
    rw [heq_s1]
    let t := s1.image (fun p => p - 1)
    have hinj : Set.InjOn (fun p => p - 1) (s1 : Set ℕ) := by
      intro p hp q hq heq
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
      dsimp only at heq
      omega
    have ht_eq : ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
    rw [ht_eq]
    let K := max 2 (t.sup id)
    have ht_sub : t ⊆ Finset.Icc 2 K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hle_sup : p - 1 ≤ t.sup id := Finset.le_sup (f := id) hm
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hle_sup (le_max_right _ _)⟩
    have hge_Icc : ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      have hsplit :
          ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) =
            (∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2))) *
              (∏ m ∈ Finset.Icc 2 K \ t, (1 - 1 / ((m : ℝ) ^ 2))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht_sub]
      rw [hsplit]
      have hrest_le1 : ∏ m ∈ Finset.Icc (2 : ℕ) K \ t, (1 - 1 / ((m : ℝ) ^ 2)) ≤ 1 := by
        have h := Finset.prod_le_prod₀ (s := Finset.Icc (2 : ℕ) K \ t)
          (f := fun m : ℕ => 1 - 1 / ((m : ℝ) ^ 2)) (g := fun _ : ℕ => (1 : ℝ))
          (fun m hm => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
            have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
            linarith)
          (fun m _ => by
            have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
            linarith)
        simpa only [Finset.prod_const_one] using h
      have ht_nn : 0 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg (fun m hm => ?_)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (ht_sub hm)).1
        have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq_eq K (by omega)
    have hK_ge : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact hK_ge.trans (by linarith)
  have hsum_term : Summable (fun p : ℕ => f p - 1) := by
    have hmaj : Summable (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hmaj_sub : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hmaj
      have hcomp : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← summable_nat_add_iff 1]
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using h0
      exact hcomp.congr_cofinite (Filter.eventually_cofinite.mpr (by
        refine (Set.finite_singleton 0).subset ?_
        intro n hn
        simp only [Set.mem_ofPred_eq] at hn
        by_contra hne
        exact hn (ite_eq_right hne)))
    refine Summable.of_norm_bounded (g := fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hmaj_sub ?_
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : 3 ≤ p := hp.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
      have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact le_refl _
    · simp only [sub_self, norm_zero]
      positivity
  have hmult : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable hsum_term
    simpa only [add_sub_cancel] using h
  have htend : Filter.Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, f p) Filter.atTop (nhds (∏' p : ℕ, f p)) :=
    hmult.hasProd.tendsto_prod_nat
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hfin_ge_half (Finset.range n)))

theorem sigma_ge_one (N : ℕ) : 1 ≤ sigma N := by
  unfold sigma
  apply one_le_mul_of_one_le_of_one_le
  · linarith [twin_prime_tprod_ge_half]
  · apply Finset.one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem topL : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_power {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ z : ℝ in atTop, (Real.log z)^k ≤ ε*z := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k (zero_lt_one : (0:ℝ)<1)).bound hε,
    eventually_ge_atTop (1:ℝ)] with z hz hz1
  have hz0 : 0 ≤ z := by linarith
  simpa only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hz1) k), abs_of_nonneg hz0] using hz

theorem y_range {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^((1:ℝ)/2-δ/2) ≤ Y N ∧ Y N ≤ (N:ℝ)^((1:ℝ)/2) := by
  filter_upwards [topL.eventually (log_power (show 0 < δ/6 by positivity) 4),
    eventually_ge_atTop 2] with N hL hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Y, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp,
      ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  change L N * _ ≤ L N * _ + _ ∧ L N * _ + _ ≤ L N * _
  constructor
  · linarith
  · linarith [show 0 ≤ Real.log (L N) ^ 4 by positivity]


def unitWeight (_ : ℕ) : ℝ := 1

def raw (N : ℕ) (c : ℝ) :=
  (∑ x ∈ X N, B N c x * S N unitWeight (N - x)) / (sigma N * (N : ℝ) / (L N)^2)

def row (N : ℕ) (c : ℝ) (d : ℕ) :=
  ∑ x ∈ X N, if d ∣ N-x then B N c x else 0

theorem q_bound {N : ℕ} (hY : Y N ≤ N)
    {d : ℕ} (hdF : d ∈ F N) : |q N unitWeight d| ≤ L N := by
  obtain ⟨hi,hdy,_⟩ := mem_filter.mp hdF
  have hd1 := (mem_Icc.mp hi).1
  have hmu : |mu d| ≤ 1 := by
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hlog : |Real.log (Y N / d)| ≤ L N := by
    have hh : 1 ≤ Y N / d := (one_le_div (by linarith)).mpr hdy
    rw [abs_of_nonneg (Real.log_nonneg hh)]
    exact Real.log_le_log (by linarith) ((div_le_self (by linarith) hd').trans hY)
  rw [q,unitWeight,mul_one,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans hlog

theorem sum_at {N p : ℕ} (hL : 0 < L N) (hY : 0 < Y N) (hp : p ∈ X N) (f : ℕ → ℝ) :
    S N f (N-p) * L N =
    ∑ d ∈ F N, if d ∣ N-p then q N f d else 0 := by
  obtain ⟨hip,hco,_⟩ := mem_filter.mp hp
  obtain ⟨h2,hpn⟩ := mem_Icc.mp hip
  have hlt : p < N := by omega
  have hcp := (Nat.coprime_self_sub_left hlt.le).mpr hco
  rw [← sum_filter, S, sum_mul]
  let D := (F N).filter fun d => d ∣ N-p
  have hs : D ⊆ (N-p).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
  refine (sum_subset hs ?_).symm.trans (sum_congr rfl ?_)
  · intro d hd hnot
    obtain ⟨hdv,hz⟩ := Nat.mem_divisors.mp hd
    have hd1 : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
    have hdn := Nat.le_of_dvd (by omega : 0 < N-p) hdv
    have hdY : Y N < d := by
      by_contra! hh
      exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, by omega⟩, hh,
        hcp.of_dvd_left hdv⟩,hdv⟩)
    have hp' : (0:ℝ) < d := by exact_mod_cast hd1
    have hneg := Real.log_nonpos (show 0 ≤ Y N / d by positivity)
      ((div_le_one hp').mpr hdY.le)
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hneg hL.le), mul_zero, zero_mul]
  · intro d hd
    obtain ⟨hi,hdy,_⟩ := mem_filter.mp (mem_filter.mp hd).1
    have hd1 : 0 < d := (mem_Icc.mp hi).1
    have hp' : (0:ℝ) < d := by exact_mod_cast hd1
    have hpos := Real.log_nonneg ((one_le_div hp').mpr hdy)
    rw [max_eq_left (div_nonneg hpos hL.le),mul_assoc,div_mul_cancel₀ _ hL.ne']
    rfl


theorem transform {N : ℕ} (hL : 0 < L N) (hY : 0 < Y N) (c : ℝ) :
    raw N c = (∑ d ∈ F N, q N unitWeight d * row N c d) * L N / (sigma N * N) := by
  have he : (∑ x ∈ X N, B N c x * S N unitWeight (N-x)) * L N =
      ∑ d ∈ F N, q N unitWeight d * row N c d := by
    rw [sum_mul]
    calc
      _ = ∑ x ∈ X N, ∑ d ∈ F N, q N unitWeight d * (if d ∣ N-x then B N c x else 0) := by
        refine sum_congr rfl fun x hx => ?_
        rw [mul_assoc, sum_at hL hY hx, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        by_cases h : d ∣ N-x <;> simp [h,mul_comm]
      _ = _ := by simp only [sum_comm (s := X N),row,mul_sum]
  rw [← he, raw, div_div_eq_mul_div, sq, ← mul_assoc]

end SAPB.Model
