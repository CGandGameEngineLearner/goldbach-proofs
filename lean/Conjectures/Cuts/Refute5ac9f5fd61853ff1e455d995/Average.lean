import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Coefficients

noncomputable section
open scoped Classical
open Finset
namespace BH01

def nu (B : Blocks) (n : ℕ) : ℝ := |corr B n| * (n:ℝ)^(-θ)

theorem nu_nonneg (B : Blocks) (n : ℕ) : 0 ≤ nu B n := by
  exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem nu_split {B : Blocks} {a b : ℕ} (h : corr B (a*b) = corr B a * corr B b) :
    nu B (a*b) = nu B a * nu B b := by
  unfold nu
  rw [h, abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  ring

def pairIn (B : Blocks) (j n : ℕ) : Prop :=
  ∃ p ∈ cell B j, ∃ r ∈ cell B j, p < r ∧ n = p*r

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def meanDamp (n : ℕ) : ℝ := (n:ℝ)^(-(1961/2000 : ℝ))

theorem meanDamp_nn (n : ℕ) : 0 ≤ meanDamp n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

def smoothFin (s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n.primeFactors ⊆ s)

theorem mem_smoothFin {s : Finset ℕ} {n N : ℕ} :
    n ∈ smoothFin s N ↔ 1 ≤ n ∧ n ≤ N ∧ n.primeFactors ⊆ s := by
  simp only [smoothFin, mem_filter, mem_Icc, and_assoc]

private theorem damp_div_sum (s : Finset ℕ) (N p : ℕ) :
    (∑ n ∈ smoothFin s N, if p ∣ n then meanDamp n else 0) ≤
      meanDamp p * ∑ n ∈ smoothFin s N, meanDamp n := by
  rw [← sum_filter, mul_sum]
  apply sum_le_sum_of_injOn (fun n : ℕ => n/p)
  · intro n hn m hm e
    exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
      ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    obtain ⟨hn0,hnN,hs⟩ := mem_smoothFin.mp hn
    have hne : n ≠ 0 := by omega
    have hd : n/p ∣ n := Nat.div_dvd_of_dvd hp
    exact mem_smoothFin.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hne hd),
      (Nat.div_le_self _ _).trans hnN, (Nat.primeFactors_mono hd hne).trans hs⟩
  · intro n hn
    have eq : p*(n/p) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
    unfold meanDamp
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, eq]
  · intro n _ _
    exact mul_nonneg (meanDamp_nn p) (meanDamp_nn n)

private theorem damp_card_sum (s : Finset ℕ) (N : ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    (∑ n ∈ smoothFin s N, (n.primeFactors.card:ℝ)*meanDamp n) ≤
      (∑ p ∈ s, meanDamp p) * ∑ n ∈ smoothFin s N, meanDamp n := by
  calc
    _ = ∑ n ∈ smoothFin s N, ∑ p ∈ s, if p ∣ n then meanDamp n else 0 := by
      apply sum_congr rfl
      intro n hn
      have hs := (mem_smoothFin.mp hn).2.2
      have hf : s.filter (fun p => p ∣ n) = n.primeFactors := by
          ext p
          simp only [mem_filter]
          constructor
          · intro e
            exact (h p e.1).mem_primeFactors e.2 (Nat.ne_of_gt (mem_smoothFin.mp hn).1)
          · intro e
            exact ⟨hs e, Nat.dvd_of_mem_primeFactors e⟩
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      exact sum_le_sum (fun p _ => damp_div_sum s N p)

private theorem damp_first (s : Finset ℕ) (N : ℕ) :
    (∑ n ∈ smoothFin s N, meanDamp n) ≤
      1 + ∑ n ∈ smoothFin s N, (n.primeFactors.card:ℝ)*meanDamp n := by
  have hi : (∑ n ∈ smoothFin s N, if n = 1 then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split <;> simp
  refine le_trans ?_ (add_le_add_left hi _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  by_cases he : n = 1
  · simp [he, meanDamp]
  have hn2 : 1 < n := by have := (mem_smoothFin.mp hn).1; omega
  have hc : 1 ≤ (n.primeFactors.card:ℝ) := by
    exact_mod_cast (show 1 ≤ _ from card_pos.mpr (Nat.nonempty_primeFactors.mpr hn2))
  rw [ite_eq_right he, zero_add]
  exact le_mul_of_one_le_left (meanDamp_nn _) hc

theorem smallPrime_damp (s : Finset ℕ) (hs : ∀ p ∈ s, 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ n ∈ smoothFin s N, meanDamp n ≤ C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    intro N
    have hsub : smoothFin ∅ N ⊆ {1} := by
      intro n hn
      have h := mem_smoothFin.mp hn
      have h0 := Nat.primeFactors_eq_empty.mp (subset_empty.mp h.2.2)
      simp only [mem_singleton]
      omega
    have h := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => meanDamp_nn n)
    simpa [meanDamp] using h
  | @insert p s hp ih =>
    obtain ⟨C,hC,h⟩ := ih (fun n hn => hs n (mem_insert_of_mem hn))
    have hp0 : 1 < (p:ℝ) := by exact_mod_cast hs p (mem_insert_self ..)
    have hq : 0 < 1 - meanDamp p :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp0 (by norm_num))
    refine ⟨C/(1-meanDamp p), div_pos hC hq, ?_⟩
    intro N
    let t := smoothFin (insert p s) N
    have h1 : (∑ n ∈ t, if p ∣ n then 0 else meanDamp n) ≤ C := by
      simp_rw [← ite_not (p ∣ _) (meanDamp _) 0]
      rw [← sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => meanDamp_nn n)).trans (h N)
      intro n hn
      obtain ⟨hn,hp'⟩ := mem_filter.mp hn
      obtain ⟨h0,hu,hsub⟩ := mem_smoothFin.mp hn
      refine mem_smoothFin.mpr ⟨h0,hu,?_⟩
      intro r hr
      rcases mem_insert.mp (hsub hr) with he|he
      · exact False.elim (hp' (he ▸ Nat.dvd_of_mem_primeFactors hr))
      exact he
    have h2 := damp_div_sum (insert p s) N p
    have h3 : (∑ n ∈ t, meanDamp n) ≤ C + meanDamp p * ∑ n ∈ t, meanDamp n := by
      refine le_trans ?_ (add_le_add h1 h2)
      change (∑ n ∈ t, meanDamp n) ≤ (∑ n ∈ t, _) + ∑ n ∈ t, _
      rw [← sum_add_distrib]
      exact sum_le_sum (fun n _ => by split <;> simp)
    change (∑ n ∈ t, meanDamp n) ≤ _
    exact (le_div_iff₀ hq).mpr (by linarith only [h3])

theorem mean_q_small (B : Blocks) (j : ℕ) : q (B.y j) ≤ 1/32 := by
  have h : 1 ≤ (B.y j:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (B.low j)
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (cell_pos B j).le _) (B.big j) 5
  rw [← Real.rpow_mul_natCast (cell_pos B j).le] at hp
  apply le_trans (Real.rpow_le_rpow_of_exponent_le h
    (by norm_num [lam, θ] : -lam ≤ -(θ/2) * (↑(5:ℕ) : ℝ)))
  exact hp.trans (by norm_num)

private theorem damp_factor (B : Blocks) (j : ℕ) :
    (B.y j:ℝ)^(-(1/2000:ℝ)) ≤ 19/20 := by
  by_contra! h
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/20) h.le 10
  rw [← Real.rpow_mul_natCast (cell_pos B j).le,
      show -(1/2000:ℝ) * (↑(10:ℕ):ℝ) = -(θ/2) by norm_num [θ]] at hpow
  have := hpow.trans (B.big j)
  norm_num at this

private theorem damp_factor_sum (B : Blocks) (j : ℕ) :
    ∑ p ∈ cell B j, meanDamp p ≤ 63/64 := by
  calc
    _ ≤ ∑ p ∈ cell B j, q p * (19/20) := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_cell.mp hp).2.pos
      have hpy : (B.y j:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).1.1
      unfold meanDamp q
      rw [show -(1961/2000:ℝ) = -lam + -(1/2000:ℝ) by norm_num [lam], Real.rpow_add hp0]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (cell_pos B j)
        hpy (by norm_num)).trans (damp_factor B j)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      change S B j * (19/20) ≤ _
      have hs : S B j ≤ 1 + q (B.y j) := B.mass_hi j
      linarith only [hs, mean_q_small B j]

theorem smooth_damp_cell (B : Blocks) (j : ℕ) (t : Finset ℕ)
    (ht : ∀ n ∈ t, 1 ≤ n ∧ n.primeFactors ⊆ cell B j) :
    ∑ n ∈ t, (1 + (n.primeFactors.card:ℝ)) * meanDamp n ≤ 128 := by
  let V := smoothFin (cell B j) (t.sup id)
  have hs : t ⊆ V := by
    intro n hn
    exact mem_smoothFin.mpr ⟨(ht n hn).1, le_sup (f := id) hn, (ht n hn).2⟩
  have h1 : (∑ n ∈ V, meanDamp n) ≤
      1 + ∑ n ∈ V, (n.primeFactors.card:ℝ)*meanDamp n := damp_first _ _
  have h2 : (∑ n ∈ V, (n.primeFactors.card:ℝ)*meanDamp n) ≤
      (63/64 : ℝ) * ∑ n ∈ V, meanDamp n :=
    (damp_card_sum _ _ (fun _ hp => (mem_cell.mp hp).2)).trans
      (mul_le_mul_of_nonneg_right (damp_factor_sum B j)
        (sum_nonneg (fun n _ => meanDamp_nn n)))
  have h3 : (∑ n ∈ t, (1 + (n.primeFactors.card:ℝ)) * meanDamp n) ≤
      (∑ n ∈ V, (1 + (n.primeFactors.card:ℝ)) * meanDamp n) :=
    sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => mul_nonneg (by positivity) (meanDamp_nn n))
  refine h3.trans ?_
  simp only [add_mul, one_mul, sum_add_distrib]
  linarith only [h1,h2]

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private theorem damp_base_eq {n : ℕ} (hn : 1 ≤ n) :
    q n * (n:ℝ)^(-θ) * (n:ℝ)^(θ/4) = meanDamp n * (n:ℝ)^(-(7/1000:ℝ)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold q meanDamp
  rw [← Real.rpow_add h, ← Real.rpow_add h, ← Real.rpow_add h]
  congr 1
  norm_num [lam, θ]

theorem nu_head_moment (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Finset ℕ,
      (∀ n ∈ t, 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p < B.y 0) →
      ∑ n ∈ t, nu B n * (n:ℝ)^(θ/4) ≤ C := by
  let s := (range (B.y 0)).filter Nat.Prime
  have hs : ∀ p ∈ s, 1 < p := fun _ h => (mem_filter.mp h).2.one_lt
  obtain ⟨C,hC,h⟩ := smallPrime_damp s hs
  refine ⟨C,hC,?_⟩
  intro t ht
  have hsub : t ⊆ smoothFin s (t.sup id) := by
    intro n hn
    refine mem_smoothFin.mpr ⟨(ht n hn).1, le_sup (f := id) hn, ?_⟩
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((ht n hn).2 p hp), Nat.prime_of_mem_primeFactors hp⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => meanDamp_nn n)).trans (h _))
  apply sum_le_sum
  intro n hn
  obtain ⟨h0,hnp⟩ := ht n hn
  have hq : 0 ≤ q n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [nu, corr_head B n (Nat.ne_of_gt h0) hnp, abs_of_nonneg hq, damp_base_eq h0]
  exact mul_le_of_le_one_right (meanDamp_nn n)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h0) (by norm_num))

private theorem nonpair_large {B : Blocks} {j n : ℕ}
    (hn : 1 < n) (hs : n.primeFactors ⊆ cell B j) (h : ¬ pairIn B j n)
    (hc : n.primeFactors.card ≠ 1) : B.y j ^ 3 ≤ n := by
  have hp0 : 0 < n.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  obtain ⟨p,hp,r,hr,hpr⟩ := one_lt_card.mp (show 1 < n.primeFactors.card by omega)
  have hp' := hs hp
  have hr' := hs hr
  have hd : p * r ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes (mem_cell.mp hp').2 (mem_cell.mp hr').2).mpr hpr)
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hr)
  have hn0 : n ≠ 0 := by omega
  have hne : n ≠ p*r := by
    intro e
    apply h
    rcases hpr.lt_or_gt with hl|hl
    · exact ⟨p,hp',r,hr',hl,e⟩
    exact ⟨r,hr',p,hp',hl,e.trans (Nat.mul_comm p r)⟩
  obtain ⟨k,hk⟩ := hd
  have hk0 : 1 < k := by
    by_contra! e
    rcases (show k = 0 ∨ k = 1 by omega) with eq|eq
    · exact hn0 (by simpa [eq] using hk)
    exact hne (by simpa [eq] using hk)
  obtain ⟨t,ht⟩ := Nat.nonempty_primeFactors.mpr hk0
  have ht' := hs (Nat.primeFactors_mono (show k ∣ n from ⟨p*r, hk.trans (Nat.mul_comm ..)⟩)
    hn0 ht)
  have hky := (mem_cell.mp ht').1.1.trans (Nat.le_of_mem_primeFactors ht)
  rw [hk, pow_succ, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (mem_cell.mp hp').1.1 (mem_cell.mp hr').1.1) hky

private theorem mean_tiny (B : Blocks) (j : ℕ) :
    |1 - 1 / S B j| ≤ (B.y j:ℝ)^(-(21/1000:ℝ)) := by
  have hs : 1 ≤ S B j := B.mass_lo j
  have hs0 := zero_lt_one.trans_le hs
  have h1 : 1 / S B j ≤ 1 := (div_le_iff₀ hs0).mpr (by simpa using hs)
  have h2 : 1 - 1 / S B j ≤ q (B.y j) := by
    rw [sub_le_comm, le_div_iff₀ hs0]
    have hq : 0 ≤ q (B.y j) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu : S B j ≤ 1 + q (B.y j) := B.mass_hi j
    nlinarith only [hu, hs, hq]
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have hy : 1 ≤ (B.y j:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (B.low j)
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le hy (by norm_num [lam]))

private theorem mean_large {B : Blocks} {j n : ℕ} (h : B.y j ^ 3 ≤ n) :
    (n:ℝ)^(-(7/1000:ℝ)) ≤ (B.y j:ℝ)^(-(21/1000:ℝ)) := by
  have h1 : (B.y j:ℝ)^3 ≤ n := by exact_mod_cast h
  have h2 : 0 < (B.y j:ℝ)^3 := pow_pos (cell_pos B j) _
  refine (Real.rpow_le_rpow_of_nonpos h2 h1 (by norm_num : -(7/1000:ℝ) ≤ 0)).trans ?_
  rw [← Real.rpow_natCast_mul (cell_pos B j).le]
  norm_num

private theorem nu_nonpair_point {B : Blocks} {j n : ℕ}
    (hn : 1 < n) (hs : n.primeFactors ⊆ cell B j) (h : ¬ pairIn B j n) :
    nu B n * (n:ℝ)^(θ/4) ≤
      (B.y j:ℝ)^(-(21/1000:ℝ)) * ((1 + (n.primeFactors.card:ℝ)) * meanDamp n) := by
  have hn0 : n ≠ 0 := by omega
  have hq : 0 ≤ q n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ S B j := B.mass_lo j
  have hcard : 0 ≤ (n.primeFactors.card:ℝ) := by positivity
  have hS : |1 - (n.primeFactors.card:ℝ) / S B j| * (n:ℝ)^(-(7/1000:ℝ)) ≤
      (1 + (n.primeFactors.card:ℝ)) * (B.y j:ℝ)^(-(21/1000:ℝ)) := by
    by_cases hc : n.primeFactors.card = 1
    · rw [hc, Nat.cast_one]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hn.le) (by norm_num))).trans ((mean_tiny B j).trans ?_)
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    have ht : (n.primeFactors.card:ℝ) / S B j ≤ n.primeFactors.card :=
      div_le_self hcard hs1
    have ht0 := div_nonneg hcard (zero_le_one.trans hs1)
    apply mul_le_mul _ (mean_large (nonpair_large hn hs h hc)) (by positivity) (by positivity)
    rw [abs_le]
    constructor <;> linarith only [ht,ht0,hcard]
  rw [nu, corr_cell B j n hn0 hs, abs_mul, abs_of_nonneg hq]
  calc
    _ = (|1 - (n.primeFactors.card:ℝ) / S B j| * (n:ℝ)^(-(7/1000:ℝ))) * meanDamp n := by
      rw [mul_assoc _ _ (meanDamp n), mul_comm ((n:ℝ)^(-(7/1000:ℝ))), ← damp_base_eq hn.le]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS (meanDamp_nn _)).trans_eq (by ring)

theorem nu_nonpair_moment (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
      (∀ j ∈ s, ∀ n ∈ t j, 1 < n ∧ n.primeFactors ⊆ cell B j ∧ ¬ pairIn B j n) →
      ∑ j ∈ s, ∑ n ∈ t j, nu B n * (n:ℝ)^(θ/4) ≤ C := by
  let g := fun j : ℕ => (B.y j:ℝ)^(-(21/1000:ℝ)) * 128
  have hg : Summable g := (cells_summable B (by norm_num [β] : β < (21/1000:ℝ))).mul_right _
  have g0 : ∀ j, 0 ≤ g j := fun _ => by unfold g; positivity
  refine ⟨1 + ∑' j, g j, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg g0), ?_⟩
  intro s t h
  refine le_trans ?_ ((hg.sum_le_tsum s (fun j _ => g0 j)).trans (le_add_of_nonneg_left zero_le_one))
  apply sum_le_sum
  intro j hj
  have ht : ∀ n ∈ t j, 1 ≤ n ∧ n.primeFactors ⊆ cell B j :=
    fun n hn => ⟨(h j hj n hn).1.le, (h j hj n hn).2.1⟩
  unfold g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_damp_cell B j _ ht) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hr,hs,hp⟩ := h j hj n hn
  exact nu_nonpair_point hr hs hp

private def pairWt (n : ℕ) : ℝ := (n:ℝ)^(-(lam + θ))

private theorem pairWt_pos (n : ℕ) : 0 ≤ pairWt n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem pair_cost {B : Blocks} {j p r : ℕ}
    (hp : p ∈ cell B j) (hr : r ∈ cell B j) (h : p < r) :
    nu B (p*r) ≤ pairWt p * pairWt r := by
  have hp' := (mem_cell.mp hp).2
  have hr' := (mem_cell.mp hr).2
  have hpr := mul_ne_zero hp'.ne_zero hr'.ne_zero
  have hs : (p*r).primeFactors = {p,r} := by
    rw [Nat.primeFactors_mul hp'.ne_zero hr'.ne_zero, hp'.primeFactors, hr'.primeFactors]
    simp
  have hsub : (p*r).primeFactors ⊆ cell B j := by simp [hs,Finset.subset_iff,hp,hr]
  have hm : (1:ℝ) ≤ S B j := B.mass_lo j
  have h0 : (0:ℝ) < S B j := lt_of_lt_of_le zero_lt_one hm
  have hh : |1 - ((p*r).primeFactors.card:ℝ) / S B j| ≤ 1 := by
    rw [hs, card_pair h.ne, Nat.cast_ofNat, abs_le]
    have hd : 2/S B j ≤ 2 := div_le_self (by norm_num) hm
    have hn : 0 ≤ 2/S B j := by positivity
    constructor <;> linarith
  have hn0 : 0 < ((p*r:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpr
  have hq : 0 ≤ q (p*r) := Real.rpow_nonneg hn0.le _
  rw [nu, corr_cell B j _ hpr hsub, abs_mul, abs_of_nonneg hq]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq hh)
    (Real.rpow_nonneg hn0.le (-θ))) ?_
  unfold q pairWt
  rw [← Real.rpow_add hn0, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), neg_add]

private theorem pair_count_bound (B : Blocks) (j : ℕ) (t s : Finset ℕ)
    (hs : s ⊆ cell B j)
    (ht : ∀ n ∈ t, ∃ p ∈ s, ∃ r ∈ s, p < r ∧ n = p*r) :
    2 * ∑ n ∈ t, nu B n ≤ (∑ p ∈ s, pairWt p)^2 := by
  let V := s ×ˢ s
  let w := fun z : ℕ × ℕ => pairWt z.1 * pairWt z.2
  let f := fun (n : ℕ) (z : ℕ × ℕ) => if z.1*z.2 = n then w z else 0
  have hw (z : ℕ × ℕ) : 0 ≤ w z := mul_nonneg (pairWt_pos _) (pairWt_pos _)
  have hf (n : ℕ) (z : ℕ × ℕ) : 0 ≤ f n z := by unfold f; split; exact hw _; exact le_rfl
  calc
    _ = ∑ n ∈ t, 2 * nu B n := mul_sum ..
    _ ≤ ∑ n ∈ t, ∑ z ∈ V, f n z := by
      apply sum_le_sum
      intro n hn
      obtain ⟨p,hp,r,hr,hpr,rfl⟩ := ht n hn
      have hsub : ({(p,r),(r,p)} : Finset (ℕ × ℕ)) ⊆ V := by simp [V,Finset.subset_iff,hp,hr]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf _ z))
      have hne : (p,r) ≠ (r,p) := fun e => hpr.ne (congrArg Prod.fst e)
      rw [sum_pair hne]
      simp only [f, w, Nat.mul_comm r p, ite_true]
      have hle := pair_cost (hs hp) (hs hr) hpr
      linarith only [hle]
    _ ≤ ∑ z ∈ V, w z := by
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      unfold f
      rw [sum_ite_eq]
      split
      · exact le_rfl
      exact hw z
    _ = _ := by
      unfold V w
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul, sq]

theorem nu_pair_bound (B : Blocks) (j : ℕ) (t : Finset ℕ) (h : ∀ n ∈ t, pairIn B j n) :
    ∑ n ∈ t, nu B n ≤ 2 * (B.y j:ℝ)^(-β) := by
  have ht := pair_count_bound B j t (cell B j) (Subset.refl _) h
  have hq : S B j ≤ 2 := by
    have hs : S B j ≤ 1 + q (B.y j) := B.mass_hi j
    linarith only [hs, mean_q_small B j]
  have h1 : ∑ p ∈ cell B j, pairWt p ≤ 2 * (B.y j:ℝ)^(-θ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    unfold S
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_cell.mp hp).2.pos
    unfold pairWt q
    rw [neg_add, Real.rpow_add hp0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (cell_pos B j)
      (by exact_mod_cast (mem_cell.mp hp).1.1) (by norm_num [θ])) (by positivity)
  have hh := ht.trans (pow_le_pow_left₀ (sum_nonneg fun p _ => pairWt_pos p) h1 2)
  rw [mul_pow, ← Real.rpow_mul_natCast (cell_pos B j).le,
    show -θ * (↑(2:ℕ):ℝ) = -β by norm_num [θ, β]] at hh
  linarith only [hh]

theorem nu_pair_sharp (B : Blocks) (j : ℕ) (t s : Finset ℕ)
    (hs : s ⊆ cell B j)
    (ht : ∀ n ∈ t, ∃ p ∈ s, ∃ r ∈ s, p < r ∧ n = p*r) :
    2 * ∑ n ∈ t, nu B n ≤ S B j * ∑ p ∈ s, 1/(p:ℝ) := by
  refine (pair_count_bound B j t s hs ht).trans ?_
  have hq (p : ℕ) : 0 ≤ q p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp (p : ℕ) : 0 ≤ 1/(p:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hq p)) (sum_nonneg (fun p _ => hp p)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun p _ => hq p) (fun p _ => hp p)
  intro p hp'
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (mem_cell.mp (hs hp')).2.pos
  unfold pairWt q
  rw [← Real.rpow_mul_natCast hpos.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
  norm_num [θ, lam]

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def meanLayer (B : Blocks) (j N : ℕ) : Finset ℕ :=
  (Icc 2 N).filter (fun n => n.primeFactors ⊆ cell B j)

def meanBelow (B : Blocks) (j N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p < B.y j)

theorem mem_meanLayer {B : Blocks} {j N n : ℕ} :
    n ∈ meanLayer B j N ↔ 1 < n ∧ n ≤ N ∧ n.primeFactors ⊆ cell B j := by
  simp only [meanLayer, mem_filter, mem_Icc, and_assoc, Nat.lt_iff_add_one_le]

theorem mem_meanBelow {B : Blocks} {j N n : ℕ} :
    n ∈ meanBelow B j N ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ p ∈ n.primeFactors, p < B.y j := by
  simp only [meanBelow, mem_filter, mem_Icc, and_assoc]

private def meanPrimes (B : Blocks) (j N : ℕ) := (cell B j).filter (· ≤ N)

private def meanRecip (B : Blocks) (j N : ℕ) :=
  ∑ p ∈ meanPrimes B j N, 1 / (p:ℝ)

private theorem recip_cost (B : Blocks) (j N : ℕ) : meanRecip B j N ≤ 2 := by
  have hs : S B j ≤ 1 + q (B.y j) := B.mass_hi j
  have hs' : S B j ≤ 2 := by linarith only [hs, mean_q_small B j]
  have hsub : meanPrimes B j N ⊆ cell B j := filter_subset _ _
  unfold meanRecip
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => (show 0 ≤ q p from Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans hs')
  apply sum_le_sum
  intro p hp
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_cell.mp (hsub hp)).2.one_lt.le
  rw [one_div, ← Real.rpow_neg_one, q]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num [lam])

private theorem mean_pair_cost (B : Blocks) (j N : ℕ) :
    2 * (∑ n ∈ meanLayer B j N with pairIn B j n, nu B n) ≤
      meanRecip B j N + 2 * q (B.y j) := by
  let t := (meanLayer B j N).filter (pairIn B j)
  have hsub : meanPrimes B j N ⊆ cell B j := filter_subset _ _
  have h : 2 * ∑ n ∈ t, nu B n ≤ S B j * meanRecip B j N := by
    apply nu_pair_sharp B j t (meanPrimes B j N) hsub
    intro n hn
    obtain ⟨hn, p,hp,r,hr,hpr,he⟩ := mem_filter.mp hn
    have h0 := (mem_meanLayer.mp hn).1
    have hnN := (mem_meanLayer.mp hn).2.1
    have hpN : p ≤ N := (Nat.le_of_dvd (show 0 < n by omega)
      (by rw [he]; exact dvd_mul_right p r)).trans hnN
    have hrN : r ≤ N := (Nat.le_of_dvd (show 0 < n by omega)
      (by rw [he]; exact dvd_mul_left r p)).trans hnN
    exact ⟨p,mem_filter.mpr ⟨hp,hpN⟩,r,mem_filter.mpr ⟨hr,hrN⟩,hpr,he⟩
  have hq : 0 ≤ q (B.y j) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ meanRecip B j N := sum_nonneg fun _ _ => by positivity
  have hs : S B j ≤ 1 + q (B.y j) := B.mass_hi j
  exact h.trans (by nlinarith only [hs,hq,hr,recip_cost B j N])

private theorem mean_recip_total (B : Blocks) (s : Finset ℕ) (N : ℕ) :
    (∑ j ∈ s, meanRecip B j N) ≤
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, 1/(p:ℝ) := by
  let t := fun j => meanPrimes B j N
  have hd : (s:Set ℕ).PairwiseDisjoint t := by
    intro i _ j _ h
    exact (cell_disjoint B h).mono (filter_subset _ _) (filter_subset _ _)
  have hsub : s.biUnion t ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    obtain ⟨h,hpN⟩ := mem_filter.mp hj
    have pp := (mem_cell.mp h).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,hpN⟩,pp⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) hsub
    (fun _ _ _ => by positivity)
  rw [sum_biUnion hd] at ht
  exact ht

theorem nu_le_extra (B : Blocks) {n : ℕ} (hn : 1 ≤ n) :
    nu B n ≤ nu B n * (n:ℝ)^(θ/4) :=
  le_mul_of_one_le_right (nu_nonneg B n)
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num [θ]))

private theorem mean_layer_total (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ s : Finset ℕ,
      (∑ j ∈ s, ∑ n ∈ meanLayer B j ⌊x⌋₊, nu B n) ≤
        C + Real.log (Real.log (2+x))/2 := by
  obtain ⟨D,hD,hP⟩ := prime_harmonic
  obtain ⟨E,hE,hE'⟩ := nu_nonpair_moment B
  have hg : Summable (fun j => q (B.y j)) :=
    cells_summable B (by norm_num [lam,β] : β < lam)
  have h0 (j : ℕ) : 0 ≤ q (B.y j) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨D/2 + E + ∑' j, q (B.y j), add_pos_of_pos_of_nonneg
    (by positivity) (tsum_nonneg h0), ?_⟩
  intro x hx s
  let N := ⌊x⌋₊
  let z := fun j => (meanLayer B j N).filter (fun n => ¬ pairIn B j n)
  have hn : (∑ j ∈ s, ∑ n ∈ z j, nu B n) ≤ E := by
    apply le_trans (b := ∑ j ∈ s, ∑ n ∈ z j, nu B n * (n:ℝ)^(θ/4))
    · refine sum_le_sum (fun j _ => sum_le_sum (fun n h => nu_le_extra B ?_))
      exact (mem_meanLayer.mp (mem_filter.mp h).1).1.le
    apply hE'
    intro j _ n h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    have hs := mem_meanLayer.mp h1
    exact ⟨hs.1,hs.2.2,h2⟩
  have hp : 2 * (∑ j ∈ s, ∑ n ∈ meanLayer B j N with pairIn B j n, nu B n) ≤
      (∑ j ∈ s, meanRecip B j N) + 2 * ∑ j ∈ s, q (B.y j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => mean_pair_cost B j N
  have hrec := (mean_recip_total B s N).trans (hP x hx)
  have hc := hg.sum_le_tsum s (fun j _ => h0 j)
  have heq : (∑ j ∈ s, ∑ n ∈ meanLayer B j N, nu B n) =
      (∑ j ∈ s, ∑ n ∈ meanLayer B j N with pairIn B j n, nu B n) +
      (∑ j ∈ s, ∑ n ∈ z j, nu B n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_filter_add_sum_filter_not _ _ _).symm
  rw [heq]
  linarith only [hp,hn,hrec,hc]

private theorem mean_below_step (B : Blocks) (j N : ℕ) :
    (∑ n ∈ meanBelow B (j+1) N, nu B n) ≤
      (1 + ∑ n ∈ meanLayer B j N, nu B n) * ∑ n ∈ meanBelow B j N, nu B n := by
  let R := insert 1 (meanLayer B j N)
  let D := R ×ˢ meanBelow B j N
  have hD : ∀ n ∈ meanBelow B (j+1) N, ∃ z ∈ D,
      z.1 * z.2 = n ∧ nu B n = nu B z.1 * nu B z.2 := by
    intro n hn
    obtain ⟨hn0,hN,hp⟩ := mem_meanBelow.mp hn
    have hn' := Nat.ne_of_gt hn0
    obtain ⟨a,b,he,ha,hb,hν⟩ := corr_split B j n hn'
    have hab : a ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (he ▸ hn')
    have hda : a ∣ n := ⟨b,he⟩
    have hdb : b ∣ n := ⟨a,he.trans (Nat.mul_comm ..)⟩
    have haR : a ∈ R := by
      rcases eq_or_lt_of_le (show 1 ≤ a from Nat.pos_of_ne_zero hab.1) with h|h
      · exact mem_insert.mpr (Or.inl h.symm)
      exact mem_insert_of_mem (mem_meanLayer.mpr ⟨h,(Nat.le_of_dvd hn0 hda).trans hN,ha⟩)
    have hbR : b ∈ meanBelow B j N := by
      refine mem_meanBelow.mpr ⟨Nat.pos_of_ne_zero hab.2,(Nat.le_of_dvd hn0 hdb).trans hN,?_⟩
      intro p h
      by_contra! hh
      have hle := hp p (Nat.primeFactors_mono hdb hn' h)
      exact disjoint_left.mp hb h (mem_cell.mpr ⟨⟨hh,hle⟩,Nat.prime_of_mem_primeFactors h⟩)
    refine ⟨(a,b),mem_product.mpr ⟨haR,hbR⟩,he.symm,?_⟩
    rw [he] at hν ⊢
    exact nu_split hν
  choose! z hz hprod hnu using hD
  have hi : Set.InjOn z ↑(meanBelow B (j+1) N) := by
    intro n hn m hm e
    exact (hprod n hn).symm.trans ((congrArg (fun u : ℕ × ℕ => u.1*u.2) e).trans (hprod m hm))
  have hsub : (meanBelow B (j+1) N).image z ⊆ D := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact hz n hn
  refine le_trans (b := ∑ p ∈ D, nu B p.1 * nu B p.2) ?_ ?_
  · exact sum_le_sum_of_injOn z hi hsub (fun n hn => (hnu n hn).le)
      (fun _ _ _ => mul_nonneg (nu_nonneg _ _) (nu_nonneg _ _))
  have h1 : nu B 1 = 1 := by
    rw [nu, corr_head B 1 one_ne_zero (by simp)]
    simp [q]
  have hn : 1 ∉ meanLayer B j N := by simp [mem_meanLayer]
  unfold D R
  rw [sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul, sum_insert hn, h1]

private theorem mean_initial_bound (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ),
      (∑ n ∈ meanBelow B k N, nu B n) ≤
        C * Real.exp (∑ j ∈ range k, ∑ n ∈ meanLayer B j N, nu B n) := by
  obtain ⟨C,hC,h⟩ := nu_head_moment B
  refine ⟨C,hC,?_⟩
  intro N k
  induction k with
  | zero =>
    rw [range_zero, sum_empty, Real.exp_zero, mul_one]
    have hx : ∀ n ∈ meanBelow B 0 N, 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p < B.y 0 :=
      fun n hn => ⟨(mem_meanBelow.mp hn).1,(mem_meanBelow.mp hn).2.2⟩
    exact (sum_le_sum fun n hn => nu_le_extra B (hx n hn).1).trans (h _ hx)
  | succ k ih =>
    rw [sum_range_succ, Real.exp_add, ← mul_assoc, mul_comm (_ * _)]
    refine (mean_below_step B k N).trans (mul_le_mul ?_ ih
      (sum_nonneg (fun _ _ => nu_nonneg _ _)) (Real.exp_pos _).le)
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem nu_initial (B : Blocks) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ t : Finset ℕ,
      (∀ n ∈ t, 1 ≤ n ∧ (n:ℝ) ≤ x) →
      ∑ n ∈ t, nu B n ≤ C * Real.sqrt (Real.log (2+x)) := by
  obtain ⟨A,hA,hA'⟩ := mean_initial_bound B
  obtain ⟨C,_,hC⟩ := mean_layer_total B
  refine ⟨A * Real.exp C, by positivity, ?_⟩
  intro x hx t ht
  let N := ⌊x⌋₊
  have hsub : t ⊆ meanBelow B (N+1) N := by
    intro n hn
    have hnN : n ≤ N := Nat.le_floor (ht n hn).2
    refine mem_meanBelow.mpr ⟨(ht n hn).1, hnN, ?_⟩
    intro p hp
    exact (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hnN)).trans_le
      (B.mono.id_le _)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => nu_nonneg B n)).trans
    ((hA' N _).trans ?_)
  have hl : 0 < Real.log (2+x) := Real.log_pos (by linarith)
  rw [mul_assoc, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl, ← Real.exp_add, mul_one_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hC x hx _)) hA.le

end BH01

end
