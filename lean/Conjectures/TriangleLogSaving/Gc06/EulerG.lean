import Conjectures.TriangleLogSaving.Gc06.Mist

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Using the verified GreenTao SelbergWeights construction.
open Finset GreenTao
open scoped Classical
noncomputable section
namespace TileC

private theorem gp {W y p : ℕ} (hp : p ∈ gateP W y) : p.Prime ∧ p ≤ y :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).symm

private theorem subP {W R y d : ℕ} (hd : d ∈ selbergSupp (sieveV W R y) R) :
    d.primeFactors ⊆ gateP W y := by
  simp only [selbergSupp, mem_filter, mem_Icc] at hd
  intro p hp
  obtain ⟨h, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hn := h.coprime_iff_not_dvd.mp (hd.2.2.coprime_dvd_left hpd)
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, h⟩, fun hw =>
    hn (dvd_trans hw (dividesV _ _ _))⟩
  by_contra! hy
  apply hn
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hd.1.1 hpd).trans hd.1.2, h⟩, hy⟩)) _

private theorem expansion (W R y : ℕ) :
    selbergG (sieveV W R y) R =
      ∑ s ∈ (gateP W y).powerset.filter (fun s => (∏ p ∈ s, p) ≤ R),
        ∏ p ∈ s, (1 / ((p:ℝ)-1)) := by
  unfold selbergG
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    have hs := subP hd
    simp only [mem_filter, mem_Icc] at hd
    exact mem_filter.mpr ⟨mem_powerset.mpr hs, by
      rw [Nat.prod_primeFactors_of_squarefree hd.2.1]; exact hd.1.2⟩
  · intro d hd e he h
    simp only [mem_filter] at hd he
    simpa only [Nat.prod_primeFactors_of_squarefree hd.2.1,
      Nat.prod_primeFactors_of_squarefree he.2.1] using
      congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h
  · intro s hs
    obtain ⟨hs, hr⟩ := mem_filter.mp hs
    have h := mem_powerset.mp hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun _ ha => (gp (h ha)).1
    have hf := Nat.primeFactors_prod hp
    refine ⟨∏ p ∈ s, p, ?_, hf⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨prod_pos (fun p ha => (hp p ha).pos), hr⟩,
      by simpa only [hf] using Nat.squarefree_prod_primeFactors (∏ p ∈ s, p), ?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro p ha
    apply (hp p ha).coprime_iff_not_dvd.mpr
    apply (hp p ha).not_dvd_mul (mem_filter.mp (h ha)).2
    intro hd
    obtain ⟨q,hq,hpq⟩ := ((hp p ha).prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hq,hy⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq (hp p ha) (Nat.mem_primesLE.mp hq).2).mp hpq
    exact (not_lt_of_ge (gp (h ha)).2) (he.symm ▸ hy)
  · intro d hd
    simp only [mem_filter] at hd
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd.2.1,
      Nat.div_self hd.2.1.ne_zero.bot_lt, one_mul, Nat.cast_prod, prod_div_distrib, prod_const_one]
    congr 1
    exact prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem fogDom (k w N b : ℕ) (x : ZMod N) :
    0 ≤ fog k w N b x ∧ fog k w N b x ≤ mixNu k w N (fogV k w N) b x := by
  unfold fog
  split
  next h =>
    refine ⟨selbergG_nonneg _ _, ?_⟩
    unfold mixNu mixVal
    by_cases hr : 1 ≤ gtR k N
    · rw [selbergSum, sum_eq_single_of_mem 1, selbergLam_one _ _ hr, one_pow, mul_one]
      · simp [selbergSupp, hr]
      · intro d hd hne
        obtain ⟨hs,hdiv⟩ := mem_filter.mp hd
        exfalso
        apply h d.minFac (subP hs (Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime hne, Nat.minFac_dvd _, (mem_filter.mp hs).2.1.ne_zero⟩))
        exact dvd_trans (Nat.minFac_dvd _) hdiv
    · have hz : gtR k N = 0 := by omega
      simp [hz, selbergG, TZPS.sqfHarmonic]
  next => exact ⟨le_rfl, mixNonneg _ _ _ _ _ _⟩

private theorem scaleEq (W y : ℕ) (a : ℝ) :
    (∑ s ∈ (gateP W y).powerset, a^s.card * ∏ p ∈ s, (1 / ((p:ℝ)-1))) *
      countRate W y = ∏ p ∈ gateP W y, (1 + (a-1)/(p:ℝ)) := by
  have he : (∑ s ∈ (gateP W y).powerset, a^s.card * ∏ p ∈ s, (1 / ((p:ℝ)-1))) =
      ∏ p ∈ gateP W y, (1 + a * (1 / ((p:ℝ)-1))) := by
    rw [prod_one_add]
    simp only [prod_mul_distrib, prod_const]
  rw [he, countRate, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (gp hp).1.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p - 1 := by linarith
  field_simp
  ring

theorem eulerG {W R y m : ℕ} (hw : 0 < W) (hm : y^m ≤ R) (hy : y ≤ R) (hr : 0 < R) :
   (1 - (∏ p ∈ gateP W y, (1 + 2/(p:ℝ))) / 2^m) ≤
    selbergG (sieveV W R y) R * countRate W y ∧
    selbergG (sieveV W R y) R * countRate W y ≤ 1 := by
  have _ := hw
  have _ := hy
  let P := gateP W y
  let t := fun s : Finset ℕ => ∏ p ∈ s, (1 / ((p:ℝ)-1))
  have ht : ∀ s ∈ P.powerset, 0 ≤ t s := by
    intro s hs
    refine prod_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact_mod_cast (gp (mem_powerset.mp hs hp)).1.one_le
  have hc : 0 ≤ countRate W y := by
    refine prod_nonneg fun p hp => sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by exact_mod_cast (gp hp).1.one_le) |>.trans ?_)
    norm_num
  have h1 : (∑ s ∈ P.powerset, t s) * countRate W y = 1 := by
    simpa [P,t] using scaleEq W y 1
  have h2 := scaleEq W y 2
  norm_num at h2
  rw [expansion]
  constructor
  · have hb : (∑ s ∈ P.powerset, t s) ≤
        (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R), t s) +
        (∑ s ∈ P.powerset, (2:ℝ)^s.card * t s) / 2^m := by
      rw [sum_filter, sum_div, ← sum_add_distrib]
      apply sum_le_sum
      intro s hs
      have h := ht s hs
      split
      · exact le_add_of_nonneg_right (by positivity)
      next hR =>
        have hlt : m < s.card := by
          by_contra! hm'
          apply hR
          have hle : ∀ p ∈ s, p ≤ y := fun p hp => (gp (mem_powerset.mp hs hp)).2
          have hy' : 0 < y := by
            by_cases hs' : s.Nonempty
            · obtain ⟨p,hp⟩ := hs'
              exact (gp (mem_powerset.mp hs hp)).1.pos.trans_le (hle p hp)
            · rw [not_nonempty_iff_eq_empty.mp hs', prod_empty] at hR
              omega
          calc
            _ ≤ ∏ _p ∈ s, y := prod_le_prod hle
            _ = y^s.card := prod_const _
            _ ≤ y^m := Nat.pow_le_pow_right hy' hm'
            _ ≤ R := hm
        rw [zero_add, le_div_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt.le) h
    have hh := mul_le_mul_of_nonneg_right hb hc
    rw [h1, add_mul, div_mul_eq_mul_div] at hh
    apply sub_le_iff_le_add.mpr
    apply hh.trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (∑ s ∈ P.powerset, (2:ℝ)^s.card * t s) * countRate W y =
      ∏ p ∈ P, (1 + 1/(p:ℝ)) by simpa [P,t] using h2]
    change (∏ p ∈ P, (1 + 1/(p:ℝ))) ≤ ∏ p ∈ P, (1 + 2/(p:ℝ))
    gcongr
    norm_num
  · apply le_trans _ h1.le
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s hs _ => ht s hs) hc

end TileC
