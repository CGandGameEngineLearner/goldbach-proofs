import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy


/- The two elementary prime estimates from BinaryShiftShortMixedEnergy
   bound the sum of log p / p up to and beyond the cutoff log n. -/
section
open Real Finset Filter Conjectures.Goldbach.ShiftPairSieve.Foundation

private theorem gzWeight (d n : ℕ) (hd : 0 < d) (hdn : d ≤ n)
    (hn : 1 ≤ Real.log n) :
    (∑ p ∈ d.primeFactors, Real.log (p:ℝ)/(p:ℝ)) ≤
      2*Real.log (Real.log n) + 1 := by
  let x := Real.log n
  let S := d.primeFactors
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hn
  have fy : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff xp.le).mpr (by simpa using hn)
  have small :
      (∑ p ∈ S.filter (fun p => p ≤ ⌊x⌋₊), Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log x := by
    apply le_trans _ ((CentralSelberg.weighted_harmonic _ fy).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le xp.le)) (by norm_num)))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨pm,ps⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨ps,Nat.prime_of_mem_primeFactors pm⟩
    · intro p hp _
      have one : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      exact div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _)
  have lg (p : ℕ) (hp : p ∈ S) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have large :
      (∑ p ∈ S.filter (fun p => ¬p ≤ ⌊x⌋₊), Real.log (p:ℝ)/(p:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬p ≤ ⌊x⌋₊), Real.log (p:ℝ)/x := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pm,ps⟩ := mem_filter.mp hp
        exact div_le_div_of_nonneg_left (lg _ pm) xp
          (le_of_not_ge (fun h => ps ((Nat.le_floor_iff xp.le).mpr h)))
      _ ≤ ∑ p ∈ S, Real.log p/x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p hp _ => div_nonneg (lg p hp) xp.le)
      _ ≤ 1 := by
        rw [← sum_div, div_le_one xp]
        exact (CentralSelberg.prime_log_mass _ hd).trans
          (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdn))
  exact (sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊x⌋₊)
      (fun p => Real.log p / (p:ℝ))).symm.le.trans (add_le_add small large)

private theorem gzPartial (δ : ℝ) (hδ : 0 < δ) (T : ℕ)
    (hT : Real.exp (3/δ) < T) (d : ℕ) :
    Real.log (CentralSelberg.singular d) ≤ ((T:ℝ)+1) +
      δ * ∑ p ∈ d.primeFactors, Real.log p / (p:ℝ) := by
  let S := d.primeFactors.filter (fun p => 2 < p)
  let a := fun p : ℕ => 1 + 1/((p:ℝ)-2)
  have pp (p : ℕ) (hp : p ∈ S) : (3:ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p from (mem_filter.mp hp).2)
  have step (p : ℕ) (hp : p ∈ S) : 0 < (p:ℝ)-2 := by linarith [pp p hp]
  have pos (p : ℕ) (hp : p ∈ S) : 0 < a p := by
    have := step p hp
    unfold a
    positivity
  have first (p : ℕ) (hp : p ∈ S) : Real.log (a p) ≤ 1/((p:ℝ)-2) := by
    exact (Real.log_le_sub_one_of_pos (pos _ hp)).trans_eq (add_sub_cancel_left _ _)
  have init :
      (∑ p ∈ S.filter (fun p => p ≤ T), Real.log (a p)) ≤ ((T:ℝ)+1) := by
    have sub : S.filter (fun p => p ≤ T) ⊆ range (T+1) :=
      fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => p ≤ T), (1:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have pm := (mem_filter.mp hp).1
        exact (first _ pm).trans ((div_le_one (step _ pm)).mpr (by linarith [pp p pm]))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (card_le_card sub).trans (card_range _).le
  have tail :
      (∑ p ∈ S.filter (fun p => ¬p ≤ T), Real.log (a p)) ≤
        δ * ∑ p ∈ d.primeFactors, Real.log p / (p:ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬p ≤ T), δ * (Real.log p / (p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pm,pt⟩ := mem_filter.mp hp
        have pl := pp p pm
        have ph : 0 < (p:ℝ) := by linarith
        have e : Real.exp (3/δ) < p :=
          hT.trans (by exact_mod_cast lt_of_not_ge pt)
        have big := (div_lt_iff₀ hδ).mp ((Real.lt_log_iff_exp_lt ph).mpr e)
        apply (first _ pm).trans
        rw [← mul_div_assoc,div_le_div_iff₀ (step _ pm) ph]
        nlinarith only [pl, mul_le_mul_of_nonneg_right big.le (step p pm).le]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans (filter_subset _ _)
        · intro p hp _
          have lg : 0 ≤ Real.log p :=
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
          positivity
  change Real.log (∏ p ∈ S, a p) ≤ _
  rw [Real.log_prod (fun p hp => (pos _ hp).ne'),
    ← sum_filter_add_sum_filter_not S (fun p => p ≤ T)]
  exact add_le_add init tail

private theorem gzSingular (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 0 < d → d ≤ n →
      4114 * CentralSelberg.singular d ≤ (c/2) * (Real.log n)^ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (Real.exp (3/(ε/4)))
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp lim
  let C := Real.log 4114 + ((T:ℝ)+1) + ε/4 - Real.log (c/2)
  apply eventually_atTop.mp
  filter_upwards [lim.eventually (eventually_ge_atTop 1),
    lim'.eventually (eventually_ge_atTop (C/(ε/2)))] with n hn hln
  intro d hd hdn
  have a : 0 < CentralSelberg.singular d :=
    lt_of_lt_of_le zero_lt_one (CentralSelberg.singular_one_le d)
  have b : 0 < Real.log n := lt_of_lt_of_le zero_lt_one hn
  have upper := (gzPartial _ hδ T hT d).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gzWeight d n hd hdn hn) hδ.le))
  have room : C ≤ Real.log (Real.log n) * (ε/2) :=
    (div_le_iff₀ (by positivity : 0 < ε/2)).mp hln
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) a.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow b]
  unfold C at room
  linarith only [room,upper]

end
/- The pair estimate and the prime weight estimates are from
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. The proof covers each
   point by a nonzero shift arising from the convolution identity. -/

open Finset
open scoped Classical

private def gzHit (B : Finset ℕ) (h : ℤ) : Finset ℕ :=
  B.filter fun p => ∃ q ∈ B, q ≠ p ∧ (q : ℤ) = (p : ℤ) + h

private theorem gzCover {P W B : Finset ℕ} {C D : Finset ℤ} {f g : ℤ → ℤ}
    (hd : Disjoint P W) (hs : P ∪ W ⊆ B)
    (he : ∀ z : ℤ,
      (∑ t ∈ C, ∑ p ∈ P, if t + (p : ℤ) = z then f t else 0) =
      (∑ u ∈ D, ∑ w ∈ W, if u + (w : ℤ) = z then g u else 0))
    {t : ℤ} (ht : t ∈ C) (hf : f t ≠ 0) :
    P ⊆ (C ∪ D).biUnion (fun u => gzHit B (t-u)) := by
  intro p hp
  by_contra hn
  have uniq (u : ℤ) (hu : u ∈ C ∪ D) (q : ℕ) (hq : q ∈ P ∪ W)
      (eq : u + (q : ℤ) = t + (p : ℤ)) : q = p := by
    by_contra hqp
    apply hn
    refine mem_biUnion.mpr ⟨u, hu, ?_⟩
    exact mem_filter.mpr ⟨hs (mem_union_left _ hp), q, hs hq, hqp, by omega⟩
  have hl : (∑ u ∈ C, ∑ q ∈ P, if u + (q : ℤ) = t + (p : ℤ) then f u else 0) =
      f t := by
    rw [sum_eq_single_of_mem t ht]
    · rw [sum_eq_single_of_mem p hp]
      · simp
      · intro q _ hq
        exact ite_eq_right (by omega)
    · intro u hu hne
      apply sum_eq_zero
      intro q hq
      apply ite_eq_right
      intro h
      have := uniq u (mem_union_left _ hu) q (mem_union_left _ hq) h
      omega
  have hr : (∑ u ∈ D, ∑ q ∈ W, if u + (q : ℤ) = t + (p : ℤ) then g u else 0) =
      0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro q hq
    apply ite_eq_right
    intro h
    have hqp := uniq u (mem_union_right _ hu) q (mem_union_right _ hq) h
    exact disjoint_left.mp hd hp (hqp ▸ hq)
  exact hf (hl.symm.trans ((he _).trans hr))

private theorem gzBudget {P B : Finset ℕ} {C D : Finset ℤ} {t : ℤ}
    {L R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ h : ℤ, ((gzHit B h).card : ℝ) * L^2 ≤ R)
    (hp : P ⊆ (C ∪ D).biUnion (fun u => gzHit B (t-u))) :
    (P.card : ℝ) * L^2 ≤ ((C.card : ℝ) + D.card) * R := by
  have hs : P.card ≤ ∑ u ∈ C ∪ D, (gzHit B (t-u)).card :=
    (card_le_card hp).trans card_biUnion_le
  calc
    (P.card : ℝ) * L^2 ≤ (∑ u ∈ C ∪ D, ((gzHit B (t-u)).card : ℝ)) * L^2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
    _ = ∑ u ∈ C ∪ D, ((gzHit B (t-u)).card : ℝ) * L^2 := sum_mul _ _ _
    _ ≤ ∑ _u ∈ C ∪ D, R := sum_le_sum fun u _ => hb _
    _ = ((C ∪ D).card : ℝ) * R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((C.card : ℝ) + D.card) * R := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le C D) hr

open Conjectures.Goldbach.ShiftPairSieve.Foundation

private theorem gzPair {n : ℕ} (hn : 1024 ≤ n) {B : Finset ℕ}
    (hB : ∀ p ∈ B, 1 ≤ p ∧ 2*p < n ∧ (n-p).Prime)
    {R : ℝ} (hr : 0 ≤ R)
    (hpairs : ∀ d b : ℕ, 0 < d → 2 ∣ d →
      (((Ico (d+b) (d+b+n)).filter (fun x => x.Prime ∧ (x-d).Prime)).card : ℝ) *
        (Real.log n)^2 ≤ 4114*(n : ℝ)*CentralSelberg.singular d)
    (hs : ∀ d : ℕ, 0 < d → d ≤ n → 4114*(n : ℝ)*CentralSelberg.singular d ≤ R)
    (h : ℤ) : ((gzHit B h).card : ℝ) * (Real.log n)^2 ≤ R := by
  by_cases he : (gzHit B h).Nonempty
  · let d := h.natAbs
    have hd : 0 < d ∧ d ≤ n ∧ 2 ∣ d := by
      obtain ⟨p, hp⟩ := he
      obtain ⟨hp, q, hq, hne, heq⟩ := mem_filter.mp hp
      obtain ⟨_, hpn, hpp⟩ := hB p hp
      obtain ⟨_, hqn, hqp⟩ := hB q hq
      obtain ⟨a, ha⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨b, hb⟩ := hqp.odd_of_ne_two (by omega)
      unfold d
      omega
    have hcard : (gzHit B h).card ≤
        ((Ico (d+0) (d+0+n)).filter (fun x => x.Prime ∧ (x-d).Prime)).card := by
      refine card_le_card_of_injOn (fun p => n-p + (-h).toNat) ?_ ?_
      · intro p hp
        obtain ⟨hp, q, hq, hne, heq⟩ := mem_filter.mp hp
        obtain ⟨hpl, hpn, hpp⟩ := hB p hp
        obtain ⟨hql, hqn, hqp⟩ := hB q hq
        apply mem_filter.mpr
        constructor
        · apply mem_Ico.mpr
          dsimp only
          unfold d
          omega
        · change (n-p + (-h).toNat).Prime ∧ (n-p + (-h).toNat - d).Prime
          by_cases hh : 0 ≤ h
          · rwa [show n-p + (-h).toNat = n-p by omega, show n-p-d = n-q by unfold d; omega,
              and_iff_right hpp]
          · rwa [show n-p + (-h).toNat = n-q by omega, show n-q-d = n-p by unfold d; omega,
              and_iff_right hqp]
      · intro p hp q hq heq
        have hpn := (hB p (mem_filter.mp hp).1).2.1
        have hqn := (hB q (mem_filter.mp hq).1).2.1
        dsimp only at heq
        omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans
      ((hpairs d 0 hd.1 hd.2.2).trans (hs d hd.1 hd.2.1))
  · simpa only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul] using hr

theorem Conjectures.TriangleLogSaving.Gz07 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let cert := fun (P W : Finset ℕ) (C D : Finset ℤ) (f g : ℤ → ℤ) =>
  C.Nonempty ∧ D.Nonempty ∧ (∀ t ∈ C, f t ≠ 0) ∧ (∀ u ∈ D, g u ≠ 0) ∧
  ∀ z : ℤ,
    (∑ t ∈ C, ∑ p ∈ P, if t + (p:ℤ) = z then f t else 0) =
    (∑ u ∈ D, ∑ w ∈ W, if u + (w:ℤ) = z then g u else 0)
∀ P W : Finset ℕ, P.Nonempty → W.Nonempty → Disjoint P W → P ∪ W ⊆ B →
 c*n ≤ ((P ∪ W).card:ℝ)*L →
 ∀ (C D : Finset ℤ) (f g : ℤ → ℤ), cert P W C D f g →
 L^((1:ℝ)-ε) ≤ (C.card:ℝ) + D.card) := by
  intro c ε hc he
  obtain ⟨N, hN⟩ := gzSingular c ε hc he
  obtain ⟨M, hM⟩ := Goldbach.ShortShift.pairs
  refine ⟨max N M, ?_⟩
  intro n hn hmin _ L I B cert P W _ _ hd hs hm C D f g hcert
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩, hf, hg, heq⟩ := hcert
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let R := (c/2)*(n : ℝ)*L^ε
  have hr : 0 ≤ R := by unfold R; positivity
  have hb : ∀ h : ℤ, ((gzHit B h).card : ℝ) * L^2 ≤ R := by
    apply gzPair hmin _ hr (hM n (by omega))
    · intro d hpos hle
      calc
        4114*(n : ℝ)*CentralSelberg.singular d =
            (4114 * CentralSelberg.singular d) * (n : ℝ) := by ring
        _ ≤ ((c/2)*L^ε)*(n : ℝ) :=
          mul_le_mul_of_nonneg_right (hN n (by omega) d hpos hle) hp.le
        _ = R := by unfold R; ring
    · intro p h
      obtain ⟨hi, hpr⟩ := mem_filter.mp h
      obtain ⟨hi, _, hn'⟩ := mem_filter.mp hi
      exact ⟨(mem_Icc.mp hi).1, hn', hpr⟩
  have hP := gzBudget hr hb (gzCover hd hs heq ht (hf t ht))
  have hs' : W ∪ P ⊆ B := by rw [union_comm]; exact hs
  have heq' := fun z => (heq z).symm
  have hW := gzBudget hr hb (gzCover hd.symm hs' heq' hu (hg u hu))
  have hpos : 0 < L^ε := Real.rpow_pos_of_pos hl _
  rw [Real.rpow_sub hl, Real.rpow_one, div_le_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (mul_pos hc hp)
  calc
    c*(n : ℝ)*L ≤ ((P ∪ W).card : ℝ)*L*L :=
      mul_le_mul_of_nonneg_right hm hl.le
    _ = (P.card : ℝ)*L^2 + (W.card : ℝ)*L^2 := by
      rw [card_union_of_disjoint hd, Nat.cast_add]
      ring
    _ ≤ ((C.card : ℝ) + D.card)*R + ((D.card : ℝ) + C.card)*R := add_le_add hP hW
    _ = c*(n : ℝ)*(((C.card : ℝ)+D.card)*L^ε) := by unfold R; ring
