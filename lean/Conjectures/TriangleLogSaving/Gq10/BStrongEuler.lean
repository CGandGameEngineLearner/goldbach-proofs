import Conjectures.TriangleLogSaving.Gr05.AP

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 StrongEuler with its original credits.
-- Adapted from our verified Gr05 Euler.
-- Euler factors adapted from our GV06 Tot and GW09 Tot, with credit to
-- kamyururi's Gu01 for the earlier product estimates.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD.StrongAux
open Crown

private def absentP (N m : ℕ) := m.primeFactors.filter fun p => Y N < p

private theorem densityBounds (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < den S ∧ den S ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ S) : 0 < 1-1/(p:ℝ) :=
    sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt))
  exact ⟨prod_pos h, prod_le_one₀ (fun p hp => (h p hp).le)
    (fun p _ => sub_le_self _ (by positivity))⟩

private theorem denTot (m : ℕ) : (m.totient:ℝ) = m * den m.primeFactors := by
  have hprod : 0 < ∏ p ∈ m.primeFactors, (p:ℝ) :=
    prod_pos fun _ hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors m)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  rw [← mul_left_inj' hprod.ne', he, mul_assoc, den, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_sub hp'.one_le, Nat.cast_one, sub_mul, one_mul,
    div_mul_cancel₀ _ (by exact_mod_cast hp'.ne_zero)]

private theorem eulerFactor {N m : ℕ} (hm : 0 < m) :
    cash N * den (ban N m) / m = 1/(m.totient:ℝ) * den (absentP N m) := by
  let S := m.primeFactors.filter (fun p => p ≤ Y N)
  have hs : S = (Y N).primesLE.filter (fun p => p ∣ m) := by
    ext p
    simp only [S, mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    have := hm.ne'
    tauto
  have hp : den m.primeFactors = den S * den (absentP N m) := by
    unfold den S absentP
    simp only [← not_le]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  have hall : den S * den (ban N m) = den (Y N).primesLE := by
    rw [hs]
    exact prod_filter_mul_prod_filter_not _ _ _
  have hcash : cash N * den (Y N).primesLE = 1 := by
    rw [cash,den,← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have h1 : 0 < (p:ℝ) - 1 := by linarith
    have h2 : 0 < (p:ℝ) := by linarith
    field_simp
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  rw [one_div, inv_mul_eq_div, div_eq_div_iff (by positivity) ht.ne', denTot, hp]
  rw [← hall] at hcash
  linear_combination (m * den (absentP N m)) * hcash

private theorem tailDense {N m : ℕ} (hy : 0 < (Y N:ℝ)) :
    1 - den (absentP N m) ≤ ((absentP N m).card:ℝ) / Y N := by
  suffices ∀ S ⊆ absentP N m, 1 - den S ≤ (S.card:ℝ) / Y N from this _ (Subset.refl _)
  intro S hs
  induction S using Finset.induction_on with
  | empty => simp [den]
  | @insert p S hp ih =>
    have hs' := (subset_insert p S).trans hs
    have h := (densityBounds S (fun _ hq => Nat.prime_of_mem_primeFactors
      (mem_filter.mp (hs' hq)).1)).2
    have hpy := (mem_filter.mp (hs (mem_insert_self p S))).2
    have hh := one_div_le_one_div_of_le hy (show (Y N:ℝ) ≤ p by exact_mod_cast hpy.le)
    have he : den (insert p S) = (1-1/(p:ℝ))*den S := prod_insert hp
    rw [he, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,add_div]
    linarith only [ih hs',hh,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1/p by positivity)]

private theorem tailSize {N m : ℕ} (hm : 0 < m) (hmn : m ≤ N) :
    ((absentP N m).card:ℝ) ≤ 2 * level N := by
  have hb : 2^m.primeFactors.card ≤ N := by
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ _ := (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hmn
  have hh := log_le_log (by positivity : (0:ℝ)<2^m.primeFactors.card)
    (show (2:ℝ)^m.primeFactors.card ≤ N by exact_mod_cast hb)
  rw [log_pow] at hh
  have hc : (absentP N m).card ≤ m.primeFactors.card := card_filter_le _ _
  unfold level
  linarith only [hh,show ((absentP N m).card:ℝ) ≤ m.primeFactors.card by exact_mod_cast hc,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m.primeFactors.card),
    Nat.cast_nonneg (α := ℝ) m.primeFactors.card]

private theorem residueBound {d q : ℕ} (hd : 0 < d) (I : Finset ℕ)
    (ht : ∀ t ∈ I, t < d*q) (he : ∀ a ∈ I, ∀ b ∈ I, a ≡ b [MOD d]) :
    I.card ≤ q := by
  rw [← card_range q]
  apply card_le_card_of_injOn (fun i => i/d)
  · intro t ht'
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact ht t ht'))
  · intro a ha b hb e
    change a/d = b/d at e
    have h : a % d = b % d := he a ha b hb
    exact (Nat.mod_add_div a d).symm.trans (by rw [e,h,Nat.mod_add_div])

private theorem badCount {N d q b : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hy : 0 < (Y N:ℝ)) (hs : ∀ p ∈ d.primeFactors, p ≤ Y N) :
    let m := d*q
    let J := (range m).filter (fun t => t % d = b % d)
    (((J.filter (fun t => ok N m t ∧ ¬t.Coprime m)).card):ℝ) ≤
      ((absentP N m).card:ℝ) * (q / (Y N:ℝ)) := by
  intro m J
  let T := absentP N m
  let W (p : ℕ) := J.filter (fun t => p ∣ t)
  have hsub : J.filter (fun t => ok N m t ∧ ¬t.Coprime m) ⊆ T.biUnion W := by
    intro t ht
    obtain ⟨ht,ho,hn⟩ := mem_filter.mp ht
    obtain ⟨p,hp,hpt,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpy : Y N < p := lt_of_not_ge fun h => ho p (Nat.mem_primesLE.mpr ⟨h,hp⟩) hpm hpt
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hpm,(Nat.mul_pos hd hq).ne'⟩,hpy⟩,mem_filter.mpr ⟨ht,hpt⟩⟩
  have hbound (p : ℕ) (hp : p ∈ T) : ((W p).card:ℝ) ≤ q / (Y N:ℝ) := by
    obtain ⟨hp,hpy⟩ := mem_filter.mp hp
    obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
    have hpd : ¬p ∣ d := fun h => hpy.not_ge (hs p (Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩))
    have hdq := (hp.dvd_mul.mp hpm).resolve_left hpd
    have hc := (hp.coprime_iff_not_dvd.mpr hpd).symm
    have hb : (W p).card ≤ q/p := by
      apply residueBound (Nat.mul_pos hd hp.pos)
      · intro t ht
        rw [mul_assoc, Nat.mul_div_cancel' hdq]
        exact mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
      · intro a ha c hc'
        obtain ⟨ha,ha'⟩ := mem_filter.mp ha
        obtain ⟨hc',hc''⟩ := mem_filter.mp hc'
        exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
          ⟨(mem_filter.mp ha).2.trans (mem_filter.mp hc').2.symm,
            (Nat.modEq_zero_iff_dvd.mpr ha').trans (Nat.modEq_zero_iff_dvd.mpr hc'').symm⟩
    rw [le_div_iff₀ hy]
    exact_mod_cast (Nat.mul_le_mul hb hpy.le).trans (Nat.div_mul_le_self q p)
  have h := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ p ∈ T, ((W p).card:ℝ) := by exact_mod_cast h
    _ ≤ ∑ _p ∈ T, q / (Y N:ℝ) := sum_le_sum hbound
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem eulerRoom {L y : ℝ} (hl : 8 ≤ L) (hy : L^5000 ≤ y) :
    0 < y ∧ 2*L/y ≤ 1/2 ∧ 8*L^4004 ≤ y := by
  have h : 1 ≤ L := by linarith
  have h1 : 8*L^4004 ≤ y := by
    calc
      _ ≤ L*L^4004 := by gcongr
      _ = L^4005 := by ring
      _ ≤ L^5000 := pow_le_pow_right₀ h (by decide)
      _ ≤ _ := hy
  have h2 : L ≤ L^4004 := le_self_pow₀ h (by decide)
  have hp : 0 < y := by linarith
  exact ⟨hp, (div_le_iff₀ hp).mpr (by linarith), h1⟩

private theorem eulerNum {d q L y B E : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hl : 8 ≤ L) (hr : 8*L^4004 ≤ y) (hy : 0 < y)
    (he0 : 0 ≤ E) (he : E ≤ 2*L/y) (hb' : B ≤ 2*L/(d*q)) :
    q*(B*E) + q*E*B ≤ 1/(d*L^4002) := by
  have hl' : 0 < L := by linarith
  calc
    _ = 2*q*B*E := by ring
    _ ≤ 2*q*(2*L/(d*q))*(2*L/y) := by
      apply mul_le_mul _ he (by assumption) (by positivity)
      gcongr
    _ ≤ _ := by
      field_simp
      linarith only [hr]

theorem eulerStrong : ∀ᶠ N : ℕ in atTop, (level N)^5000 ≤ (Y N:ℝ) → cash N ≤ level N →
    ∀ (q d b : ℕ), 0 < q → 0 < d → d*q ≤ N → (∀ p ∈ d.primeFactors, p ≤ Y N) →
    let m := d*q
    let J := (range m).filter (fun t => t % d = b % d)
    (∑ t ∈ J, |(if ok N m t then cash N * den (ban N m) / m else (0:ℝ)) -
        (if t.Coprime m then 1/(m.totient:ℝ) else 0)|) ≤ 1/((d:ℝ)*(level N)^4002) := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 8)] with N hl
  intro hY hC q d b hq hd hmn hs m J
  have hm : 0 < m := Nat.mul_pos hd hq
  have hl' : 0 < level N := by linarith
  obtain ⟨hy,hsmall,hr⟩ := eulerRoom hl hY
  let E := ((absentP N m).card:ℝ) / Y N
  let B := 1 / (m.totient:ℝ)
  let A := cash N * den (ban N m) / m
  have he : E ≤ 2*level N/Y N := div_le_div_of_nonneg_right (tailSize hm hmn) hy.le
  have he0 : 0 ≤ E := by unfold E; positivity
  have hb : 0 < B := one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hm)
  have hAB : A = B * den (absentP N m) := eulerFactor hm
  have ha : A ≤ B := hAB.le.trans (mul_le_of_le_one_right hb.le
    (densityBounds _ (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2)
  have ha' : B - A ≤ B * E := by
    rw [hAB, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (tailDense hy) hb.le
  have hb' : B ≤ 2*level N/((d:ℝ)*q) := by
    have had : A ≤ level N / (m:ℝ) := by
      have ht' := densityBounds (ban N m) (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hC ht'.1.le).trans
        (mul_le_of_le_one_right hl'.le ht'.2)) (by positivity)
    have hhalf := mul_le_mul_of_nonneg_left (he.trans hsmall) hb.le
    rw [← Nat.cast_mul, mul_div_assoc]
    change B ≤ 2 * (level N / (m:ℝ))
    linarith only [ha',had,hhalf]
  let bad := fun t : ℕ => ok N m t ∧ ¬t.Coprime m
  have hsum (t : ℕ) :
      |(if ok N m t then A else 0) - (if t.Coprime m then B else 0)| ≤
        B * E + (if bad t then B else 0) := by
    have hbe := mul_nonneg hb.le he0
    by_cases hc : t.Coprime m
    · have ho : ok N m t := fun p hp hpm hpt =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primesLE hp,hpt,hpm⟩ hc
      rw [ite_eq_left ho, ite_eq_left hc, ite_eq_right (show ¬bad t from fun h => h.2 hc), add_zero]
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha)]
      exact ha'
    by_cases ho : ok N m t
    · have ha0 : 0 ≤ A := by
        rw [hAB]
        exact (mul_nonneg hb.le
          (densityBounds _ (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le)
      simp [bad,ho,hc,abs_of_nonneg ha0]
      linarith
    · simpa [bad,ho,hc] using hbe
  have hj : J.card ≤ q := residueBound hd J (fun t ht => mem_range.mp (mem_filter.mp ht).1)
    (fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hc : ((J.filter bad).card:ℝ) ≤ q * E := by
    unfold E
    rw [← mul_div_assoc,mul_comm (q:ℝ),mul_div_assoc]
    exact badCount hd hq hy hs
  refine (sum_le_sum (s := J) (fun t _ => hsum t)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (J.card:ℝ) ≤ q)
      (mul_nonneg hb.le he0)) (mul_le_mul_of_nonneg_right hc hb.le)).trans
    (eulerNum (by positivity) (by positivity) hl hr hy he0 he hb')

end EngineD.StrongAux
