import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov
import Conjectures.Goldbach.SurplusAffineMarkCost
import Conjectures.Goldbach.SurplusAffineTotientLog
import Conjectures.Goldbach.SurplusAffineMarks
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore

private noncomputable def pbLi (x : ℝ) : ℝ :=
  intervalIntegral (fun t : ℝ => (Real.log t)⁻¹) 2 x MeasureTheory.volume

private noncomputable def pbProg (y : ℝ) (q a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊y⌋₊).filter fun p => p.Prime ∧ Nat.ModEq q p a

private noncomputable def pbErr (x : ℝ) (q : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ y ∈ Set.Icc (2 : ℝ) x, ∃ a : ℕ,
    a.Coprime q ∧ z = |((pbProg y q a).card : ℝ) - pbLi y / (q.totient:ℝ)|}

private lemma pbInt {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  have hh : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (show x ≠ 0 by linarith [hx.1])
  exact hh.inv₀ fun x hx => (Real.log_pos (by linarith [hx.1] : 1 < x)).ne'

private lemma pbLiBounds {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (v-u)/Real.log v ≤ pbLi v - pbLi u ∧ pbLi v - pbLi u ≤ (v-u)/Real.log u := by
  have hi := pbInt hu huv
  have he : pbLi v - pbLi u =
      intervalIntegral (fun t : ℝ => (Real.log t)⁻¹) u v MeasureTheory.volume := by
    unfold pbLi
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals (pbInt le_rfl hu) hi).symm
  rw [he]
  have hl := intervalIntegral.integral_mono_on huv (intervalIntegrable_const (c:=(Real.log v)⁻¹)) hi
    (fun x hx => inv_anti₀ (Real.log_pos (by linarith [hx.1] : 1 < x))
      (Real.log_le_log (by linarith [hx.1]) hx.2))
  have hr := intervalIntegral.integral_mono_on huv hi (intervalIntegrable_const (c:=(Real.log u)⁻¹))
    (fun x hx => inv_anti₀ (Real.log_pos (by linarith : 1 < u)) (Real.log_le_log (by linarith) hx.1))
  simp only [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hl hr
  exact ⟨hl,hr⟩

private lemma pbEbound {x y : ℝ} {q a : ℕ} (hy : y ∈ Set.Icc 2 x) (hc : a.Coprime q) :
    |((pbProg y q a).card:ℝ) - pbLi y / q.totient| ≤ pbErr x q := by
  apply le_csSup _ (show ∃ z ∈ Set.Icc (2:ℝ) x, ∃ b : ℕ, b.Coprime q ∧
    |((pbProg y q a).card:ℝ) - pbLi y / q.totient| =
    |((pbProg z q b).card:ℝ) - pbLi z / q.totient| from ⟨y,hy,a,hc,rfl⟩)
  refine ⟨x + (x/Real.log 2)/(q.totient:ℝ), ?_⟩
  rintro _ ⟨z,hz,b,_,rfl⟩
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hzz : 0 < z := by linarith [hz.1]
  have hzero : pbLi 2 = 0 := by simp [pbLi]
  have hli := pbLiBounds le_rfl hz.1
  rw [hzero, sub_zero] at hli
  have hz0 : 0 ≤ pbLi z := le_trans (div_nonneg (sub_nonneg.mpr hz.1)
    (Real.log_pos (by linarith [hz.1] : 1 < z)).le) hli.1
  have hzx : pbLi z ≤ x/Real.log 2 := hli.2.trans
    (div_le_div_of_nonneg_right (by linarith [hz.2]) h2.le)
  have hc0 : (pbProg z q b).card ≤ ⌊z⌋₊ := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      (Finset.card_le_card (show pbProg z q b ⊆ Finset.Icc 1 ⌊z⌋₊ from Finset.filter_subset _ _))
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (div_nonneg hz0 (Nat.cast_nonneg _))]
  exact add_le_add ((show ((pbProg z q b).card:ℝ) ≤ (⌊z⌋₊:ℝ) by exact_mod_cast hc0).trans
    ((Nat.floor_le hzz.le).trans hz.2)) (div_le_div_of_nonneg_right hzx (Nat.cast_nonneg _))

private lemma pbMean {x u a : ℝ} (hu : 2 ≤ u) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hu' : 2*u ≤ a*x) (hl : (1-a)*Real.log x ≤ Real.log u) :
    |(pbLi (x-u) - pbLi u)*Real.log x/x - 1| ≤ 2*a := by
  have hx : 0 < x := pos_of_mul_pos_right (show 0 < a*x by linarith) ha.le
  have hs : u ≤ x-u := by nlinarith
  have ht := Real.log_pos (by linarith : 1 < x)
  have hl0 := Real.log_pos (by linarith : 1 < u)
  have h1 := Real.log_pos (by linarith : 1 < x-u)
  obtain ⟨hmin,hmax⟩ := pbLiBounds hu hs
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hx]
    calc
      _ ≤ x-u-u := by linarith [mul_pos ha hx]
      _ = (x-u-u)/Real.log (x-u)*Real.log (x-u) := (div_mul_cancel₀ _ h1.ne').symm
      _ ≤ _ := mul_le_mul hmin (Real.log_le_log (by linarith) (by linarith)) h1.le
        (le_trans (div_nonneg (by linarith) h1.le) hmin)
  · rw [sub_le_iff_le_add,div_le_iff₀ hx]
    refine (mul_le_mul_of_nonneg_right hmax ht.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
    have hc : 1 ≤ (2*a+1)*(1-a) := by nlinarith
    have hd : Real.log x ≤ (2*a+1) * Real.log u := calc
      _ ≤ (2*a+1)*(1-a)*Real.log x := le_mul_of_one_le_left ht.le hc
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by positivity)
    calc
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ ≤ x*((2*a+1)*Real.log u) := mul_le_mul_of_nonneg_left hd hx.le
      _ = _ := by ring

private noncomputable def pbX (N : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (N-2)).filter fun x => x.Coprime N ∧ u ≤ (x:ℝ) ∧ u ≤ ((N-x:ℕ):ℝ)

private noncomputable def pbHit (N d : ℕ) (u : ℝ) : Finset ℕ :=
  (pbX N u).filter fun x => x.Prime ∧ d ∣ N-x

private lemma pbWindow {N d : ℕ} {u : ℝ} (hu : 2 ≤ u) (hv : u ≤ (N:ℝ)-u)
    (hu2 : (N:ℝ) < u^2) :
    |((pbHit N d u).card:ℝ) - (((pbProg (N-u) d N).card:ℝ) - (pbProg u d N).card)| ≤ 1 := by
  let S := pbProg ((N:ℝ)-u) d N \ pbProg u d N
  let T := pbHit N d u
  have hnu : 0 ≤ u := by linarith
  have hv0 : 0 ≤ (N:ℝ)-u := by linarith
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  have hsub : pbProg u d N ⊆ pbProg ((N:ℝ)-u) d N := by
    intro p hp
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (Nat.floor_mono hv)⟩,h⟩
  have he : ((pbProg (N-u) d N).card:ℝ) - (pbProg u d N).card = (S.card:ℝ) := by
    unfold S
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [he]
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ u < (p:ℝ) ∧ (p:ℝ) ≤ (N:ℝ)-u ∧ d ∣ N-p := by
    obtain ⟨hi,hlo⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpx,hpr,hmod⟩ := Finset.mem_filter.mp hi
    obtain ⟨hp1,hp2⟩ := Finset.mem_Icc.mp hpx
    have hhigh := (Nat.le_floor_iff hv0).mp hp2
    have hpN : p ≤ N := by exact_mod_cast (show (p:ℝ) ≤ N by linarith)
    refine ⟨hpr,?_,hhigh,(Nat.modEq_iff_dvd' hpN).mp hmod⟩
    exact lt_of_not_ge fun hpu => hlo (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp1,Nat.le_floor hpu⟩,hpr,hmod⟩)
  have hbad (p : ℕ) (hp : p ∈ S \ T) : p.Prime ∧ u < (p:ℝ) ∧ p ∣ N := by
    obtain ⟨hps,hpt⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,hpu,hph,hd⟩ := hs p hps
    have hpn : p+2 ≤ N := by exact_mod_cast (show (p:ℝ) + 2 ≤ N by linarith)
    refine ⟨hpr,hpu,?_⟩
    by_contra hpd
    apply hpt
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpr.two_le,by omega⟩,hpr.coprime_iff_not_dvd.mpr hpd,hpu.le,?_⟩,hpr,hd⟩
    rw [Nat.cast_sub (by omega : p ≤ N)]
    linarith
  have hst : (S \ T).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp',hpu,hpd⟩ := hbad p hp
    obtain ⟨hq',hqu,hqd⟩ := hbad q hq
    by_contra hne
    have hm := Nat.le_of_dvd hN (((Nat.coprime_primes hp' hq').mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd)
    have hm' : (p:ℝ)*q ≤ N := by exact_mod_cast hm
    have hl : u^2 ≤ (p:ℝ)*q := by rw [sq]; exact mul_le_mul hpu.le hqu.le hnu (Nat.cast_nonneg _)
    exact hu2.not_ge (hl.trans hm')
  have heq (p : ℕ) (hp : p ∈ T \ S) : (p:ℝ) = u := by
    obtain ⟨hpt,hps⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpx,hpr,hpd⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hip,_,hpu,hhi⟩ := Finset.mem_filter.mp hpx
    obtain ⟨hp1,hp2⟩ := Finset.mem_Icc.mp hip
    have hpn : p ≤ N := by omega
    rw [Nat.cast_sub hpn] at hhi
    refine le_antisymm (le_of_not_gt fun hgt => hps ?_) hpu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega,Nat.le_floor (by linarith : (p:ℝ) ≤ N-u)⟩,hpr,(Nat.modEq_iff_dvd' hpn).mpr hpd⟩,?_⟩
    exact fun hr => hgt.not_ge ((Nat.le_floor_iff hnu).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2)
  have hts : (T \ S).card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq =>
    Nat.cast_injective (R:=ℝ) ((heq p hp).trans (heq q hq).symm)
  have hle (A B : Finset ℕ) (hc : (A \ B).card ≤ 1) : (A.card:ℝ) ≤ B.card+1 := by
    have hh : A ⊆ B ∪ (A \ B) := by intro i hi; simp only [Finset.mem_union,Finset.mem_sdiff]; tauto
    have hvv := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    exact_mod_cast (show A.card ≤ B.card+1 by omega)
  exact abs_le.mpr ⟨by change -1 ≤ (T.card:ℝ) - S.card; linarith only [hle _ _ hst],
    by change (T.card:ℝ) - S.card ≤ 1; linarith only [hle _ _ hts]⟩

private noncomputable def pbD (N : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun d => (d:ℝ) ≤ Y ∧ d.Coprime N

private noncomputable def pbW (Y : ℝ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d:ℝ) * f d * Real.log (Y/(d:ℝ))

private noncomputable def pbE (N : ℕ) (Y : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ pbD N Y, pbW Y f d / d.totient

private noncomputable def pbT (Y L : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ) * f d * max (Real.log (Y/(d:ℝ))/L) 0

private lemma pbSwap {N : ℕ} {L Y u : ℝ} (hL : 0 < L) (hY : 0 < Y) (f : ℕ → ℝ) :
    (∑ x ∈ pbX N u, (if x.Prime then (1:ℝ) else 0) * pbT Y L f (N-x)) =
    ∑ d ∈ pbD N Y, ((pbHit N d u).card:ℝ) * (pbW Y f d/L) := by
  classical
  have one (x : ℕ) (hx : x ∈ pbX N u) :
      pbT Y L f (N-x) = ∑ d ∈ pbD N Y, if d ∣ N-x then pbW Y f d/L else 0 := by
    obtain ⟨hxi,hcp,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_Icc.mp hxi
    have hp : 0 < N-x := by omega
    have hco := (Nat.coprime_self_sub_left (by omega : x ≤ N)).mpr hcp
    have hset : (pbD N Y).filter (fun d => d ∣ N-x) =
        (N-x).divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y) := by
      ext d
      simp only [pbD,Finset.mem_filter,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨⟨h.2,hp.ne'⟩,h.1.2.1⟩
      · rintro ⟨⟨hd,_⟩,hdY⟩
        exact ⟨⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
          (Nat.le_of_dvd hp hd).trans (Nat.sub_le N x)⟩,hdY,hco.of_dvd_left hd⟩,hd⟩
    rw [← Finset.sum_filter,hset,Finset.sum_filter (fun d : ℕ => (d:ℝ) ≤ Y)]
    unfold pbT
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hp
    by_cases hy : (d:ℝ) ≤ Y
    · have hl := Real.log_nonneg ((one_le_div hd0).mpr hy)
      rw [ite_eq_left hy,max_eq_left (div_nonneg hl hL.le),pbW,mul_div_assoc]
    · have hl := Real.log_nonpos (div_pos hY hd0).le ((div_le_one hd0).mpr (le_of_not_ge hy))
      rw [ite_eq_right hy,max_eq_right (div_nonpos_of_nonpos_of_nonneg hl hL.le),mul_zero]
  calc
    _ = ∑ x ∈ pbX N u, ∑ d ∈ pbD N Y, if x.Prime ∧ d ∣ N-x then pbW Y f d/L else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [one x hx,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hxp : x.Prime <;> simp [hxp]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      rfl

private lemma pbRaw {N : ℕ} {Y u : ℝ} (hu : 2 ≤ u) (hv : u ≤ (N:ℝ)-u)
    (hu2 : (N:ℝ) < u^2) (hY : 0 < Y) (hYn : Y ≤ N)
    (f : ℕ → ℝ) (hf : ∀ d : ℕ, 1 ≤ d → d ≤ N → |f d| ≤ 5) :
    let L := Real.log N
    let I := pbLi (N-u) - pbLi u
    |(∑ x ∈ pbX N u, (if x.Prime then (1:ℝ) else 0) * pbT Y L f (N-x)) -
      (I/L) * pbE N Y f| ≤
      5 * (Y + 2 * ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, pbErr N d) := by
  classical
  intro L I
  have hn : (2:ℝ) ≤ N := by linarith
  have hL : 0 < L := Real.log_pos (by linarith : 1 < (N:ℝ))
  have hnn (d : ℕ) : 0 ≤ pbErr N d :=
    (abs_nonneg _).trans (pbEbound (show (2:ℝ) ∈ Set.Icc 2 (N:ℝ) from ⟨le_rfl,hn⟩)
      (Nat.coprime_one_left d))
  have hsub : pbD N Y ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro d hd
    obtain ⟨hi,hy,_⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,Nat.le_floor hy⟩
  have hcard : ((pbD N Y).card:ℝ) ≤ Y := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (show ((pbD N Y).card:ℝ) ≤ (⌊Y⌋₊:ℝ) by exact_mod_cast h).trans (Nat.floor_le hY.le)
  have hdif (d : ℕ) (hd : d ∈ pbD N Y) :
      |((pbHit N d u).card:ℝ) - I/d.totient| ≤ 1 + 2 * pbErr N d := by
    have hc := ((Finset.mem_filter.mp hd).2.2).symm
    have hb := pbWindow (d:=d) hu hv hu2
    have hl := pbEbound (show u ∈ Set.Icc 2 (N:ℝ) from ⟨hu,by linarith⟩) hc
    have hr := pbEbound (show ((N:ℝ)-u) ∈ Set.Icc 2 (N:ℝ) from ⟨by linarith,by linarith⟩) hc
    unfold I
    rw [sub_div]
    obtain ⟨hl1,hl2⟩ := abs_le.mp hl
    obtain ⟨hr1,hr2⟩ := abs_le.mp hr
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [hl1,hl2,hr1,hr2,hb1,hb2]
  have hw (d : ℕ) (hd : d ∈ pbD N Y) : |pbW Y f d/L| ≤ 5 := by
    obtain ⟨hi,hy,_⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1,hdN⟩ := Finset.mem_Icc.mp hi
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have hd0 : 0 < (d:ℝ) := by linarith
    have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    have hlog := Real.log_nonneg ((one_le_div hd0).mpr hy)
    have hlog' : Real.log (Y/d) ≤ L :=
      Real.log_le_log (div_pos hY hd0) ((div_le_self hY.le hd').trans hYn)
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL,pbW,abs_mul,abs_mul,abs_of_nonneg hlog]
    calc
      _ ≤ 1*5*L := mul_le_mul (mul_le_mul hμ (hf d hd1 hdN) (abs_nonneg _) zero_le_one)
        hlog' hlog (by norm_num)
      _ = _ := by ring
  rw [pbSwap hL hY,pbE,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ pbD N Y, 5 * (1 + 2 * pbErr N d) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [show ((pbHit N d u).card:ℝ) * (pbW Y f d/L) - I/L * (pbW Y f d/d.totient) =
        (pbW Y f d/L) * (((pbHit N d u).card:ℝ) - I/d.totient) by ring,abs_mul]
      exact mul_le_mul (hw d hd) (hdif d hd) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f:=pbErr N) hsub (fun d _ _ => hnn d)
      gcongr

private noncomputable def pbMarks (N : ℕ) (c : ℝ) :=
  (Finset.Icc 1 N).filter fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c

private noncomputable def pbH (L : ℝ) (r : ℕ) := 1/(1-Real.log r/L)
private def pbU (_ : ℕ) : ℝ := 1
private noncomputable def pbC (N : ℕ) (c L : ℝ) (d : ℕ) :=
  1 + ∑ r ∈ d.primeFactors.filter (fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c), pbH L r

private lemma pbFactor {N r : ℕ} {Y : ℝ} (hY : Y ≤ Real.sqrt N) (hN : Y ≤ (N:ℝ))
    (hr : r.Prime) (h3 : N < r^3) (hco : r.Coprime N) :
    (∑ d ∈ (pbD N Y).filter (fun d => r ∣ d), pbW Y pbU d / d.totient) =
      -(pbE N (Y/r) pbU / r.totient) := by
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have he (e : ℕ) (he : e ∈ pbD N (Y/r)) :
      r*e ∈ pbD N Y ∧ r.Coprime e := by
    obtain ⟨hi,hy,hc⟩ := Finset.mem_filter.mp he
    have hep : 0 < e := (Finset.mem_Icc.mp hi).1
    have hprod : (r:ℝ)*e ≤ Y := by rw [mul_comm]; exact (le_div_iff₀ hr0).mp hy
    have hle : ((r*e:ℕ):ℝ) ≤ (N:ℝ) := by rw [Nat.cast_mul]; exact hprod.trans hN
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hep,by exact_mod_cast hle⟩,
      by rw [Nat.cast_mul];exact hprod, hco.mul_left hc⟩,hr.coprime_iff_not_dvd.mpr ?_⟩
    intro hd
    have hre : (r:ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd hep hd
    have hrs : (r:ℝ)^2 ≤ Real.sqrt N := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left hre hr0.le).trans (hprod.trans hY)
    have h4 := pow_le_pow_left₀ (sq_nonneg _) hrs 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N),← pow_mul] at h4
    have h4' : r^4 ≤ N := by exact_mod_cast h4
    exact h3.not_ge ((Nat.pow_le_pow_right hr.pos (by decide : 3≤4)).trans h4')
  unfold pbE
  rw [Finset.sum_div,← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun e _ => r*e) ?_ ?_ ?_ ?_
  · intro e hh
    exact Finset.mem_filter.mpr ⟨(he e hh).1,dvd_mul_right _ _⟩
  · intro e _ j _ hh
    exact Nat.eq_of_mul_eq_mul_left hr.pos hh
  · intro d hd
    obtain ⟨hh,hdv⟩ := Finset.mem_filter.mp hd
    obtain ⟨e,rfl⟩ := hdv
    obtain ⟨hi,hy,hc⟩ := Finset.mem_filter.mp hh
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1,
      (Nat.le_mul_of_pos_left _ hr.pos).trans h2⟩,?_,hc.of_dvd_left (dvd_mul_left _ _)⟩,rfl⟩
    rw [le_div_iff₀ hr0,mul_comm]
    rwa [Nat.cast_mul] at hy
  · intro e hh
    have hc := (he e hh).2
    dsimp only [pbW,pbU]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hr,Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul,div_div]
    push_cast
    ring

private lemma pbSplit {N : ℕ} {Y : ℝ} (hY : Y ≤ Real.sqrt N) (hN : Y ≤ (N:ℝ)) (c L : ℝ) :
    pbE N Y (pbC N c L) = pbE N Y pbU -
      ∑ r ∈ pbMarks N c, if r.Coprime N then
        (pbH L r/r.totient) * pbE N (Y/r) pbU else 0 := by
  classical
  let g := fun d => pbW Y pbU d / d.totient
  have hd (d : ℕ) (hd : d ∈ pbD N Y) :
      pbW Y (pbC N c L) d/d.totient = g d +
        ∑ r ∈ pbMarks N c, if r ∣ d then pbH L r * g d else 0 := by
    obtain ⟨hd1,hdN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hdpos : 0 < d := hd1
    have hset : (pbMarks N c).filter (fun r => r ∣ d) =
        d.primeFactors.filter (fun r : ℕ => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c) := by
      ext r
      simp only [pbMarks,Finset.mem_filter,Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_,hr,hc⟩,hrd⟩
        exact ⟨⟨hr,hrd,hdpos.ne'⟩,hc⟩
      · rintro ⟨⟨hr,hrd,_⟩,hc⟩
        exact ⟨⟨Finset.mem_Icc.mpr ⟨hr.pos,(Nat.le_of_dvd hdpos hrd).trans hdN⟩,hr,hc⟩,hrd⟩
    rw [← Finset.sum_filter,hset,← Finset.sum_mul]
    dsimp only [g,pbW,pbU,pbC]
    ring
  unfold pbE
  rw [Finset.sum_congr rfl hd,Finset.sum_add_distrib,Finset.sum_comm (s:=pbD N Y) (t:=pbMarks N c),
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine congrArg (fun x => (∑ d ∈ pbD N Y, g d) + x) (Finset.sum_congr rfl ?_)
  intro r hr
  by_cases hc : r.Coprime N
  · obtain ⟨hpr,h3,_⟩ := (Finset.mem_filter.mp hr).2
    rw [ite_eq_left hc, ← Finset.sum_filter, ← Finset.mul_sum]
    dsimp only [g]
    rw [pbFactor hY hN hpr h3 hc,pbE]
    ring
  · rw [ite_eq_right hc,neg_zero]
    exact Finset.sum_eq_zero (fun d hdm => ite_eq_right fun hrd =>
      hc ((Finset.mem_filter.mp hdm).2.2.of_dvd_left hrd))

private lemma pbHbound {N r : ℕ} {c L : ℝ} (hL : L = Real.log N) (hN : 1 < (N:ℝ))
    (hc : c ≤ 1/2) (hr : r.Prime) (hyr : (r:ℝ) ≤ (N:ℝ)^c) :
    0 ≤ pbH L r ∧ |pbH L r| ≤ 2 := by
  have hpos : 0 < L := hL.symm ▸ Real.log_pos hN
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hs := Real.log_le_log hr0 hyr
  rw [Real.log_rpow (by linarith : 0 < (N:ℝ)),← hL] at hs
  have hhl : Real.log r/L ≤ 1/2 :=
    (div_le_iff₀ hpos).mpr (hs.trans (mul_le_mul_of_nonneg_right hc hpos.le))
  have ht : 0 < 1-Real.log r/L := by linarith
  unfold pbH
  exact ⟨(one_div_pos.mpr ht).le, by rw [abs_of_pos (one_div_pos.mpr ht),div_le_iff₀ ht];linarith⟩

private lemma pbEb {N : ℕ} {c L Y K σ θ : ℝ}
    (hL : L = Real.log N) (hN : 1 < (N:ℝ)) (hK : 0 < K)
    (hc : c ≤ 1/2) (hc0 : 0 < c)
    (hY : Y ≤ Real.sqrt N) (hYn : Y ≤ (N:ℝ))
    (hYl : (N:ℝ)^(θ+c) ≤ Y)
    (hs : (∑ r ∈ pbMarks N c, pbH L r/r.totient) ≤ K)
    (hm : ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ N → |pbE N V pbU/σ-1| ≤ 1)
    (f : ℕ → ℝ) (hf : f = pbU ∨ f = pbC N c L) :
    |pbE N Y f/σ| ≤ 2 + 2*K := by
  have hp : 0 < (N:ℝ) := by linarith
  have hu (V : ℝ) (hv : (N:ℝ)^θ ≤ V) (hv' : V ≤ N) : |pbE N V pbU/σ| ≤ 2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hm V hv hv')
    exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  have hb := hu _ ((Real.rpow_le_rpow_of_exponent_le hN.le
    (show θ ≤ θ+c by linarith)).trans hYl) hYn
  rcases hf with rfl|rfl
  · exact hb.trans (le_add_of_nonneg_right (by positivity))
  rw [pbSplit hY hYn,sub_div]
  refine (abs_sub _ _).trans (add_le_add hb ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨hrp,_,hrc⟩ := (Finset.mem_filter.mp hr).2
  have hnn := div_nonneg (pbHbound hL hN hc hrp hrc).1 (Nat.cast_nonneg (α:=ℝ) r.totient)
  by_cases hco : r.Coprime N
  · have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hrp.pos)
    have hyl : (N:ℝ)^θ ≤ Y/r := by
      rw [le_div_iff₀ (by linarith : (0:ℝ)<r)]
      rw [Real.rpow_add hp] at hYl
      exact (mul_le_mul_of_nonneg_left hrc (by positivity)).trans hYl
    have hyu : Y/r ≤ N := (div_le_self ((Real.rpow_pos_of_pos hp _).le.trans hYl) hr1).trans hYn
    rw [ite_eq_left hco,mul_div_assoc,abs_mul,abs_of_nonneg hnn,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hu _ hyl hyu) hnn
  · rw [ite_eq_right hco,zero_div,abs_zero]
    exact mul_nonneg (by norm_num) hnn

private lemma pbPowers {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : ℕ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 0 < x → (Real.log x)^k ≤ b*x^s := by
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hb)
  refine ⟨x₀, fun x hx hp => ?_⟩
  have ht := hx₀ x hx
  simp only [Real.norm_eq_abs,Real.rpow_natCast, abs_of_nonneg (Real.rpow_nonneg hp.le s)] at ht
  exact (le_abs_self _).trans ht

private lemma pbScale {x δ B : ℝ} (hx : 1 < x) (_hd : 0 < δ) (hd' : δ < 1/20)
    (h1 : 1 ≤ Real.log (Real.log x)) (hb : B ≤ Real.log (Real.log x))
    (hsmall : Real.log (Real.log x)^4 ≤ δ/6 * Real.log x) :
    let Y := Real.sqrt x * Real.exp (-3 * (Real.log (Real.log x))^4)
    1 ≤ Y ∧ x ^ (δ/2 + (1/2-δ)) ≤ Y ∧ Y ≤ Real.sqrt x ∧
      Y ≤ x ∧ Y ≤ Real.sqrt x / (Real.log x) ^ B := by
  intro Y
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hs := Real.sqrt_pos_of_pos hx0
  have hy0 : 0 < Y := mul_pos hs (Real.exp_pos _)
  have hye : Real.log Y = Real.log x / 2 + -3 * Real.log (Real.log x)^4 := by
    unfold Y
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_sqrt hx0.le, Real.log_exp]
  have hlow : x ^ (δ/2+(1/2-δ)) ≤ Y := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hy0,Real.log_rpow hx0,hye]
    linarith only [hsmall]
  have hup : Y ≤ Real.sqrt x := mul_le_of_le_one_right hs.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have hx' : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith⟩)
  refine ⟨(Real.one_le_rpow hx.le (by linarith only [hd'] : 0 ≤ δ/2+(1/2-δ))).trans hlow,
    hlow,hup,hup.trans hx',?_⟩
  rw [← Real.log_le_log_iff hy0 (div_pos hs (Real.rpow_pos_of_pos hL _)), hye,
      Real.log_div hs.ne' (Real.rpow_pos_of_pos hL _).ne',Real.log_sqrt hx0.le,Real.log_rpow hL]
  have hc := mul_le_mul_of_nonneg_right hb (zero_le_one.trans h1)
  have h2 : Real.log (Real.log x) ^ 2 ≤ Real.log (Real.log x) ^ 4 :=
    pow_le_pow_right₀ h1 (by decide)
  nlinarith only [hc,h2,sq_nonneg (Real.log (Real.log x))]

private lemma pbCut {x a : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 16 ≤ x) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hl : 1 ≤ Real.log x) (hla : 2/a ≤ Real.log x) (hp : Real.log x^k ≤ x^a) :
    let u := x / Real.log x^k
    2 ≤ u ∧ u ≤ x-u ∧ x < u^2 ∧ 2*u ≤ a*x ∧ (1-a)*Real.log x ≤ Real.log u := by
  intro u
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hlo : x^(1-a) ≤ u := by
    rw [Real.rpow_sub hx0,Real.rpow_one]
    exact div_le_div_of_nonneg_left hx0.le (pow_pos hL _) hp
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hx0 _).trans_le hlo
  have hsq : x < u^2 := by
    calc
      _ = x ^ (1:ℝ) := (Real.rpow_one _).symm
      _ < x ^ ((1-a)+(1-a)) := Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith only [ha'])
      _ = (x^(1-a))^2 := by rw [Real.rpow_add hx0,sq]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlo 2
  have hga : 2 ≤ a * Real.log x^k := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hla.trans (le_self_pow₀ hl hk))
  have hgu : 2*u ≤ a*x := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ (pow_pos hL k)]
    linarith only [mul_le_mul_of_nonneg_right hga hx0.le]
  refine ⟨by nlinarith only [hsq,hx,hu0],by nlinarith only [hgu,hx0,ha'],hsq,hgu,?_⟩
  rw [← Real.log_rpow hx0]
  exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hlo

private lemma pbFinal {x Y L I E S K a C η σ : ℝ}
    (hx : 0 < x) (hη : 0 < η) (hC : 0 < C) (hL : 1 ≤ L)
    (hK : 0 < K) (hσ : 1 ≤ σ) (hY : Y ≤ Real.sqrt x)
    (h1 : L^2 ≤ η/20 * Real.sqrt x) (h2 : 40*C/η ≤ L)
    (h3 : 2*a*K ≤ η/2)
    (hmain : |S - (I/L)*E| ≤ 5*(Y + 2*(C*x/L^4)))
    (hb : |E/σ| ≤ K) (hi : |I*L/x-1| ≤ 2*a) :
    |S/(σ*x/L^2) - E/σ| ≤ η := by
  have hl := zero_lt_one.trans_le hL
  have hs := zero_lt_one.trans_le hσ
  have hM : 0 < σ*x/L^2 := by positivity
  have hs1 : 5*Y*L^2 ≤ η/4*x := by
    calc
      _ ≤ 5*Real.sqrt x * L^2 := by gcongr
      _ ≤ 5*Real.sqrt x * (η/20*Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η/4*(Real.sqrt x)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  have hs2 : 10*(C*x/L^4)*L^2 ≤ η/4*x := by
    have h4 := (div_le_iff₀ hη).mp (h2.trans (le_self_pow₀ hL (by decide : 2 ≠ 0)))
    rw [show 10*(C*x/L^4)*L^2 = 10*C*x/L^2 by field_simp,div_le_iff₀ (by positivity : 0 < L^2)]
    linarith only [mul_le_mul_of_nonneg_right h4 hx.le]
  have hbase : |(S - (I/L)*E)/(σ*x/L^2)| ≤ η/2 := by
    rw [abs_div,abs_of_pos hM,div_le_iff₀ hM,← mul_div_assoc (η/2),
      le_div_iff₀ (by positivity : 0 < L^2)]
    have hσ' : x ≤ σ*x := le_mul_of_one_le_left hx.le hσ
    linarith only [mul_le_mul_of_nonneg_right hmain (sq_nonneg L),hs1,hs2,
      mul_le_mul_of_nonneg_left hσ' (by positivity : 0 ≤ η/2)]
  have heq : S/(σ*x/L^2) - E/σ =
      (S - (I/L)*E)/(σ*x/L^2) + (I*L/x-1)*(E/σ) := by field_simp; ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h4 := mul_le_mul hi hb (abs_nonneg _) ((abs_nonneg _).trans hi)
  linarith only [h4,hbase,h3]

private lemma pbNorm {N : ℕ} {c L : ℝ} (hN : 1 < (N:ℝ)) (hl : L = Real.log N) (hc : c ≤ 1/2)
    (marks : ∀ N n : ℕ, 1 ≤ n → n ≤ N → (n.primeFactors.filter fun r => N < r^3).card ≤ 2)
    (f : ℕ → ℝ) (hf : f = pbU ∨ f = pbC N c L) :
    ∀ d : ℕ, 1 ≤ d → d ≤ N → |f d| ≤ 5 := by
  intro d hd hdN
  rcases hf with rfl|rfl
  · norm_num [pbU]
  let A := d.primeFactors.filter (fun r : ℕ => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c)
  have ha : A.card ≤ 2 :=
    (Finset.card_le_card (show A ⊆ d.primeFactors.filter (fun r => N < r^3) from by
      intro r hr
      obtain ⟨hr1,hr2,_⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr1,hr2⟩)).trans (marks N d hd hdN)
  have hh (r : ℕ) (hr : r ∈ A) : |pbH L r| ≤ 2 := by
    obtain ⟨hp,_,hy⟩ := Finset.mem_filter.mp hr
    exact (pbHbound hl hN hc (Nat.mem_primeFactors.mp hp).1 hy).2
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul A _ _ hh)
  rw [nsmul_eq_mul] at hs
  have hcard : (A.card:ℝ) ≤ 2 := by exact_mod_cast ha
  unfold pbC
  apply (abs_add_le _ _).trans
  rw [abs_one]
  change 1+|∑ r ∈ A, pbH L r| ≤ 5
  linarith

private lemma pbLate (k : ℕ) (hk : k ≠ 0) (a δ B C η : ℝ) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hd : 0 < δ) (hd' : δ < 1/20) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let x : ℝ := N
      let L := Real.log x
      let Y := Real.sqrt x * Real.exp (-3 * (Real.log L)^4)
      let u := x/L^k
      16 ≤ x ∧ 1 ≤ L ∧ 1 ≤ Y ∧ x^(δ/2+(1/2-δ)) ≤ Y ∧ Y ≤ Real.sqrt x ∧
      Y ≤ x ∧ Y ≤ Real.sqrt x / L^B ∧ 2 ≤ u ∧ u ≤ x-u ∧ x < u^2 ∧
      2*u ≤ a*x ∧ (1-a)*L ≤ Real.log u ∧ L^2 ≤ η/20 * Real.sqrt x ∧ 40*C/η ≤ L := by
  obtain ⟨t₀,ht₀⟩ := pbPowers ha zero_lt_one k
  obtain ⟨t₁,ht₁⟩ := pbPowers (by norm_num : (0:ℝ)<1/2) (by positivity : 0 < η/20) 2
  obtain ⟨t₂,ht₂⟩ := pbPowers (by norm_num : (0:ℝ)<1) (by positivity : 0 < δ/6) 4
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim' : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlim
  have hlim0 : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [hlim0.eventually (Filter.eventually_ge_atTop 16),
    hlim0.eventually (Filter.eventually_ge_atTop t₀),hlim0.eventually (Filter.eventually_ge_atTop t₁),
    hlim.eventually (Filter.eventually_ge_atTop t₂), hlim.eventually (Filter.eventually_ge_atTop 1),
    hlim.eventually (Filter.eventually_ge_atTop (2/a)),hlim.eventually (Filter.eventually_ge_atTop (40*C/η)),
    hlim'.eventually (Filter.eventually_ge_atTop 1),hlim'.eventually (Filter.eventually_ge_atTop B)]
    with N hn hn0 hn1 hn2 hl hla hlc hll hlb
  have h0 : 0 < (N:ℝ) := by linarith only [hn]
  have ht := ht₂ _ hn2 (zero_lt_one.trans_le hl)
  rw [Real.rpow_one] at ht
  obtain ⟨hy1,hy2,hy3,hy4,hy5⟩ := pbScale (by linarith only [hn] : 1 < (N:ℝ)) hd hd' hll hlb ht
  have h300 := ht₀ _ hn0 h0
  rw [one_mul] at h300
  obtain ⟨hu1,hu2,hu3,hu4,hu5⟩ := pbCut hk hn ha ha' hl hla h300
  have hsq := ht₁ _ hn1 h0
  rw [← Real.sqrt_eq_rpow] at hsq
  exact ⟨hn,hl,hy1,hy2,hy3,hy4,hy5,hu1,hu2,hu3,hu4,hu5,hsq,hlc⟩

private lemma pbAll (k : ℕ) (hk : k ≠ 0)
    (hBV : (∀ A : ℝ,
      let count : ℝ → ℕ → ℕ → ℝ := fun y q a =>
        (((Finset.Icc 1 (Nat.floor y)).filter (fun p => p.Prime ∧ Nat.ModEq q p a)).card : ℝ)
      let li : ℝ → ℝ := fun y =>
        intervalIntegral (fun t : ℝ => (Real.log t)⁻¹) 2 y MeasureTheory.volume
      let err : ℝ → ℕ → ℝ := fun x q =>
        sSup {z : ℝ | ∃ y ∈ Set.Icc (2 : ℝ) x, ∃ a : ℕ,
          a.Coprime q ∧ z = |count y q a - li y / (q.totient : ℝ)|}
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
        Q ≤ Real.sqrt x / (Real.log x) ^ B →
        (Finset.Icc 1 (Nat.floor Q)).sum (err x) ≤ C * x / (Real.log x) ^ A))
    (hCost : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    (∑ r ∈ (Finset.Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c),
      h r / (Nat.totient r:ℝ)) ≤ K₀))
    (hTot : (by
  classical
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E V U / σ - 1| ≤ η))
    (hMarks : (by
  classical
  exact
    ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      (n.primeFactors.filter fun r => N < r^3).card ≤ 2))
    (hTwin : (6601:ℝ)/10000 < (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1)) :
    (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^k
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ f : ℕ → ℝ, (f = U ∨ f = C) → |br P (S Y f) - E Y f / σ| ≤ η) := by
  classical
  intro δ hd hd' η hη
  obtain ⟨B,_,C₀,hC₀,hbv⟩ := hBV ((4:ℕ):ℝ)
  obtain ⟨K,hK,n₀,hs⟩ := hCost δ hd hd'
  obtain ⟨n₁,hm⟩ := hTot (δ/2) (by positivity) (by linarith only [hd']) 1 zero_lt_one
  let K' := 2 + 2*K
  have hk' : 0 < K' := by unfold K';positivity
  let a := min (1/4) (η/(4*K'))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a ≤ 1/4 := min_le_left _ _
  have haK : 2*a*K' ≤ η/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*K')).mp
      (show a ≤ η/(4*K') from min_le_right _ _)
    linarith only [hh]
  obtain ⟨n₂,hlate⟩ := pbLate k hk a δ B C₀ η ha ha' hd hd' hη
  refine ⟨max (max n₀ n₁) n₂, ?_⟩
  intro N hN he L c Y σ M lo X br μ A h C U P t S F q E f hf
  obtain ⟨hx,hl,hy1,hy2,hy3,hy4,hy5,hu1,hu2,hu3,hu4,hu5,hsq,hlc⟩ := hlate N (by omega)
  have h1 : 1 < (N:ℝ) := by linarith only [hx]
  have hp := zero_lt_one.trans h1
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hσ : 1 ≤ σ := by
    unfold σ
    apply one_le_mul_of_one_le_of_one_le
    · linarith only [hTwin]
    · apply Finset.one_le_prod₀
      intro p hh
      have h2 : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hh).2
      exact (one_le_div (by linarith only [h2] : 0 < (p:ℝ)-2)).mpr (by linarith only)
  have hcc : c ≤ 1/2 := sub_le_self _ hd.le
  have hc0 : 0 < c := by unfold c; linarith only [hd']
  have hf' : f = pbU ∨ f = pbC N c L := hf
  have hb : |pbE N Y f/σ| ≤ K' := pbEb (N:=N) (σ:=σ) (θ:=δ/2) rfl h1 hK hcc hc0 hy3 hy4 hy2
    (hs N (by omega) he) (hm N (by omega) he) f hf'
  have hsum : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, pbErr N d) ≤ C₀ * N / L^4 := by
    have hi := hbv (N:ℝ) Y (by linarith only [hx]) hy1 hy5
    rw [Real.rpow_natCast] at hi
    exact hi
  have hr := pbRaw (N:=N) (Y:=Y) (u:=lo) hu1 hu2 hu3 (zero_lt_one.trans_le hy1) hy4 f
    (pbNorm h1 rfl hcc hMarks f hf')
  let I := pbLi (N-lo) - pbLi lo
  have hi : |I*L/N-1| ≤ 2*a := pbMean hu1 ha ha' hu4 hu5
  have hfinal := pbFinal (E:=pbE N Y f) (L:=L) hp hη hC₀ hl hk' hσ hy3 hsq hlc haK
    (hr.trans (by gcongr)) hb hi
  exact hfinal


theorem Conjectures.Goldbach.SurplusAffinePrimeBv : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ f : ℕ → ℝ, (f = U ∨ f = C) → |br P (S Y f) - E Y f / σ| ≤ η) := by
  exact pbAll 300 (by decide) Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov
    Conjectures.Goldbach.SurplusAffineMarkCost Conjectures.Goldbach.SurplusAffineTotientLog
    Conjectures.Goldbach.SurplusAffineMarks Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS.Goldbach.Linnik.twin_bounds.2.1
