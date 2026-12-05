import Mathlib
import Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap

namespace MajorArcAsymptoticRefuteAux

noncomputable section
open Finset MeasureTheory

private def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
private def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
private def S (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range (n + 1), (w k : ℂ) * e ((k : ℝ) * t)
private def f (n : ℕ) (t : ℝ) : ℂ := (S n t) ^ 2 * e (-(n : ℝ) * t)
private def R (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), w k * w (n - k)

private def A (n Q : ℕ) (u : ℝ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ u * Q / ((q : ℝ) * n)}

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_e_mul (a : ℝ) : Continuous (fun t : ℝ => e (a * t)) := by
  unfold e
  exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_const.mul continuous_id)))).mul continuous_const)

private lemma continuous_f (n : ℕ) : Continuous (f n) := by
  unfold f S
  refine (Continuous.pow ?_ 2).mul (continuous_e_mul (-(n : ℝ)))
  have hsum : ∀ s : Finset ℕ, Continuous (fun t => ∑ k ∈ s, (w k : ℂ) * e ((k : ℝ) * t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_e_mul (a : ℝ))).add ih
  exact hsum _

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume (0 : ℝ) 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : IntervalIntegrable (g a) volume (0 : ℝ) 1 := hg a (Finset.mem_insert_self a s)
    have hs_int : IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume (0 : ℝ) 1 :=
      intervalIntegrable_finset_sum' s g fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add ha_int hs_int, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma measurableSet_A (n Q : ℕ) (u : ℝ) : MeasurableSet (A n Q u) := by
  have hEq : A n Q u =
      ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ Finset.range (q + 1),
        {t : ℝ | a.Coprime q ∧ |t - (a : ℝ) / q| ≤ u * Q / ((q : ℝ) * n)} := by
    ext t
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, ⟨h1, h2⟩, a, by omega, h4, h5⟩
    · rintro ⟨q, ⟨h1, h2⟩, a, h3, h4, h5⟩
      exact ⟨q, a, h1, h2, by omega, h4, h5⟩
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun q _ => Finset.measurableSet_biUnion _ fun a _ => ?_
  by_cases hcop : a.Coprime q
  · have hset : {t : ℝ | a.Coprime q ∧ |t - (a : ℝ) / q| ≤ u * Q / ((q : ℝ) * n)} =
        {t : ℝ | |t - (a : ℝ) / q| ≤ u * Q / ((q : ℝ) * n)} := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨hcop, h⟩⟩
    rw [hset]
    exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  · have hset : {t : ℝ | a.Coprime q ∧ |t - (a : ℝ) / q| ≤ u * Q / ((q : ℝ) * n)} = ∅ := by
      ext t
      exact ⟨fun h => hcop h.1, False.elim⟩
    rw [hset]
    exact MeasurableSet.empty

private lemma integral_e_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, e ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [e]
  · simp only [hm, ite_false]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hfun : (fun t : ℝ => e ((m : ℝ) * t)) = fun t : ℝ => Complex.exp (c * t) := by
      ext t
      unfold e
      congr 1
      dsimp only [c]
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      have : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [h1]

private lemma integral_f_eq_R (n : ℕ) :
    (∫ t in (0 : ℝ)..1, f n t).re = R n := by
  have hexp : ∀ t : ℝ, f n t =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((w j * w k : ℝ) : ℂ) * e ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    unfold f S
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : e ((j : ℝ) * t) * e ((k : ℝ) * t) * e (-(n : ℝ) * t) =
        e ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring
    calc (w j : ℂ) * e ((j : ℝ) * t) * ((w k : ℂ) * e ((k : ℝ) * t)) * e (-(n : ℝ) * t)
        = ((w j : ℂ) * (w k : ℂ)) * (e ((j : ℝ) * t) * e ((k : ℝ) * t) * e (-(n : ℝ) * t)) := by ring
      _ = ((w j * w k : ℝ) : ℂ) * e ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
          rw [he, Complex.ofReal_mul]
  have hint_term : ∀ j k : ℕ, IntervalIntegrable
      (fun t : ℝ => ((w j * w k : ℝ) : ℂ) * e ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * t))
      volume (0 : ℝ) 1 := fun j k =>
    (continuous_const.mul (continuous_e_mul _)).intervalIntegrable 0 1
  have hI : (∫ t in (0 : ℝ)..1, f n t) = (R n : ℂ) := by
    simp_rw [hexp]
    rw [integral_finset_sum' _ _ fun j _ =>
      intervalIntegrable_finset_sum' _ _ fun k _ => hint_term j k]
    rw [show (R n : ℂ) = ∑ j ∈ Finset.range (n + 1), ((w j * w (n - j) : ℝ) : ℂ) by
      unfold R; rw [Complex.ofReal_sum]]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finset_sum' _ _ fun k _ => hint_term j k]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinner : ∀ k ∈ Finset.range (n + 1),
        (∫ t in (0 : ℝ)..1,
          ((w j * w k : ℝ) : ℂ) * e ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) =
        if k = n - j then ((w j * w (n - j) : ℝ) : ℂ) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_e_int]
      have hiff : (j : ℤ) + (k : ℤ) - (n : ℤ) = 0 ↔ k = n - j := by omega
      simp only [hiff]
      by_cases hkj : k = n - j <;> simp [hkj]
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mpr (show n - j < n + 1 by omega)]
  rw [hI, Complex.ofReal_re]

private lemma major_add_minor_eq_R (n Q : ℕ) (u : ℝ) :
    (∫ t in (0 : ℝ)..1, (A n Q u).indicator (f n) t).re +
    (∫ t in (0 : ℝ)..1, (A n Q u)ᶜ.indicator (f n) t).re = R n := by
  have hm := measurableSet_A n Q u
  have hf : IntervalIntegrable (f n) volume (0 : ℝ) 1 := (continuous_f n).intervalIntegrable 0 1
  have h1 : IntervalIntegrable ((A n Q u).indicator (f n)) volume 0 1 :=
    ⟨hf.1.indicator hm, hf.2.indicator hm⟩
  have h2 : IntervalIntegrable ((A n Q u)ᶜ.indicator (f n)) volume 0 1 :=
    ⟨hf.1.indicator hm.compl, hf.2.indicator hm.compl⟩
  rw [← Complex.add_re, ← intervalIntegral.integral_add h1 h2]
  have hsum : (fun t => (A n Q u).indicator (f n) t + (A n Q u)ᶜ.indicator (f n) t) = f n := by
    ext t
    by_cases ht : t ∈ A n Q u <;> simp [ht]
  rw [hsum, integral_f_eq_R]

private def primorial (y : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p

private lemma primorial_pos (y : ℕ) : 0 < primorial y :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

private lemma primorial_even {y : ℕ} (hy : 2 ≤ y) : Even (primorial y) := by
  have h2 : 2 ∈ (Finset.Icc 2 y).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hy⟩, Nat.prime_two⟩
  exact even_iff_two_dvd.mpr (Finset.dvd_prod_of_mem _ h2)

private lemma exists_primorial_ge (M : ℕ) : ∃ y : ℕ, 2 ≤ y ∧ ∀ y' ≥ y, M ≤ primorial y' := by
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (max 2 M)
  refine ⟨p, (le_max_left 2 M).trans hpM, fun y' hy' => ?_⟩
  have hmem : p ∈ (Finset.Icc 2 y').filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hy'⟩, hp⟩
  exact (le_max_right 2 M).trans (hpM.trans (Nat.le_of_dvd (primorial_pos y')
    (Finset.dvd_prod_of_mem _ hmem)))

private lemma q1_bounds {n : ℕ} (hn : 2 ^ 112 ≤ n) :
    let Q₁ := ⌊(n : ℝ) ^ (1 / 14 : ℝ)⌋₊
    n ≤ Q₁ ^ 16 ∧ Q₁ ^ 12 ≤ n := by
  intro Q₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : ((2 : ℝ) ^ 112) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ) ^ (1 / 14 : ℝ)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hn_pos.le _
  have hQ₁_le : (Q₁ : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hupper : Q₁ ^ 12 ≤ n := by
    have h1 : ((Q₁ ^ 12 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (Q₁ : ℝ) ^ 12 ≤ x ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₁_le 12
        _ = (n : ℝ) ^ ((1 / 14 : ℝ) * (12 : ℕ)) := by
            dsimp only [x]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ ≤ (n : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
            norm_num
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hlower : n ≤ Q₁ ^ 16 := by
    have hx_ge : (256 : ℝ) ≤ x := by
      have h256 : (256 : ℝ) = ((2 : ℝ) ^ 112) ^ (1 / 14 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 112, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h256]
      exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
    have hhalf : x / 2 ≤ (Q₁ : ℝ) := by
      have hlt := Nat.sub_one_lt_floor x
      linarith
    have h16 : (n : ℝ) ≤ ((Q₁ ^ 16 : ℕ) : ℝ) := by
      push_cast
      have hpow : (x / 2) ^ 16 ≤ (Q₁ : ℝ) ^ 16 :=
        pow_le_pow_left₀ (by linarith) hhalf 16
      have hx16 : (x / 2) ^ 16 = (n : ℝ) * ((n : ℝ) ^ (1 / 7 : ℝ) / (2 : ℝ) ^ 16) := by
        rw [div_pow]
        have hx16' : x ^ 16 = (n : ℝ) * (n : ℝ) ^ (1 / 7 : ℝ) := by
          dsimp only [x]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          have : (1 / 14 : ℝ) * (16 : ℕ) = 1 + (1 / 7 : ℝ) := by norm_num
          rw [this, Real.rpow_add hn_pos, Real.rpow_one]
        rw [hx16', mul_div_assoc]
      have hn17 : (2 : ℝ) ^ 16 ≤ (n : ℝ) ^ (1 / 7 : ℝ) := by
        have h216 : (2 : ℝ) ^ 16 = ((2 : ℝ) ^ 112) ^ (1 / 7 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 112, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h216]
        exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 7 : ℝ) / (2 : ℝ) ^ 16 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (1 / 7 : ℝ) / (2 : ℝ) ^ 16) :=
            mul_le_mul_of_nonneg_left hge1 hn_pos.le
        _ = (x / 2) ^ 16 := hx16.symm
        _ ≤ (Q₁ : ℝ) ^ 16 := hpow
    exact_mod_cast h16
  exact ⟨hlower, hupper⟩

end
end MajorArcAsymptoticRefuteAux

theorem Conjectures.Goldbach.MajorArcAsymptoticRefute :
    ¬ (by
      classical
      exact let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
        let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
        let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
        let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
        let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
        let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
        let major := fun n : ℕ => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume
        let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
        let SS := fun n : ℕ => 2 * C₀ * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → |(major n).re - SS n * (n : ℝ)| ≤ ε * (n : ℝ)) := by
  classical
  intro hAsymp
  obtain ⟨⟨_, _, C, hCpos, N₀, hSigned⟩, hGap⟩ :=
    Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap
  obtain ⟨c, hcpos, Y, hY2, hPrimGap⟩ := hGap 2 le_rfl
  obtain ⟨N₁, hAsympN⟩ := hAsymp (c / 2) (by linarith)
  let Mlog : ℕ := Nat.ceil (Real.exp (Real.sqrt (2 * C / c) + 1)) + 2
  let M : ℕ := max N₀ (max N₁ (max (2 ^ 112) Mlog))
  obtain ⟨y₀, hy₀2, hy₀⟩ := MajorArcAsymptoticRefuteAux.exists_primorial_ge M
  let y : ℕ := max Y y₀
  have hyY : Y ≤ y := le_max_left Y y₀
  have hyy₀ : y₀ ≤ y := le_max_right Y y₀
  have hy2 : 2 ≤ y := hY2.trans hyY
  let n : ℕ := MajorArcAsymptoticRefuteAux.primorial y
  have hnM : M ≤ n := hy₀ y hyy₀
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hnM
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnM
  have hn112 : 2 ^ 112 ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hnM
  have hnLog : Mlog ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hnM
  have hnEven : Even n := MajorArcAsymptoticRefuteAux.primorial_even hy2
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast MajorArcAsymptoticRefuteAux.primorial_pos y
  let Q₀ : ℕ := (Nat.log 2 (n + 2)) ^ 2
  let Q₁ : ℕ := ⌊(n : ℝ) ^ (1 / 14 : ℝ)⌋₊
  have hQ₁ := MajorArcAsymptoticRefuteAux.q1_bounds hn112
  obtain ⟨hss1, hMinor⟩ := hSigned n hnN₀ hnEven
  have hMinorQ₁ := (hMinor Q₁ hQ₁.1 hQ₁.2 1 (by norm_num) (by norm_num)).1
  have hGapY := hPrimGap y hyY
  have hAsympY := hAsympN n hnN₁ hnEven
  have hSumQ₁ := MajorArcAsymptoticRefuteAux.major_add_minor_eq_R n Q₁ 1
  have hA0 : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₀ ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (n : ℝ))} =
      MajorArcAsymptoticRefuteAux.A n Q₀ 1 := by
    ext t
    simp only [MajorArcAsymptoticRefuteAux.A, Set.mem_ofPred_eq, one_mul]
  let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let ss : ℝ := 2 * C₀ * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let maj0 : ℝ := (intervalIntegral ((MajorArcAsymptoticRefuteAux.A n Q₀ 1).indicator
    (MajorArcAsymptoticRefuteAux.f n)) (0 : ℝ) 1 MeasureTheory.volume).re
  let maj1 : ℝ := (intervalIntegral ((MajorArcAsymptoticRefuteAux.A n Q₁ 1).indicator
    (MajorArcAsymptoticRefuteAux.f n)) (0 : ℝ) 1 MeasureTheory.volume).re
  let min1 : ℝ := (intervalIntegral ((MajorArcAsymptoticRefuteAux.A n Q₁ 1)ᶜ.indicator
    (MajorArcAsymptoticRefuteAux.f n)) (0 : ℝ) 1 MeasureTheory.volume).re
  have hGap' : c * (n : ℝ) * ss ≤ maj1 - maj0 := hGapY
  have hMinor' : |min1 - (MajorArcAsymptoticRefuteAux.R n - (n : ℝ) * ss)| ≤
      C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := hMinorQ₁
  have hAsymp' : |maj0 - ss * (n : ℝ)| ≤ (c / 2) * (n : ℝ) := by
    have hAsympY' : |(intervalIntegral ({t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₀ ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (n : ℝ))}.indicator
        (MajorArcAsymptoticRefuteAux.f n)) (0 : ℝ) 1 MeasureTheory.volume).re - ss * (n : ℝ)| ≤
        (c / 2) * (n : ℝ) := hAsympY
    rwa [hA0] at hAsympY'
  have hss1' : 1 ≤ ss := hss1
  have hDiff1 : maj1 - (n : ℝ) * ss ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hEq : min1 - (MajorArcAsymptoticRefuteAux.R n - (n : ℝ) * ss) = (n : ℝ) * ss - maj1 := by
      linarith [hSumQ₁]
    rw [hEq] at hMinor'
    linarith [(abs_le.mp hMinor').1]
  have hLogGt : Real.sqrt (2 * C / c) + 1 ≤ Real.log (n : ℝ) := by
    have hExpLe : Real.exp (Real.sqrt (2 * C / c) + 1) ≤ (n : ℝ) := by
      have h1 : Real.exp (Real.sqrt (2 * C / c) + 1) ≤ (Nat.ceil (Real.exp (Real.sqrt (2 * C / c) + 1)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (Real.sqrt (2 * C / c) + 1)) : ℝ) ≤ (Mlog : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (Real.sqrt (2 * C / c) + 1)) ≤ Mlog by omega)
      have h3 : (Mlog : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLog
      linarith
    calc Real.sqrt (2 * C / c) + 1
        = Real.log (Real.exp (Real.sqrt (2 * C / c) + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hExpLe
  have hLogSq : 2 * C / c < (Real.log (n : ℝ)) ^ 2 := by
    have hs : 0 ≤ Real.sqrt (2 * C / c) := Real.sqrt_nonneg _
    have hlt : Real.sqrt (2 * C / c) < Real.log (n : ℝ) := by linarith
    calc 2 * C / c = (Real.sqrt (2 * C / c)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < (Real.log (n : ℝ)) ^ 2 := pow_lt_pow_left₀ hlt hs (by norm_num)
  have hErrLt : C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 < (c / 2) * (n : ℝ) := by
    have hlog2pos : 0 < (Real.log (n : ℝ)) ^ 2 := lt_trans (by positivity) hLogSq
    rw [div_lt_iff₀ hlog2pos]
    have h1 : C < (c / 2) * (Real.log (n : ℝ)) ^ 2 := by
      have := (div_lt_iff₀ hcpos).mp hLogSq
      linarith
    nlinarith
  have hcn : c * (n : ℝ) ≤ c * (n : ℝ) * ss := by nlinarith [mul_pos hcpos hnPos]
  have hlow : (n : ℝ) * ss - maj0 ≤ (c / 2) * (n : ℝ) := by
    have := (abs_le.mp hAsymp').1
    linarith
  linarith

