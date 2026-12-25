import Mathlib

noncomputable section
namespace OddFinal
open Finset DirichletCharacter ArithmeticFunction

def delta (r t : ℕ) : ℝ :=
  (if (t : ZMod r) = 1 then (1:ℝ) else 0) - (if (t : ZMod r) = -1 then (1:ℝ) else 0)
variable {q d t : ℕ} [NeZero q]

lemma allOdd (q : ℕ) [NeZero q] (t : ℕ) :
    2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ (-1) = -1), χ t) =
      ((q.totient:ℂ) * delta q t) := by
  classical
  rw [sum_filter,mul_sum]
  trans ∑ χ : DirichletCharacter ℂ q, (χ t - χ (-(t:ZMod q)))
  · refine sum_congr rfl fun χ _ => ?_
    rw [← neg_one_mul (t:ZMod q),map_mul]
    rcases χ.even_or_odd with h|h
    · change χ (-1) = 1 at h
      rw [h, if_neg (by norm_num : (1:ℂ) ≠ -1)]
      ring
    · change χ (-1) = -1 at h
      rw [h, if_pos rfl]
      ring
  rw [sum_sub_distrib, sum_characters_eq, sum_characters_eq]
  simp only [neg_eq_iff_eq_neg]
  unfold delta
  split_ifs <;> push_cast <;> ring

lemma minus_one [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) :
    changeLevel hd χ (-1) = χ (-1) := by
  have h := changeLevel_eq_cast_of_dvd χ hd (-1)
  rw [← ZMod.castHom_apply (h:=hd)] at h
  change changeLevel hd χ (-1) = χ (ZMod.castHom hd (ZMod d) (-1)) at h
  rw [map_neg (ZMod.castHom hd (ZMod d)),map_one] at h
  exact h

lemma pcl {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ht : t.Coprime d) :
    χ.primitiveCharacter t = χ t := by
  have hu := (ZMod.isUnit_iff_coprime t d).mpr ht
  have h := changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level hu.unit
  rw [hu.unit_spec,← ZMod.castHom_apply (h:=χ.conductor_dvd_level),map_natCast (ZMod.castHom χ.conductor_dvd_level (ZMod χ.conductor)),
    changeLevel_primitiveCharacter] at h
  exact h.symm

lemma liftOdd [NeZero d] (hd : d ∣ q) (ht : t.Coprime d) :
    2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ (-1) = -1 ∧ χ.conductor ∣ d), χ.primitiveCharacter t) =
      (d.totient:ℂ)*delta d t := by
  classical
  rw [← allOdd]
  congr 1
  symm
  refine sum_bij (fun χ _ => changeLevel hd χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,by
      rw [minus_one, conductor_changeLevel]; exact ⟨(mem_filter.mp hχ).2,χ.conductor_dvd_level⟩⟩
  · intro χ _ ψ _ h
    exact changeLevel_injective hd h
  · intro χ hχ
    obtain ⟨h,s⟩ := (mem_filter.mp hχ).2
    have hh := (mem_conductorSet_iff_conductor_dvd χ hd).mpr s
    change FactorsThrough χ d at hh
    obtain ⟨_,ψ,hψ⟩ := hh
    exact ⟨ψ,mem_filter.mpr ⟨mem_univ _,by rwa [← minus_one hd,← hψ]⟩,hψ.symm⟩
  · intro χ _
    have h := primitiveCharacter_changeLevel_apply hd χ t
    push_cast at h
    rw [h,pcl χ ht]


theorem first : (∀ (d t : ℕ), 1 ≤ d →
      2 * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d =>
        χ (-1) = -1 ∧ χ.conductor = d), χ t) =
        if Nat.Coprime t d then
          ((∑ e ∈ d.divisors,
            (ArithmeticFunction.moebius (d / e) : ℝ) * (Nat.totient e : ℝ) * delta e t : ℝ) : ℂ)
        else 0) := by
  classical
  intro n x hn
  letI : NeZero n := ⟨by omega⟩
  split
  next hx =>
    let f (e : ℕ) := 2 * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n =>
      χ (-1) = -1 ∧ χ.conductor = e), χ.primitiveCharacter x
    let g (e : ℕ) : ℂ := e.totient * (delta e x:ℂ)
    have h : ∀ e > 0, e ∈ {e : ℕ | e ∣ n} → ∑ d ∈ e.divisors, f d = g e := by
      intro e he hen
      letI : NeZero e := ⟨he.ne'⟩
      let S := univ.filter (fun χ : DirichletCharacter ℂ n =>
        χ (-1) = -1 ∧ χ.conductor ∣ e)
      have m : ∀ χ ∈ S, conductor χ ∈ e.divisors :=
        fun χ hχ => Nat.mem_divisors.mpr ⟨(mem_filter.mp hχ).2.2,he.ne'⟩
      unfold f g
      rw [← mul_sum,← liftOdd hen (Nat.Coprime.of_dvd_right hen hx),
        ← sum_fiberwise_of_maps_to (g:=conductor) m]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have a : (univ.filter (fun χ : DirichletCharacter ℂ n =>
          χ (-1) = -1 ∧ χ.conductor = i)) = S.filter (fun χ => χ.conductor = i) := by
        ext χ
        simp only [S,mem_filter,mem_univ,true_and]
        exact ⟨fun h => ⟨⟨h.1,h.2 ▸ (Nat.mem_divisors.mp hi).1⟩,h.2⟩,
          fun h => ⟨h.1.1,h.2⟩⟩
      rw [a]
    have hm := (sum_eq_iff_sum_mul_moebius_eq_on (f:=f) (g:=g)
      {e | e ∣ n} (fun a b ab h => ab.trans h)).mp h n hn (dvd_refl _)
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a : ℂ) * g b)] at hm
    simp only [g, f] at hm
    simp only [Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_intCast,
      Complex.ofReal_natCast,mul_assoc]
    rw [hm]
    congr 1
    exact sum_congr rfl fun χ _ => (pcl χ hx).symm
  next hx =>
    apply mul_eq_zero_of_right
    exact sum_eq_zero fun χ _ => MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime x n).not.mpr hx)

theorem second : (∀(q p j : ℕ), 4 ≤ q → Even q → p ∈ q.primeFactors → 1 ≤ j →
      ((2 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
          χ (-1) = -1 ∧ ¬ (p ∣ χ.conductor)),
          χ.primitiveCharacter ((p ^ j : ℕ) : ZMod χ.conductor)) =
        ((delta (q / p ^ (q.factorization p)) (p ^ j) /
          (Nat.totient (p ^ (q.factorization p)) : ℝ) : ℝ) : ℂ)) := by
  classical
  intro n p j hn _ hpn _
  have hp := (Nat.mem_primeFactors.mp hpn).1
  letI : NeZero n := ⟨by omega⟩
  let a := p^n.factorization p
  let b := n/a
  have ha : a ∣ n := Nat.ordProj_dvd _ _
  have hb : b ∣ n := Nat.div_dvd_of_dvd ha
  have hh : a*b = n := Nat.mul_div_cancel' ha
  have ap : 0 < a := pow_pos hp.pos _
  have bp : 0 < b := Nat.pos_of_dvd_of_pos hb (by omega)
  letI : NeZero b := ⟨bp.ne'⟩
  have hcop : p.Coprime b := Nat.coprime_ordCompl hp (NeZero.ne n)
  have hcc : a.Coprime b := hcop.pow_left _
  have e (χ : DirichletCharacter ℂ n) : ¬ p ∣ χ.conductor ↔ χ.conductor ∣ b := by
    refine ⟨fun h => ?_, fun h he => hp.coprime_iff_not_dvd.mp hcop (he.trans h)⟩
    have c : χ.conductor.Coprime a := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right _
    exact c.dvd_of_dvd_mul_left (hh.symm ▸ χ.conductor_dvd_level)
  have ht : n.totient = a.totient * b.totient := hh ▸ Nat.totient_mul hcc
  have nz1 : (a.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr ap).ne'
  have nz2 : (b.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr bp).ne'
  simp only [e,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div, liftOdd hb (hcop.pow_left j),ht,Nat.cast_mul]
  change _ = (delta b (p^j):ℂ) / a.totient
  field_simp

lemma band {q t : ℕ} (hq : 10 ≤ q) (ht : t ∈ Ioo (q/2) (3*q/2)) :
    delta q t = (if t = q+1 then (1:ℝ) else 0) - (if t = q-1 then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := mem_Ioo.mp ht
  have l : (t : ZMod q) = 1 ↔ t = q+1 := by
    rw [← sub_eq_zero,← Nat.cast_one (R:=ZMod q),← Nat.cast_sub (by omega : 1 ≤ t),
      ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · intro h
      rw [show t-1=q by omega]
  have r : (t : ZMod q) = -1 ↔ t = q-1 := by
    rw [← add_eq_zero_iff_eq_neg,← Nat.cast_one (R:=ZMod q),← Nat.cast_add,
      ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · intro h
      rw [show t+1=q by omega]
  simp only [delta,l,r]

lemma mainSum {q : ℕ} (hq : 10 ≤ q) (h : ℕ → ℝ) (hl : h (q - 1) = 1) (hr : h (q+1) = 1) :
    ((2 / (q.totient:ℝ):ℝ):ℂ) * (∑ χ ∈ univ.filter
        (fun χ : DirichletCharacter ℂ q => χ (-1) = -1),
        ∑ t ∈ Ioo (q/2) (3*q/2), ((vonMangoldt t * h t:ℝ):ℂ) * χ t) =
      ((vonMangoldt (q+1) - vonMangoldt (q-1) : ℝ):ℂ) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have nz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega)).ne'
  rw [sum_comm,mul_sum]
  trans ∑ t ∈ Ioo (q/2) (3*q/2), ((if t = q+1 then ((vonMangoldt t:ℝ):ℂ) else 0) -
    (if t = q-1 then ((vonMangoldt t:ℝ):ℂ) else 0))
  · refine sum_congr rfl fun t ht => ?_
    rw [← mul_sum, mul_left_comm,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,
      div_mul_eq_mul_div,allOdd,band hq ht]
    split_ifs with ha hb hb
    · omega
    · rw [ha,hr]; push_cast; field_simp; ring
    · rw [hb,hl]; push_cast; field_simp; ring
    · simp
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_Ioo.mpr ⟨by omega,by omega⟩),
    if_pos (mem_Ioo.mpr ⟨by omega,by omega⟩),Complex.ofReal_sub]

theorem third : (∀(q : ℕ) (h : ℕ → ℝ), 10 ≤ q → Even q →
      (∀ t : ℕ, (2 * t ≤ q ∨ 3 * q ≤ 2 * t) → h t = 0) →
      h (q - 1) = 1 → h (q + 1) = 1 →
      let oddQ : Finset (DirichletCharacter ℂ q) :=
        Finset.univ.filter (fun χ => χ (-1) = -1)
      let Mq : ℂ :=
        ((2 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ χ ∈ oddQ,
            ((∑ t ∈ Finset.Ioo (q / 2) (3 * q / 2),
                ((ArithmeticFunction.vonMangoldt t * h t : ℝ) : ℂ) * χ t) +
              ∑ p ∈ q.primeFactors,
                if ¬ (p ∣ χ.conductor) then
                  ((Real.log (p : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
                      ((h (p ^ j) : ℝ) : ℂ) * χ.primitiveCharacter ((p ^ j : ℕ) : ZMod χ.conductor)
                else 0)
      let Cq : ℝ :=
        ∑ p ∈ q.primeFactors,
          (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
              h (p ^ j) * delta (q / p ^ (q.factorization p)) (p ^ j)
      (Cq : ℂ) - Mq =
        ((ArithmeticFunction.vonMangoldt (q - 1) - ArithmeticFunction.vonMangoldt (q + 1) : ℝ) : ℂ)) := by
  classical
  intro n h hn he _ hl hr
  dsimp only
  rw [sum_add_distrib, mul_add,mainSum hn h hl hr]
  have hc : ((∑ p ∈ n.primeFactors,
          (Real.log p / (Nat.totient (p ^ (n.factorization p)) : ℝ)) *
            ∑ j ∈ Icc 1 (Nat.log p (3 * n)),
              h (p ^ j) * delta (n / p ^ (n.factorization p)) (p ^ j):ℝ):ℂ) =
       ((2 / (n.totient:ℝ):ℝ):ℂ) *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = -1),
            ∑ p ∈ n.primeFactors,
              if ¬ (p ∣ χ.conductor) then
                (Real.log p:ℂ) * ∑ j ∈ Icc 1 (Nat.log p (3*n)),
                    (h (p^j):ℂ) * χ.primitiveCharacter ((p ^ j : ℕ) : ZMod χ.conductor)
              else 0 := by
    rw [Complex.ofReal_sum, sum_comm,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_filter,filter_filter,← mul_sum,sum_comm,Complex.ofReal_mul,Complex.ofReal_sum,
      mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum,← mul_assoc, mul_comm _ (∑ χ ∈ _, _)]
    have e := second n p j (by omega) he hp (mem_Icc.mp hj).1
    rw [← mul_assoc, mul_comm ((2 / (n.totient:ℝ):ℝ):ℂ) (Real.log p:ℂ),mul_assoc (Real.log p:ℂ), e]
    push_cast
    ring
  rw [hc,Complex.ofReal_sub,Complex.ofReal_sub]
  ring

lemma jbound {n p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (h : ℕ → ℝ) (hs : ∀ t, (2*t ≤ n ∨ 3*n ≤ 2*t) → h t = 0)
    (hm : ∀ t, |h t| ≤ 1) (b : ℕ) :
    |∑ j ∈ s, h (p ^ j) * delta b (p ^ j)| ≤ 2 := by
  let w := s.filter (fun j => h (p^j) ≠ 0)
  have hc : w.card ≤ 2 := by
    by_cases hw : w.Nonempty
    · let a := w.min' hw
      have prop (i : ℕ) (hi : i ∈ w) : n < 2*p^i ∧ 2*p^i < 3*n := by
        have z := (mem_filter.mp hi).2
        exact ⟨lt_of_not_ge fun hn => z (hs _ (.inl hn)), lt_of_not_ge fun hn => z (hs _ (.inr hn))⟩
      refine le_trans (card_le_card (show w ⊆ {a,a+1} from ?_)) card_le_two
      intro j hj
      have ha : a ≤ j := min'_le _ _ hj
      have hb := prop _ (min'_mem _ hw)
      have hj' := prop _ hj
      simp only [mem_insert,mem_singleton]
      by_contra e
      have g : a+2 ≤ j := by omega
      have u : p^a*2^2 ≤ p^j := by
        refine le_trans ?_ (Nat.pow_le_pow_right hp.pos g)
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
      change n < 2*p^a ∧ _ at hb
      omega
    · rw [not_nonempty_iff_eq_empty.mp hw, card_empty]; omega
  rw [← sum_subset (show w ⊆ s from filter_subset _ _) (by
    intro j hj hnj
    rw [not_ne_iff.mp (fun hh => hnj (mem_filter.mpr ⟨hj,hh⟩)),zero_mul])]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) ?_)
  · intro j hj
    rw [abs_mul]
    have hd : |delta b (p^j)| ≤ 1 := by unfold delta; split_ifs <;> norm_num
    exact mul_le_one₀ (hm _) (abs_nonneg _) hd
  · simpa using (show (w.card:ℝ) ≤ 2 by exact_mod_cast hc)

theorem fourth : (∀(q : ℕ) (h : ℕ → ℝ), 10 ≤ q → Even q →
      (∀ t : ℕ, (2 * t ≤ q ∨ 3 * q ≤ 2 * t) → h t = 0) →
      (∀ t : ℕ, |h t| ≤ 1) →
      |∑ p ∈ q.primeFactors,
        (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
            h (p ^ j) * delta (q / p ^ (q.factorization p)) (p ^ j)| ≤
        2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
  intro n h hn _ hs hm
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hpn => ?_)
  obtain ⟨hp,hp1,nn⟩ := Nat.mem_primeFactors.mp hpn
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : (p:ℝ)-1 ≤ Nat.totient (p^n.factorization p) := by
    rw [Nat.totient_prime_pow hp (hp.factorization_pos_of_dvd nn hp1), Nat.cast_mul,
      Nat.cast_sub hp.one_le,Nat.cast_one]
    exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.one_le_pow _ _ hp.pos)
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.log p / Nat.totient (p^n.factorization p)),
    mul_comm (2:ℝ)]
  exact mul_le_mul (div_le_div_of_nonneg_left hl (by linarith) ha) (jbound hp _ h hs hm _)
    (abs_nonneg _) (div_nonneg hl (by linarith))


end OddFinal
end

/-!
# Divisor average of the odd correction

For each p and j, encode q by its p-adic exponent and the remaining factor.
Nonzero terms have remaining factor dividing p^j - 1 or p^j + 1. Summing
the reciprocal prime-power totients over the first coordinate is geometric.
-/

noncomputable section
namespace OddAvg

open Finset

def delta (r t : ℕ) : ℝ :=
  (if (t : ZMod r) = 1 then (1 : ℝ) else 0) - (if (t : ZMod r) = -1 then (1 : ℝ) else 0)

def weight (p a : ℕ) : ℝ := Real.log p / (Nat.totient (p^a) : ℝ)

def bound (p : ℕ) : ℝ := (p : ℝ) * Real.log p / ((p : ℝ) - 1)^2

def hit (p j q : ℕ) : ℝ :=
  weight p (q.factorization p) * |delta (q / p ^ (q.factorization p)) (p ^ j)|

def near (t : ℕ) := (t - 1).divisors ∪ (t + 1).divisors

lemma delta_abs (r t : ℕ) : |delta r t| ≤ 1 := by
  unfold delta
  split_ifs <;> norm_num

lemma delta_mem {r t : ℕ} (ht : 1 < t) (hd : delta r t ≠ 0) : r ∈ near t := by
  unfold near
  by_cases hp : (t : ZMod r) = 1
  · refine mem_union.mpr (Or.inl (Nat.mem_divisors.mpr ⟨?_,by omega⟩))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ht.le, Nat.cast_one, hp, sub_self]
  · have hn : (t : ZMod r) = -1 := by
      by_contra hn
      exact hd (by simp [delta, hp, hn])
    refine mem_union.mpr (Or.inr (Nat.mem_divisors.mpr ⟨?_, by omega⟩))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hn, neg_add_cancel]

lemma weight_nonneg {p : ℕ} (hp : Nat.Prime p) (a : ℕ) : 0 ≤ weight p a :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (by positivity)

lemma hit_nonneg {p : ℕ} (hp : Nat.Prime p) (j q : ℕ) : 0 ≤ hit p j q :=
  mul_nonneg (weight_nonneg hp _) (abs_nonneg _)

lemma bound_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ bound p := by
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  unfold bound
  positivity

lemma weight_partial {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    ∑ a ∈ Icc 1 m, weight p a = bound p * (1 - 1 / ((p : ℝ)^m)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 1 ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), ih, weight, Nat.totient_prime_pow_succ hp,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one, pow_succ, bound]
    field_simp
    ring

lemma weight_sum {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    ∑ a ∈ Icc 1 m, weight p a ≤ bound p := by
  rw [weight_partial hp]
  exact mul_le_of_le_one_right (bound_nonneg hp) (sub_le_self _ (by positivity))

lemma prime_le_half {p q : ℕ} (hq : 10 ≤ q) (he : Even q) (hp : p ∈ q.primeFactors) :
    2 * p ≤ q := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ q := by
    intro h
    subst q
    have ht : 2 ∣ p := even_iff_two_dvd.mp he
    have := (hp'.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp ht
    omega
  obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactors hp
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  rw [ha, mul_comm 2]
  exact Nat.mul_le_mul_left p ha2

def code (p q : ℕ) : ℕ × ℕ := (q.factorization p, q / p ^ q.factorization p)

lemma code_inj (p : ℕ) : Function.Injective (code p) := by
  intro q q' h
  have he := congrArg (fun z : ℕ × ℕ => p ^ z.1 * z.2) h
  exact (Nat.ordProj_mul_ordCompl_eq_self q p).symm.trans
    (he.trans (Nat.ordProj_mul_ordCompl_eq_self q' p))

lemma code_mem {p q j Y : ℕ} (hp : p ∈ q.primeFactors) (hy : q ≤ Y) (hj : 2 ≤ j)
    (hh : hit p j q ≠ 0) : code p q ∈ (Icc 1 Y) ×ˢ (near (p^j)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq := (Nat.mem_primeFactors.mp hp).2.2
  have ha : 1 ≤ q.factorization p :=
    (hp'.dvd_iff_one_le_factorization hq).mp (Nat.dvd_of_mem_primeFactors hp)
  have hau : q.factorization p ≤ Y := by
    have hlt : q.factorization p < p ^ (q.factorization p) := Nat.lt_pow_self hp'.one_lt
    exact hlt.le.trans ((Nat.ordProj_le p hq).trans hy)
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hau⟩, ?_⟩
  refine delta_mem (Nat.one_lt_pow (by omega) hp'.one_lt) ?_
  intro hz
  exact hh (by simp [hit, code] at hz ⊢; simp [hz])

def numDiv (t : ℕ) : ℝ := ((t - 1).divisors.card + (t + 1).divisors.card : ℕ)

lemma box_sum {p : ℕ} (hp : Nat.Prime p) (Y t : ℕ) :
    ∑ z ∈ (Icc 1 Y) ×ˢ (near t), weight p z.1 ≤ bound p * numDiv t := by
  rw [sum_product_right]
  calc
    _ ≤ ∑ _ ∈ near t, bound p := sum_le_sum (fun _ _ => weight_sum hp Y)
    _ = bound p * ((near t).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (bound_nonneg hp)
      unfold numDiv near
      exact_mod_cast card_union_le _ _

lemma column {p j Y : ℕ} (hp : Nat.Prime p) (hj : 2 ≤ j)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q ≤ Y ∧ p ∈ q.primeFactors) :
    ∑ q ∈ Q, hit p j q ≤ bound p * numDiv (p^j) := by
  rw [← sum_filter_ne_zero]
  refine le_trans ?_ (box_sum hp Y (p^j))
  refine sum_le_sum_of_injOn (code p) (code_inj p).injOn ?_ ?_ ?_
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hqQ, hh⟩ := mem_filter.mp hq
    obtain ⟨hy,hpq⟩ := hQ q hqQ
    exact code_mem hpq hy hj hh
  · intro q _
    exact mul_le_of_le_one_right (weight_nonneg hp _) (delta_abs _ _)
  · exact fun z _ _ => weight_nonneg hp _

def qs (Y : ℕ) := (Icc 10 Y).filter Even
def ps (Y : ℕ) := (Icc 2 (3*Y)).filter Nat.Prime
def js (p q : ℕ) := (Icc 1 (Nat.log p (3*q))).filter
    (fun j => q < 2 * p^j ∧ 2 * p^j < 3*q)

lemma js_sub {Y p q : ℕ} (hq : q ∈ qs Y) (hp : p ∈ q.primeFactors) :
    js p q ⊆ Icc 2 (Nat.log p (3*Y)) := by
  obtain ⟨hqI,he⟩ := mem_filter.mp hq
  obtain ⟨hq10,hqY⟩ := mem_Icc.mp hqI
  intro j hj
  obtain ⟨hjI,hjt,_⟩ := mem_filter.mp hj
  obtain ⟨hj1,hjL⟩ := mem_Icc.mp hjI
  refine mem_Icc.mpr ⟨?_, hjL.trans (Nat.log_mono_right (by omega))⟩
  by_contra! h
  have hj' : j = 1 := by omega
  rw [hj',pow_one] at hjt
  exact hjt.not_ge (prime_le_half hq10 he hp)

lemma prime_switch (Y : ℕ) :
    ∑ q ∈ qs Y, ∑ p ∈ q.primeFactors, ∑ j ∈ js p q, hit p j q =
      ∑ p ∈ ps Y, ∑ q ∈ (qs Y).filter (fun q => p ∈ q.primeFactors),
        ∑ j ∈ js p q, hit p j q := by
  refine sum_comm' ?_
  intro q p
  rw [mem_filter]
  refine ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩
  obtain ⟨hq,hp⟩ := h
  obtain ⟨hq10,hqY⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.le_of_dvd (by omega : 0 < q) (Nat.dvd_of_mem_primeFactors hp)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,by omega⟩,hp'⟩

lemma prime_bound (Y : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (∑ q ∈ (qs Y).filter (fun q => p ∈ q.primeFactors), ∑ j ∈ js p q, hit p j q) ≤
      bound p * ∑ j ∈ Icc 2 (Nat.log p (3*Y)), numDiv (p^j) := by
  let Q := (qs Y).filter (fun q => p ∈ q.primeFactors)
  calc
    _ = ∑ j ∈ Icc 2 (Nat.log p (3*Y)), ∑ q ∈ Q.filter (fun q => j ∈ js p q), hit p j q := by
      refine sum_comm' ?_
      intro q j
      change q ∈ Q ∧ j ∈ js p q ↔ _
      exact ⟨fun h => ⟨mem_filter.mpr h,js_sub (mem_filter.mp h.1).1 (mem_filter.mp h.1).2 h.2⟩,
        fun h => mem_filter.mp h.1⟩
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro j hj
      refine column (Y := Y) hp (mem_Icc.mp hj).1 _ ?_
      intro q hq
      obtain ⟨hq',hpq⟩ := mem_filter.mp (mem_filter.mp hq).1
      exact ⟨(mem_Icc.mp (mem_filter.mp hq').1).2,hpq⟩

theorem avg : (∀ (Y : ℕ), 10 ≤ Y →
      (∑ q ∈ (Finset.Icc 10 Y).filter Even,
        ∑ p ∈ q.primeFactors,
          (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
            ∑ j ∈ (Finset.Icc 1 (Nat.log p (3 * q))).filter (fun j => q < 2 * p ^ j ∧ 2 * p ^ j < 3 * q),
              |delta (q / p ^ (q.factorization p)) (p ^ j)|) ≤
        ∑ p ∈ (Finset.Icc 2 (3 * Y)).filter Nat.Prime,
          ((p : ℝ) * Real.log (p : ℝ) / (((p : ℝ) - 1) ^ 2)) *
            ∑ j ∈ Finset.Icc 2 (Nat.log p (3 * Y)),
              (((p ^ j - 1).divisors.card + (p ^ j + 1).divisors.card : ℕ) : ℝ)) := by
  intro Y _
  change (∑ q ∈ qs Y, ∑ p ∈ q.primeFactors,
      weight p (q.factorization p) * ∑ j ∈ js p q,
        |delta (q / p ^ (q.factorization p)) (p^j)|) ≤
    ∑ p ∈ ps Y, bound p * ∑ j ∈ Icc 2 (Nat.log p (3*Y)), numDiv (p^j)
  have he : ∀ p q : ℕ, weight p (q.factorization p) *
      (∑ j ∈ js p q, |delta (q / p ^ (q.factorization p)) (p^j)|) =
      ∑ j ∈ js p q, hit p j q := fun p q => mul_sum _ _ _
  simp_rw [he]
  rw [prime_switch]
  exact sum_le_sum (fun p hp => prime_bound Y (mem_filter.mp hp).2)

end OddAvg
end


theorem Conjectures.Goldbach.RoughOddFirstMomentTraceAndDivisorAverage : (
by
  classical
  exact
    let Δ : ℕ → ℕ → ℝ := fun r t =>
      (if (t : ZMod r) = 1 then (1 : ℝ) else 0) - (if (t : ZMod r) = -1 then (1 : ℝ) else 0)
    (∀ (d t : ℕ), 1 ≤ d →
      2 * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d =>
        χ (-1) = -1 ∧ χ.conductor = d), χ t) =
        if Nat.Coprime t d then
          ((∑ e ∈ d.divisors,
            (ArithmeticFunction.moebius (d / e) : ℝ) * (Nat.totient e : ℝ) * Δ e t : ℝ) : ℂ)
        else 0) ∧
    (∀ (q p j : ℕ), 4 ≤ q → Even q → p ∈ q.primeFactors → 1 ≤ j →
      ((2 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
          χ (-1) = -1 ∧ ¬ (p ∣ χ.conductor)),
          χ.primitiveCharacter ((p ^ j : ℕ) : ZMod χ.conductor)) =
        ((Δ (q / p ^ (q.factorization p)) (p ^ j) /
          (Nat.totient (p ^ (q.factorization p)) : ℝ) : ℝ) : ℂ)) ∧
    (∀ (q : ℕ) (h : ℕ → ℝ), 10 ≤ q → Even q →
      (∀ t : ℕ, (2 * t ≤ q ∨ 3 * q ≤ 2 * t) → h t = 0) →
      h (q - 1) = 1 → h (q + 1) = 1 →
      let oddQ : Finset (DirichletCharacter ℂ q) :=
        Finset.univ.filter (fun χ => χ (-1) = -1)
      let Mq : ℂ :=
        ((2 / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ χ ∈ oddQ,
            ((∑ t ∈ Finset.Ioo (q / 2) (3 * q / 2),
                ((ArithmeticFunction.vonMangoldt t * h t : ℝ) : ℂ) * χ t) +
              ∑ p ∈ q.primeFactors,
                if ¬ (p ∣ χ.conductor) then
                  ((Real.log (p : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
                      ((h (p ^ j) : ℝ) : ℂ) * χ.primitiveCharacter ((p ^ j : ℕ) : ZMod χ.conductor)
                else 0)
      let Cq : ℝ :=
        ∑ p ∈ q.primeFactors,
          (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
              h (p ^ j) * Δ (q / p ^ (q.factorization p)) (p ^ j)
      (Cq : ℂ) - Mq =
        ((ArithmeticFunction.vonMangoldt (q - 1) - ArithmeticFunction.vonMangoldt (q + 1) : ℝ) : ℂ)) ∧
    (∀ (q : ℕ) (h : ℕ → ℝ), 10 ≤ q → Even q →
      (∀ t : ℕ, (2 * t ≤ q ∨ 3 * q ≤ 2 * t) → h t = 0) →
      (∀ t : ℕ, |h t| ≤ 1) →
      |∑ p ∈ q.primeFactors,
        (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (Nat.log p (3 * q)),
            h (p ^ j) * Δ (q / p ^ (q.factorization p)) (p ^ j)| ≤
        2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) ∧
    (∀ (Y : ℕ), 10 ≤ Y →
      (∑ q ∈ (Finset.Icc 10 Y).filter Even,
        ∑ p ∈ q.primeFactors,
          (Real.log (p : ℝ) / (Nat.totient (p ^ (q.factorization p)) : ℝ)) *
            ∑ j ∈ (Finset.Icc 1 (Nat.log p (3 * q))).filter (fun j => q < 2 * p ^ j ∧ 2 * p ^ j < 3 * q),
              |Δ (q / p ^ (q.factorization p)) (p ^ j)|) ≤
        ∑ p ∈ (Finset.Icc 2 (3 * Y)).filter Nat.Prime,
          ((p : ℝ) * Real.log (p : ℝ) / (((p : ℝ) - 1) ^ 2)) *
            ∑ j ∈ Finset.Icc 2 (Nat.log p (3 * Y)),
              (((p ^ j - 1).divisors.card + (p ^ j + 1).divisors.card : ℕ) : ℝ))
) := by
  classical
  exact ⟨OddFinal.first, OddFinal.second, OddFinal.third, OddFinal.fourth, OddAvg.avg⟩
