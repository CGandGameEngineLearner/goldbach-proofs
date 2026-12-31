import Conjectures.TriangleLogSaving.Gv03.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

private def discrTail (T : Finset ℕ) := ∏ i ∈ T, ∏ j ∈ T, max 1 (i-j)

private lemma discrSize (T : Finset ℕ) (x : ℝ) (hx : 1 ≤ x)
    (hT : ∀ i ∈ T, (i:ℝ) ≤ x) :
    0 < discrTail T ∧ (discrTail T : ℝ) ≤ x^(T.card^2) := by
  constructor
  · exact prod_pos fun _ _ => prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  · unfold discrTail
    simp only [Nat.cast_prod]
    rw [sq, pow_mul]
    rw [← prod_const]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => prod_nonneg fun _ _ => by positivity
    intro i hi
    rw [← prod_const]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => by positivity
    intro j _
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hx ((Nat.cast_le.mpr (Nat.sub_le i j)).trans (hT i hi))

private lemma noColl (a p : ℕ) (S : Finset ℕ) (ha : a ∉ S)
    (hp : ¬ p ∣ discrTail (insert a S)) : (res a S p).card = S.card := by
  let T := insert a S
  have ltcase (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (he : i % p = j % p) (hl : j < i) : False := by
    apply hp
    apply dvd_trans _ (dvd_prod_of_mem _ hi)
    apply dvd_trans _ (dvd_prod_of_mem _ hj)
    rw [max_eq_right (show 1 ≤ i-j by omega)]
    exact (Nat.ModEq.dvd' (show j ≡ i [MOD p] from he.symm))
  have inj : Set.InjOn (fun i => i % p) (T : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (ltcase j i hj hi he.symm h).elim
    · exact h
    · exact (ltcase i j hi hj he h).elim
  have sub : (S : Set ℕ) ⊆ (T : Set ℕ) := fun i hi => mem_insert_of_mem hi
  have hne : a % p ∉ S.image (· % p) := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact ha (inj (sub hi) (mem_insert_self a S) he ▸ hi)
  rw [res, erase_eq_of_notMem hne, card_image_of_injOn (inj.mono sub)]

private lemma quad (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 2*u) (h : v = u + u*v) (k : ℕ) :
    |1 - k*v - (1-u)^k| ≤ 2*(k:ℝ)^2*u^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ, show 1 - ((k:ℝ)+1)*v - (1-u)^k*(1-u) =
        (1 - k*v - (1-u)^k)*(1-u) - ((k:ℝ)+1)*u*v by linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu'), abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)*u*v)]
    calc
      _ ≤ 2*(k:ℝ)^2*u^2*1 + ((k:ℝ)+1)*u*(2*u) := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith [show 0 ≤ (k:ℝ)*u^2 by positivity]

private def bill (k : ℕ) (D p : ℕ) : ℝ :=
  2*(k:ℝ)^2*(1/(p:ℝ)^2) + 2*k*(if p ∣ D then 1/(p:ℝ) else 0)

private lemma termBound (a p : ℕ) (S : Finset ℕ) (ha : a ∉ S) (hp : p.Prime) :
    |1 - ((res a S p).card : ℝ) / ((p:ℝ)-1) - (1-1/(p:ℝ))^S.card| ≤
    bill S.card (discrTail (insert a S)) p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have hm : 0 < (p:ℝ)-1 := by linarith
  have hv : 1/((p:ℝ)-1) ≤ 2*(1/(p:ℝ)) := by field_simp; linarith
  have he := quad (1/p) (1/((p:ℝ)-1)) (by positivity) (by field_simp; linarith)
    (by positivity) hv (by field_simp; ring) S.card
  unfold bill
  refine (abs_sub_le _ (1 - S.card*(1/((p:ℝ)-1))) _).trans ?_
  rw [add_comm]
  apply add_le_add
  · simpa only [div_pow, one_pow] using he
  · split
    · have hc : ((res a S p).card:ℝ) ≤ S.card := by
        exact_mod_cast (card_le_card (erase_subset _ _)).trans card_image_le
      rw [div_eq_mul_one_div, show 1 - ((res a S p).card:ℝ)*(1/((p:ℝ)-1)) -
          (1 - S.card*(1/((p:ℝ)-1))) =
          ((S.card:ℝ) - (res a S p).card)*(1/((p:ℝ)-1)) by ring,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by positivity))]
      calc
        _ ≤ (S.card:ℝ)*(2*(1/(p:ℝ))) := by
          gcongr
          exact sub_le_self _ (by positivity)
        _ = _ := by ring
    · next h => rw [noColl a p S ha h, div_eq_mul_one_div, sub_self, abs_zero, mul_zero]

private lemma expandBound (P : Finset ℕ) (f g : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (hg : ∀ p ∈ P, b ≤ g p)
    (hs : ∑ p ∈ P, |f p - g p| ≤ b/2) :
    b * |∏ p ∈ P, f p - ∏ p ∈ P, g p| ≤
      (2 * ∑ p ∈ P, |f p - g p|) * ∏ p ∈ P, g p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [sum_insert hp] at hs
    have hsmall := (le_add_of_nonneg_left (abs_nonneg (f p - g p))).trans hs
    have hgp := hg p (mem_insert_self ..)
    have hgP (q) (hq : q ∈ P) := hg q (mem_insert_of_mem hq)
    have hpos := prod_nonneg (s := P) fun q hq => hb.le.trans (hgP q hq)
    have hi := ih hgP hsmall
    have hf : |∏ q ∈ P, f q| ≤ 2*∏ q ∈ P, g q := by
      have hh : |∏ q ∈ P, f q - ∏ q ∈ P, g q| ≤ ∏ q ∈ P, g q :=
        le_of_mul_le_mul_left (hi.trans (mul_le_mul_of_nonneg_right (by linarith) hpos)) hb
      have hh' := abs_sub_abs_le_abs_sub (∏ q ∈ P, f q) (∏ q ∈ P, g q)
      rw [abs_of_nonneg hpos] at hh'
      linarith
    rw [prod_insert hp, prod_insert hp, sum_insert hp,
      show f p * ∏ q ∈ P, f q - g p * ∏ q ∈ P, g q =
        (f p - g p) * ∏ q ∈ P, f q + g p * (∏ q ∈ P, f q - ∏ q ∈ P, g q) by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hb.le).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hb.trans_le hgp), mul_add]
    calc
      _ ≤ g p * (|f p - g p| * (2*∏ q ∈ P, g q)) +
          g p * ((2 * ∑ q ∈ P, |f q - g q|) * ∏ q ∈ P, g q) := by
        apply add_le_add
        · gcongr
          exact hb.le.trans hgp
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hi (hb.le.trans hgp)
      _ = _ := by ring

private lemma logCost (t : ℝ) (ht : 12 ≤ t) (N D : ℕ) (hD : 0 < D)
    (hd : (D:ℝ) ≤ (12*t)^N) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ D) :
    ∑ p ∈ P, log p ≤ (N:ℝ)*(2*log t) := by
  have hdiv := prod_primes_dvd (s := P) D (fun p h => (hp p h).1.prime) fun p h => (hp p h).2
  have hpos (p) (h : p ∈ P) : (0:ℝ) < p := by exact_mod_cast (hp p h).1.pos
  have hc : ∏ p ∈ P, (p:ℝ) ≤ D := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hD hdiv)
  rw [← Real.log_prod (fun p h => (hpos p h).ne')]
  refine (Real.log_le_log (prod_pos hpos) (hc.trans hd)).trans ?_
  have ht' : 0 < t := by linarith
  rw [Real.log_pow, Real.log_mul (by norm_num) ht'.ne']
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log (by norm_num) ht]) (by positivity)

private lemma badSum (k N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ (D : ℕ) (P : Finset ℕ), 0 < D → (D:ℝ) ≤ (12*t)^N →
      (∀ p ∈ P, p.Prime ∧ cutoff t < p) →
      (∑ p ∈ P, 2*(k:ℝ)*(if p ∣ D then 1/(p:ℝ) else 0)) ≤ η := by
  filter_upwards [eventually_ge_atTop (12:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (32 * Real.exp (128*k*N/η)))] with t ht ht' D P hD hd hP
  have hl := Real.log_pos (show 1 < t by linarith)
  let Q := P.filter (· ∣ D)
  have hQ (p) (h : p ∈ Q) : p.Prime ∧ p ∣ D :=
    ⟨(hP p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have htQ (p) (h : p ∈ Q) : log t < 32 * (p:ℝ) := by
    have h2 : log t / 32 < (cutoff t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (cutoff t : ℝ) + 1 ≤ p := by exact_mod_cast (hP p (mem_filter.mp h).1).2
    linarith
  simp only [mul_ite, mul_zero, ← sum_filter]
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)*(2*log t) by positivity)
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logCost t ht N D hD hd Q hQ) hη.le)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' : (0:ℝ) < p := by exact_mod_cast (hQ p hp).1.pos
  have he : Real.exp (128*k*N/η) ≤ p := by linarith [htQ p hp]
  have he' := (Real.le_log_iff_exp_le hp').mpr he
  rw [div_le_iff₀ hη, mul_comm (Real.log p)] at he'
  calc
    _ ≤ 2*(k:ℝ)*(1/(p:ℝ))*(N*(2*(32*(p:ℝ)))) := by gcongr; exact (htQ p hp).le
    _ = 128*k*N := by field_simp; ring
    _ ≤ _ := he'

private lemma sqSum (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ cutoff t < p) →
      (∑ p ∈ P, 2*(k:ℝ)^2*(1/(p:ℝ)^2)) ≤ η := by
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (2*(k:ℝ)^2)
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp hs η hη
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (32 * ((F.sup id : ℕ) : ℝ)))] with t ht P hP
  have hh : F.sup id ≤ cutoff t := Nat.le_floor (by linarith)
  have hd : Disjoint P F := by
    rw [Finset.disjoint_left]
    intro p hp hf
    exact (hP p hp).2.not_ge ((le_sup (f := id) hf).trans hh)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hF P hd).le)

theorem tail (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ t : ℝ in atTop,
  ∀ (P : Finset ℕ) (a : ℕ) (S : Finset ℕ), (∀ p ∈ P, p.Prime ∧ cutoff t < p) →
  (a:ℝ) ≤ 12*t → (∀ i ∈ S, (i:ℝ) ≤ 12*t) → a ∉ S → S.card = k →
  |mulP P a S - rat P ^ k| ≤ ε * rat P ^ k := by
  let b : ℝ := (1/2)^k
  have hb : 0 < b := by unfold b; positivity
  let η := min (b/4) (b*ε/4)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventually_ge_atTop (12:ℝ), sqSum k η hη,
    badSum k ((k+1)^2) (by positivity) η hη] with t ht hs hd P a S hP ha hS hne hk
  let D := discrTail (insert a S)
  obtain ⟨hD, hd'⟩ := discrSize (insert a S) (12*t) (by linarith) (by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ha
    · exact hS i hi)
  rw [card_insert_of_notMem hne, hk] at hd'
  let f (p : ℕ) := 1 - ((res a S p).card:ℝ) / ((p:ℝ)-1)
  let g (p : ℕ) := (1-1/(p:ℝ))^k
  have hg (p) (hp : p ∈ P) : b ≤ g p := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    have hu := one_div_le_one_div_of_le (by norm_num) h2
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 1/2 ≤ 1-1/(p:ℝ)) k
  have fee : ∑ p ∈ P, |f p - g p| ≤ η + η := by
    calc
      _ ≤ ∑ p ∈ P, bill k D p := by
        apply sum_le_sum
        intro p hp
        unfold f g
        rw [← hk]
        exact termBound a p S hne (hP p hp).1
      _ ≤ _ := by
        unfold bill
        rw [sum_add_distrib]
        exact add_le_add (hs P hP) (hd D P hD hd' hP)
  have hsmall := expandBound P f g b hb hg (by linarith [show η ≤ b/4 from min_le_left ..])
  have hg0 := prod_nonneg (s := P) fun p hp => hb.le.trans (hg p hp)
  unfold rat mulP
  rw [← prod_pow]
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc]
  exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith [show η ≤ b*ε/4 from min_le_right ..]) hg0)

end CellP
