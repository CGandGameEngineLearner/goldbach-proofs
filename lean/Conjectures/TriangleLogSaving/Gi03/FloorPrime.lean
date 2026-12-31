import Conjectures.TriangleLogSaving.Gi03.FloorWheel
import Conjectures.TriangleLogSaving.Fb13.PrimeMajor

noncomputable section
namespace GIB
open Finset Filter FB11
open scoped Classical

private def lowEdge (Y : ℕ) := (anchor Y - 1) / 4
private def highEdge (Y : ℕ) := (anchor Y - 1) / 2
private def invLog (j : ℕ) : ℝ := 1 / Real.log j
private def plainMass (Y : ℕ) : ℝ := ∑ j ∈ Ioc (lowEdge Y) (highEdge Y), invLog j

private theorem edge_facts {X Y : ℕ} (hX : 100 ≤ X) (hY : valid X Y) :
    PF.span X (lowEdge Y) (highEdge Y) ∧ 3 ≤ lowEdge Y ∧
    X ≤ 5 * (highEdge Y - lowEdge Y) ∧ highEdge Y ≤ Y := by
  obtain ⟨h₁,h₂⟩ := hY
  unfold PF.span lowEdge highEdge anchor
  split <;> omega

private theorem primes_at {X Y : ℕ} (hX : 100 ≤ X) (hY : valid X Y) :
    primes (anchor Y) = (Ioc (lowEdge Y) (highEdge Y)).filter Nat.Prime := by
  ext x
  simp only [primes, mem_filter, mem_Icc, mem_Ioc, lowEdge, highEdge]
  have hh : 100 ≤ anchor Y := by
    have := hY.1
    unfold anchor
    split <;> omega
  constructor
  · rintro ⟨_,h₁,h₂,hp⟩
    exact ⟨by omega,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨by omega,by omega,by omega,hp⟩

private theorem log_at {x : ℕ} (h : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hm : (3:ℝ) ≤ x := by exact_mod_cast h
  linarith only [hm, Real.exp_one_lt_d9]

private theorem mass_floor {X Y : ℕ} (hX : 100 ≤ X) (hY : valid X Y) :
    (X:ℝ)/(5 * L X) ≤ plainMass Y := by
  obtain ⟨hs,hl,hb,_⟩ := edge_facts hX hY
  have hp : 0 < L X := zero_lt_one.trans_le (log_at (by omega))
  have hc : (X:ℝ) ≤ 5 * ((Ioc (lowEdge Y) (highEdge Y)).card:ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast hb
  calc
    _ ≤ ∑ _i ∈ Ioc (lowEdge Y) (highEdge Y), 1 / L X := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
      linarith only [hc]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le (log_at (by omega)))
        (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < j)) (by exact_mod_cast hb.trans hs.2.2))

private theorem packet_range {X : ℕ} (hl : 2 ≤ L X) :
    (K X:ℝ) ≤ (L X)^6 := by
  have ht : (K X:ℝ)^2 ≤ H X := by exact_mod_cast Nat.sqrt_le' (H X)
  have hu : (H X:ℝ) < (L X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl1 : 1 ≤ (L X)^10 := one_le_pow₀ (by linarith only [hl])
  have ht2 : 2 ≤ (L X)^2 :=
    hl.trans (le_self_pow₀ (by linarith only [hl]) (by decide : (2:ℕ) ≠ 0))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul, show 6*2=10+2 by decide, pow_add]
  have hmul := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ (L X)^10)
  linarith only [ht,hu,hl1,hmul]

private def PrimeApprox (X : ℕ) : Prop :=
  ∀ t ∈ FB.packet (K X), ∀ a b : ℕ, PF.span X a b →
    ‖∑ j ∈ Ioc a b, ((PF.theta j:ℂ) * PF.phase (FB.freq t) j - FB.wt t.1)‖ ≤
      PF.save X 20

private theorem prime_approx : ∀ᶠ X : ℕ in atTop, PrimeApprox X := by
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 2),
    FB.prime_major FB.ram_mean 6 20] with X hl hp
  intro t ht a b hab
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp ht
  have hs : t ∈ FB.packet ⌊(Real.log X)^6⌋₊ := by
    have hb : K X ≤ ⌊(Real.log X)^6⌋₊ := Nat.le_floor (packet_range hl)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2.trans hb⟩,h₂⟩
  have hz (j : ℕ) : PF.phase 0 j = 1 := by simp [PF.phase]
  have hh := hp t hs 0 (by rw [abs_zero,zero_mul]; positivity) a b hab
  rw [PF.arcSum, add_zero, mul_sum, ← sum_sub_distrib] at hh
  simpa only [hz, mul_one] using hh

private theorem unweight {X Y : ℕ} (hX : 100 ≤ X) (hY : valid X Y)
    (hp : PrimeApprox X) (t : FB.Frac) (ht : t ∈ FB.packet (K X)) :
    ‖(∑ p ∈ primes (anchor Y), PF.phase (FB.freq t) p) -
        FB.wt t.1 * (plainMass Y:ℂ)‖ ≤ 2 * PF.save X 20 := by
  obtain ⟨hs,hl,_,_⟩ := edge_facts hX hY
  let s := fun j => (PF.theta j:ℂ) * PF.phase (FB.freq t) j - FB.wt t.1
  have hb (j) (ha : lowEdge Y ≤ j) (hj : j ≤ highEdge Y) :
      ‖∑ x ∈ Ioc (lowEdge Y) j, s x‖ ≤ PF.save X 20 :=
    hp t ht _ _ ⟨hs.1,ha,hj.trans hs.2.2⟩
  have hw : ∀ x ∈ Icc (lowEdge Y) (highEdge Y), 0 ≤ invLog x ∧ invLog x ≤ 1 := by
    intro x hx
    have hx' := log_at (hl.trans (mem_Icc.mp hx).1)
    unfold invLog
    exact ⟨by positivity, (div_le_one (zero_lt_one.trans_le hx')).mpr hx'⟩
  have ha : AntitoneOn invLog (Set.Icc (lowEdge Y) (highEdge Y)) := by
    intro x hx y _ hxy
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (log_at (hl.trans hx.1)))
      (Real.log_le_log (Nat.cast_pos.mpr (by have := hx.1; omega : 0 < x)) (by exact_mod_cast hxy))
  have h := PF.arc_mono s invLog hs.2.1 hb hw (.inr ha)
  have he : ((∑ p ∈ primes (anchor Y), PF.phase (FB.freq t) p) -
      FB.wt t.1 * (plainMass Y:ℂ)) =
      ∑ j ∈ Ioc (lowEdge Y) (highEdge Y), s j * (invLog j:ℂ) := by
    rw [primes_at hX hY, sum_filter, plainMass, Complex.ofReal_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hn : (Real.log j:ℂ) ≠ 0 := by
      have hx := log_at (hl.trans (mem_Ioc.mp hj).1.le)
      exact_mod_cast (zero_lt_one.trans_le hx).ne'
    by_cases hpr : j.Prime
    · simp only [s, PF.theta, hpr, ite_true, invLog, Complex.ofReal_div, Complex.ofReal_one]
      field_simp
    · simp [s,PF.theta,hpr]
  rw [he]
  simpa only [one_add_one_eq_two,mul_comm (PF.save X 20)] using h

private theorem phase_split {p n : ℕ} (h : p ≤ n) (u : ℝ) :
    PF.phase (-u) (n-p) = PF.phase (-u) n * PF.phase u p := by
  unfold PF.phase
  rw [← Complex.exp_add, Nat.cast_sub h]
  congr 1
  push_cast
  ring

private theorem phase_unit (u : ℝ) (n : ℕ) : ‖PF.phase u n‖ = 1 := by
  simp [PF.phase, Complex.norm_exp]

private theorem proxy_expand {X Y n : ℕ} (hX : 100 ≤ X)
    (hY : valid X Y) (hn : Y ≤ n) :
    proxy X Y n =
    ∑ t ∈ FB.packet (K X), FB.wt t.1 * PF.phase (-FB.freq t) n *
      ∑ p ∈ primes (anchor Y), PF.phase (FB.freq t) p := by
  unfold proxy FB.ram
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := by
    rw [primes_at hX hY] at hp
    exact (mem_Ioc.mp (mem_filter.mp hp).1).2.trans
      ((edge_facts hX hY).2.2.2.trans hn)
  rw [phase_split hpn, mul_assoc]

-- Packet size bound adapted from Fb13.PairMain, Apache-2.0.
private theorem packet_size (h : ℕ) : (FB.packet h).card ≤ h^2 := by
  unfold FB.packet
  rw [card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 h, h := by
      refine sum_le_sum fun q hq => ?_
      exact (card_filter_le _ _).trans ((card_range q).trans_le (mem_Icc.mp hq).2)
    _ = h^2 := by simp [Nat.card_Icc, sq]

private theorem prime_budget {X : ℕ} (hl : 40 ≤ L X) :
    (K X:ℝ)^2 * (2 * PF.save X 20) ≤ (X:ℝ)/(20*L X) := by
  have hp : 0 < L X := by linarith only [hl]
  have h7 : 40 ≤ (L X)^7 :=
    hl.trans (le_self_pow₀ (by linarith only [hl]) (by decide : (7:ℕ) ≠ 0))
  have ht : 40 * (K X:ℝ)^2 ≤ (L X)^19 := by
    calc
      _ ≤ (L X)^7 * ((L X)^6)^2 := mul_le_mul h7
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (packet_range (by linarith only [hl])) 2)
        (by positivity) (by positivity)
      _ = _ := by ring
  change (K X:ℝ)^2 * (2 * ((X:ℝ)/(L X)^20)) ≤ _
  calc
    _ = (40 * (K X:ℝ)^2 * X)/(20 * (L X)^20) := by ring
    _ ≤ ((L X)^19 * X)/(20 * (L X)^20) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    _ = _ := by field_simp

private theorem proxy_approx {X Y n : ℕ} (hX : 100 ≤ X) (hl : 40 ≤ L X)
    (hp : PrimeApprox X) (hY : valid X Y) (hn : Y ≤ n) :
    ‖proxy X Y n - FB.diag (K X) n * (plainMass Y:ℂ)‖ ≤ (X:ℝ)/(20*L X) := by
  let err (t : FB.Frac) := (∑ p ∈ primes (anchor Y), PF.phase (FB.freq t) p) -
    FB.wt t.1 * (plainMass Y:ℂ)
  let z (t : FB.Frac) := FB.wt t.1 * PF.phase (-FB.freq t) n * err t
  have he : proxy X Y n - FB.diag (K X) n * (plainMass Y:ℂ) =
      ∑ t ∈ FB.packet (K X), z t := by
    rw [proxy_expand hX hY hn, FB.diag, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold z err
    ring
  have hw (t) (ht : t ∈ FB.packet (K X)) : ‖z t‖ ≤ 2 * PF.save X 20 := by
    have hq : 1 ≤ t.1 := (mem_Icc.mp (mem_sigma.mp ht).1).1
    obtain ⟨hu,hv,_⟩ := FB.weight_small hq
    rw [show z t = _ from rfl, norm_mul, norm_mul, phase_unit, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.trans hv)).trans
      (unweight hX hY hp t ht)
  rw [he]
  refine le_trans ?_ (prime_budget hl)
  calc
    _ ≤ ∑ _t ∈ FB.packet (K X), 2 * PF.save X 20 :=
      (norm_sum_le _ _).trans (sum_le_sum hw)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast packet_size (K X))
        (by unfold PF.save; positivity)

private theorem proxy_floor {X Y n : ℕ} (hX : 100 ≤ X) (hl : 40 ≤ L X)
    (hp : PrimeApprox X) (hY : valid X Y) (hn : Y ≤ n) (hd : 1/2 ≤ (FB.diag (K X) n).re) :
    (X:ℝ)/(20*L X) ≤ (proxy X Y n).re := by
  have h := (Complex.abs_re_le_norm _).trans (proxy_approx hX hl hp hY hn)
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  have ht : 0 < L X := by linarith only [hl]
  have hmain := mul_le_mul hd (mass_floor hX hY) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans hd)
  have hh : ((1:ℝ)/2) * ((X:ℝ)/(5*L X)) = 2 * ((X:ℝ)/(20*L X)) := by ring
  linarith only [(abs_le.mp h).1, hmain, hh]

theorem floor_bound : FloorBound := by
  intro δ hδ
  have ht : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [diagonal_floor δ hδ, prime_approx, ht.eventually (eventually_ge_atTop 40),
    eventually_ge_atTop 100] with X hd hp hl hX
  intro Y hY
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hd Y)
  intro n hn
  obtain ⟨hJ,hh⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hJ, ?_⟩
  exact lt_of_not_ge fun ha => hh.not_ge
    (proxy_floor hX hl hp hY (mem_Ico.mp (mem_filter.mp hJ).1).1 ha)

end GIB
end
