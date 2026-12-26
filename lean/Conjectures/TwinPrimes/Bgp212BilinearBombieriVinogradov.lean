import Mathlib
import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Characters
import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Conductors
import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Parameters

namespace TB
open Finset Filter
open scoped Classical

lemma major_swap (α β : ℕ → ℂ) (m n Q : ℕ) :
    major α β m n Q = major β α n m Q := by
  unfold major mass
  simp_rw [mul_comm ‖mask α _ _ _‖ ‖mask β _ _ _‖]

def BV (C : ℝ) (k l : ℕ) (a b H : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ) (ξ A : ℝ)
    (Q : ℕ) (x : ℝ) : Prop :=
  ∀ α β : ℕ → ℂ, ∀ M ≥ (1:ℝ), ∀ N ≥ (1:ℝ),
  Coeff C k l α → Coeff C k l β → Located a b α M → Located a b β N →
  M*N ≤ H*x → x^ξ ≤ M → x^ξ ≤ N → (SW S E α M ∨ SW S E β N) →
  ∑ q ∈ Icc 1 Q, loss α β q ≤ x / (Real.log x)^A

lemma budget {x κ U A : ℝ} (hx : 1 ≤ x) (hu : 3 ≤ U)
    (hκ : κ ≤ U) (ha : (Real.log x)^A ≤ U) (hl : 3 ≤ Real.log x) :
    2 * (κ*x) / U^4 ≤ x / (Real.log x)^A := by
  have hx0 := zero_lt_one.trans_le hx
  have hu1 : 1 ≤ U := by linarith
  have hu0 := zero_lt_one.trans_le hu1
  have hl0 : 0 < Real.log x := by linarith
  have hh : 2 ≤ U^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2 * (U*x) * U := by gcongr
    _ = x*U^2 * 2 := by ring
    _ ≤ x*U^2 * U^2 := by gcongr
    _ = _ := by ring

theorem asymptotic (C : ℝ) (k l : ℕ) (a b H : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (ξ A : ℝ) (hξ : 0 < ξ) (p : ℕ) (hp : 2 ≤ p)
    (hp1 : 1+2*(l+2^(2*k)) ≤ p) (hp2 : 1+2*(2^(k+2)+1) ≤ p) (hp3 : A ≤ (p:ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ Real.sqrt x / (Real.log x ^ p)^8 →
      BV C k l a b H S E ξ A Q x := by
  let K := max 1 b
  let κ := max 1 (K^2 * H)
  have hk : 1 ≤ K := le_max_left _ _
  have hk' : 1 ≤ κ := le_max_left _ _
  have hp' : 1 ≤ p := by omega
  filter_upwards [eventually_ge_atTop κ, Real.tendsto_log_atTop.eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually_ge_atTop |C|, Real.tendsto_log_atTop.eventually_ge_atTop κ,
    sw_uniform p hp' ξ hξ S E, scale_power p hξ, log_count p hp]
    with x hx hl hc hκ hs hpow hcount
  let U := Real.log x ^ p
  let R := ⌈2*U^8⌉₊
  have hx' := hk'.trans hx
  have hx0 := zero_lt_one.trans_le hx'
  have hl1 : 1 ≤ Real.log x := by linarith
  have hlu : Real.log x ≤ U := by simpa [U] using pow_le_pow_right₀ hl1 hp'
  have hu := hl.trans hlu
  have hu1 := hl1.trans hlu
  have ha : (Real.log x)^A ≤ U := by
    simpa [U] using Real.rpow_le_rpow_of_exponent_le hl1 hp3
  have hr : 2*U^8 ≤ (R:ℝ) := Nat.le_ceil _
  have hr' : (R:ℝ) ≤ U^9 := log_ceiling hu
  intro Q hq α β M hm N hn hα hβ hlα hlβ hv hxM hxN hsw
  have hq1 : (Q:ℝ) ≤ x := by
    refine (hq.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hu1))).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  have hq2 : (Q:ℝ) ≤ Real.sqrt (κ*x) / U^8 :=
    hq.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (le_mul_of_one_le_left hx0.le hk')) (by positivity))
  have hd := hcount Q hq1
  have hw := weight_bound hp2 hl hq1
  have hm' := le_mul_of_one_le_left (zero_le_one.trans hm) hk
  have hn' := le_mul_of_one_le_left (zero_le_one.trans hn) hk
  obtain ⟨hv',hlm,hln⟩ := volume hk hm hn hx' (show K^2 * H ≤ κ from le_max_right _ _) hx hv
  have hm0 := hpow.trans (Real.sqrt_le_sqrt (hxM.trans hm'))
  have hn0 := hpow.trans (Real.sqrt_le_sqrt (hxN.trans hn'))
  have wm := scale_well hp1 hx' hl hc hm hk (le_max_right _ _) hlm hα hlα
  have wn := scale_well hp1 hx' hl hc hn hk (le_max_right _ _) hln hβ hlβ
  refine (sum_loss_le_major wm.supp wn.supp Q).trans (le_trans ?_
    (budget hx' hu (hκ.trans hlu) ha hl))
  rcases hsw with h|h
  · exact major_bound hu wm wn hv' hm0 hn0 hr hr' hq2 hd hw (hs α M _ R hxM hm' hr' h)
  · rw [major_swap]
    exact major_bound hu wn wm ((mul_comm _ _).le.trans hv') hn0 hm0 hr hr' hq2 hd hw
      (hs β N _ R hxN hn' hr' h)

theorem theorem_bv (C : ℝ) (k l : ℕ) (a b H : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (ξ A : ℝ) (hξ : 0 < ξ) :
    ∃ B > (0:ℝ), ∀ x : ℝ, 3 ≤ x →
      BV C k l a b H S E ξ A ⌊x ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊ x := by
  obtain ⟨p,hp⟩ := exists_nat_gt A
  let P := 2 + (1+2*(l+2^(2*k))) + (1+2*(2^(k+2)+1)) + p
  have hp' : A ≤ (P:ℝ) := hp.le.trans (Nat.cast_le.mpr (by unfold P; omega))
  apply final_cut _ _ (asymptotic C k l a b H S E ξ A hξ P (by unfold P; omega)
    (by unfold P; omega) (by unfold P; omega) hp')
  intro x hx α β M _ N _ _ _ _ _ _ _ _ _
  have hl := Real.log_nonneg (show 1 ≤ x by linarith)
  simp only [show Icc 1 (0:ℕ) = ∅ by simp, sum_empty]
  positivity

end TB

/-!
Bilinear Bombieri–Vinogradov for two divisor-bounded sequences.
We separate primitive conductors, use two Möbius inversions for the
small conductors, and the verified multiplicative large sieve for the
large conductors. Only one sequence needs to satisfy Siegel–Walfisz.
The initial bounded interval is handled by the choice of logarithmic cutoff.
-/


theorem Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ξ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ),
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N → AsympEq asympLo asympHi (M * N) x →
      x ^ ξ ≤ M → x ^ ξ ≤ N →
      (HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow α M ∨ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N) →
      ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊,
        (({a ∈ Finset.range q | Nat.Coprime a q}.sup
          fun a ↦ ‖sumError (dconv α β) q a‖₊ : NNReal) : ℝ) ≤ C * x / (Real.log x) ^ A) := by
  classical
  dsimp only
  intro C k l a b h H _ _ S E _ _ _ _ ξ hξ A _
  obtain ⟨B,hB,hbv⟩ := TB.theorem_bv C k l a b H S E ξ A hξ
  refine ⟨B,hB,1,?_⟩
  intro x hx α β M hm N hn hα hβ hlα hlβ hv hxM hxN hsw
  rw [one_mul]
  exact hbv x hx α β M hm N hn hα hβ hlα hlβ hv.2 hxM hxN hsw
