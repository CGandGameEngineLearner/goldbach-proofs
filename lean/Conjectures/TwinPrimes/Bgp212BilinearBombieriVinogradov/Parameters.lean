import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli

/-!
Bilinear Bombieri–Vinogradov. The arithmetic sums begin at one.
The zero index in the statement is harmless since its divisor set is empty.
-/
namespace TB
open Finset
open scoped Classical
noncomputable section

def tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

def Coeff (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l

def Supp (α : ℕ → ℂ) (A : ℕ) : Prop := ∀ n : ℕ, A < n → α n = 0

def conv (α β : ℕ → ℂ) (n : ℕ) := ∑ d ∈ n.divisors, α d * β (n / d)

def err (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
    (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n

def dev (α : ℕ → ℂ) (q e a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n e}, α n) -
    (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * e)}, α n

def SW (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
    ‖dev α q r a‖ ≤ S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B

def loss (α β : ℕ → ℂ) (q : ℕ) : ℝ :=
  (({a ∈ Finset.range q | Nat.Coprime a q}.sup
    fun a ↦ ‖err (conv α β) q a‖₊ : NNReal) : ℝ)

def mask (α : ℕ → ℂ) (A c : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Icc 1 A, if Nat.Coprime n c then α n * ψ (n : ZMod r) else 0

def primitive (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter
  (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)

def mass (α β : ℕ → ℂ) (A B c r : ℕ) : ℝ :=
  ((r : ℝ) / (r.totient : ℝ)) *
    ∑ ψ ∈ primitive r, ‖mask α A c ψ‖ * ‖mask β B c ψ‖

def major (α β : ℕ → ℂ) (A B Q : ℕ) :=
  ∑ c ∈ Icc 1 Q, (1 / (c.totient : ℝ)) *
    ∑ r ∈ Icc 1 Q, mass α β A B c r / (r : ℝ)

end
end TB

namespace TB
open Finset

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tau n := by
  have hp : 1 ≤ n.divisors.card := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
  unfold tau
  exact_mod_cast hp

lemma tau_mul (n m : ℕ) : tau (n*m) ≤ tau n * tau m := by
  unfold tau
  exact_mod_cast ExceptionalModuli.divisors_card_mul_le n m

lemma divisor_sum {U A : ℕ} {L : ℝ} (j : ℕ) (hU : U ≤ A) (_hL : 1 ≤ L)
    (hlog : 1+Real.log A ≤ L) :
    ∑ n ∈ Icc 1 U, tau n ^ j ≤ (U:ℝ)*L^(2^j) := by
  by_cases hp : 1 ≤ U
  · have hu : (0:ℝ) < U := by exact_mod_cast (show 0 < U by omega)
    have hl : 1 + Real.log U ≤ L :=
      le_trans (add_le_add_right (Real.log_le_log hu (Nat.cast_le.mpr hU)) _) hlog
    have hl' := Real.log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hp)
    calc
      _ ≤ ∑ n ∈ Icc 1 U, (U:ℝ)*(tau n ^ j / n) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
        have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn2) (pow_nonneg (tau_nonneg n) _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((ExceptionalModuli.sum_divisors_pow_div_le j U hp).trans
          (pow_le_pow_left₀ (by positivity) hl _)) hu.le
  · simp [show U = 0 by omega]

lemma coeff_point {C L : ℝ} {k l A : ℕ} {α : ℕ → ℂ} (h : Coeff C k l α)
    (hlog : 1+Real.log A ≤ L) {n : ℕ} (hn : n ∈ Icc 1 A) :
    ‖α n‖ ≤ |C| * L^l * tau n^k := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hl := Real.log_nonneg hn'
  have hl' : 1 + Real.log n ≤ L := le_trans
    (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hn') (Nat.cast_le.mpr hn2)) _) hlog
  refine (h n hn1).trans ?_
  unfold tau
  rw [mul_right_comm |C|]
  gcongr
  exact le_abs_self C

lemma multiples_eq (α : ℕ → ℂ) (d A : ℕ) (hd : 1 ≤ d) :
    ∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), ‖α n‖ =
      ∑ m ∈ Icc 1 (A/d), ‖α (d*m)‖ := by
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro m hm
    simp only [mem_Icc] at hm
    refine ⟨d*m, ?_, Nat.mul_div_cancel_left m hd⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd hm.1, ?_⟩, dvd_mul_right d m⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).1 hm.2
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

structure Well (α : ℕ → ℂ) (A : ℕ) (Z D : ℝ) (k : ℕ) : Prop where
  supp : Supp α A
  upper : (A:ℝ) ≤ Z
  l2 : ∑ n ∈ Icc 1 A, ‖α n‖ ^ 2 ≤ Z * D ^ 2
  multiples : ∀ d : ℕ, 1 ≤ d →
    ∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), ‖α n‖ ≤ Z*D * tau d ^ k / (d:ℝ)

lemma Well.l1 {α : ℕ → ℂ} {A k : ℕ} {Z D : ℝ} (h : Well α A Z D k) :
    ∑ n ∈ Icc 1 A, ‖α n‖ ≤ Z*D := by
  simpa [tau] using h.multiples 1 le_rfl
end TB

namespace TB
open Finset

theorem good_coeff {k l A : ℕ} {C Z D L : ℝ} {α : ℕ → ℂ}
    (h : Coeff C k l α) (hs : Supp α A) (ha : (A:ℝ) ≤ Z)
    (hL : 1 ≤ L) (hlog : 1+Real.log A ≤ L) (hd : |C| *L^(l+2^(2*k)) ≤ D) :
    Well α A Z D k := by
  have hz := (Nat.cast_nonneg A).trans ha
  have hl := zero_le_one.trans hL
  have he : |C| *L^l * L^(2^(2*k)) ≤ D := by rw [mul_assoc, ← pow_add]; exact hd
  have hc : 0 ≤ |C| *L^l := by positivity
  refine ⟨hs, ha, ?_, ?_⟩
  · calc
      _ ≤ ∑ n ∈ Icc 1 A, (|C| *L^l)^2 * tau n^(2*k) := by
        refine sum_le_sum fun n hn => ?_
        rw [mul_comm 2 k, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (coeff_point h hlog hn) _
      _ ≤ (|C| *L^l)^2 * (Z * (L^(2^(2*k)))^2) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (divisor_sum _ le_rfl hL hlog).trans ?_
        have hp := one_le_pow₀ (n := 2^(2*k)) hL
        exact mul_le_mul ha (le_self_pow₀ hp (by decide)) (by positivity) hz
      _ = Z * (|C| * L^l * L^(2^(2*k)))^2 := by ring
      _ ≤ _ := by gcongr
  · intro d hd'
    have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have htd := tau_nonneg d
    have hf : ((A/d:ℕ):ℝ) ≤ Z/d := by
      rw [le_div_iff₀ hd0]
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self A d) ha
    have he' : |C| *L^l * L^(2^k) ≤ D := by
      apply le_trans _ he
      apply mul_le_mul_of_nonneg_left _ hc
      exact pow_le_pow_right₀ hL (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega))
    rw [multiples_eq _ _ _ hd']
    calc
      _ ≤ ∑ m ∈ Icc 1 (A/d), (|C| *L^l * tau d^k) * tau m^k := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
        have hdm : d*m ∈ Icc 1 A :=
          mem_Icc.mpr ⟨Nat.mul_pos hd' hm1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd').mp hm2⟩
        refine (coeff_point h hlog hdm).trans ?_
        rw [mul_assoc (|C| * L^l), ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) (tau_mul d m) _) hc
      _ ≤ (|C| *L^l * tau d^k) * (Z/d * L^(2^k)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((divisor_sum _ (Nat.div_le_self A d) hL hlog).trans
          (mul_le_mul_of_nonneg_right hf (by positivity))) (by positivity)
      _ = Z * (|C| * L^l * L^(2^k)) * tau d^k / d := by ring
      _ ≤ _ := by gcongr
end TB

namespace TB
open Finset Filter

theorem weight_bound {Q k p : ℕ} {x : ℝ} (hp : 1 + 2*(2^(k+2)+1) ≤ p)
    (hl : 3 ≤ Real.log x) (hQ : (Q:ℝ) ≤ x) :
    ∑ c ∈ Icc 1 Q, tau c^(k+2)/(c.totient:ℝ) ≤ Real.log x^p := by
  have hl1 : 1 ≤ Real.log x := by linarith
  by_cases h : 1 ≤ Q
  · have h' : (1 : ℝ) ≤ Q := by exact_mod_cast h
    have hlog := Real.log_le_log (zero_lt_one.trans_le h') hQ
    have hlog' := Real.log_nonneg h'
    have hl2 : 1 + Real.log Q ≤ Real.log x ^ 2 := by nlinarith
    refine (ExceptionalModuli.sum_divisors_pow_div_totient_le (k+2) Q h).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ hl1 hp)
    rw [pow_add (Real.log x), pow_one, pow_mul (Real.log x)]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hl2 _) (by positivity)
      (zero_le_one.trans hl1)
  · simp [show Q = 0 by omega]
    positivity

theorem log_count (p : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ x : ℝ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ x →
      ((Nat.log 2 Q + 1 : ℕ):ℝ) * 16 ≤ Real.log x^p := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 48)]
    with x hl
  intro Q hQ
  have hl1 : 1 ≤ Real.log x := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hl1 hp)
  have hlog : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log x := by
    by_cases h : Q = 0
    · simp [h]
      linarith
    have hpow : (2:ℝ) ^ Nat.log 2 Q ≤ Q := by exact_mod_cast Nat.pow_log_le_self 2 h
    have ha := Real.log_le_log (by positivity) (hpow.trans hQ)
    rw [Real.log_pow] at ha
    have hb : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 Q))]
  push_cast
  nlinarith

end TB

namespace TB
open Finset Filter

def Located (a b : ℝ) (α : ℕ → ℂ) (Z : ℝ) := ∀ n ≥ (1:ℕ), α n ≠ 0 →
  a * Z ≤ (n:ℝ) ∧ (n:ℝ) ≤ b * Z

lemma scale_well {p k l : ℕ} {C a b Z K x : ℝ} {α : ℕ → ℂ}
    (hp : 1+2*(l+2^(2*k)) ≤ p)
    (hx : 1 ≤ x) (hl : 3 ≤ Real.log x) (hc : |C| ≤ Real.log x)
    (hZ : 1 ≤ Z) (hK : 1 ≤ K) (hK' : b ≤ K) (hb : K*Z ≤ x*x)
    (h : Coeff C k l α) (hs : Located a b α Z) :
    Well α ⌊K*Z⌋₊ (K*Z) (Real.log x ^ p) k := by
  have hx0 := zero_lt_one.trans_le hx
  have hz := zero_lt_one.trans_le hZ
  have hk := zero_lt_one.trans_le hK
  have hl' : 1 ≤ Real.log x := by linarith
  have hlow : 1 ≤ K*Z := one_le_mul_of_one_le_of_one_le hK hZ
  have hu := Nat.floor_le (by positivity : 0 ≤ K*Z)
  apply good_coeff (L := Real.log x ^ 2) h _ hu (one_le_pow₀ hl')
  · have hl1 : (1:ℝ) ≤ (⌊K*Z⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ K*Z by simpa using hlow))
    have hm := Real.log_le_log (zero_lt_one.trans_le hl1) (hu.trans hb)
    rw [Real.log_mul hx0.ne' hx0.ne'] at hm
    nlinarith
  · refine le_trans ?_ (pow_le_pow_right₀ hl' hp)
    rw [pow_add (Real.log x) 1, pow_one, pow_mul (Real.log x) 2]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · intro n hn
    by_contra hne
    have hh := (hs n (by omega) hne).2
    exact (not_le.mpr hn) (Nat.le_floor (hh.trans (mul_le_mul_of_nonneg_right hK' hz.le)))

lemma scale_power (p : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x ^ p)^8 ≤ Real.sqrt (x^ξ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (↑(p*16:ℕ)) hξ).eventuallyLE] with x hx he
  have hl := Real.log_nonneg hx
  have hx0 := zero_lt_one.trans_le hx
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    pow_mul] at he
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact he

lemma log_ceiling {U : ℝ} (hu : 3 ≤ U) :
    (⌈2*U^8⌉₊:ℝ) ≤ U^9 := by
  have hu1 : 1 ≤ U := by linarith
  have hh := one_le_pow₀ (n:=8) hu1
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*U^8 by positivity)
  rw [show U^9 = U^8*U by ring]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ U^8 by positivity)]

lemma volume {K M N x H κ : ℝ} (hK : 1 ≤ K) (hm : 1 ≤ M) (hn : 1 ≤ N)
    (hx : 1 ≤ x) (hκ : K^2 * H ≤ κ) (hb : κ ≤ x) (hv : M*N ≤ H*x) :
    K*M * (K*N) ≤ κ*x ∧ K*M ≤ x*x ∧ K*N ≤ x*x := by
  have h : K*M * (K*N) ≤ κ*x := by
    calc
      _ = K^2 * (M*N) := by ring
      _ ≤ K^2 * (H*x) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = K^2 * H * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (zero_le_one.trans hx)
  have h' := h.trans (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hx))
  have hl := one_le_mul_of_one_le_of_one_le hK hm
  have hr := one_le_mul_of_one_le_of_one_le hK hn
  exact ⟨h,(le_mul_of_one_le_right (zero_le_one.trans hl) hr).trans h',
    (le_mul_of_one_le_left (zero_le_one.trans hr) hl).trans h'⟩

end TB

namespace TB
open Finset Filter

/-- On the small moduli, use the verified divisor estimate with exponent one.
In units of the common log power, the modulus costs 26, constants cost one,
and the remaining 30 are saved in the discrepancy. -/
theorem sw_uniform (p : ℕ) (hp : 1 ≤ p) (ξ : ℝ) (hξ : 0 < ξ)
    (S : ℝ → ℝ) (E : ℝ → ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (α : ℕ → ℂ) (M Y : ℝ) (R : ℕ),
      x^ξ ≤ M → M ≤ Y → (R:ℝ) ≤ (Real.log x ^ p)^9 → SW S E α M →
      ∀ r ∈ Icc 1 R, ∀ e : ℕ, 1 ≤ e → (e:ℝ) ≤ (Real.log x ^ p)^17 →
      ∀ a, Nat.Coprime a r → ‖dev α r e a‖ ≤ Y / (Real.log x ^ p)^30 := by
  let k := p * 57
  let B := (k : ℝ)
  have hB : 0 < B := by unfold B k; positivity
  obtain ⟨C, hC, hdiv⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow (E B) (ε := 1) zero_lt_one
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (|S B| * C / ξ^k))]
    with x hx hl hc
  intro α M Y R hm hy hR hSW r hr e he heU a ha
  let U := Real.log x ^ p
  have hlu : Real.log x ≤ U := by simpa [U] using pow_le_pow_right₀ hl hp
  have hU : 0 < U := by linarith
  have hconst : |S B| * C ≤ U * ξ^k := (div_le_iff₀ (pow_pos hξ k)).mp (hc.trans hlu)
  have hm0 := (Real.rpow_pos_of_pos hx ξ).trans_le hm
  have hy0 := hm0.trans_le hy
  have hlog : ξ * Real.log x ≤ 1 + Real.log M := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx ξ) hm
    rw [Real.log_rpow hx] at h
    linarith
  have hl0 : 0 < Real.log x := by linarith
  have hLM : 0 < 1 + Real.log M := (mul_pos hξ hl0).trans_le hlog
  obtain ⟨hr1, hrR⟩ := mem_Icc.mp hr
  have hrU : (r:ℝ) ≤ U^9 := (Nat.cast_le.mpr hrR).trans hR
  have hcard : ((r*e).divisors.card:ℝ) ^ E B ≤ C * U^26 := by
    have h := hdiv (r*e) (Nat.mul_pos hr1 he)
    rw [Real.rpow_one, Nat.cast_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (mul_le_mul hrU heU (Nat.cast_nonneg e) (by positivity)).trans_eq (by ring)
  refine (hSW B hB r hr1 e he a ha).trans ?_
  change S B * ((r*e).divisors.card:ℝ) ^ E B * M / (1 + Real.log M) ^ (k:ℝ) ≤ Y / U^30
  rw [Real.rpow_natCast, div_le_div_iff₀ (pow_pos hLM _) (pow_pos hU _)]
  calc
    _ ≤ |S B| * (C * U^26) * Y * U^30 := by gcongr; exact le_abs_self _
    _ = (|S B| * C) * (Y * U^56) := by ring
    _ ≤ (U * ξ^k) * (Y * U^56) := by gcongr
    _ = Y * (ξ * Real.log x)^k := by
      rw [mul_pow, show k = p * 57 from rfl, pow_mul (Real.log x)]
      change _ = Y * (ξ^(p*57) * U^57)
      ring
    _ ≤ _ := by gcongr

end TB

/-! A larger logarithmic exponent makes the modulus cutoff vanish
throughout the bounded initial range. -/
namespace TB
open Filter

theorem final_cut {p : ℕ} (F : ℕ → ℝ → Prop) (hz : ∀ x : ℝ, 3 ≤ x → F 0 x)
    (hev : ∀ᶠ x : ℝ in Filter.atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt x / (Real.log x ^ p)^8 → F Q x) :
    ∃ B > (0 : ℝ), ∀ x : ℝ, 3 ≤ x → F ⌊x ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊ x := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp hev
  have h₃ : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.sqrt D) h₃
  let b := p*8+k+1
  refine ⟨(b : ℝ),Nat.cast_pos.mpr (Nat.succ_pos _),?_⟩
  intro x hx
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have hu := h₃.le.trans hl
  have hp : 0 < Real.log x := zero_lt_one.trans_le hu
  rw [← Real.sqrt_eq_rpow,Real.rpow_natCast]
  rcases le_or_gt D x with h|h
  · apply hD x h
    refine (Nat.floor_le (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hu (show p*8 ≤ b by unfold b; omega)
  · have hlt : Real.sqrt x / Real.log x ^ b < 1 := by
      rw [div_lt_one (by positivity)]
      exact ((Real.sqrt_le_sqrt h.le).trans_lt hk).trans_le
        ((pow_le_pow_left₀ (zero_le_one.trans h₃.le) hl k).trans
          (pow_le_pow_right₀ hu (show k ≤ b by unfold b; omega)))
    rw [Nat.floor_eq_zero.mpr hlt]
    exact hz x hx

end TB
