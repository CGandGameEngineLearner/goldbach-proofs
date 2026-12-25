import Mathlib
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Money

/-!
Port of OAI `ShaAV/Seed/FieldBudget.lean` and the asymptotic part of
`ShaAV/Seed/Prelim.lean` (money-free), over the platform definitions.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym
open Real Module Filter

/-! ## Basic facts on `Pads` -/

theorem rdLog_nonneg (K : Type*) [Field K] [NumberField K] : 0 ≤ rdLog K :=
  div_nonneg
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)))
    (Nat.cast_nonneg _)

theorem Pads.unram_le [Pads] {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes}
    (h : ∀ e : Pad p, localDiff L e ≤ localDiff K e) (hu : Unram K p) : Unram L p :=
  Pads.unram_iff.mpr fun e =>
    ((h e).trans_eq (Pads.unram_iff.mp hu e)).antisymm (Pads.localDiff_nonneg _ _)

theorem Pads.unram_iff_inertia [Pads] {K : Amb} [NumberField K] {p : Nat.Primes} :
    Unram K p ↔ ∀ e : Pad p, ∀ g ∈ inertia e, Fixes g K := by
  simp only [Pads.unram_iff, Pads.localDiff_eq]

variable {u : ParamV} {S : Finset Nat.Primes} {p : Nat.Primes}
variable {K L : Amb} [NumberField K] [NumberField L]

structure Budget (S : Finset Nat.Primes) (p : Nat.Primes) (d b e : ℝ)
    (K : Amb) [NumberField K] : Prop where
  unram : Unram K p
  logdeg : log (finrank ℚ K) ≤ d
  disc : rdLog K ≤ b
  exc : ∀ q ∈ S, ∀ e' : Pad q, localDiff K e' ≤ e

variable {d b e d' b' e' : ℝ}

theorem Budget.mono (h : Budget S p d b e K)
    (dd : d ≤ d') (bb : b ≤ b') (ee : e ≤ e') :
    Budget S p d' b' e' K :=
  ⟨h.unram, h.logdeg.trans dd, h.disc.trans bb, fun q hq v => (h.exc q hq v).trans ee⟩

theorem rd_le_ad (K : Amb) [NumberField K] : rdLog K ≤ adelicCost K :=
  le_add_of_nonneg_left (by positivity)

theorem Budget.cost (h : Budget S p d b e K) :
    adelicCost K ≤ 100 * (1 + d) ^ 2 + b := by
  have hz : 0 ≤ log (finrank ℚ K) := log_nonneg (by exact_mod_cast finrank_pos)
  unfold adelicCost
  gcongr
  · exact h.logdeg
  · exact h.disc

def SmallPrimes (u : ParamV) (S : Finset Nat.Primes) :=
  S.card ≤ u.Y ∧ ∀ q ∈ S, log q.val ≤ stepCost u

section
variable [Pads] {n : ℕ}

theorem Budget.extend (h : Budget S p d b e K) (hs : SmallPrimes u S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hun : Unram L p) (hb : rdLog L ≤ b') :
    Budget S p (d + stepCost u) b' (e + 2 * stepCost u) L := by
  have hl : 0 < (finrank ℚ L : ℝ) := by exact_mod_cast finrank_pos
  have pos : 0 < (n : ℝ) * finrank ℚ K := lt_of_lt_of_le hl (by exact_mod_cast hdeg)
  refine ⟨hun, ?_, hb, ?_⟩
  · calc
      _ ≤ log ((n : ℝ) * finrank ℚ K) := log_le_log hl (by exact_mod_cast hdeg)
      _ = _ + _ := log_mul (left_ne_zero_of_mul pos.ne') (right_ne_zero_of_mul pos.ne')
      _ ≤ _ := by rw [add_comm]; exact add_le_add h.logdeg hn
  · intro q hq v
    apply (Pads.localDiff_extension v hkl hdeg).trans
    linarith only [h.exc q hq v, hs.2 q hq, hn]

theorem Budget.cheap (h : Budget S p d b e K) (hs : SmallPrimes u S) (hp : p ∉ S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    Budget S p (d + stepCost u) (b + u.Y * (2 * stepCost u)) (e + 2 * stepCost u) L := by
  apply h.extend hs hkl hdeg hn (Pads.unram_le (hcheap p hp) h.unram)
  refine (Pads.rdLog_le S (fun _ => 2 * stepCost u) ?_ hcheap).trans ?_
  · intro q hq v
    apply (Pads.localDiff_extension v hkl hdeg).trans
    linarith only [hs.2 q hq, hn]
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact add_le_add h.disc (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.1)
      (by have := stepCost_pos u; positivity))

end

abbrev StartBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 105) (u.P ^ 210) (u.L ^ (1.1 : ℝ))

abbrev RootBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 106) (u.P ^ 320) (u.L ^ (1.2 : ℝ))

abbrev EndBudget (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) :=
  Budget S p (u.P ^ 110) (u.P ^ 900) (u.L * √u.L)

set_option maxRecDepth 100000 in
theorem start_cost (h : StartBudget S u p K) : adelicCost K ≤ ell u := by
  refine h.cost.trans ?_
  rw [ell_eq]
  have hP := two_le_P u
  have h1 : 1 + u.P ^ 105 ≤ u.P ^ 106 := by
    have := P_pow_add_le u (a := 0) (b := 105) (c := 106) (by norm_num) (by norm_num)
    simpa using this
  have h2 : (100 : ℝ) * (1 + u.P ^ 105) ^ 2 ≤ u.P ^ 219 := by
    have h3 : (1 + u.P ^ 105) ^ 2 ≤ (u.P ^ 106) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h4 : (100 : ℝ) ≤ u.P ^ 7 := by
      have : (100 : ℝ) ≤ 2 ^ 7 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hP 7)
    calc (100 : ℝ) * (1 + u.P ^ 105) ^ 2 ≤ u.P ^ 7 * (u.P ^ 106) ^ 2 :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = u.P ^ 219 := by rw [← pow_mul, ← pow_add]
  have := P_pow_add_le u (a := 219) (b := 210) (c := 300) (by norm_num) (by norm_num)
  linarith

/-! ## Asymptotic inequalities for the budget increments -/

set_option maxRecDepth 100000 in
theorem incr_P (u : ParamV) {a c : ℕ} (h : a < c) : u.P ^ a + stepCost u ≤ u.P ^ c := by
  have h1 : stepCost u ≤ u.X ^ 2 := L_rpow_le_X2 u (by norm_num)
  have := P_pow_add_X2 u h
  linarith

set_option maxRecDepth 100000 in
theorem incr_disc (u : ParamV) {a c : ℕ} (h : a < c) :
    u.P ^ a + u.Y * (2 * stepCost u) ≤ u.P ^ c := by
  have h2 : (u.Y : ℝ) * (2 * stepCost u) ≤ 2 * u.L ^ (1.03 : ℝ) := by
    have := Y_mul_L_rpow u (a := 1.02) (b := 1.03) (by norm_num)
    rw [stepCost]; nlinarith
  have h3 : 2 * u.L ^ (1.03 : ℝ) ≤ u.L ^ (1.04 : ℝ) :=
    L_rpow_absorb u (by norm_num) (by norm_num)
  have h4 : u.L ^ (1.04 : ℝ) ≤ u.X ^ 2 := L_rpow_le_X2 u (by norm_num)
  have := P_pow_add_X2 u h
  linarith

set_option maxRecDepth 100000 in
theorem incr_exc (u : ParamV) {a c : ℝ} (hac : a + 1e-8 ≤ c) (ha : 1.02 ≤ a) :
    u.L ^ a + 2 * stepCost u ≤ u.L ^ c := by
  have h1 : 3 * u.L ^ a ≤ u.L ^ c := L_rpow_absorb u hac (by norm_num)
  have h2 : stepCost u ≤ u.L ^ a := L_rpow_mono u ha
  linarith

set_option maxRecDepth 100000 in
theorem start_aux_logdeg (u : ParamV) (hc : adelicCost K ≤ u.P ^ 207) :
    log (finrank ℚ K) ≤ u.P ^ 104 := by
  unfold adelicCost at hc
  have hr := rdLog_nonneg K
  have hz : 0 ≤ log (finrank ℚ K) := log_nonneg (by exact_mod_cast finrank_pos)
  have hP := V.one_le_P u
  have h2 : (1 + log (finrank ℚ K)) ^ 2 ≤ (u.P ^ 104) ^ 2 := by
    have h3 : u.P ^ 207 ≤ (u.P ^ 104) ^ 2 := by
      rw [← pow_mul]; exact P_pow_mono u (by norm_num)
    nlinarith
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h2
  linarith

section
variable [Pads] {n : ℕ}

set_option maxRecDepth 100000 in
theorem start (hs : SmallPrimes u S) (hp : p ∉ S)
    (hu : Unram K p) (hc : adelicCost K ≤ u.P ^ 207)
    (he : ∀ q ∈ S, ∀ v : Pad q, localDiff K v ≤ u.Y)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    StartBudget S u p L := by
  have aux : Budget S p (u.P ^ 104) (u.P ^ 207) u.Y K :=
    ⟨hu, start_aux_logdeg u hc, (rd_le_ad _).trans hc, he⟩
  apply (aux.cheap hs hp hkl hdeg hn hcheap).mono
  · exact incr_P u (by norm_num)
  · exact incr_disc u (by norm_num)
  · have h1 : (u.Y : ℝ) ≤ u.L ^ (1.02 : ℝ) := Y_le_stepCost u
    have := incr_exc u (a := 1.02) (c := 1.1) (by norm_num) le_rfl
    rw [stepCost] at this ⊢
    linarith

set_option maxRecDepth 100000 in
theorem to_root (h : StartBudget S u p K) (hs : SmallPrimes u S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hun : Unram L p) (had : adelicCost L ≤ u.P ^ 320) :
    RootBudget S u p L :=
  (h.extend hs hkl hdeg hn hun ((rd_le_ad _).trans had)).mono
    (incr_P u (by norm_num)) le_rfl (incr_exc u (by norm_num) (by norm_num))

set_option maxRecDepth 100000 in
theorem after_division (h : RootBudget S u p K) (hs : SmallPrimes u S) (hp : p ∉ S)
    (hkl : K ≤ L) (hdeg : finrank ℚ L ≤ n * finrank ℚ K) (hn : log n ≤ stepCost u)
    (hcheap : ∀ q ∉ S, ∀ v : Pad q, localDiff L v ≤ localDiff K v) :
    EndBudget S u p L := by
  apply (h.cheap hs hp hkl hdeg hn hcheap).mono
  · exact incr_P u (by norm_num)
  · exact incr_disc u (by norm_num)
  · rw [L_mul_sqrtL]; exact incr_exc u (by norm_num) (by norm_num)

end

set_option maxRecDepth 100000 in
theorem after_root (h : RootBudget S u p K) : EndBudget S u p K := by
  apply h.mono
  · exact P_pow_mono u (by norm_num)
  · exact P_pow_mono u (by norm_num)
  · rw [L_mul_sqrtL]; exact L_rpow_mono u (by norm_num)

set_option maxRecDepth 100000 in
theorem eventually_small_primes (g : ℕ) (S : Finset Nat.Primes) :
    ∀ᶠ u in largeV g, SmallPrimes u S := by
  refine (V.tendsto_Y.eventually (eventually_ge_atTop S.card)).and ?_
  refine (eventually_all_finset S).mpr ?_
  intro q _
  filter_upwards [V.eventual_L (g₀ := g) (log q.val)] with u h
  exact h.trans (L_le_stepCost u)

/-! ## Prelim -/

/-- Sufficient conditions on the exceptional set for scalar divisions. -/
def Safe (X : AV) (S : Finset Nat.Primes) : Prop :=
  ∀ q ∉ S, (∀ e : Pad q, X.slack.toFun (.fin e) = 1) ∧ (∀ u : ParamV, ¬q.val ∣ u.D)

set_option maxRecDepth 100000 in
theorem safe (X : AV) : ∃ S₀, ∀ S : Finset Nat.Primes, S₀ ⊆ S → Safe X S := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have e := mem_cofinite.mp X.slack.cofinite'
  refine ⟨insert p e.toFinset, fun S hs q hq => ⟨?_, ?_⟩⟩
  · by_contra hh
    exact hq (hs (Finset.mem_insert_of_mem (e.mem_toFinset.mpr hh)))
  intro u
  rw [V.D_dyadic]
  intro h
  have eq : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (q.prop.dvd_of_dvd_pow h))
  exact hq (hs (Finset.mem_insert.mpr (.inl eq)))

set_option maxRecDepth 100000 in
theorem p_large (hp : u.P ≤ log p.val) : u.Y ≤ p.val := by
  have h1 := Y_le_P u
  have h2 : log (p.val : ℝ) ≤ p.val :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast p.prop.pos)).trans (by linarith)
  exact_mod_cast h1.trans (hp.trans h2)

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Approx
