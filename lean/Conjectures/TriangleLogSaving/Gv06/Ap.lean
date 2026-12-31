import Conjectures.TriangleLogSaving.Gv06.Base
import Conjectures.TriangleLogSaving.Gv03.Sieve

-- Based on our GV03 sieve and the GRH work of Levent Alpöge with Claude.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG
open CellP

private def freq (Q a b p : ℕ) : ℝ :=
  if p ∣ Q ∨ a % p = b % p then 0 else ((p:ℝ)-1)⁻¹

private theorem combine (Q r a b : ℕ) (hr : r.Coprime Q) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ ¬p ∣ Q ∧ a % p ≠ b % p) :
    let q := Q * ∏ p ∈ T, p
    (Nat.totient q : ℝ)⁻¹ = (Nat.totient Q : ℝ)⁻¹ * ∏ p ∈ T, freq Q a b p ∧
    ∃ w : ℕ, w.Coprime q ∧ ∀ z : ℕ, z ≡ w [MOD q] ↔
      z ≡ r [MOD Q] ∧ ∀ p ∈ T, z + a ≡ b [MOD p] := by
  induction T using Finset.induction_on with
  | empty => simp; exact ⟨r, hr, fun _ => Iff.rfl⟩
  | @insert p T hpt ih =>
    obtain ⟨hp', hq, hab⟩ := hp p (mem_insert_self _ _)
    have ht := fun t (h : t ∈ T) => hp t (mem_insert_of_mem h)
    obtain ⟨hφ,w,hw,he⟩ := ih ht
    let q := Q * ∏ t ∈ T, t
    have hcop : q.Coprime p := by
      unfold q
      refine Nat.coprime_mul_iff_left.mpr ⟨(hp'.coprime_iff_not_dvd.mpr hq).symm, ?_⟩
      refine Nat.coprime_prod_left_iff.mpr fun t h => ?_
      exact (Nat.coprime_primes (ht t h).1 hp').mpr (by rintro rfl; contradiction)
    dsimp only
    rw [prod_insert hpt, mul_comm p, ← mul_assoc]
    constructor
    · rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv, hφ, Nat.totient_prime hp',
        Nat.cast_sub hp'.one_le, Nat.cast_one, prod_insert hpt, freq, ite_eq_right (not_or.mpr ⟨hq,hab⟩)]
      ring
    · have : NeZero p := ⟨hp'.ne_zero⟩
      let d := ((b : ZMod p) - a).val
      have hd : d + a ≡ b [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
        simp [d]
      obtain ⟨v,hv,hu⟩ := Nat.chineseRemainder hcop w d
      have hvb := (hu.add_right a).trans hd
      refine ⟨v,Nat.coprime_mul_iff_right.mpr ⟨hv.gcd_eq.trans hw, ?_⟩, ?_⟩
      · apply Nat.Coprime.symm
        apply hp'.coprime_iff_not_dvd.mpr
        intro h
        apply hab
        simpa [Nat.ModEq] using (((Nat.modEq_zero_iff_dvd.mpr h).add_right a).symm.trans hvb)
      intro z
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, show (z ≡ v [MOD q]) ↔ z ≡ w [MOD q] from
        ⟨fun h => h.trans hv, fun h => h.trans hv.symm⟩, he, forall_mem_insert]
      have eq : z ≡ v [MOD p] ↔ z + a ≡ b [MOD p] :=
        ⟨fun h => (h.add_right a).trans hvb, fun h => Nat.ModEq.add_right_cancel' a (h.trans hvb.symm)⟩
      rw [eq]
      tauto

private theorem cross (n l u Q r a b : ℕ) (hl : boundP n < l)
    (hq : 0 < Q) (hr : r.Coprime Q)
    (ha : ∀ p ∈ oddP (boundP n), p ∣ Q → (r+a) % p ≠ b % p)
    (T : Finset ℕ) (hT : T ⊆ oddP (boundP n)) (hb : Q * ∏ p ∈ T, p ≤ n)
    (E : ℝ) (he : 0 ≤ E)
    (H : ∀ (q w : ℕ), 0 < q → q ≤ n → w.Coprime q →
      |(∑ z ∈ (Ico l u).filter (fun z => z % q = w % q), tw z) -
        ((u-l : ℕ) : ℝ) / (Nat.totient q : ℝ)| ≤ E) :
    |(∑ z ∈ ((Ico l u).filter (fun z => z % Q = r % Q)).filter
      (fun z => ∀ p ∈ T, (z+a) % p = b % p), tw z) -
      ((u-l : ℕ) : ℝ) / Nat.totient Q * ∏ p ∈ T, freq Q a b p| ≤ E * ∏ p ∈ T, (p:ℝ) := by
  have hp (p) (h : p ∈ T) := Nat.prime_of_mem_primesLE (mem_of_mem_erase (hT h))
  refine le_trans (b := E) ?_ (le_mul_of_one_le_right he (one_le_prod₀ fun p h => by
    exact_mod_cast (hp p h).one_le))
  by_cases hc : ∀ p ∈ T, ¬p ∣ Q ∧ a % p ≠ b % p
  · obtain ⟨hφ,w,hw,hw'⟩ := combine Q r a b hr T (fun p h => ⟨hp p h,hc p h⟩)
    have eq : ((Ico l u).filter (fun z => z % Q = r % Q)).filter
        (fun z => ∀ p ∈ T, (z+a) % p = b % p) =
        (Ico l u).filter (fun z => z % (Q * ∏ p ∈ T, p) = w % (Q * ∏ p ∈ T, p)) := by
      rw [filter_filter]
      exact filter_congr fun z _ => (hw' z).symm
    have h := H _ w (Nat.mul_pos hq (prod_pos fun p h => (hp p h).pos)) hb hw
    rw [div_eq_mul_inv, hφ, ← mul_assoc] at h
    rw [eq, div_eq_mul_inv]
    exact h
  push Not at hc
  obtain ⟨p,ht,h⟩ := hc
  have h0 : p ∣ Q ∨ a % p = b % p := or_iff_not_imp_left.mpr h
  rw [prod_eq_zero ht (by simp [freq,h0]), mul_zero, sub_zero, sum_eq_zero, abs_zero]
  · exact he
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hz,hrz⟩ := mem_filter.mp hz
  have hzb : z+a ≡ b [MOD p] := hz' p ht
  rcases h0 with hq'|ha'
  · exact False.elim (ha p (hT ht) hq' ((((show z ≡ r [MOD Q] from hrz).of_dvd hq').add_right a).symm.trans hzb))
  have hd : p ∣ z := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel'
    a (hzb.trans (by simpa only [zero_add] using (show a ≡ b [MOD p] from ha').symm)))
  have hlt := (Nat.le_of_mem_primesLE (mem_of_mem_erase (hT ht))).trans_lt
    (hl.trans_le (mem_Ico.mp hz).1)
  have hz0 : ¬z.Prime := fun hz0 => hlt.ne ((Nat.prime_dvd_prime_iff_eq (hp p ht) hz0).mp hd)
  simp [tw,hz0]

private theorem room (n K : ℕ) (C : ℝ) (hc : 0 < C) (hn : 1024 ≤ n) (ht : 2 ≤ tau n)
    (hb : 2 ≤ boundP n)
    (h : (2 * (n:ℝ) * (12 * tau n)^(4*20) / 2^K +
      2 * ((C+1) * tau n ^ 4 * Real.sqrt n) * (boundP n:ℝ)^(2*K)) *
       ((12 * tau n)^20) * (12 * tau n) * tau n ≤ n) :
    tau n ^ 12 * (boundP n:ℝ)^K ≤ n ∧
    (2 * (n:ℝ) * (12 * tau n)^(4*20) / 2^K +
      2 * ((C+1) * tau n ^ 4 * Real.sqrt n) * (boundP n:ℝ)^(2*K)) * tau n ^ 18 ≤ n := by
  have ht1 : 1 ≤ tau n := by linarith
  have ht2 : tau n ≤ 12 * tau n := by linarith
  have htn : 1 ≤ 12 * tau n := ht1.trans ht2
  have hb1 : (1:ℝ) ≤ boundP n := by exact_mod_cast (show 1 ≤ boundP n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 2 by norm_num)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (show 1 ≤ C+1 by linarith) (one_le_pow₀ ht1 (n := 4)))
      (Real.one_le_sqrt.mpr hn1))
  have ht0 := zero_le_one.trans ht1
  have h' := (le_mul_of_one_le_right (by positivity) ht1).trans h
  have h'' := (le_mul_of_one_le_right (by positivity) htn).trans h'
  constructor
  · rw [mul_comm]
    refine le_trans ?_ h''
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      exact (pow_le_pow_right₀ hb1 (show K ≤ 2*K by omega)).trans
        (le_mul_of_one_le_left (by positivity) hx)
    · exact (pow_le_pow_left₀ ht0 ht2 12).trans (pow_le_pow_right₀ htn (by decide))
  · exact le_trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ ht0 ht2 18).trans (pow_le_pow_right₀ htn (show 18 ≤ 20 by decide)))
      (by positivity)) h''

theorem ap : ∀ᶠ N : ℕ in atTop, ∃ E : ℝ, 0 ≤ E ∧ E * tau N ^ 18 ≤ N ∧
    ∀ (l u Q r a b : ℕ), boundP N < l → l ≤ u → u ≤ N →
      0 < Q → (Q:ℝ) ≤ tau N ^ 12 → r.Coprime Q →
      (∀ p ∈ oddP (boundP N), p ∣ Q → (r+a) % p ≠ b % p) →
      |(∑ z ∈ residue N l u Q r a b, tw z) -
        ((u-l:ℕ):ℝ) / (Nat.totient Q : ℝ) * dens N Q a b| ≤ E := by
  obtain ⟨C,hc,H⟩ := progress
  have htt : Tendsto tau atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [scales (C+1) (by positivity) 20, eventually_ge_atTop 1024,
    htt.eventually (eventually_ge_atTop 2)] with n hs hn ht
  obtain ⟨K,_,hb⟩ := hs
  have h2 : 2 ≤ boundP n := Nat.le_floor (by
    push_cast; linarith [add_one_le_exp (tau n)])
  have ht0 : 0 < tau n := by linarith
  obtain ⟨hk,he⟩ := room n K C hc hn ht h2 hb
  refine ⟨_, by positivity, he, ?_⟩
  intro l u Q r a b hl hu hv hQ hq hr ha
  have hp (p) (h : p ∈ oddP (boundP n)) :=
    Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  have hf (p) (h : p ∈ oddP (boundP n)) : 0 ≤ freq Q a b p := by
    have : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (hp p h).one_lt)
    unfold freq
    split <;> positivity
  have e := truncated (boundP n) K h2 ((Ico l u).filter (fun z => z % Q = r % Q))
    (fun z p => (z+a) % p = b % p) tw (freq Q a b) tw_pos hf
    (((u-l : ℕ):ℝ) / Nat.totient Q) ((C+1)*tau n^4*Real.sqrt n)
    (by positivity) (by positivity) (by
      intro T hT hm
      have ht' : ∏ p ∈ T, p ≤ (boundP n)^K := by
        calc
          _ ≤ ∏ _p ∈ T, boundP n := prod_le_prod fun p h =>
            Nat.le_of_mem_primesLE (mem_of_mem_erase (hT h))
          _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hm
      have hb' : Q * ∏ p ∈ T, p ≤ n := by
        exact_mod_cast (mul_le_mul hq (show (↑(∏ p ∈ T, p) : ℝ) ≤ (boundP n:ℝ)^K by
          exact_mod_cast ht') (by positivity) (by positivity)).trans hk
      refine cross n l u Q r a b hl hQ hr ha T hT hb' _ (by positivity) ?_
      intro q w hq' hqn hw
      refine (H n q w l u hn hq' hqn hw hu hv).trans ?_
      gcongr
      linarith)
  rw [filter_filter] at e
  apply e.trans
  refine add_le_add_left ?_ _
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : ((u-l:ℕ):ℝ) / Nat.totient Q ≤ n :=
    (div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr hQ)).trans
      (by exact_mod_cast (show u-l ≤ n by omega))
  refine mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) ?_
    (prod_nonneg fun p h => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hf p h))) (by positivity)
  refine le_trans ?_ ((inflate n 1 0 {1} ht (by simp)).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 12*tau n) (show 4*1 ≤ 4*20 by decide)))
  apply prod_le_prod₀
  · exact fun p h => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hf p h))
  intro p h
  have h1 := (hp p h).one_lt
  have hpos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h1)
  have hres : res 0 {1} p = {1} := by simp [res,Nat.mod_eq_of_lt h1]
  rw [hres,card_singleton,Nat.cast_one,one_div]
  unfold freq
  split
  · rw [mul_zero]
    exact add_le_add_right (by positivity) _
  · exact le_rfl

end PairG
