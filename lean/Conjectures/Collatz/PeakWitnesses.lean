import Conjectures.Collatz.PeakAscent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Ring

import Conjectures.Collatz.PeakLow
import Mathlib.Data.Finset.Lattice.Fold

/-
Based on Esythium’s peak route. The second count uses the stronger
21/125 estimate from my local application of PeakAscent.
-/

namespace Astra.Peak
noncomputable section

private def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def orbit (i x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) i

private def odds (i x : ℕ) : ℕ :=
  ((Finset.range i).filter (fun j => orbit j x % 2 = 1)).card

private def alpha : ℝ := Real.log 3 / Real.log 2

private def delta (A x : ℕ) : ℝ := (A : ℝ) - alpha * (odds A x : ℝ)

private def height (x i : ℕ) : ℝ :=
  alpha * (odds i x : ℝ) - (1 + 1 / 1000) * (i : ℝ)

private def good (x n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter
    (fun i => ∀ j ∈ Finset.Icc i n, height x i ≤ height x j)

private lemma log_powers {u v : ℕ} (p q : ℕ) (hu : 0 < u) (h : u ^ p ≤ v ^ q) :
    (p : ℝ) * Real.log u ≤ (q : ℝ) * Real.log v := by
  have h0 : (0 : ℝ) < u := by exact_mod_cast hu
  have h1 : (u : ℝ) ^ p ≤ (v : ℝ) ^ q := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos h0 p) h1

private theorem alpha_bounds : 1 + 1 / 1000 < alpha ∧ alpha ≤ 317 / 200 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lo := Real.log_lt_log (show (0 : ℝ) < 2 ^ 3 by norm_num)
    (show (2 : ℝ) ^ 3 < 3 ^ 2 by norm_num)
  have hp : (3 : ℕ) ^ 200 ≤ 2 ^ 158 * 2 ^ 159 := by decide
  rw [← pow_add] at hp
  have hi := log_powers (u := 3) (v := 2) 200 (158 + 159) (by decide) hp
  rw [Real.log_pow, Real.log_pow] at lo
  norm_num at lo hi
  unfold alpha
  exact ⟨(lt_div_iff₀ h).2 (by linarith only [lo, h]),
    (div_le_iff₀ h).2 (by linarith only [hi])⟩

/-- A finite certificate. The date n is common to all the good indices.
The cycle need not be primitive, and the chosen endpoint need not be maximal. -/
private theorem many_finite (x A n : ℕ)
    (hx : 1 ≤ x) (hA : 0 < A) (hr : orbit A x = x) (hn : n ≤ A)
    (hsmall : x ^ 10000 ≤ 2 ^ odds A x)
    (hpeak : 2 ^ odds A x ≤ orbit n x ^ 10)
    (hd : delta A x ≤ (odds A x : ℝ) / 10000) :
    (∀ i ∈ good x n, orbit i x % 2 = 1) ∧
    21 * odds A x ≤ 125 * (good x n).card := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨lo, hi⟩ := alpha_bounds
  have ha : (∀ i ∈ good x n, orbit i x % 2 = 1) ∧
      (Real.log (orbit n x : ℝ) - Real.log (x : ℝ)) / Real.log 2 ≤
        delta A x + 1 / 1000 * (n : ℝ) +
        (alpha - 1 - 1 / 1000) * ((good x n).card : ℝ) :=
    Conjectures.Collatz.PeakAscent x A n (1 / 1000) hx hA hr hn
      (by norm_num) (by change (1 : ℝ) / 1000 < alpha - 1; linarith only [lo])
  have logs := log_powers (u := x) (v := 2) 10000 (odds A x) hx hsmall
  have logp := log_powers (u := 2) (v := orbit n x) (odds A x) 10 (by decide) hpeak
  norm_num at logs logp
  have growth : 999 / 10000 * (odds A x : ℝ) ≤
      (Real.log (orbit n x : ℝ) - Real.log (x : ℝ)) / Real.log 2 := by
    apply (le_div_iff₀ h).mpr
    linarith only [logs, logp]
  have hk : 0 ≤ (odds A x : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ ((good x n).card : ℝ) := Nat.cast_nonneg _
  have ht : (n : ℝ) ≤ (A : ℝ) := by exact_mod_cast hn
  have time : (n : ℝ) ≤ (317 / 200 + 1 / 10000) * (odds A x : ℝ) := by
    unfold delta at hd
    linarith only [hd, ht, mul_le_mul_of_nonneg_right hi hk]
  refine ⟨ha.1, ?_⟩
  have cnt : 21 * (odds A x : ℝ) ≤ 125 * ((good x n).card : ℝ) := by
    linarith only [ha.2, growth, hk, hd, time, mul_le_mul_of_nonneg_right hi hs]
  exact_mod_cast cnt

/-- The finite start-height condition holds eventually for every fixed
polynomial upper bound. -/
private theorem small_eventually (p c : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, B ≤ k → (c * k ^ p) ^ 10000 ≤ 2 ^ k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ)
    (p * 10000) (show (1 : ℝ) < 2 by norm_num)).const_mul_left ((c : ℝ) ^ 10000)
  obtain ⟨B, hb⟩ := Filter.eventually_atTop.1 (h.bound (show (0 : ℝ) < 1 by norm_num))
  refine ⟨B, fun k hk => ?_⟩
  have H : ‖(c : ℝ) ^ 10000 * (k : ℝ) ^ (p * 10000)‖ ≤ 1 * ‖(2 : ℝ) ^ k‖ :=
    hb k hk
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), pow_mul, ← mul_pow] at H
  exact_mod_cast H

private lemma pass_bound {x y z : ℕ} (m : ℕ) (hxy : x ≤ y)
    (hyz : y ^ m ≤ z) : x ^ m ≤ z :=
  Nat.le_trans (Nat.pow_le_pow_left hxy m) hyz

/-- For every fixed polynomial start bound and bounded K times delta,
an exponential excursion has at least 16.8 percent of K good odd dates. -/
private theorem many_polynomial (p c : ℕ) :
    ∃ B : ℕ, ∀ x A n : ℕ, 1 ≤ x → 0 < A → orbit A x = x → n ≤ A →
      B < odds A x → x ≤ c * (odds A x) ^ p →
      (odds A x : ℝ) * delta A x ≤ c →
      2 ^ odds A x ≤ orbit n x ^ 10 →
      (∀ i ∈ good x n, orbit i x % 2 = 1) ∧
      21 * odds A x ≤ 125 * (good x n).card := by
  obtain ⟨b, hb⟩ := small_eventually p c
  refine ⟨max b (10000 * c), ?_⟩
  intro x A n hx hA hr hn hk hxk hkd hpeak
  have hbk : b ≤ odds A x := le_trans (le_max_left _ _) hk.le
  have small := pass_bound (x := x) (y := c * (odds A x) ^ p)
    (z := 2 ^ odds A x) 10000 hxk (hb (odds A x) hbk)
  have hck : 10000 * c ≤ odds A x := le_trans (le_max_right _ _) hk.le
  have hcr : 10000 * (c : ℝ) ≤ (odds A x : ℝ) := by exact_mod_cast hck
  have hk1 : (1 : ℝ) ≤ odds A x := by
    exact_mod_cast (show 1 ≤ odds A x by omega)
  have hd : delta A x ≤ (odds A x : ℝ) / 10000 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (odds A x : ℝ) by linarith only [hk1])).mp
    nlinarith only [hcr, hk1, hkd]
  exact many_finite x A n hx hA hr hn small hpeak hd

end
end Astra.Peak

theorem Conjectures.Collatz.PeakWitnesses : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ Tn A x = x ∧ (∀ j : ℕ, 0 < j → j < A → Tn j x ≠ x); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => Tn i x); let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); let L : ℕ → ℕ → Finset ℕ := fun A x => (O A x).filter (fun i => (Nat.cast (Tn i x) : ℝ) * D A x ≤ (W A x : ℝ)); let f : ℕ → ℝ → ℕ → ℝ := fun x d i => a * (W i x : ℝ) - (1 + d) * (i : ℝ); let S : ℕ → ℝ → ℕ → Finset ℕ := fun x d n => (Finset.range n).filter (fun i => ∀ j ∈ Finset.Icc i n, f x d i ≤ f x d j); let Q : ℕ → ℕ → ℕ → Prop := fun c x A => C x A ∧ (∀ i < A, x ≤ Tn i x) ∧ (W A x) ^ 2 ≤ c * x ∧ x ≤ c * (W A x) ^ 2 ∧ 1 ≤ (c : ℝ) * (W A x : ℝ) * D A x ∧ (W A x : ℝ) * D A x ≤ (c : ℝ) ∧ 2 ^ (W A x) ≤ (M A x) ^ 10; ∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ x A : ℕ, Q c x A → B < W A x → W A x ≤ 2 * c ^ 2 * (L A x).card ∧ ∃ n : ℕ, n < A ∧ Tn n x = M A x ∧ 105 * W A x ≤ 1000 * (S x (1/1000) n).card)) := by
  classical
  intro T Tn O W C M a D L f S Q c _hc
  obtain ⟨B, hB⟩ := Astra.Peak.many_polynomial 2 c
  refine ⟨B, ?_⟩
  intro x A hQ hK
  obtain ⟨⟨hx,hA,hr,_⟩, hmin, hfloor, hsmall, hpos, hbound, htop⟩ := hQ
  constructor
  · have xr : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have kn : 0 ≤ (W A x : ℝ) := Nat.cast_nonneg _
    have cn : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
    have dn : 0 ≤ D A x := by
      by_contra! hd
      have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cn kn) hd.le
      linarith only [h, hpos]
    have hlog : 1 / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith only [h]
    have hlow : (3 * Real.log 2 - 1) * D A x ≤
        ∑ i ∈ L A x, 1 / (Tn i x : ℝ) := Conjectures.Collatz.PeakLow x A hx hA hr
    have hsum : D A x / 2 ≤ (L A x).card / (x : ℝ) := by
      calc
        D A x / 2 ≤ (3 * Real.log 2 - 1) * D A x := by
          linarith only [mul_le_mul_of_nonneg_right hlog dn]
        _ ≤ ∑ i ∈ L A x, 1 / (Tn i x : ℝ) := hlow
        _ ≤ ∑ _i ∈ L A x, 1 / (x : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have ho : i ∈ O A x := (Finset.mem_filter.mp hi).1
          have hiA : i < A := Finset.mem_range.mp (Finset.mem_filter.mp ho).1
          exact one_div_le_one_div_of_le xr (by exact_mod_cast hmin i hiA)
        _ = (L A x).card / (x : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    have he : (x : ℝ) * D A x ≤ 2 * ((L A x).card : ℝ) := by
      linarith only [(le_div_iff₀ xr).mp hsum]
    have hf : (W A x : ℝ) ^ 2 ≤ (c : ℝ) * x := by exact_mod_cast hfloor
    have result : (W A x : ℝ) ≤ 2 * (c : ℝ) ^ 2 * (L A x).card := by
      calc
        (W A x : ℝ) ≤ (W A x : ℝ) * ((c : ℝ) * W A x * D A x) :=
          le_mul_of_one_le_right kn hpos
        _ = (c : ℝ) * D A x * (W A x : ℝ) ^ 2 := by ring
        _ ≤ (c : ℝ) * D A x * ((c : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hf (mul_nonneg cn dn)
        _ = (c : ℝ)^2 * (x * D A x) := by ring
        _ ≤ (c : ℝ)^2 * (2 * ((L A x).card : ℝ)) :=
          mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = _ := by ring
    exact_mod_cast result
  · obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup (Finset.range A)
      (Finset.nonempty_range_iff.mpr hA.ne') (fun i => Tn i x)
    have hna := Finset.mem_range.mp hn
    have hmax : Tn n x = M A x := he.symm
    have hp : 2 ^ W A x ≤ (Tn n x)^10 := by rw [hmax]; exact htop
    have hw : 21 * W A x ≤ 125 * (S x (1 / 1000) n).card :=
      (hB x A n hx hA hr hna.le hK hsmall hbound hp).2
    exact ⟨n, hna, hmax, by omega⟩
