import Mathlib
import Conjectures.TriangleLogSaving.Nf01.Aux2

/- Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs, Apache-2.0. Modified for NZ01. -/

noncomputable section

namespace Nz01Proof

open Nf01Proof Finset Filter MeasureTheory Set
open scoped Classical

lemma primeAboveLCM {D p : ℕ} (hp : p.Prime) (hlt : D < p) :
    p.Coprime (Nat.lcmUpto D) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hmem : p ∈ (Nat.lcmUpto D).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, (Nat.lcmUpto_pos D).ne'⟩
  rw [Nat.primeFactors_lcmUpto] at hmem
  exact hlt.not_ge (Nat.le_of_mem_primesLE hmem)

lemma rowSubMod {M q n x r : ℕ} (hx : x ≤ n)
    (h : x ≡ r [MOD M]) (hr : (r : ZMod M) = (n : ZMod M) - (q : ZMod M)) :
    (n - x) % M = q % M := by
  have hh : ((n - x : ℕ) : ZMod M) = (q : ZMod M) := by
    rw [Nat.cast_sub hx, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, hr]
    exact sub_sub_cancel _ _
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh

/-- Form the residue of the complementary product, which must be a unit
modulo both factors. No condition is needed on whether p divides n'. -/
lemma rowCRT {D n n' p a : ℕ} (hp : p.Prime) (hDp : D < p)
    (hdiff : n % p ≠ n' % p) (ha : a < Nat.lcmUpto D)
    (hu : IsUnit ((n : ZMod (Nat.lcmUpto D)) - (a : ZMod (Nat.lcmUpto D)))) :
    ∃ r : ℕ, r.Coprime (Nat.lcmUpto D * p) ∧
      ∀ x ≤ n, x ≡ r [MOD Nat.lcmUpto D * p] →
        (n - x) % p = n' % p ∧ (n - x) % Nat.lcmUpto D = a := by
  let M := Nat.lcmUpto D
  have : NeZero M := ⟨(Nat.lcmUpto_pos D).ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let u := (n : ZMod M) - (a : ZMod M)
  let v := (n : ZMod p) - (n' : ZMod p)
  have hv : IsUnit v := by
    apply IsUnit.mk0
    intro h
    exact hdiff ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp h))
  obtain ⟨r, hrM, hrp⟩ :=
    Nat.chineseRemainder (primeAboveLCM hp hDp).symm u.val v.val
  have hr1 : (r : ZMod M) = u :=
    ((ZMod.natCast_eq_natCast_iff r u.val M).mpr hrM).trans (ZMod.natCast_zmod_val u)
  have hr2 : (r : ZMod p) = v :=
    ((ZMod.natCast_eq_natCast_iff r v.val p).mpr hrp).trans (ZMod.natCast_zmod_val v)
  have hcM : r.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (hr1.symm ▸ (show IsUnit u from hu))
  have hcp : r.Coprime p := (ZMod.isUnit_iff_coprime _ _).mp (hr2.symm ▸ hv)
  refine ⟨r, hcM.mul_right hcp, ?_⟩
  intro x hx he
  refine ⟨rowSubMod hx (he.of_dvd (dvd_mul_left p M)) hr2, ?_⟩
  exact (rowSubMod hx (he.of_dvd (dvd_mul_right M p)) hr1).trans (Nat.mod_eq_of_lt ha)

lemma rowCoeff {m k r : ℕ} (hm : 0 < m) (hk : k.Coprime m) (hr : r.Coprime m) :
    ∃ b : ℕ, b.Coprime m ∧ ∀ v : ℕ, v ≡ b [MOD m] → k * v ≡ r [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := ((ZMod.isUnit_iff_coprime k m).mpr hk).unit
  let w := ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m)
  refine ⟨w.val, (ZMod.isUnit_iff_coprime _ _).mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact (Units.isUnit (u⁻¹)).mul ((ZMod.isUnit_iff_coprime _ _).mpr hr)
  · intro v hv
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv, ZMod.natCast_zmod_val]
    change (k : ZMod m) * (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m)) = r
    have hku : (k : ZMod m) = (u : ZMod m) := (IsUnit.unit_spec _).symm
    rw [hku, ← mul_assoc, Units.mul_inv, one_mul]

/-- For multiplier k this cell counts q with n - q a product k * v.
The strict lower endpoint for v will keep semiprime cells disjoint. -/
def rowCut (n q_lo q_hi m r k : ℕ) : Finset ℕ :=
  (Finset.Icc q_lo q_hi).filter fun q =>
    n - q ≡ r [MOD m] ∧ ∃ v : ℕ, v.Prime ∧ n - q = k * v ∧
      ((n - q_hi : ℕ) : ℝ) / k < (v : ℝ)

lemma rowImage {n q_lo q_hi m r k b : ℕ} (hk : 0 < k)
    (hb : ∀ v : ℕ, v ≡ b [MOD m] → k * v ≡ r [MOD m]) :
    ((Finset.Ioc ⌊((n - q_hi : ℕ) : ℝ) / k⌋₊ ⌊((n - q_lo : ℕ) : ℝ) / k⌋₊).filter
      (fun v => v.Prime ∧ v ≡ b [MOD m])).card ≤ (rowCut n q_lo q_hi m r k).card := by
  let S := (Finset.Ioc ⌊((n - q_hi : ℕ) : ℝ) / k⌋₊ ⌊((n - q_lo : ℕ) : ℝ) / k⌋₊).filter
      (fun v => v.Prime ∧ v ≡ b [MOD m])
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hle (v : ℕ) (hv : v ∈ S) : k * v ≤ n - q_lo := by
    have hv₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).2
    have hv₂ : (v : ℝ) ≤ ((n - q_lo : ℕ) : ℝ) / k :=
      le_trans (by exact_mod_cast hv₁) (Nat.floor_le (by positivity))
    have hv₃ := (le_div_iff₀ hkR).mp hv₂
    rw [mul_comm] at hv₃
    exact_mod_cast hv₃
  have hinj : Set.InjOn (fun v => n - k * v) (S : Set ℕ) := by
    intro v hv w hw heq
    dsimp only at heq
    have hv' := hle v hv
    have hw' := hle w hw
    exact Nat.eq_of_mul_eq_mul_left hk (by omega)
  change S.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
  have hkv := hle v hv
  have hv₀ := Finset.mem_filter.mp hv
  have hlt : ((n - q_hi : ℕ) : ℝ) / k < (v : ℝ) :=
    (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hv₀.1).1
  have hv₁ := (div_lt_iff₀ hkR).mp hlt
  rw [mul_comm] at hv₁
  have hv₂ : n - q_hi < k * v := by exact_mod_cast hv₁
  have hcancel : n - (n - k * v) = k * v := Nat.sub_sub_self (by omega)
  rw [rowCut, Finset.mem_filter, Finset.mem_Icc, hcancel]
  exact ⟨⟨by omega, by omega⟩, hb v hv₀.2.2, v, hv₀.2.1, rfl, hlt⟩

/-- Siegel–Walfisz gives a uniform lower estimate for the single residue.
The multiplier is 1 in the prime case and a small prime in the semiprime case. -/
lemma rowCut_lower {X n q_lo q_hi M r k : ℕ} {L W C_sw c_sw : ℝ}
    (hXn : X ≤ n) (hn2 : n ≤ X + 2)
    (hX : 200 ≤ X) (hqlo : q_lo = X / 2 + 3) (hqhi : q_hi = 3 * X / 4 - 3)
    (hMpos : 0 < M) (hr : r.Coprime M) (hk : 1 ≤ k) (hkM : k.Coprime M)
    (hW : (k : ℝ) ≤ W) (hL_pos : 0 < L) (hL_ge_logn : Real.log n ≤ 2 * L)
    (hx1_ge_2 : 2 ≤ ((n - q_hi : ℕ) : ℝ) / W)
    (hM_log : (M : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / W) ^ (12 : ℝ))
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (herr : 2 * C_sw * (M.totient : ℝ) * L *
      Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) ≤ 1 / 40) :
    (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) ≤
      ((rowCut n q_lo q_hi M r k).card : ℝ) := by
  obtain ⟨b, hb_cop, hb⟩ := rowCoeff hMpos hkM hr
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hp_diff : (X : ℝ) / 5 ≤ ((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ) := by
    have h0 : X ≤ 5 * ((n - q_lo) - (n - q_hi)) := by omega
    have h1 : (X : ℝ) ≤ 5 * (((n - q_lo) - (n - q_hi) : ℕ) : ℝ) := by exact_mod_cast h0
    rw [Nat.cast_sub (by omega : n - q_hi ≤ n - q_lo)] at h1
    linarith only [h1]
  have hi := rowImage (n := n) (q_lo := q_lo) (q_hi := q_hi) hk hb
  refine le_trans ?_ (Nat.cast_le.mpr hi)
  set x₁ : ℝ := ((n - q_hi : ℕ) : ℝ) / (k : ℝ)
  set x₂ : ℝ := ((n - q_lo : ℕ) : ℝ) / (k : ℝ)
  have hx₁_ge : ((n - q_hi : ℕ) : ℝ) / W ≤ x₁ :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hkR hW
  have hx₁2 : 2 ≤ x₁ := hx1_ge_2.trans hx₁_ge
  have hx₁₂ : x₁ ≤ x₂ := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n - q_hi ≤ n - q_lo)) hkR.le
  rw [card_primes_Ioc_modEq_eq_lixiang hx₁₂ M b]
  have hM_log1 : (M : ℝ) ≤ Real.log x₁ ^ (12 : ℝ) :=
    hM_log.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) hx₁_ge) (by norm_num))
  have hM_log2 : (M : ℝ) ≤ Real.log x₂ ^ (12 : ℝ) :=
    hM_log1.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) hx₁₂) (by norm_num))
  have hsw1 := hsw x₁ M b hx₁2 hMpos hM_log1 hb_cop
  have hsw2 := hsw x₂ M b (hx₁2.trans hx₁₂) hMpos hM_log2 hb_cop
  have hx₂_le_X : x₂ ≤ (X : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n - q_lo ≤ X)) hkR.le
  have hlogx₂ : Real.log x₂ ≤ 2 * L := by
    have hx₂_le_n : x₂ ≤ (n : ℝ) := by
      have h1 : x₂ ≤ ((n - q_lo : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)
      exact h1.trans (by exact_mod_cast (by omega : n - q_lo ≤ n))
    exact (Real.log_le_log (by linarith) hx₂_le_n).trans hL_ge_logn
  have hli : ((X : ℝ) / (10 * L)) * (1 / (k : ℝ)) ≤ lixiangLogIntegral x₂ - lixiangLogIntegral x₁ := by
    rw [logIntegral_sub_eq hx₁2 hx₁₂]
    have hdiff_eq : x₂ - x₁ = (((n - q_lo : ℕ) : ℝ) - ((n - q_hi : ℕ) : ℝ)) / (k : ℝ) := by
      dsimp [x₁, x₂]; ring
    have hdiff_ge : ((X : ℝ) / 5) / (k : ℝ) ≤ x₂ - x₁ := by
      rw [hdiff_eq]
      exact div_le_div_of_nonneg_right hp_diff hkR.le
    calc ((X : ℝ) / (10 * L)) * (1 / (k : ℝ))
        = (((X : ℝ) / 5) / (k : ℝ)) / (2 * L) := by ring
      _ ≤ (x₂ - x₁) / Real.log x₂ :=
          div_le_div₀ (by positivity) hdiff_ge (Real.log_pos (by linarith)) hlogx₂
      _ ≤ ∫ y in x₁..x₂, 1 / Real.log y :=
          integral_one_div_log_ge (lt_of_lt_of_le one_lt_two hx₁2) hx₁₂
  have hmain_ge : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) ≤
      lixiangLogIntegral x₂ / (M.totient : ℝ) - lixiangLogIntegral x₁ / (M.totient : ℝ) := by
    rw [← sub_div, le_div_iff₀ hphi_pos]
    have h1 : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) * (M.totient : ℝ) =
        ((X : ℝ) / (10 * L)) * (1 / (k : ℝ)) := by
      field_simp [hphi_pos.ne']
    rw [h1]
    exact hli
  have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
      Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [hx1_ge_2]) hx₁_ge))
      (by linarith only [hc_sw]))
  have hexp2 : Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
      Real.exp (-c_sw * Real.sqrt (Real.log x₁)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [hx₁2]) hx₁₂))
      (by linarith only [hc_sw]))
  have herr_tot : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
      C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
      (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) := by
    have h1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) +
        C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
        2 * C_sw * ((X : ℝ) / (k : ℝ)) *
          Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) := by
      have ht1 : C_sw * x₂ * Real.exp (-c_sw * Real.sqrt (Real.log x₂)) ≤
          C_sw * ((X : ℝ) / (k : ℝ)) *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) := by
        have := hexp2.trans hexp1
        gcongr
      have ht2 : C_sw * x₁ * Real.exp (-c_sw * Real.sqrt (Real.log x₁)) ≤
          C_sw * ((X : ℝ) / (k : ℝ)) *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) := by
        have := hx₁₂.trans hx₂_le_X
        gcongr
      linarith only [ht1, ht2]
    refine h1.trans ?_
    rw [show (X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) =
        ((X : ℝ) / (k : ℝ)) / (20 * (M.totient : ℝ) * L) by ring,
      le_div_iff₀ (by positivity)]
    calc 2 * C_sw * ((X : ℝ) / (k : ℝ)) *
          Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W))) *
          (20 * (M.totient : ℝ) * L)
        = 20 * ((X : ℝ) / (k : ℝ)) * (2 * C_sw * (M.totient : ℝ) * L *
          Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / W)))) := by ring
      _ ≤ 20 * ((X : ℝ) / (k : ℝ)) * (1 / 40) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
      _ ≤ (X : ℝ) / (k : ℝ) := by linarith only [show (0 : ℝ) ≤ (X : ℝ) / (k : ℝ) by positivity]
  have ha1 := (abs_le.mp hsw1).2
  have ha2 := (abs_le.mp hsw2).1
  have h20 : (X : ℝ) / (10 * (M.totient : ℝ) * L) * (1 / (k : ℝ)) =
      2 * ((X : ℝ) / (20 * (M.totient : ℝ) * L) * (1 / (k : ℝ))) := by ring
  linarith only [ha1, ha2, hmain_ge, herr_tot, h20]

/-- The small prime of a semiprime is uniquely determined because the
other factor lies strictly above the upper endpoint of the small-prime range. -/
lemma rowCut_disjoint {n q_lo q_hi m r : ℕ} {P : Finset ℕ} {W : ℝ}
    (hb : ∀ k ∈ P, k.Prime ∧ (k : ℝ) ≤ W)
    (hsep : W < ((n - q_hi : ℕ) : ℝ) / W) :
    Set.PairwiseDisjoint (P : Set ℕ) (rowCut n q_lo q_hi m r) := by
  intro k hk l hl hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro q hqk hql
  rcases Finset.mem_filter.mp hqk with ⟨_, _, v, _, heq, _⟩
  rcases Finset.mem_filter.mp hql with ⟨_, _, w, hw, heq', hw'⟩
  obtain ⟨hk', hkW⟩ := hb k hk
  obtain ⟨hl', hlW⟩ := hb l hl
  have hd : k ∣ l * w := ⟨v, heq'.symm.trans heq⟩
  rcases hk'.dvd_mul.mp hd with h | h
  · exact hne ((Nat.prime_dvd_prime_iff_eq hk' hl').mp h)
  · have hh := (Nat.prime_dvd_prime_iff_eq hk' hw).mp h
    have h₁ : ((n - q_hi : ℕ) : ℝ) / W ≤ ((n - q_hi : ℕ) : ℝ) / l :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hl'.pos) hlW
    have h₂ : (k : ℝ) < w := hkW.trans_lt (hsep.trans (h₁.trans_lt hw'))
    exact (ne_of_lt h₂) (by rw [hh])

lemma primePool_row_lower {X n D q_lo q_hi p n' a : ℕ} {L C_sw c_sw : ℝ}
    (hD : 5 ≤ D) (h2n : 2 ∣ n) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
    (hX : 200 ≤ X) (hqlo : q_lo = X / 2 + 3) (hqhi : q_hi = 3 * X / 4 - 3)
    (hL_pos : 0 < L) (hL_ge_logn : Real.log n ≤ 2 * L)
    (hM_log : ((Nat.lcmUpto D * p : ℕ) : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ))
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (herr : 2 * C_sw * ((Nat.lcmUpto D * p).totient : ℝ) * L *
      Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40)
    (hp : p.Prime) (hDp : D < p) (hpD : p ≤ 2 * D)
    (hdiff : n % p ≠ n' % p) (ha : a ∈ goodSet (Nat.lcmUpto D) n) :
    (1 / 16000 : ℝ) * (X : ℝ) / (L * ((Nat.lcmUpto D * p).totient : ℝ)) ≤
      (((primePool n (Nat.lcmUpto D) (Finset.Icc q_lo q_hi)
        (goodSet (Nat.lcmUpto D) n)).filter
          (fun q => q % p = n' % p ∧ q % Nat.lcmUpto D = a)).card : ℝ) := by
  clear hD hpD h2n
  let M := Nat.lcmUpto D
  let R := M * p
  have hR : 0 < R := mul_pos (Nat.lcmUpto_pos D) hp.pos
  have ha' := ha
  simp only [goodSet, Finset.mem_filter, Finset.mem_range] at ha'
  obtain ⟨r, hr, hcrt⟩ := rowCRT hp hDp hdiff ha'.1 ha'.2.2
  have hres (q : ℕ) (hq : q ∈ Finset.Icc q_lo q_hi) (hc : n - q ≡ r [MOD R]) :
      q % p = n' % p ∧ q % M = a := by
    have hqn : q ≤ n := by
      have := (Finset.mem_Icc.mp hq).2
      omega
    have ht := hcrt (n - q) (Nat.sub_le _ _) hc
    rw [Nat.sub_sub_self hqn] at ht
    exact ht
  have hx : 2 ≤ ((n - q_hi : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - q_hi)
  have hcut := rowCut_lower (k := 1) (W := 1) hXn hn2 hX hqlo hqhi hR hr
    le_rfl (Nat.coprime_one_left _) (by simp) hL_pos hL_ge_logn
    (by simpa only [div_one] using hx) (by simpa only [div_one] using hM_log)
    hc_sw hC_sw hsw (by simpa only [div_one] using herr)
  have hsub : rowCut n q_lo q_hi R r 1 ⊆
      (primePool n M (Finset.Icc q_lo q_hi) (goodSet M n)).filter
        (fun q => q % p = n' % p ∧ q % M = a) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hi, hc, v, hv, eq, _⟩
    have he := hres q hi hc
    rw [one_mul] at eq
    simp only [Finset.mem_filter, primePool]
    exact ⟨⟨hi, he.2 ▸ ha, eq.symm ▸ hv⟩, he⟩
  refine le_trans ?_ (hcut.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))
  change (1 / 16000 : ℝ) * X / (L * R.totient) ≤
    (X : ℝ) / (20 * R.totient * L) * (1 / ((1 : ℕ) : ℝ))
  rw [Nat.cast_one, div_one, mul_one]
  calc (1 / 16000 : ℝ) * X / (L * R.totient)
      = (1 / 800 : ℝ) * ((X : ℝ) / (20 * R.totient * L)) := by ring
    _ ≤ (X : ℝ) / (20 * R.totient * L) :=
        mul_le_of_le_one_left (by positivity) (by norm_num)

lemma semiPool_row_lower {X n D q_lo q_hi p n' a : ℕ} {L α β C_sw c_sw : ℝ}
    (hD : 5 ≤ D) (h2n : 2 ∣ n) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
    (hX : 200 ≤ X) (hqlo : q_lo = X / 2 + 3) (hqhi : q_hi = 3 * X / 4 - 3)
    (hα : 34 / 100 ≤ α) (hαβ : α < β) (hβ : β ≤ 48 / 100)
    (hL_pos : 0 < L) (hL_ge_logn : Real.log n ≤ 2 * L)
    (hD_lt_p1 : (2 * D : ℝ) < (n : ℝ) ^ α)
    (hp2_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β)
    (hx1_ge_2 : 2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β)
    (hM_log : ((Nat.lcmUpto D * p : ℕ) : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β) ^ (12 : ℝ))
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (herr : 2 * C_sw * ((Nat.lcmUpto D * p).totient : ℝ) * L *
      Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) ≤ 1 / 40)
    (hSband : (β - α) / 8 ≤
      ∑ p ∈ (Finset.Icc 2 n).filter
        (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
        (1 / (p : ℝ)))
    (hwidth : β - α = 2 / 100)
    (hp : p.Prime) (hDp : D < p) (hpD : p ≤ 2 * D)
    (hdiff : n % p ≠ n' % p) (ha : a ∈ goodSet (Nat.lcmUpto D) n) :
    (1 / 16000 : ℝ) * (X : ℝ) / (L * ((Nat.lcmUpto D * p).totient : ℝ)) ≤
      (((semiPool n (Nat.lcmUpto D) (Finset.Icc q_lo q_hi)
        (goodSet (Nat.lcmUpto D) n) α β).filter
          (fun q => q % p = n' % p ∧ q % Nat.lcmUpto D = a)).card : ℝ) := by
  clear hD hα hαβ h2n
  let M := Nat.lcmUpto D
  let R := M * p
  have hR : 0 < R := mul_pos (Nat.lcmUpto_pos D) hp.pos
  have ha' := ha
  simp only [goodSet, Finset.mem_filter, Finset.mem_range] at ha'
  obtain ⟨r, hr, hcrt⟩ := rowCRT hp hDp hdiff ha'.1 ha'.2.2
  have hres (q : ℕ) (hq : q ∈ Finset.Icc q_lo q_hi) (hc : n - q ≡ r [MOD R]) :
      q % p = n' % p ∧ q % M = a := by
    have hqn : q ≤ n := by
      have := (Finset.mem_Icc.mp hq).2
      omega
    have ht := hcrt (n - q) (Nat.sub_le _ _) hc
    rw [Nat.sub_sub_self hqn] at ht
    exact ht
  let P := (Finset.Icc 2 n).filter
    (fun k : ℕ => k.Prime ∧ α * Real.log n < Real.log k ∧ Real.log k ≤ β * Real.log n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb (k : ℕ) (hk : k ∈ P) : k.Prime ∧ (k : ℝ) ≤ (n : ℝ) ^ β := by
    have hk' := (Finset.mem_filter.mp hk).2
    refine ⟨hk'.1, ?_⟩
    rw [← Real.log_le_log_iff (by exact_mod_cast hk'.1.pos) (by positivity), Real.log_rpow hn_pos]
    exact hk'.2.2
  have hcop (k : ℕ) (hk : k ∈ P) : k.Coprime R := by
    have hk' := (Finset.mem_filter.mp hk).2
    have hlt : (n : ℝ) ^ α < k := by
      rw [← Real.log_lt_log_iff (by positivity) (by exact_mod_cast hk'.1.pos), Real.log_rpow hn_pos]
      exact hk'.2.1
    have hkD : 2 * D < k := by exact_mod_cast (hD_lt_p1.trans hlt)
    exact (primeAboveLCM hk'.1 (by omega : D < k)).mul_right
      ((Nat.coprime_primes hk'.1 hp).mpr (by omega))
  have hsep : (n : ℝ) ^ β < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (by linarith only [hβ])) hp2_gt_sqrt
  have hdis := rowCut_disjoint (q_lo := q_lo) (m := R) (r := r) hb hsep
  let U := P.biUnion (rowCut n q_lo q_hi R r)
  have hsub : U ⊆
      (semiPool n M (Finset.Icc q_lo q_hi) (goodSet M n) α β).filter
        (fun q => q % p = n' % p ∧ q % M = a) := by
    intro q hq
    obtain ⟨k, hk, hq'⟩ := Finset.mem_biUnion.mp hq
    rcases Finset.mem_filter.mp hq' with ⟨hi, hc, v, hv, eq, _⟩
    have hk' := (Finset.mem_filter.mp hk).2
    have he := hres q hi hc
    simp only [Finset.mem_filter, semiPool]
    exact ⟨⟨hi, he.2 ▸ ha, k, v, hk'.1, hv, hk'.2.1, hk'.2.2, eq⟩, he⟩
  have hsum : (X : ℝ) / (20 * R.totient * L) * ((β - α) / 8) ≤ (U.card : ℝ) := by
    rw [show U = P.biUnion (rowCut n q_lo q_hi R r) from rfl,
      Finset.card_biUnion hdis, Nat.cast_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hSband (by positivity)) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact rowCut_lower hXn hn2 hX hqlo hqhi hR hr (hb k hk).1.one_lt.le
      (hcop k hk) (hb k hk).2 hL_pos hL_ge_logn hx1_ge_2 hM_log hc_sw hC_sw hsw herr
  refine le_trans ?_ (hsum.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))
  rw [hwidth]
  change (1 / 16000 : ℝ) * X / (L * R.totient) ≤ _
  calc (1 / 16000 : ℝ) * X / (L * R.totient)
      = (1 / 2 : ℝ) * ((X : ℝ) / (20 * R.totient * L) * ((2 / 100) / 8)) := by ring
    _ ≤ (X : ℝ) / (20 * R.totient * L) * ((2 / 100) / 8) :=
        mul_le_of_le_one_left (by positivity) (by norm_num)

end Nz01Proof
