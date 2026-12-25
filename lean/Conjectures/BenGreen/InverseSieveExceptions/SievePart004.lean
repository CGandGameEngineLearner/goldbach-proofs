import Conjectures.BenGreen.InverseSieveExceptions.SievePart003

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- WideCenter
/-!
Adapted from the registered Ostmann proofs in SelectedFinalPairDecay.
Original OpenAI sources at https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann
We permit a loss of T^200 and moments down to half the square root of T.
-/
namespace Inverse47
open OAI.Ostmann Filter Asymptotics
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section

theorem wide_eventual_original_lift_probability (hBonami : PublishedBonamiBound)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (X : ℝ),
      0 < X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 1 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      Real.exp (-(Q.card : ℝ) / 5) ≤ (Fintype.card (Fin k ↪ P) : ℝ)⁻¹ *
        (tupleLiftFamily P k ⌈Real.exp (13 * T / 100)⌉₊
          ⌈X * Real.exp (13 * T / 100)⌉₊ t).card := by
  have hsupport (x : ℝ) (hx : B ^ 2 < x) : 𝓕 ψ x = 0 := hsupp x (hx.trans_le (le_abs_self x))
  filter_upwards [wide_eventual_original_positive_mean cψ a c C hcψ ha hc (by linarith),
    wide_eventual_original_witness_probability hBonami C hC (B ^ 2) (𝓕 ψ) (sq_nonneg _) hsupport,
    eventual_original_tuple_witness_lift B (𝓕 ψ) hB hsupport,
    eventually_ge_atTop (1 : ℝ)] with T hfirst hprob hlift hT
  intro Q P hQ hP hodd D X hX hBX S hS hsize hD hSD ε t hε hbias k l N Z
    hk heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hXk hcop hPZ hmin
    hZ hZU hl hlL hlU hN1 hN hscale
  have hkP : k ≤ P.card := by nlinarith only [hksize, hk]
  have hpopC : Real.exp T ≤ C * T * P.card := hpop.trans (by
    gcongr)
  obtain ⟨τ, h₀, hphase, hmean⟩ := hfirst Q P hQ hP hodd D ψ X (B ^ 2)
    hX (sq_nonneg _) hreal hψ0 hψ1 hBX hsupp hCψ S hS hsize hD hSD ε t hε hbias
    k N hk heven hkP hkU hK (by exact_mod_cast hK3) hpopC hXk hcop
    (fun m hm => (hscale m hm).1)
  have hphaseRange (m : ℕ) (hm : m ∈ primeSubsetProducts P k) :
      h₀ m < Q.toList.prod ∧ 0 ≤ (τ m : ℝ) / m ∧ (τ m : ℝ) / m ≤ 1 ∧
      1 ≤ (m : ℝ) / X ∧ (m : ℝ) / X ≤ Real.exp (14 * T) ∧
      (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ (m : ℝ) / X := by
    obtain ⟨ht0, htM, hh, _, _⟩ := hphase m hm
    have hm0 : (0 : ℝ) < m := by
      have hm' : (0 : ℤ) < m := ht0.trans_lt htM
      exact_mod_cast hm'
    refine ⟨hh, div_nonneg (by exact_mod_cast ht0) hm0.le,
      (div_le_one hm0).mpr (by exact_mod_cast htM.le), ?_, (hscale m hm).2.2, ?_⟩
    · exact (Real.one_le_exp (by linarith : 0 ≤ 10 * T)).trans (hscale m hm).2.1
    · exact fourier_grid_margin_of_prime_scale T _ _ hT hL (hscale m hm).2.1
  have hp := hprob Q hQ D P N Z k l hK hK3 hKU hlarge
    (hL.trans (Real.exp_le_exp.mpr (by linarith))) hL2 hP hodd hPZ hmin hZ hpop hZU
    hk hksize hkL hkU hl hlL hlU hN1 hN h₀ (fun m => (τ m : ℝ) / m)
    (fun m => (m : ℝ) / X) hphaseRange (fun m hm => (hscale m hm).1) hmean
  apply hp.trans
  apply tupleLiftFamily_probability P hP k _ _ t
    (fun m => principalSmallWitness Q hQ D m N (h₀ m) ((τ m : ℝ) / m) ((m : ℝ) / X) (𝓕 ψ))
  apply hlift Q hQ D P hP k N t τ h₀ X hX hL hKU
  intro m hm
  refine ⟨(hscale m hm).2.1, (hscale m hm).2.2, ?_⟩
  intro p hp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (t p) (τ m) p).mp ((hphase m hm).2.2.2.2 p hp).symm

theorem wide_eventual_original_tail_commonCenter (hBonami : PublishedBonamiBound)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      ∀ hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (X : ℝ),
      1 ≤ X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 10 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      X ≤ Real.exp (((k - 10 : ℕ) : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      ∃ a ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊,
        ∃ n ∈ Finset.Ico (-(⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ))
          (⌈X * Real.exp (13 * T / 100)⌉₊ + 1), ∃ h : ℤ, ∃ m : ℕ,
          0 < m ∧ m ≤ ⌈Real.exp (13 * T / 100)⌉₊ ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
          Real.exp (3 * T / 5) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          (P.card : ℝ) * Real.exp (-T / (k - 1 : ℕ)) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
            let _ : Fact p.Prime := ⟨hP p (Finset.mem_filter.mp hp).1⟩
            (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  filter_upwards [wide_eventual_original_lift_probability hBonami cψ a c C B hcψ ha hc hC hB ψ
    hreal hψ0 hψ1 hsupp hCψ, eventual_original_commonCenter C hC,
    eventually_ge_atTop (1 : ℝ)] with T hlift hcenter hT
  intro Q P hQ hP hodd D X hX hBX S hS hsize hD hSD ε t hε hbias k l N Z
    hk heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hPU hXU hcop hPZ hmin
    hZ hZU hll hlL hlU hN1 hN hscale
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hXk : X ≤ Real.exp (((j + 1 : ℕ) : ℝ) * T) := hXU.trans (Real.exp_le_exp.mpr (by
    have hh : ((j + 1 - 10 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (j + 1) 10
    exact mul_le_mul_of_nonneg_right hh (by linarith)))
  have hp := hlift Q P hQ hP hodd D X (by linarith) hBX S hS hsize hD hSD ε t hε hbias
    (j + 1) l N Z (by omega) heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hXk hcop
    hPZ hmin hZ hZU hll hlL hlU hN1 hN hscale
  have hKT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hc := hcenter P t j Q.card X hP hmin hpop hPU hk hksize hkU hK hKT hX hXU hp
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hc

end
end Inverse47

-- ClusterLift
/-!
One-set adaptation of the registered E432 QuadMid argument using the
OpenAI Ostmann quadratic centre and signed kernel estimates.
-/
namespace Inverse47
open OAI.Ostmann Filter
open scoped ComplexConjugate FourierTransform SchwartzMap Classical
noncomputable section

lemma cluster_original (hBonami : PublishedBonamiBound)
    (sieve : PublishedQuadraticLargeSieve)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      ∀ _hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (L X : ℝ),
      X = Real.exp L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 → 
      1 ≤ X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 10 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      X ≤ Real.exp (((k - 10 : ℕ) : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) → (Z : ℝ) ^ k ≤ Real.exp (2 * L) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      Cluster L c S := by
  filter_upwards [cluster_center sieve C hC c hc, eventual_commonCenter_denominator (1/10) (by norm_num),
    wide_eventual_original_tail_commonCenter hBonami cψ a c C B hcψ ha hc hC hB ψ hreal
      hψ0 hψ1 hsupp hCψ, eventually_ge_atTop 3] with T hcnt hden hfull hT
  intro Q P hQ hP hodd D L X hXL hTL hLT hX hBq S hS hs hD hmem ε t hε hSε
    k l N Z hk hke hkP hkl hku hQl hQm hQu hq hQprod hQp hcp hpu hXu hcop hpZ hpL hZ
    hZu hZk hl hll hlu hN hNu hfreq
  obtain ⟨b, _, n, hn, h, m, hm, hm', hcop', hh, hr, hr', ht⟩ :=
    hfull Q P hQ hP hodd D X hX hBq S hS hs hD hmem ε t hε hSε k l N Z hk hke hkP
      hkl hku hQl hQm hQu hq hQprod hQp hcp hpu hXu hcop hpZ hpL hZ hZu hl hll hlu hN hNu hfreq
  let R := matchingPrimes P b t n
  have hsub : R ⊆ P := fun _ hp => (Finset.mem_filter.mp hp).1
  have hpos : 0 < R.card := by exact_mod_cast (Real.exp_pos _).trans_le hr
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hJ : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hsub hp⟩
  have hEZ := (hpL p (hsub hp)).trans (Nat.cast_le.mpr (hpZ p (hsub hp)))
  have hT₁ : 1 ≤ T := le_trans (by norm_num) hT
  have hmax := (commonCenter_original_cutoffs T X k hT₁ hX hXu).2.1
  have hmh := (Nat.cast_le.mpr hm').trans (hden L hTL)
  have hh' : |h| ≤ (⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ) := by
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    exact hh.trans (abs_le.mpr ⟨hn₁, Int.le_of_lt_add_one hn₂⟩)
  have hbound := fun x hx => commonCenter_endpoint_power_bound T X k Z m h x hT hX
    hk hXu hm' hh' hx hEZ
  have h₁ : 1 ≤ Z ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (Nat.ne_of_gt hZ))

  refine hcnt L P.card R k Z (Z ^ k) m h ε t S hTL hLT (le_trans (by decide) hk)
    hku hJ hcp hr' hr hZu hZ h₁ le_rfl hZk (fun q hq' => hP q (hsub hq'))
    (fun q hq' => hodd q (hsub hq')) (fun q hq' => hpZ q (hsub hq'))
    (fun q hq' => hε q (hsub hq')) ?_ ?_ ht hm hmh hcop' ?_ ?_ (fun q hq' => hSε q (hsub hq'))
  · intro q hq'
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hpL q (hsub hq')))).mpr
      (hpL q (hsub hq'))
  · intro q hq'
    exact hm'.trans_lt (commonCenter_denominator_lt_primes T _ q hT hmax (hpL q (hsub hq')))
  · simpa using hbound 0 (by simpa using le_trans zero_le_one hX)
  · intro x hx
    apply hbound
    rw [abs_of_nonneg (hS x hx).1]
    exact (hS x hx).2

end
end Inverse47

-- WideScale
/-!
Extending the scale estimates to V^(3/2) ≤ log X ≤ (9/5)V^(8/5).
Adapted from the registered InitialSelectedPrior and TailPairDeletion modules, OpenAI.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann
-/
namespace Inverse47
open OAI.Ostmann Filter Asymptotics
noncomputable section

theorem wide_originalMomentOrder_size (L V : ℝ) (hV : 0 < V)
    (hlo : V ^ (3 / 2 : ℝ) ≤ L) (hhi : L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ))
    (hlarge : 60 ≤ V ^ (3 / 5 : ℝ)) :
    V ^ (1 / 2 : ℝ) / 2 ≤ (originalMomentOrder L V : ℝ) ∧
      (originalMomentOrder L V : ℝ) ≤ 2 * V ^ (3 / 5 : ℝ) := by
  have hpow : V ^ (8 / 5 : ℝ) = V * V ^ (3 / 5 : ℝ) := by
    rw [show (8 / 5 : ℝ) = 1 + 3 / 5 by norm_num, Real.rpow_add hV, Real.rpow_one]
  have hL : 0 ≤ L := (by positivity : 0 ≤ V ^ (3 / 2 : ℝ)).trans hlo
  obtain ⟨hk, hlow, hupp⟩ := originalMomentOrder_scale L V hL hV
  have hsub : ((originalMomentOrder L V - 10 : ℕ) : ℝ) = (originalMomentOrder L V : ℝ) - 10 := by
    rw [Nat.cast_sub hk]
    norm_num
  have he : V ^ (3 / 2 : ℝ) = V * V ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV, Real.rpow_one]
  rw [he] at hlo
  rw [hpow] at hhi
  rw [hsub] at hlow
  constructor
  · apply (mul_le_mul_iff_right₀ hV).mp
    nlinarith only [hlow, hlo, hV.le, hL]
  · apply (mul_le_mul_iff_right₀ hV).mp
    nlinarith only [hupp, hhi, mul_nonneg hV.le (sub_nonneg.mpr hlarge)]

theorem wide_local_scales :
    ∀ᶠ V : ℝ in atTop, ∀ L : ℝ,
      V ^ (3 / 2 : ℝ) ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      V ^ (3 / 2 : ℝ) ≤ L ∧ L ≤ 2 * V ^ 2 ∧ 13 * V ≤ L ∧
      V ^ (1 / 2 : ℝ) / 2 ≤ (originalMomentOrder L V : ℝ) ∧
      (originalMomentOrder L V : ℝ) ≤ 2 * V ^ (3 / 5 : ℝ) ∧
      (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V ∧
      1 ≤ originalHolderOrder V ∧
      V ^ (1 / 1000000 : ℝ) / 2 ≤ (originalHolderOrder V : ℝ) ∧
      (originalHolderOrder V : ℝ) ≤ V ^ (1 / 1000000 : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop 13,
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).eventually_ge_atTop 60,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000000 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with V h10 h25 h35 hμ hV L hLlo hLhi
  have hVp : 0 < V := by linarith
  have hsize := wide_originalMomentOrder_size L V hVp hLlo hLhi h35
  have hholder := originalHolderOrder_bounds V hVp.le hμ
  have hpow32 : V ^ (3 / 2 : ℝ) = V * V ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hVp, Real.rpow_one]
  have hpow2 : V ^ (8 / 5 : ℝ) ≤ V ^ 2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hV (show (8 / 5 : ℝ) ≤ 2 by norm_num)
  have hpowlog : V = V ^ (3 / 5 : ℝ) * V ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hVp, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  have h32 := hLlo
  have h13 : 13 * V ≤ L := by
    have hm := mul_le_mul_of_nonneg_left h10 hVp.le
    rw [← hpow32] at hm
    linarith only [hm,h32]
  have hlog : (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V := by
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    have hm := mul_le_mul_of_nonneg_left h25 (Real.rpow_nonneg hVp.le (3 / 5 : ℝ))
    rw [← hpowlog] at hm
    have hk := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (originalMomentOrder L V))
    nlinarith only [hm, hk, hsize.2]
  exact ⟨h32, by nlinarith only [hpow2,hLhi,sq_nonneg V], h13, hsize.1, hsize.2, hlog, hholder.1, hholder.2.1, hholder.2.2⟩

theorem wide_population (C : ℝ) (hC : 0 < C) :
    ∀ᶠ V : ℝ in atTop, ∀ (L : ℝ) (J : ℕ),
      V ^ (3 / 2 : ℝ) ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      Real.exp V ≤ C * V * J → 2 * (originalMomentOrder L V) ^ 2 ≤ J := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop 3 (show (0 : ℝ) < 1 by norm_num)).const_mul_left
    (8 * C)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hpoly, wide_local_scales, eventually_ge_atTop (1 : ℝ)]
    with V hpoly hsc hV L J hLlo hLhi hpop
  have hnum : 8 * C * V ^ 3 ≤ Real.exp V := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (8 * C) * V ^ 3),
      one_mul, abs_of_pos (Real.exp_pos _)] using hpoly
  have hJ : 8 * V ^ 2 ≤ (J : ℝ) := by
    have hp := hnum.trans hpop
    have hCV : 0 < C * V := mul_pos hC (by linarith)
    apply (mul_le_mul_iff_left₀ hCV).mp
    nlinarith only [hp]
  have hk := (hsc L hLlo hLhi).2.2.2.2.1
  have hpow : V ^ (3 / 5 : ℝ) ≤ V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hV (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hkV : (originalMomentOrder L V : ℝ) ≤ 2 * V := by linarith
  have hk0 : (0 : ℝ) ≤ originalMomentOrder L V := Nat.cast_nonneg _
  have hh : 2 * (originalMomentOrder L V : ℝ) ^ 2 ≤ (J : ℝ) := by nlinarith
  exact_mod_cast hh

end
end Inverse47

-- ClusterDyadic
/-!
One-set adaptation of the registered E432 QuadMid argument using the
OpenAI Ostmann quadratic centre and signed kernel estimates.
-/
namespace Inverse47
open OAI.Ostmann Filter
open scoped ComplexConjugate FourierTransform SchwartzMap Classical
noncomputable section

lemma cluster_dyadic (hBonami : PublishedBonamiBound)
    (sieve : PublishedQuadraticLargeSieve)
    (cψ c C B : ℝ) (hcψ : 0 < cψ) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ V : ℝ in atTop, ∀ L : ℝ,
      V ^ (3 / 2 : ℝ) ≤ L → L ≤ V ^ (8 / 5 : ℝ) →
      ∀ (z : ℕ) (Q P : Finset ℕ), 2 ≤ z → Real.log (z : ℝ) = V →
      (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p) →
      (∀ p ∈ P, p.Prime ∧ Odd p) →
      (∀ p ∈ P, z ≤ p ∧ p < 2 * z) → (z : ℝ) ≤ C * V * P.card →
      V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) →
      2 ≤ Q.toList.prod → (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) →
      (∀ p ∈ Q, ∀ q ∈ P, p < q) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (S : Finset ℤ),
      (∀ x ∈ S, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.exp L) →
      Real.sqrt (Real.exp L) / L ^ 100 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ),
      (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, S.card * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      Cluster L c S := by
  have hall := cluster_original hBonami sieve cψ 1 c C B hcψ (by positivity)
    hc hC hB ψ hreal hψ0 hψ1 hsupp hCψ
  have hC₀ : 0 < C := lt_of_lt_of_le (by norm_num) hC
  filter_upwards [hall, wide_local_scales, wide_population C hC₀,
    eventually_ge_atTop 2, eventually_ge_atTop (25 * B ^ 2 / 12)] with V horig hscale hpop hV hBV
  intro L hlo hhi₀ z Q P hz hlog hQ hP hblock hcp hQl hQm hQu hQp hQprod hsep
    D S hS hs hD hmem ε t hε hSε
  have hhi : L ≤ 9/5 * V ^ (8/5:ℝ) :=
    hhi₀.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hVL, hLV, h13, hkl, hku, hklog, hl, hll, hlu⟩ := hscale L hlo hhi
  have hV₀ : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) h13
  have hz₀ : 0 < z := lt_of_lt_of_le (by decide) hz
  have hze : Real.exp V = z := hlog ▸ Real.exp_log (by exact_mod_cast hz₀ : (0 : ℝ) < z)
  have hlow : Real.exp V ≤ C * V * P.card := hze.trans_le hcp
  have hcard := hpop L P.card hlo hhi hlow
  have hQ' := fun p hp => (hQ p hp).1
  have hP' := fun p hp => (hP p hp).1
  obtain ⟨hk, hkX, _⟩ := originalMomentOrder_scale L V hL₀.le hV₀
  obtain ⟨hN, hNu⟩ := originalFrequencyCutoff_bounds V hV
  have hQ₀ : (0 : ℝ) < Q.toList.prod := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hQp
  have hBe : B ^ 2 ≤ Real.exp (12 * V / 25) := by
    linarith only [hBV, Real.add_one_le_exp (12 * V / 25)]
  have hZ : ((2 * z : ℕ) : ℝ) ≤ Real.exp (V + 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.exp_add, hze, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (by positivity)

  have hM := original_prime_product_scale P z L V hz₀ hV₀ hlog hL₀.le hP'
    (fun p hp => ⟨(hblock p hp).1, (hblock p hp).2.le⟩) hklog
  refine horig Q P hQ' hP' (fun p hp => (hP p hp).2) D L (Real.exp L)
    rfl hVL hLV (Real.one_le_exp hL₀.le) (original_tail_weight_cutoff L V B _
      hV₀ h13 hQ₀ hQprod hBe) S hS ?_ hD hmem ε t hε hSε
    (originalMomentOrder L V) (originalHolderOrder V) (originalFrequencyCutoff V) (2 * z)
    hk (originalMomentOrder_even L V) hcard hkl hku hQl hQm hQu
    (fun p hp => (hQ p hp).2) hQprod hQp hlow ?_ (Real.exp_le_exp.mpr hkX)
    (separated_prime_products_coprime Q P hQ' hP' hsep _) (fun p hp => (hblock p hp).2.le)
    ?_ (by omega) hZ (original_upper_endpoint_power z L V hz₀ hV₀ hlog hL₀.le hklog h13)
    hl hll hlu hN hNu ?_
  · rw [one_mul]
    refine le_trans ?_ hs
    have hw : L ≤ V ^ 2 := hhi₀.trans (by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le
        (le_trans (by norm_num : (1:ℝ) ≤ 2) hV) (by norm_num : (8:ℝ)/5 ≤ 2))
    have hp : L ^ 100 ≤ V ^ 200 := by
      rw [show 200 = 2*100 by decide, pow_mul]
      gcongr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp
  · have hpc : (P.card : ℝ) ≤ z := Nat.cast_le.mpr (dyadic_block_card_le P z hblock)
    exact (hpc.trans_eq hze.symm).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
  · intro p hp
    exact hze.trans_le (Nat.cast_le.mpr (hblock p hp).1)
  · intro M hM'
    obtain ⟨h₁, h₂⟩ := hM M hM'
    exact ⟨originalFrequencyCutoff_covers V B _ _ (by positivity) hQ₀.le h₂ hQprod hBe, h₁,
      h₂.trans (Real.exp_le_exp.mpr (by linarith only [hV₀]))⟩

end
end Inverse47

-- Auxiliary
/-!
An amplifying set of small primes, independently of the set being sieved. Uses the registered OpenAI estimates on logarithmic prime bands.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann Filter

lemma auxiliary :
    ∀ᶠ V : ℝ in atTop, ∃ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p) ∧ (∀ p ∈ Q, Real.log p < V) ∧
      V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) ∧
      3000 ≤ Q.card ∧ (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) ∧
      2 ≤ Q.toList.prod ∧ (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) := by
  obtain ⟨C,_,hM,_⟩ := primeEstimates
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000000)
  have hlarge := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999999 / 10000000)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hsmall.eventually_ge_atTop 1, hsmall.eventually_ge_atTop (Real.log 2),
    hsmall.eventually_ge_atTop (2 * (Real.log 2 + 2 * C)),
    hsmall.eventually_ge_atTop (Real.log ((1000000 : ℕ) : ℝ)),
    eventual_small_prime_separation, hlarge.eventually_ge_atTop 3000000,
    eventual_amplification_prime_count_available ((4 + 4 / Real.log 2) / (1/2)) (by positivity)]
    with V hv hu hu₂ huC huN hsep hbig hcount
  let U := V ^ (1 / 10000000 : ℝ)
  have hv₀ : 0 < V := zero_lt_one.trans_le hv
  have he : (1/2)*U ≤ ∑ p ∈ logPrimeBand U, Real.log (p:ℝ) / p := by
    change 2 * (Real.log 2 + 2 * C) ≤ U at huC
    linarith only [huC,(logPrimeBand_weight_bounds U C hu hM).1]
  obtain ⟨z,R,hz,hsub,hne,hblock,hpop⟩ :=
    exists_populated_prime_block (logPrimeBand U) ⌊Real.exp (2*U)⌋₊ U (1/2)
      hu (by norm_num) (fun _ hp => (logPrimeBand_mem hp).1)
      (fun _ hp => Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)
      (Nat.floor_le (Real.exp_pos _).le) he
  obtain ⟨hlo,hhi⟩ := primeBlock_log_bounds R z U hz hne hsub hblock
  have hz' : 0 < z := by omega
  obtain ⟨hl,hh⟩ := small_primeBlock_log_bounds V V z hv₀ (by linarith) (by linarith)
    hu₂ hz' hlo hhi
  obtain ⟨hK,hK₁,hK₂⟩ := amplificationPrimeCount_bounds V z hv₀ hl hh hbig
  obtain ⟨Q,hqr,heq,hprime,hp₀,hprod⟩ :=
    exists_amplification_prime_subset R z V hz hv₀.le
      (fun _ hp => (logPrimeBand_mem (hsub hp)).1)
      (fun p hp => (hblock p hp).2) (hcount z R hz' hl hh hpop) (le_trans (by decide) hK)
  have hq := hqr.trans hsub
  refine ⟨Q, ?_, ?_, by rwa [heq], by rwa [heq], by rwa [heq], hp₀, hprod⟩
  · intro p hp
    refine ⟨hprime p hp, ?_⟩
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.log_le_log_iff (by norm_num) (by exact_mod_cast (hprime p hp).pos)).mp
    exact huN.trans (logPrimeBand_mem (hq hp)).2.1.le
  · intro p hp
    exact lt_of_le_of_lt (logPrimeBand_mem (hq hp)).2.2 hsep

end
end Inverse47

-- BiasCell
/-!
One populated octave with a shift at each prime suffices to produce a seed. The allowed octaves occupy a fixed interval in log log scale.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter OAI.Ostmann
open scoped SchwartzMap FourierTransform

def Biased (c : ℝ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ j : ℤ, S.card * c ≤ |∑ n ∈ S, (jacobiSym ((n:ℤ)-j) p : ℝ)|

def Cell (c C L V : ℝ) (S : Finset ℕ) : Prop :=
  V ^ (3/2:ℝ) ≤ L ∧ L ≤ V ^ (8/5:ℝ) ∧
  ∃ (z : ℕ) (P : Finset ℕ), 2 ≤ z ∧ Real.log z = V ∧
    (∀ p ∈ P, p.Prime ∧ Odd p) ∧ (∀ p ∈ P, z ≤ p ∧ p < 2*z) ∧
    (z:ℝ) ≤ C*V*P.card ∧ ∀ p ∈ P, Biased c S p

lemma orient {S P : Finset ℕ} {c : ℝ} (hb : ∀ p ∈ P, Biased c S p) :
    ∃ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) ∧
      ∀ p ∈ P, (castSet S).card*c ≤ ∑ n ∈ castSet S, orientedQuadraticValue ε t n p := by
  have ha (p : ℕ) : ∃ j : ℤ, p ∈ P →
      S.card*c ≤ |∑ n ∈ S, (jacobiSym ((n:ℤ)-j) p : ℝ)| := by
    by_cases hp : p ∈ P
    · obtain ⟨j,hj⟩ := hb p hp
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using ha
  let v (p : ℕ) := ∑ n ∈ S, (jacobiSym ((n:ℤ)-t p) p : ℝ)
  let ε (p : ℕ) : ℝ := if 0 ≤ v p then 1 else -1
  refine ⟨ε,t,fun p _ => by unfold ε;split <;> simp,?_⟩
  intro p hp
  rw [castSet_card,castSet,sum_image (g := fun x : ℕ => (x:ℤ)) (fun _ _ _ _ he => Int.ofNat_injective he)]
  simp only [orientedQuadraticValue,←Finset.mul_sum]
  change (S.card:ℝ)*c ≤ ε p * v p
  have h := ht p hp
  change (S.card:ℝ)*c ≤ |v p| at h
  by_cases h0 : 0 ≤ v p
  · simpa only [ε,ite_eq_left h0,one_mul] using h.trans_eq (abs_of_nonneg h0)
  · simpa only [ε,ite_eq_right h0,neg_one_mul] using h.trans_eq (abs_of_neg (lt_of_not_ge h0))

lemma smallMask {S : Finset ℕ} {p : ℕ} (h : HalfAt S p) (hp : 3 ≤ p) :
    ((S.image fun n : ℕ => (n:ZMod p)).card:ℝ) / p ≤ 2/3 := by
  have hpo : 0 < p := by omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold HalfAt at h
  exact_mod_cast (show (S.image fun n : ℕ => (n:ZMod p)).card*3 ≤ 2*p by omega)

lemma cluster_of_cell (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ V : ℝ in atTop, ∀ (X : ℕ) (S : Finset ℕ), 0 < X →
      (∀ x ∈ S, x ≤ X) → (∀ p : ℕ, p.Prime → HalfAt S p) →
      threshold X ≤ (S.card:ℝ) → Cell c C (Real.log X) V S →
      Cluster (Real.log X) c (castSet S) := by
  obtain ⟨cψ,ψ,hcψ,hreal,hψ₀,hψ₁,hsupp⟩ := exists_positive_fourier_cutoff
  let K := max 500 (max (𝓕 ψ 0).re C)
  have hk : 500 ≤ K := le_max_left _ _
  have hw : (𝓕 ψ 0).re ≤ K := le_trans (le_max_left _ C) (le_max_right _ _)
  have hC : C ≤ K := le_trans (le_max_right (𝓕 ψ 0).re C) (le_max_right _ _)
  filter_upwards [auxiliary,cluster_dyadic publishedBonamiBound publishedQuadraticLargeSieve
    cψ c K 3 hcψ hc hk le_rfl ψ hreal hψ₀ hψ₁ hsupp hw,eventually_ge_atTop (0:ℝ)]
    with V ha hd hv X S hX hs hp hsize hcell
  obtain ⟨hlo,hhi,z,P,hz,hv',hP,hb,hpop,hbias⟩ := hcell
  obtain ⟨Q,hQ,hsm,hQl,hmid,hQu,hprod,hprod'⟩ := ha
  obtain ⟨ε,t,hε,hmean⟩ := orient hbias
  refine hd (Real.log X) hlo hhi z Q P hz hv' hQ hP hb (hpop.trans (by gcongr))
    hQl hmid hQu hprod hprod' ?_ (fun p => S.image fun n : ℕ => (n:ZMod p))
    (castSet S) ?_ ?_ ?_ ?_ ε t hε hmean
  · intro p h q hq
    have hlt : Real.log (p:ℝ) < Real.log (z:ℝ) := (hsm p h).trans_eq hv'.symm
    have h' : (p:ℝ) < z := (Real.log_lt_log_iff (by exact_mod_cast (hQ p h).1.pos)
      (by exact_mod_cast (show 0 < z by omega))).mp hlt
    exact (Nat.cast_lt.mp h').trans_le (hb q hq).1
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    rw [Real.exp_log (by positivity)]
    exact ⟨by positivity,by exact_mod_cast hs x hx⟩
  · rw [Real.exp_log (by positivity),castSet_card]
    exact hsize
  · intro p h
    exact smallMask (hp p (hQ p h).1) (le_trans (by decide) (hQ p h).2)
  · intro n hn p _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    simpa using mem_image_of_mem (fun n : ℕ => (n:ZMod p)) hx

end
end Inverse47

-- BandControl
/-!
Uniform control of the character and collision errors for all cutoffs with log at least the square root of log X.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter OAI.Ostmann

lemma scale_cost {X k : ℕ} {t : ℝ} (ht : 2 ≤ t) (hX : 0 < X)
    (hl : Real.log X ≤ t^2) (hk : (k:ℝ) ≤ Real.exp (t/3))
    (he : 5120*t^2 ≤ Real.exp ((1/3)*t)) :
    2 * cost X k / (cut t:ℝ) ≤ 1/16 := by
  have h0 : (0:ℝ) < cut t := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (cut_large ht))
  have hn := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  have h1 : (k:ℝ)+1 ≤ 2*Real.exp (t/3) := by linarith [Real.add_one_le_exp (t/3)]
  rw [div_le_iff₀ h0, cost]
  calc
    _ ≤ 2 * (20 * (2*Real.exp (t/3))^2 * t^2) := by gcongr
    _ = 1/32 * ((5120*t^2) * Real.exp (t/3)^2) := by ring
    _ ≤ 1/32 * (Real.exp ((1/3)*t) * Real.exp (t/3)^2) := by gcongr
    _ = 1/32 * Real.exp t := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ _ := by linarith [cut_lower (show 1 ≤ t by linarith)]

lemma scale_character {C t : ℝ} {X : ℕ} (hc : 0 < C) (ht : 2 ≤ t) (hX : 0 < X)
    (hl : Real.log X ≤ t^2) (he : (32*C)*t^6 ≤ Real.exp ((1/2)*t)) :
    C * (Real.log X)^3 / Real.sqrt (cut t) ≤ 1/16 := by
  have h0 : (0:ℝ) < cut t := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (cut_large ht))
  have hn := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr h0)]
  calc
    _ ≤ C*(t^2)^3 := by gcongr
    _ = 1/32 * (32*C*t^6) := by ring
    _ ≤ 1/32 * Real.exp ((1/2)*t) := by gcongr
    _ ≤ _ := by
      rw [show (1/2)*t = t/2 by ring]
      linarith [cut_sqrt (show 1 ≤ t by linarith)]

theorem eventualBands :
    ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (k b : ℕ),
      2 ≤ t → Real.sqrt (Real.log X) ≤ t → (k:ℝ) ≤ Real.exp (t/3) →
      cut t ≤ b → b ≤ X → 1/4 ≤ harmonic (primeBand (cut t) b) → Band X k (cut t) b := by
  obtain ⟨C,hC,h⟩ := harmonicCharacter
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp
    ((eventual_exp_wins 2 5120 (1/3) (by norm_num)).and
    (eventual_exp_wins 6 (32*C) (1/2) (by norm_num)))
  have hlim : Tendsto (fun X : ℕ => Real.sqrt (Real.log X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (eventually_ge_atTop t₀),eventually_gt_atTop (0:ℕ)] with X ht₀ hX
  intro t k b ht ht' hk hb hxb hm
  have h1 := h₀ t (ht₀.trans ht')
  have hl := (Real.sqrt_le_iff.mp ht').2
  have hc := scale_cost ht hX hl hk h1.1
  have he := scale_character hC ht hX hl h1.2
  have ha := cut_large ht
  have hlog : 1 ≤ Real.log (cut t) := by
    linarith [(cut_log (show 1 ≤ t by linarith)).1]
  refine ⟨ha,hb,hxb,fun χ hq => ?_⟩
  have hchar := h χ (cut t) b X ha hb hlog hxb hq
  linarith only [hchar,he,hc,hm]

end
end Inverse47

-- LongBand
/-!
The second stage uses a fixed number of marked points. A wider interval of primes supplies a power of log X after amplification.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter OAI.Ostmann

lemma longRange {L : ℝ} (hl : 10^12 ≤ L) :
    100000 ≤ Real.sqrt L ∧ Real.sqrt L ≤ L/100000 := by
  have h₁ : (100000:ℝ)^2 ≤ L := by linarith
  refine ⟨Real.le_sqrt_of_sq_le h₁,Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩⟩
  nlinarith

lemma longMass {L H : ℝ} (hM : MertensHarmonicEstimate H) (hl : 10^12 ≤ L)
    (hh : 4*(Real.log 200000+2*H) ≤ Real.log L) :
    Real.log L/4 ≤ harmonic (primeBand (cut (Real.sqrt L)) (cut (L/100000))) := by
  obtain ⟨hs,hb⟩ := longRange hl
  have he : 2 ≤ cut (Real.sqrt L) := (by decide : 2 ≤ 3).trans (cut_large (by linarith))
  apply le_trans _ (band_long hM he (cut_mono hb))
  have hp : 0 < L := by linarith
  have h1 : L/200000 ≤ Real.log (cut (L/100000)) := by
    linarith [(cut_log (show 1 ≤ L/100000 by linarith)).1]
  have hh1 := Real.log_le_log (by positivity : 0 < L/200000) h1
  rw [Real.log_div hp.ne' (by norm_num)] at hh1
  have he' : 1 < (cut (Real.sqrt L):ℝ) := by
    exact_mod_cast (show 1 < cut (Real.sqrt L) from he)
  have hh2 := Real.log_le_log (Real.log_pos he') (cut_log (show 1 ≤ Real.sqrt L by linarith)).2
  rw [Real.log_sqrt hp.le] at hh2
  linarith only [hh,hh1,hh2]

lemma longMean {L C : ℝ} (hM : MertensEstimate C) (hl : 10^12 ≤ L)
    (hc : 100000*(C+1) ≤ L) :
    (↑(4096:ℕ):ℝ) * weighted (primeBand (cut (Real.sqrt L)) (cut (L/100000))) ≤
      Real.log (cut (L/5))/2 := by
  have h1 := cut_log (show 1 ≤ L/100000 by linarith)
  have h2 := cut_log (show 1 ≤ L/5 by linarith)
  have h3 := band_upper hM (show 1 ≤ cut (L/100000) from
    (by decide : 1 ≤ 3).trans (cut_large (by linarith))) (cut (Real.sqrt L))
  push_cast
  linarith

lemma longExponential {L h : ℝ} (hl : 10^12 ≤ L) (hh : Real.log L/4 ≤ h) :
    L^101 ≤ Real.exp ((↑(4096:ℕ):ℝ)*(h/8)) := by
  have hp : 0 < L := by linarith
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
  push_cast
  linarith [Real.log_nonneg (show 1 ≤ L by linarith)]

lemma longGain {X a b : ℕ} (hx : 0 < X) (hl : 10^12 ≤ Real.log X)
    (hh : Real.log (Real.log X)/4 ≤ harmonic (primeBand a b)) :
    ¬ productGain a b 4096 * (threshold X/2) ≤ 12*Real.sqrt X := by
  have hp : 0 < Real.log X := by linarith
  have he : (Real.log X)^101/2 ≤ productGain a b 4096 :=
    div_le_div_of_nonneg_right (longExponential hl hh) (by norm_num)
  have hth : 0 ≤ threshold X/2 := by unfold threshold;positivity
  apply not_le.mpr
  calc
    _ < Real.log X/4 * Real.sqrt X :=
      mul_lt_mul_of_pos_right (by linarith only [hl]) (by positivity)
    _ = (Real.log X)^101/2 * (threshold X/2) := by
      unfold threshold
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right he hth

end
end Inverse47

-- First
/-!
The first sieve uses primes between X^(1/10) and X^(1/5) and tests up to X^(1/32) exceptional values.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

lemma shortMass {C L : ℝ} (hM : MertensEstimate C) (hL : 100 ≤ L)
    (hC : 100*(C+1) ≤ L) :
    1/4 ≤ harmonic (primeBand (cut (L/10)) (cut (L/5))) := by
  have ha := cut_log (show 1 ≤ L/10 by linarith)
  have hb := cut_log (show 1 ≤ L/5 by linarith)
  have hA : 1 ≤ cut (L/10) := le_trans (by decide : 1 ≤ 3) (cut_large (by linarith))
  have h := band_short hM hA (cut_mono (show L/10 ≤ L/5 by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < Real.log (cut (L/5)) by linarith)
  linarith

lemma few_growing : ∀ᶠ X : ℕ in atTop, (cut (Real.log X/32):ℝ) ≤ threshold X/2 := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventual_exp_wins 100 2 (1/2-1/32) (by norm_num)),
    eventual_log 1,eventually_gt_atTop (0:ℕ)] with X he hL hX
  let L := Real.log X
  have hl' : 0 < L := by unfold L;linarith
  rw [threshold, log_sqrt_exp hX, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp (L/32) * 2 * L^100 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cut_upper _) (by norm_num))
        (by positivity)
    _ ≤ Real.exp (L/32) * Real.exp ((1/2-1/32)*L) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp (L/2) := by rw [← Real.exp_add]; congr 1;ring

lemma shortGain {X : ℕ} (hX : 0 < X) (hl : 20000 ≤ Real.log X)
    (hm : 1/4 ≤ harmonic (primeBand (cut (Real.log X/10)) (cut (Real.log X/5)))) :
    12*Real.sqrt X < (cut (Real.log X/32):ℝ)*
      (harmonic (primeBand (cut (Real.log X/10)) (cut (Real.log X/5)))/4)*seedSize X := by
  let L := Real.log X
  have h0 : 20000 ≤ L := hl
  have h1 : 384 < Real.exp ((1/32+49/100-1/2)*L) := by
    linarith [Real.add_one_le_exp ((1/32+49/100-1/2)*L)]
  rw [log_sqrt_exp hX]
  calc
    _ < (1/32)*Real.exp ((1/32+49/100-1/2)*L)*Real.exp (L/2) := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      linarith
    _ = (Real.exp (L/32)/2)*((1/4)/4)*seedSize X := by
      change _ = _ * Real.exp (49/100 * L)
      rw [mul_assoc, ← Real.exp_add, show (1/32+49/100-1/2)*L+L/2 =
        L/32 + 49/100*L by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [cut_lower (show 1 ≤ L/32 by linarith)])
        (div_le_div_of_nonneg_right hm (by norm_num)) (by norm_num) (by positivity))
      (Real.exp_pos _).le

theorem stageOne : ∀ᶠ X : ℕ in atTop, FirstStage X := by
  obtain ⟨C,_,hM,_⟩ := primeEstimates
  filter_upwards [eventualBands,few_growing,eventual_log 20000,eventual_log (100*(C+1)),
    eventually_gt_atTop (0:ℕ)] with X h hsmall hL hC hX
  let L := Real.log X
  have hl : 20000 ≤ L := hL
  have hmass := shortMass hM (show 100 ≤ L by linarith) hC
  refine ⟨cut (L/10), cut (L/32), cut (L/5),roomCut hX (by linarith),?_,
    hsmall,shortGain hX hL hmass⟩
  apply h _ _ _ (by linarith) _ _ (cut_mono (by linarith)) (cut_top hX (by linarith)) hmass
  · apply Real.sqrt_le_iff.mpr
    change 0 ≤ L/10 ∧ L ≤ (L/10)^2
    exact ⟨by linarith only [hl], by nlinarith only [hl]⟩
  exact (cut_upper _).trans (Real.exp_le_exp.mpr (by linarith))

end
end Inverse47

-- Second
/-!
A fixed exception bound conditional only on a power-sized quadratic population of controlled height. The exponent of log in the inverse sieve assertion is 100.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter OAI.Ostmann

theorem stageTwo : ∀ᶠ X : ℕ in atTop, SecondStage X 4096 := by
  obtain ⟨C,H,hM,hH⟩ := primeEstimates
  have hlim : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventualBands, eventual_log (10^12),eventual_log (100000*(C+1)),
    hlim.eventually (eventually_ge_atTop (4*(Real.log 200000+2*H))),
    hlim.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with X h hL hC hD hlog hX
  let L := Real.log X
  have hl : 10^12 ≤ L := hL
  have hmass := longMass hH hl hD
  refine ⟨cut (Real.sqrt L),cut (L/100000),cut (L/5),roomCut hX (by linarith only [hL]),?_,
    longMean hM hl hC, longGain hX hL hmass⟩
  obtain ⟨hs,hb⟩ := longRange hl
  have hk : (↑(8*4096:ℕ):ℝ) ≤ Real.exp (Real.sqrt L/3) := by
    push_cast
    linarith only [hs,Real.add_one_le_exp (Real.sqrt L/3)]
  apply h _ _ _ (by linarith only [hs]) le_rfl hk (cut_mono hb)
    (cut_top hX (by linarith only [hl]))
  exact (div_le_div_of_nonneg_right hlog (by norm_num : (0:ℝ) ≤ 4)).trans hmass

/-- A single power-sized quadratic population forces fewer than 32768 exceptions.
This constant was chosen for elementary uniform estimates. -/
theorem eventualFew :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, x ≤ X) →
      (∀ p : ℕ, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
      ∀ (m : ℕ) (J D : ℤ), Seed S X m J D → (exceptions S m J D).card < 32768 := by
  filter_upwards [stageOne,stageTwo,eventually_ge_atTop (2:ℕ)] with X h1 h2 hx
  intro S hs hp hd m J D h
  exact fewExceptions (by decide : 0 < 4096) h1 h2 h (h.sample hx hs hp) hd

theorem finite_of_seed : SeedBound → FiniteAssertion :=
  via_stages (by decide : 0 < 4096) stageOne stageTwo

theorem via_seed (h : SeedBound) : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  via_finite (finite_of_seed h)

end
end Inverse47

-- LocalBias
/-!
A single interval carrying a positive proportion of biased primes suffices for the full inverse sieve assertion.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter OAI.Ostmann

def goodBand (S : Finset ℕ) (c T : ℝ) :=
  (logPrimeBand T).filter (Biased c S)

def biasMass (S : Finset ℕ) (c T : ℝ) :=
  ∑ p ∈ goodBand S c T, Real.log (p:ℝ) / p

def LocalBias : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ X) → (∀ p : ℕ, p.Prime → HalfAt S p) →
    threshold X ≤ (S.card:ℝ) → ∃ T : ℝ,
      (Real.log X) ^ (63/100:ℝ) ≤ T ∧ T ≤ (Real.log X) ^ (66/100:ℝ) ∧
      d*T ≤ biasMass S c T

lemma cell_scales :
    ∀ᶠ L : ℝ in atTop, ∀ T V : ℝ,
      L ^ (63/100:ℝ) ≤ T → T ≤ L ^ (66/100:ℝ) →
      T/2 ≤ V → V ≤ 2*T → V ^ (3/2:ℝ) ≤ L ∧ L ≤ V ^ (8/5:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3-66/100)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<63/100-5/8)).eventually_ge_atTop 2]
    with L hl hlo hhi T V ht ht' hv hv'
  have hp : 0 < L := by linarith
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hlo hhi
  have ht₀ := (Real.rpow_nonneg hp.le _).trans ht
  have hv₀ : 0 ≤ V := (by positivity : 0 ≤ T/2).trans hv
  constructor
  · calc
      _ ≤ (L ^ (2/3:ℝ)) ^ (3/2:ℝ) := Real.rpow_le_rpow hv₀ (by linarith) (by norm_num)
      _ = L := by rw [←Real.rpow_mul hp.le]; norm_num
  · calc
      _ = (L ^ (5/8:ℝ)) ^ (8/5:ℝ) := by rw [←Real.rpow_mul hp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)

lemma cell_from_mass {S : Finset ℕ} {L T c d : ℝ} (hd : 0 < d) (ht : 2 ≤ T)
    (hscale : ∀ V : ℝ, T/2 ≤ V → V ≤ 2*T → V ^ (3/2:ℝ) ≤ L ∧ L ≤ V ^ (8/5:ℝ))
    (hm : d*T ≤ biasMass S c T) :
    ∃ V : ℝ, T/2 ≤ V ∧ Cell c ((4+4/Real.log 2)/d) L V S := by
  have sub : goodBand S c T ⊆ logPrimeBand T := filter_subset ..
  obtain ⟨z,P,hz,hsub,hne,hblock,hpop⟩ :=
    exists_populated_prime_block (goodBand S c T) ⌊Real.exp (2*T)⌋₊ T d
      (by linarith) hd (fun _ hp => (logPrimeBand_mem (sub hp)).1)
      (fun _ hp => Nat.le_of_mem_primesLE (mem_sdiff.mp (sub hp)).1)
      (Nat.floor_le (Real.exp_pos _).le) hm
  obtain ⟨hlo,hhi⟩ := primeBlock_log_bounds P z T hz hne (hsub.trans sub) hblock
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hzl : T/2 ≤ Real.log z := by linarith
  obtain ⟨ha,hb⟩ := hscale _ hzl hhi
  refine ⟨_,hzl,ha,hb,z,P,hz,rfl,?_,hblock,hpop,fun p hp => (mem_filter.mp (hsub hp)).2⟩
  intro p hp
  have hh := logPrimeBand_mem (sub (hsub hp))
  refine ⟨hh.1,hh.1.odd_of_ne_two ?_⟩
  rintro rfl
  have hg := hh.2.1
  norm_num only [Nat.cast_ofNat] at hg
  linarith only [ht,hg,hlog]

theorem seed_of_bias (b : LocalBias) : SeedBound := by
  obtain ⟨c,d,hc,hd,h⟩ := b
  obtain ⟨V₀,hV⟩ := eventually_atTop.mp (cluster_of_cell c ((4+4/Real.log 2)/d) hc)
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,clusterSeed c hc,hTop.eventually cell_scales,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<63/100) |>.comp hTop).eventually_ge_atTop (max 2 (2*V₀)),
      eventually_gt_atTop (0:ℕ)]
    with X hx hs hsc hlarge hX S hS hp hsize
  obtain ⟨T,ht,ht',hm⟩ := hx S hS hp hsize
  have hm' : max 2 (2*V₀) ≤ T := le_trans hlarge ht
  obtain ⟨V,hv,hcell⟩ := cell_from_mass hd ((le_max_left _ _).trans hm')
    (fun V => hsc T V ht ht') hm
  exact hs S hsize (hV V (by linarith [le_max_right (2:ℝ) (2*V₀)]) X S hX
    (fun x hx => (hS x hx).2) hp hsize hcell)

theorem via_bias (b : LocalBias) : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  via_seed (seed_of_bias b)

end
end Inverse47

-- DetectMean
/-!
Transfer between the character test on the empirical distribution and on the padded half-size residue set.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {S : Finset ℕ}

def maskMean (A : Finset (ZMod p)) (j : ZMod p) :=
  ∑ x ∈ A, (A.card:ℂ)⁻¹ * quad p (x-j)

def obsMean (S : Finset ℕ) (A : Finset (ZMod p)) (j : ZMod p) :=
  ∑ x ∈ A, (empirical S p x:ℂ) * quad p (x-j)

lemma detect_scale (hp : 3 ≤ p) (hc : A.card = (p+1)/2) (j : ZMod p) :
    detect A j = (ratio A:ℂ)*maskMean A j := by
  have ht (x : ZMod p) : test A x * quad p (x-j) =
      (if x ∈ A then (1 + (ratio A:ℂ)) * quad p (x-j) else 0) -
        (ratio A:ℂ)*quad p (x-j) := by
    unfold test;split <;> ring
  have hz : ∑ x, quad p (x-j) = 0 :=
    (Equiv.sum_comp (Equiv.subRight j) (quad p)).trans
      (MulChar.sum_eq_zero_of_ne_one (complexJacobiCharacter_ne_one (by omega)))
  unfold detect maskMean
  simp_rw [ht]
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,←mul_sum,←mul_sum,hz,mul_zero,sub_zero,
    ←mul_sum,←mul_assoc,←mul_assoc]
  have h : ((p:ℂ)-A.card)*ratio A = A.card := by
    exact_mod_cast ratio_id (show A.card < p by omega)
  have ha : (A.card:ℂ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1; field_simp;linear_combination -h

lemma obsMean_sum (ha : classesAt S p ⊆ A) (j : ZMod p) :
    obsMean S A j =
      (S.card:ℂ)⁻¹ * ∑ n ∈ S, (jacobiSym ((n:ℤ) - j.val) p : ℂ) := by
  have hf : ∀ n ∈ S, (n:ZMod p) ∈ A := fun _ hn => ha (mem_image_of_mem _ hn)
  unfold obsMean
  rw [←sum_fiberwise_of_maps_to hf (fun n : ℕ => (jacobiSym ((n:ℤ)-j.val) p:ℂ)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold empirical fiberMass
  rw [Complex.ofReal_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [←quad_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,(mem_filter.mp hn).2]
  simp [weightOn]

lemma obsMean_bound {c : ℝ} (hS : S.Nonempty) (ha : classesAt S p ⊆ A)
    (h : ¬ Biased c S p) (j : ZMod p) : ‖obsMean S A j‖ ≤ c := by
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
  rw [obsMean_sum ha,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hn]
  have hx : |∑ n ∈ S, (jacobiSym ((n:ℤ)-j.val) p:ℝ)| < S.card*c :=
    lt_of_not_ge (fun he => h ⟨j.val,he⟩)
  rw [←Real.norm_eq_abs,←Complex.norm_real] at hx
  simpa only [Complex.ofReal_sum,Complex.ofReal_intCast] using hx.le

end
end Inverse47

-- DetectVariance
/-!
A large discrepancy from the mask mean pays for itself in the larger sieve.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def extra (S : Finset ℕ) (p : ℕ) :=
  (((p+1)/2:ℕ):ℝ)*collisions S p - 1

variable {p : ℕ} {A : Finset (ZMod p)} {S : Finset ℕ}

lemma extra_identity (hp : 0 < p) (hS : S.Nonempty) (ha : classesAt S p ⊆ A)
    (hc : A.card = (p+1)/2) :
    (A.card:ℝ) * (∑ x ∈ A, ((A.card:ℝ)⁻¹-empirical S p x)^2) = extra S p := by
  have hh : (A.card:ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,←mul_sum,nsmul_eq_mul,
    empirical_total hS _ ha,empirical_energy hp A ha]
  rw [extra,←hc]
  field_simp
  ring

lemma extra_nn (hp : 0 < p) (hS : S.Nonempty) (ha : classesAt S p ⊆ A)
    (hc : A.card = (p+1)/2) : 0 ≤ extra S p := by
  rw [extra,←hc,sub_nonneg]
  exact collisions_lower hS hp A ha

variable [Fact p.Prime]

lemma mean_close (hS : S.Nonempty) (ha : classesAt S p ⊆ A) (hc : A.card = (p+1)/2)
    (j : ZMod p) :
    ‖maskMean A j - obsMean S A j‖^2 ≤ extra S p := by
  have he : ‖maskMean A j - obsMean S A j‖ ≤
      ∑ x ∈ A, |(A.card:ℝ)⁻¹-empirical S p x| := by
    rw [maskMean,obsMean,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [←sub_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_mulChar_le_one _ _)).trans_eq ?_
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ((sq_sum_le_card_mul_sum_sq ..).trans_eq ?_)
  simp only [sq_abs]
  exact extra_identity (NeZero.pos p) hS ha hc

lemma quiet_of_small {c : ℝ} (hp : 3 ≤ p) (hS : S.Nonempty) (ha : classesAt S p ⊆ A)
    (hc : A.card = (p+1)/2) (h : ¬ Biased c S p) (hs : extra S p ≤ c^2) (h₀ : 0 ≤ c) :
    Quiet A (4*c) := by
  intro j
  have hd : ‖maskMean A j - obsMean S A j‖ ≤ c :=
    le_of_sq_le_sq ((mean_close hS ha hc j).trans hs) h₀
  have hm : ‖maskMean A j‖ ≤ c+c := by
    simpa only [sub_add_cancel] using (norm_add_le _ _).trans
      (add_le_add hd (obsMean_bound hS ha h j))
  obtain ⟨hr,hr',_⟩ := ratio_control hp hc
  rw [detect_scale hp hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  refine (mul_le_mul hr' hm (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

end
end Inverse47

-- ExtraCost
/-!
Pointwise and summed excess in the larger sieve. We drop a short initial segment of primes to pay for the difference between p/2 and (p+1)/2.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def extraCost (S P : Finset ℕ) := ∑ p ∈ P, Real.log (p:ℝ)/p*extra S p

variable {p X : ℕ} {P S : Finset ℕ} {A : MasksFamily} {L : ℝ}

lemma extra_prime (h : Masks S A) (hS : S.Nonempty) (hp : p.Prime) :
    0 ≤ extra S p := extra_nn hp.pos hS (h p hp).1 (h p hp).2

lemma extra_le (h : Masks S A) (hS : S.Nonempty) (hp : p.Prime)
    (hl : 2 ≤ L) (hb : L ≤ (p:ℝ)) :
    (2-2/L+extra S p) ≤ (p:ℝ)*collisions S p := by
  have hh : (((p+1)/2:ℕ):ℝ)*2 ≤ p+1 := by
    exact_mod_cast (show ((p+1)/2)*2 ≤ p+1 by omega)
  have h₀ : 0 ≤ 2-2/L := by field_simp;linarith
  have hr : 1 ≤ 2-2/L := by field_simp;linarith
  have hu : (2-2/L)*(((p+1)/2:ℕ):ℝ) ≤ p := by
    have he : (2-2/L)*((p:ℝ)+1) ≤ 2*p := by field_simp;linarith
    nlinarith only [he,mul_le_mul_of_nonneg_left hh h₀]
  calc
    _ ≤ (2-2/L)*(1+extra S p) := by
      nlinarith only [mul_le_mul_of_nonneg_right hr (extra_prime h hS hp)]
    _ = (2-2/L)*(((p+1)/2:ℕ):ℝ)*collisions S p := by unfold extra; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (collisions_nonneg ..)

lemma full_extra_cost (h : Masks S A) (hS : S.Nonempty) (hX : 1 ≤ X) (hs : ∀ n ∈ S, n ≤ X)
    (hl : 2 ≤ L) (hP : ∀ p ∈ P, p.Prime ∧ L ≤ (p:ℝ)) :
    (2-2/L)*weighted P + extraCost S P ≤
      Real.log (X:ℝ) + (1:ℝ)/S.card * ∑ p ∈ P, Real.log (p:ℝ) := by
  refine le_trans ?_ (collisionsBound hX (fun p hp => (hP p hp).1) hS hs)
  rw [weighted,extraCost,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',hb⟩ := hP p hp
  have hg : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  rw [mul_comm (2-2/L),←mul_add]
  refine (mul_le_mul_of_nonneg_left (extra_le h hS hp' hl hb) (by positivity)).trans_eq ?_
  rw [←mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hp'.ne_zero)]

lemma extra_mono {Q : Finset ℕ} (h : Masks S A) (hS : S.Nonempty)
    (hQ : Q ⊆ P) (hp : ∀ p ∈ P, p.Prime) :
    extraCost S Q ≤ extraCost S P := by
  refine sum_le_sum_of_subset_of_nonneg hQ fun p ht _ => ?_
  have hh := hp p ht
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hh.pos)) (by positivity))
    (extra_prime h hS hh)

end
end Inverse47

-- ExtraBand
/-!
The total log-weighted excess over the prime range from (log X)² to √X/(log X)^101 is at most 250 log log X.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def depthBound (L : ℝ) := L/2 - 101*Real.log L
def innerPrimes (L : ℝ) := primeBand (cut (2*Real.log L)) (cut (depthBound L))

variable {X : ℕ} {L C : ℝ}

lemma depth_count (hl : 2 ≤ L) (hu : 2 ≤ depthBound L) :
    ∑ p ∈ innerPrimes L, Real.log (p:ℝ) ≤ Real.exp (L/2) / L^100 := by
  have h₀ : 0 < L := by linarith
  let Z := cut (depthBound L)
  have hc : #(innerPrimes L) ≤ Z := by
    rw [←show #(Icc 1 Z) = Z by rw [Nat.card_Icc];omega]
    apply card_le_card
    intro p hp
    obtain ⟨_,h₁,h₂⟩ := primeBand_mem.mp hp
    exact mem_Icc.mpr ⟨h₂.pos,h₁⟩
  calc
    _ ≤ ∑ _ ∈ innerPrimes L, L := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,h₁,h₂⟩ := primeBand_mem.mp hp
      refine (Real.log_le_log (by exact_mod_cast h₂.pos) (Nat.cast_le.mpr h₁)).trans
        ((cut_log (one_le_two.trans hu)).2.trans ?_)
      unfold depthBound
      linarith [Real.log_nonneg (one_le_two.trans hl)]
    _ = (#(innerPrimes L):ℝ)*L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ Real.exp (depthBound L)*L :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (cut_upper _)) h₀.le
    _ = _ := by
      unfold depthBound
      rw [Real.exp_sub,show 101*Real.log L = (101:ℕ)*Real.log L by norm_num,
        Real.exp_nat_mul,Real.exp_log h₀,pow_succ]
      field_simp

lemma depth_lower (hm : MertensEstimate C) (hl : 1 ≤ Real.log L) (hu : 2*Real.log L ≤ depthBound L)
    (hc : 2*C ≤ Real.log L) :
    L/2 - 105*Real.log L ≤ weighted (innerPrimes L) := by
  have h₂ : 1 ≤ 2*Real.log L := by linarith
  have h := band_weighted hm (floor_exp_log_bounds _ h₂).1 (cut_mono hu)
  refine le_trans ?_ h
  change _ ≤ Real.log (cut (depthBound L)) - Real.log (cut (2*Real.log L)) - 2*C
  have hre := (cut_log (h₂.trans hu)).1
  unfold depthBound at hre
  unfold depthBound
  linarith only [(cut_log h₂).2,hre,hc,hl]

lemma depth_bottom (hl : 2 ≤ L) (ht : 1 ≤ Real.log L) :
    L ≤ (cut (2*Real.log L):ℝ) := by
  have hp : 0 < L := by linarith
  have hg := cut_lower (show 1 ≤ 2*Real.log L by linarith)
  rw [two_mul,Real.exp_add,Real.exp_log hp] at hg
  rw [two_mul]
  nlinarith

end
end Inverse47

-- ExtraBudget
/-!
Only O(log log X) excess is available, uniformly in the admissible set and in all choices of padded masks.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter OAI.Ostmann

structure Sieved (X : ℕ) (S : Finset ℕ) (A : MasksFamily) : Prop where
  inside : ∀ x ∈ S, 1 ≤ x ∧ x ≤ X
  mass : threshold X ≤ (S.card:ℝ)
  restrictions : ∀ p, p.Prime → HalfAt S p
  masks : Masks S A
  nonempty : S.Nonempty

lemma sieved_of_size {X : ℕ} {S : Finset ℕ} (hs : ∀ x ∈ S, 1 ≤ x ∧ x ≤ X)
    (hp : ∀ p, p.Prime → HalfAt S p) (hn : 0 < S.card) :
    threshold X ≤ (S.card:ℝ) → ∃ A, Sieved X S A := by
  intro hm
  refine ⟨(masks_exist hp).choose,hs,hm,hp,(masks_exist hp).choose_spec,card_pos.mp ?_⟩
  exact hn

lemma exp_log_wins (C r : ℝ) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L ≤ L^r := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventual_exp_wins 1 C r hr)] with L hl hc
  rw [Real.rpow_def_of_pos hl,mul_comm (Real.log L)]
  simpa using hc

lemma depth_grows :
    ∀ᶠ L : ℝ in atTop, 2*Real.log L ≤ depthBound L ∧ L/4 ≤ depthBound L := by
  filter_upwards [exp_log_wins 500 1 (by norm_num),eventually_ge_atTop (2:ℝ)] with L hh hl
  rw [Real.rpow_one] at hh
  unfold depthBound
  constructor <;> linarith

lemma extra_budget :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Sieved X S A →
      extraCost S (innerPrimes (Real.log X)) ≤ 250*Real.log (Real.log X) := by
  obtain ⟨C,_,hm,_⟩ := primeEstimates
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := Real.tendsto_log_atTop.comp hTop
  filter_upwards [eventually_gt_atTop (1:ℕ),eventual_log 2,hTop.eventually depth_grows,
    h₂.eventually_ge_atTop 1,h₂.eventually_ge_atTop (2*C)] with X hX hl hu ht hc S A h
  let L := Real.log X
  change 2*Real.log L ≤ depthBound L ∧ _ at hu
  change 1 ≤ Real.log L at ht
  change 2*C ≤ Real.log L at hc
  have hb (p) (hp : p ∈ innerPrimes L) : p.Prime ∧ L ≤ (p:ℝ) :=
    ⟨(primeBand_mem.mp hp).2.2,(depth_bottom hl ht).trans (Nat.cast_le.mpr (primeBand_mem.mp hp).1)⟩
  have hcost := full_extra_cost h.masks h.nonempty hX.le (fun n hn => (h.inside n hn).2) hl hb
  have hct : (1:ℝ)/S.card * (∑ p ∈ innerPrimes L, Real.log (p:ℝ)) ≤ 1 := by
    rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast h.nonempty.card_pos),mul_one]
    refine (depth_count hl (show 2 ≤ depthBound L by linarith [hu.1])).trans ?_
    have hx := h.mass
    rwa [threshold,log_sqrt_exp (by omega)] at hx
  have hn : 0 ≤ 2-2/L := by
    have : 2 ≤ L := hl
    field_simp;linarith
  have he : (2-2/L)*(L/2 - 105*Real.log L) = L-1-210*Real.log L + (2/L)*(105*Real.log L) := by
    have h₀ : L ≠ 0 := ne_of_gt (show 0 < L from lt_of_lt_of_le (by norm_num) hl)
    field_simp;ring
  have hd := mul_le_mul_of_nonneg_left (depth_lower hm ht hu.1 hc) hn
  rw [he] at hd
  have hn' : 0 ≤ (2/L)*(105*Real.log L) := by have : 2 ≤ L := hl; positivity
  change _ ≤ L + _ at hcost
  change _ ≤ 250*Real.log L
  linarith only [hcost,hct,hd,ht,hn']

end
end Inverse47

-- MiddleBands
/-!
Locate a range of spectator primes far above all frequencies and below the bulk prime scales.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def InRange (L T : ℝ) := L^(63/100:ℝ) ≤ T ∧ T ≤ L^(66/100:ℝ)

lemma middle_contained :
    ∀ᶠ L : ℝ in atTop, ∀ T, InRange L T → logPrimeBand T ⊆ innerPrimes L := by
  filter_upwards [depth_grows,exp_log_wins 2 (63/100) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-66/100)).eventually_ge_atTop 8,
    eventually_gt_atTop (2:ℝ)] with L hu hh hx hl T hT
  have h₀ : 0 < L := by linarith
  rw [Real.rpow_sub h₀,Real.rpow_one,le_div_iff₀ (by positivity)] at hx
  have hd : 2*T ≤ depthBound L := by linarith [hu.2,hT.2]
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  have hb : cut T < p :=
    lt_of_not_ge (fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,h₄⟩))
  exact primeBand_mem.mpr ⟨(cut_mono (hh.trans hT.1)).trans hb.le,h₃.trans (cut_mono hd),h₄⟩

lemma middle_budget (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Sieved X S A →
      ∀ T, InRange (Real.log X) T → extraCost S (logPrimeBand T) ≤ c*T := by
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [extra_budget,hTop.eventually middle_contained,
    hTop.eventually (exp_log_wins (250/c) (63/100) (by norm_num))] with X hb hm hw S A h T ht
  refine (extra_mono h.masks h.nonempty (hm T ht) (fun _ hp => (primeBand_mem.mp hp).2.2)).trans
    ((hb h).trans ?_)
  have hn := hw.trans ht.1
  rwa [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm T] at hn

lemma middle_large (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ T, InRange L T → B ≤ T := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 63/100)).eventually_ge_atTop B]
    with L h T ht
  exact h.trans ht.1

lemma middle_prime {T p₀ : ℝ} {p : ℕ} (hp : p ∈ logPrimeBand T) (ht : p₀ ≤ T) :
    p₀ ≤ (p:ℝ) := by
  obtain ⟨h,h₁,_⟩ := logPrimeBand_mem hp
  have hh := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ) by exact_mod_cast h.pos)
  linarith

end
end Inverse47

-- QuietBand
/-!
Every middle log band has reciprocal mass at least one quarter in quiet primes unless one of the bands already gives the required bias.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def untested (S : Finset ℕ) (c T : ℝ) :=
  (logPrimeBand T).filter (fun p => ¬Biased c S p ∧ extra S p ≤ c^2)

variable {X : ℕ} {S : Finset ℕ} {A : MasksFamily} {c T : ℝ}

lemma cost_cover (h : Sieved X S A) (hc : 0 < c) :
    weighted (logPrimeBand T) ≤
      weighted (untested S c T) + biasMass S c T + (c^2)⁻¹ * extraCost S (logPrimeBand T) := by
  unfold weighted untested biasMass goodBand extraCost
  rw [sum_filter,sum_filter,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' := (logPrimeBand_mem hp).1
  have hx := extra_prime h.masks h.nonempty hp'
  have hw : 0 ≤ Real.log (p:ℝ)/p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp'.pos)) (by positivity)
  have hy := mul_nonneg (inv_nonneg.mpr (sq_nonneg c)) (mul_nonneg hw hx)
  by_cases hb : Biased c S p
  · simpa only [hb,not_true_eq_false,false_and,ite_false,ite_true,zero_add] using
      (le_add_of_nonneg_right (a:=Real.log (p:ℝ)/p) hy)
  · simp only [hb,not_false_eq_true,true_and,ite_false,add_zero]
    split
    · exact le_add_of_nonneg_right hy
    · next hh =>
      rw [zero_add,le_inv_mul_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) hw

lemma quiet_mass (h : Sieved X S A) (hc : 0 < c) (ht : 1 ≤ T)
    (hw : 3*T/4 ≤ weighted (logPrimeBand T))
    (hb : biasMass S c T ≤ T/8)
    (he : extraCost S (logPrimeBand T) ≤ c^2/8*T) :
    1/4 ≤ harmonic (untested S c T) := by
  have hcost := cost_cover (T:=T) h hc
  have hs : (c^2)⁻¹ * extraCost S (logPrimeBand T) ≤ T/8 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hu : weighted (untested S c T) ≤ (2*T)*harmonic (untested S c T) := by
    rw [weighted,harmonic,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (logPrimeBand_mem (mem_filter.mp hp).1).2.2
      (by positivity)
  apply le_of_mul_le_mul_left (a:=2*T) _ (by positivity)
  linarith

structure Calm (A : MasksFamily) (c : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  odd_size : 3 ≤ p
  fine : 8/(p:ℝ) ≤ c
  quiet : ∀ [Fact p.Prime], Quiet (A p) c

def LeanBand (S : Finset ℕ) (c L : ℝ) :=
  ∀ T, InRange L T → biasMass S c T ≤ T/8

theorem quiet_band (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Sieved X S A →
      LeanBand S c (Real.log X) → ∀ T, InRange (Real.log X) T →
      1/4 ≤ harmonic (untested S c T) ∧ ∀ p ∈ untested S c T, Calm A (4*c) p := by
  obtain ⟨C,_,hm,_⟩ := primeEstimates
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hTop.eventually (middle_large 3),hTop.eventually (middle_large (8/(4*c))),
    hTop.eventually (middle_large (4*Real.log 2+8*C)),
    middle_budget (c^2/8) (by positivity)] with X ht hh hu he S A h hb T hr
  have ht' := ht T hr
  have h₁ : 1 ≤ T := by linarith
  constructor
  · apply quiet_mass h hc h₁ _ (hb T hr) (he h T hr)
    unfold weighted
    linarith only [hu T hr,(logPrimeBand_weight_bounds T C h₁ hm).1]
  intro p hp
  obtain ⟨hr',hn,hx⟩ := mem_filter.mp hp
  have hp' := (logPrimeBand_mem hr').1
  have hlo : 3 ≤ p := by exact_mod_cast middle_prime hr' ht'
  refine ⟨hp',hlo,?_,?_⟩
  · have hb' := middle_prime hr' (hh T hr)
    rw [div_le_iff₀ (by positivity),mul_comm] at hb'
    rwa [div_le_iff₀ (by exact_mod_cast hp'.pos)]
  · intro _
    exact quiet_of_small hlo h.nonempty (h.masks p hp').1 (h.masks p hp').2 hn hx hc.le

end
end Inverse47

-- BandPacking
/-!
Pack disjoint prime bands into labelled groups with enough reciprocal mass for independent sampling.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def slotCount (k : ℕ) (L : ℝ) := ⌊Real.log L/(100*(k:ℝ))⌋₊
def groupSlots (k : ℕ) (L : ℝ) (i : Fin k) :=
  Ico (i.val*slotCount k L) ((i.val+1)*slotCount k L)
def slotSize (L : ℝ) (j : ℕ) := L^(63/100:ℝ)*2^j

variable {k : ℕ} {L : ℝ}

lemma slot_count (hk : 0 < k) (hl : 200*k ≤ Real.log L) :
    Real.log L/(200*k) ≤ (slotCount k L:ℝ) := by
  have hn : 0 < (k:ℝ) := by positivity
  have hd : 2 ≤ Real.log L/(100*(k:ℝ)) := by
    rw [le_div_iff₀ (by positivity)];linarith
  have ht : Real.log L/(200*k) = Real.log L/(100*k)/2 := by ring
  unfold slotCount
  rw [ht]
  linarith [Nat.lt_floor_add_one (Real.log L/(100*(k:ℝ)))]

lemma slot_disjoint {i i' : Fin k} (h : i < i') (L : ℝ) :
    Disjoint (groupSlots k L i) (groupSlots k L i') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact (mem_Ico.mp hj).2.not_ge
    ((Nat.mul_le_mul_right _ (show i.val+1 ≤ i'.val from h)).trans (mem_Ico.mp hj').1)

lemma slot_growth {j j' : ℕ} (hl : 1 ≤ L) (h : j < j') :
    2*slotSize L j ≤ slotSize L j' := by
  have hd : 0 < L := by linarith
  unfold slotSize
  rw [mul_left_comm,←pow_succ']
  gcongr <;> first | norm_num; exact h | norm_num

lemma slot_in_range (hl : 1 ≤ L) (i : Fin k) {j : ℕ} (hj : j ∈ groupSlots k L i) :
    InRange L (slotSize L j) ∧ 2*slotSize L j ≤ L^(66/100:ℝ) := by
  have hd : 0 < L := by linarith
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have h₁ : j+1 ≤ k*slotCount k L :=
    Nat.le_trans (mem_Ico.mp hj).2 (Nat.mul_le_mul_right _ i.isLt)
  have hf := Nat.floor_le (div_nonneg (Real.log_nonneg hl) (by positivity : (0:ℝ) ≤ 100*k))
  change (slotCount k L:ℝ) ≤ _ at hf
  rw [le_div_iff₀ (by positivity)] at hf
  have h₂ : (j:ℝ)+1 ≤ k*(slotCount k L:ℝ) := by exact_mod_cast h₁
  have h₃ : (↑(j+1):ℝ)*Real.log 2 ≤ Real.log L*(66/100 - 63/100) := by
    push_cast
    linarith only [Real.log_nonneg hl,hf,h₂,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : 0 ≤ (j:ℝ)+1)]
  have h₄ : 2*slotSize L j ≤ L^(66/100:ℝ) := by
    unfold slotSize
    rw [mul_left_comm,←pow_succ',Real.rpow_def_of_pos hd,Real.rpow_def_of_pos hd,
      ←Real.exp_log (by norm_num : (0:ℝ) < 2),←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    linarith
  refine ⟨⟨?_,le_trans ?_ h₄⟩,h₄⟩
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · unfold slotSize
    exact le_mul_of_one_le_left (by positivity) one_le_two

end
end Inverse47

-- CalmGroups
/-!
A version of the inverse sieve with explicit disjoint groups of spectator primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def groupSet (k : ℕ) (L : ℝ) (S : Finset ℕ) (c : ℝ) (i : Fin k) :=
  (groupSlots k L i).biUnion fun j => untested S c (slotSize L j)

structure Supply (k : ℕ) (L : ℝ) (A : MasksFamily) (c : ℝ) (P : Fin k → Finset ℕ) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (P i) (P j))
  large : ∀ i, Real.log L/(800*k) ≤ harmonic (P i)
  ok : ∀ i, ∀ p ∈ P i, Calm A c p ∧ L^(63/100:ℝ) < Real.log p ∧ Real.log p ≤ L^(66/100:ℝ)

variable {k : ℕ} {L c : ℝ} {S : Finset ℕ}

lemma slot_unique (hl : 1 ≤ L) {j j' p : ℕ} (h : p ∈ untested S c (slotSize L j))
    (h' : p ∈ untested S c (slotSize L j')) : j = j' := by
  obtain ⟨_,ha,hb⟩ := logPrimeBand_mem (mem_filter.mp h).1
  obtain ⟨_,ha',hb'⟩ := logPrimeBand_mem (mem_filter.mp h').1
  rcases lt_trichotomy j j' with hlt|he|hgt
  · exact (ha'.not_ge (hb.trans (slot_growth hl hlt))).elim
  · exact he
  · exact (ha.not_ge (hb'.trans (slot_growth hl hgt))).elim

lemma groupSet_disjoint (hl : 1 ≤ L) (S : Finset ℕ) (c : ℝ) :
    Pairwise (fun i j => Disjoint (groupSet k L S c i) (groupSet k L S c j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨s,hs,hps⟩ := mem_biUnion.mp hp
  obtain ⟨t,ht,hpt⟩ := mem_biUnion.mp hq
  have hst := slot_unique hl hps hpt
  subst t
  rcases lt_or_gt_of_ne hij with h|h
  · exact disjoint_left.mp (slot_disjoint h L) hs ht
  · exact disjoint_left.mp (slot_disjoint h L) ht hs

lemma groupSet_mass (hl : 1 ≤ L) (hk : 0 < k) (hu : 200*k ≤ Real.log L)
    (hb : ∀ T, InRange L T → 1/4 ≤ harmonic (untested S c T)) (i : Fin k) :
    Real.log L/(800*k) ≤ harmonic (groupSet k L S c i) := by
  have hd : Set.PairwiseDisjoint (↑(groupSlots k L i) : Set ℕ)
      (fun j => untested S c (slotSize L j)) := by
    intro j _ t _ hj
    exact disjoint_left.mpr fun _ hs ht => hj (slot_unique hl hs ht)
  rw [harmonic,groupSet,sum_biUnion hd]
  refine le_trans ?_ (sum_le_sum (s:=groupSlots k L i)
    (fun j hj => hb (slotSize L j) (slot_in_range hl i hj).1))
  have hm : #(groupSlots k L i) = slotCount k L := by
    rw [groupSlots,Nat.card_Ico,add_mul,one_mul];omega
  rw [sum_const,nsmul_eq_mul,hm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (slot_count hk hu)
    (by norm_num : (0:ℝ) ≤ 1/4))
  ring

theorem supply (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ {S : Finset ℕ} {A : MasksFamily}, Sieved X S A →
      LeanBand S c (Real.log X) → Supply k (Real.log X) A (4*c) (groupSet k (Real.log X) S c) := by
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [quiet_band c hc,eventual_log 1,
    (Real.tendsto_log_atTop.comp hTop).eventually_ge_atTop (200*k)] with X h hl hu S A hx hb
  refine ⟨groupSet_disjoint hl S c,groupSet_mass hl hk hu
    (fun T hh => (h hx hb T hh).1),?_⟩
  intro i p hp
  obtain ⟨j,hj,ht⟩ := mem_biUnion.mp hp
  obtain ⟨hr,hs⟩ := slot_in_range hl i hj
  obtain ⟨_,hlo,hhi⟩ := logPrimeBand_mem (mem_filter.mp ht).1
  exact ⟨(h hx hb _ hr).2 p ht,hr.1.trans_lt hlo,hhi.trans hs⟩

end
end Inverse47

-- GeomInterval
/-!
Interval Fourier coefficients on a cyclic group. Summing the complete frequency range will avoid any smoothing error in the progression estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

def intervalChar (a : ZMod q) (N : ℕ) (z : ZMod q) :=
  ∑ n ∈ range N, ZMod.stdAddChar (z*(a+(n:ZMod q)))

lemma interval_neg (a : ZMod q) (N : ℕ) (z : ZMod q) :
    intervalChar a N (-z) = conj (intervalChar a N z) := by
  simp only [intervalChar,map_sum,neg_mul,stdAddChar_conj]

lemma sine_lower (x : ℝ) (hx : 0 ≤ x) (hx' : 2*x ≤ 1) :
    2*x ≤ Real.sin (Real.pi*x) := by
  simpa only [show Real.pi / 2 * (2*x) = Real.pi*x by ring] using
    Real.le_sin_mul (by positivity : 0 ≤ 2*x) hx'

lemma interval_exp (a : ZMod q) (N k : ℕ) :
    intervalChar a N k =
    ∑ n ∈ range N, sieveHalfPhase (2*((a.val:ℝ)+(n:ℝ))*((k:ℝ)/q)) := by
  refine sum_congr rfl fun n _ => ?_
  have he := sieveAdditivePhase_eq_half q k a.val n
  rw [sieveAdditivePhase_eq_stdAddChar] at he
  push_cast at he
  simpa only [ZMod.natCast_zmod_val] using he

lemma interval_geom (a : ZMod q) (N k : ℕ) (hk : 0 < k) (hk' : 2*k ≤ q) :
    ‖intervalChar a N k‖ ≤ (q:ℝ) / k := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < (k:ℝ)/q := by positivity
  have hw : 2*((k:ℝ)/q) ≤ 1 := by
    rw [←mul_div_assoc,div_le_one hq]
    exact_mod_cast hk'
  have hh := sine_lower _ ht.le hw
  have hs : (k:ℝ)/q ≤ Real.sin (Real.pi*((k:ℝ)/q)) := by linarith
  have hpos := ht.trans_le hs
  rw [interval_exp,sieve_geometric_kernel N (a.val:ℝ) _ hpos.ne',norm_mul,norm_div,
    norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos]
  calc
    _ ≤ 1 * (Real.sin (Real.pi*((k:ℝ)/q)))⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_one (by norm_num : (0:ℝ)<2)]
      exact (norm_sub_le ..).trans (by rw [sieveHalfPhase_norm,sieveHalfPhase_norm];norm_num)
    _ ≤ ((k:ℝ)/q)⁻¹ := by rw [one_mul]; exact inv_anti₀ ht hs
    _ = _ := by rw [inv_div]

omit [NeZero q] in
lemma cast_rev {k : ℕ} (hk : k ≤ q) :
    ((q-k:ℕ):ZMod q) = -(k:ZMod q) := by rw [Nat.cast_sub hk,ZMod.natCast_self,zero_sub]

lemma interval_geom_full (a : ZMod q) (N k : ℕ) (hk : 0 < k) (hk' : k < q) :
    ‖intervalChar a N k‖ ≤ (q:ℝ)/k + (q:ℝ)/(q-k:ℕ) := by
  by_cases hw : 2*k ≤ q
  · exact le_add_of_le_of_nonneg (interval_geom a N k hk hw) (by positivity)
  · have h := interval_geom a N (q-k) (by omega) (by omega)
    rw [cast_rev hk'.le,interval_neg,RCLike.norm_conj] at h
    exact le_add_of_nonneg_of_le (by positivity) h

end
end Inverse47

-- Discrepancy
/-!
Sharp interval sums controlled by the harmonic sum of all nonzero Fourier coefficients. This form has no cutoff or endpoint loss.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

def wave (f : ZMod q → ℝ) (k : ZMod q) :=
  ∑ t, (f t:ℂ) * ZMod.stdAddChar (-(t*k))

lemma wave_neg (f : ZMod q → ℝ) (k : ZMod q) :
    wave f (-k) = conj (wave f k) := by
  simp only [wave,mul_neg,neg_neg,map_sum,map_mul,Complex.conj_ofReal,stdAddChar_conj]

lemma wave_inv (f : ZMod q → ℝ) (a : ZMod q) (N : ℕ) :
    (∑ n ∈ range N, f (a+(n:ZMod q)) : ℝ) =
      (∑ k ∈ range q, (q:ℂ)⁻¹ * wave f k * intervalChar a N k) := by
  rw [zmod_range (fun k : ZMod q => (q:ℂ)⁻¹ * wave f k * intervalChar a N k),Complex.ofReal_sum]
  simp only [intervalChar,mul_sum]
  rw [sum_comm (s := (univ:Finset (ZMod q)))]
  refine sum_congr rfl fun n _ => ?_
  simpa only [additiveFourier_apply,wave] using
    additiveFourier_inversion (fun x => (f x:ℂ)) (a+(n:ZMod q))

lemma wave_remove_zero (f : ZMod q → ℝ) (a : ZMod q) (N : ℕ) :
    (((∑ n ∈ range N, f (a+(n:ZMod q))) - (N:ℝ)/q * (∑ x, f x) : ℝ):ℂ) =
      ∑ k ∈ Ico 1 q, (q:ℂ)⁻¹ * wave f k * intervalChar a N k := by
  rw [Complex.ofReal_sub,wave_inv,sum_range_eq_add_Ico _ (NeZero.pos q)]
  have hz : wave f 0 = ((∑ x, f x:ℝ):ℂ) := by simp [wave]
  have hz' : intervalChar a N 0 = N := by simp [intervalChar]
  rw [Nat.cast_zero,hz,hz',Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  ring

lemma wave_size (f : ZMod q → ℝ) (a : ZMod q) (N k : ℕ) (hk : k ∈ Ico 1 q) :
    ‖(q:ℂ)⁻¹ * wave f k * intervalChar a N k‖ ≤
      ‖wave f k‖ / k + ‖wave f ((q-k:ℕ):ZMod q)‖ / (q-k:ℕ) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,cast_rev h₂.le,
    wave_neg,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (interval_geom_full a N k h₁ h₂) (by positivity)).trans_eq ?_
  rw [mul_add]
  simp only [div_eq_mul_inv]
  field_simp

omit [NeZero q] in
lemma reverse_Ico (q : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 q, f (q-k) = ∑ k ∈ Ico 1 q, f k := by
  refine sum_bij' (fun k _ => q-k) (fun k _ => q-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro k hk; simp only [mem_Ico] at *;omega

theorem interval_bound (f : ZMod q → ℝ) (a : ZMod q) (N : ℕ) :
    |(∑ n ∈ range N, f (a+(n:ZMod q))) - (N:ℝ)/q * ∑ x, f x| ≤
      2 * ∑ k ∈ Ico 1 q, ‖wave f k‖ / k := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,wave_remove_zero]
  refine (norm_sum_le_of_le _ (wave_size f a N)).trans_eq ?_
  rw [sum_add_distrib,reverse_Ico q (fun k => ‖wave f k‖/k),two_mul]

end
end Inverse47

