import Conjectures.Goldbach.Ogp06LocalLaw.Major.Block

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include ChowlaLiouvilleUniformShifts.CuParseval, CuGcdWave and CuFull.
Here the short column is an arbitrary bounded sequence.
-/

section
open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain
open CU.MA

-- Adapted from Goldbach-Proofs (Apache-2.0), ChowlaTypicalLiouvilleCancellation.lean,
-- ChowlaMajor.dyadic_gcd_reduction. The multiplicative phase uses the natural power
-- product identity from MoebiusShiftedPrimesSubexpShift.lean.

private lemma wave_mul (b m g n : ℕ) (hm : 0 < m) (s : ℂ) :
    ((b : ℂ) * m * ((g * n : ℕ) : ℂ)) ^ s =
      (g : ℂ) ^ s * ((b : ℂ) * m * n) ^ s := by
  have hprod : (0 : ℝ) ≤ (b : ℝ) * m * n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_pos.mpr hm).le) (Nat.cast_nonneg n)
  have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg g) hprod s
  rw [Nat.cast_mul, show (b : ℂ) * m * (g * n) = (g : ℂ) * (b * m * n) by ring]
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h

-- For a fixed b and m, divide by g₁ and separate the possible extra endpoint.
set_option maxHeartbeats 800000 in
private lemma wave_row {b m g₁ r'' q Q h N : ℕ}
    (hg₁_pos : 0 < g₁) (hg₁q : g₁ ∣ q) (hg₁N : g₁ ≤ N) (hqh_eq : q * h = g₁ * Q)
    (hbm_cop_q : (b * m).Coprime q) (hr''_cop : r''.Coprime Q)
    (β : ℕ → ℂ) (F : ℕ → ℂ → ℂ) (χ : ℂ)
    (hzero : ∀ n, F n 0 = 0) (hphase : ∀ n z, F (g₁ * n) z = χ * F n z) :
    let N₀ := N / g₁
    let β₁ : ℕ → ℂ := fun n' =>
      if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
    let β₂ : ℕ → ℂ := fun n' =>
      if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
    (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      χ * ((∑ n ∈ Ioc N₀ (2 * N₀), if (b * m * n) % Q = r'' then F n (β₁ n) else 0) +
        ∑ n ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n) % Q = r'' then F n (β₂ n) else 0) := by
  intro N₀ β₁ β₂
  have hN₀_pos : 1 ≤ N₀ := Nat.div_pos hg₁N hg₁_pos
  have hmod_iff : ∀ n' : ℕ, (b * m * (g₁ * n')) % (q * h) = g₁ * r'' ↔ (b * m * n') % Q = r'' := fun n' => by
    rw [hqh_eq, show b * m * (g₁ * n') = g₁ * (b * m * n') by ring, Nat.mul_mod_mul_left]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg₁_pos h, fun h => by rw [h]⟩
  let S_n := (Ioc N (2 * N)).filter (fun n => n.gcd q = g₁)
  have hlhs_filt :
      (∑ n ∈ Ioc N (2 * N), if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      ∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0 := by
    symm; refine Finset.sum_subset (filter_subset _ _) fun n hn hnot => ?_
    by_cases hmod : (b * m * n) % (q * h) = g₁ * r''
    · exfalso
      have hgcd_qh : (b * m * n).gcd (q * h) = g₁ := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, hqh_eq, Nat.gcd_mul_left, hr''_cop.gcd_eq_one, mul_one]
      have hgcd_q : (b * m * n).gcd q = g₁ := by
        have h1 : g₁ ∣ (b * m * n).gcd q := Nat.dvd_gcd (hgcd_qh ▸ Nat.gcd_dvd_left _ _) hg₁q
        have h2 : (b * m * n).gcd q ∣ g₁ := by
          rw [← hgcd_qh]
          exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right q h))
        exact Nat.dvd_antisymm h2 h1
      have hn_gcd : n.gcd q = g₁ := by
        have h1 := hbm_cop_q.gcd_mul_left_cancel n
        exact h1.symm.trans hgcd_q
      exact hnot (mem_filter.mpr ⟨hn, hn_gcd⟩)
    · simp only [hmod, ↓reduceIte]
  rw [hlhs_filt]
  let S_n' := (Ioc N₀ (2 * N₀ + 1)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁)
  have hbij_Sn :
      (∑ n ∈ S_n, if (b * m * n) % (q * h) = g₁ * r'' then F n (β n) else 0) =
      χ * (∑ n' ∈ S_n', if (b * m * n') % Q = r'' then F n' (β (g₁ * n')) else 0) := by
    rw [mul_sum]
    symm
    refine Finset.sum_bij (fun n' _ => g₁ * n') ?_ ?_ ?_ ?_
    · intro n' hn'
      rcases (mem_filter.mp hn').2 with ⟨hmem, hgcd⟩
      exact mem_filter.mpr ⟨hmem, hgcd⟩
    · intro a _ c _ heq; exact Nat.eq_of_mul_eq_mul_left hg₁_pos heq
    · intro n hn
      rcases mem_filter.mp hn with ⟨hI, hgcd⟩
      have hdvd : g₁ ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
      refine ⟨n / g₁, mem_filter.mpr ⟨mem_Ioc.mpr ?_, ?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
      · have hI' := mem_Ioc.mp hI
        have hdiv_mod := Nat.div_add_mod N g₁
        have hrem : N % g₁ < g₁ := Nat.mod_lt N hg₁_pos
        have hmul_eq : g₁ * (n / g₁) = n := Nat.mul_div_cancel' hdvd
        constructor
        · by_contra hle; push Not at hle
          have hle1 : g₁ * (n / g₁) ≤ g₁ * N₀ := Nat.mul_le_mul_left g₁ hle
          have hle2 : g₁ * N₀ ≤ N := Nat.mul_div_le N g₁
          omega
        · by_contra hgt; push Not at hgt
          have hgt1 : g₁ * (2 * N₀ + 2) ≤ g₁ * (n / g₁) := Nat.mul_le_mul_left g₁ hgt
          have hN_lt : N < g₁ * (N₀ + 1) := by dsimp only [N₀]; rw [mul_add, mul_one]; omega
          have h2N : 2 * N < g₁ * (2 * N₀ + 2) := by
            have : g₁ * (2 * N₀ + 2) = 2 * (g₁ * (N₀ + 1)) := by ring
            omega
          omega
      · rwa [Nat.mul_div_cancel' hdvd]
      · rwa [Nat.mul_div_cancel' hdvd]
    · intro n' _
      simp only [hmod_iff n', hphase, mul_ite, mul_zero]
  rw [hbij_Sn]
  refine congrArg (χ * ·) ?_
  have hsplit_Ioc : Ioc N₀ (2 * N₀ + 1) = insert (2 * N₀ + 1) (Ioc N₀ (2 * N₀)) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  have hnot_mem : 2 * N₀ + 1 ∉ Ioc N₀ (2 * N₀) := by simp only [mem_Ioc]; omega
  have hrhs1 :
      (∑ n' ∈ Ioc N₀ (2 * N₀), if (b * m * n') % Q = r'' then F n' (β₁ n') else 0) =
      ∑ n' ∈ (Ioc N₀ (2 * N₀)).filter (fun n' => g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁),
        if (b * m * n') % Q = r'' then F n' (β (g₁ * n')) else 0 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun n' hn' => ?_
    by_cases hc : g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ <;>
      simp only [β₁, hn', true_and, hc, ↓reduceIte, hzero, ite_self]
  have hrhs2 :
      (∑ n' ∈ Ioc (N₀ + 1) (2 * (N₀ + 1)), if (b * m * n') % Q = r'' then F n' (β₂ n') else 0) =
      if g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ then
        if (b * m * (2 * N₀ + 1)) % Q = r'' then F (2 * N₀ + 1) (β (g₁ * (2 * N₀ + 1))) else 0
      else 0 := by
    rw [Finset.sum_eq_single (2 * N₀ + 1)]
    · by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁ <;>
        simp only [β₂, true_and, hc, ↓reduceIte, hzero, ite_self]
    · intro n' _ hne
      simp [β₂, hne, hzero]
    · intro hnot
      exact absurd (mem_Ioc.mpr (by omega)) hnot
  rw [hrhs1, hrhs2]
  dsimp only [S_n']
  rw [hsplit_Ioc, Finset.filter_insert]
  by_cases hc : g₁ * (2 * N₀ + 1) ∈ Ioc N (2 * N) ∧ (g₁ * (2 * N₀ + 1)).gcd q = g₁
  · rw [ite_eq_left hc, ite_eq_left hc, Finset.sum_insert (fun h => hnot_mem (mem_filter.mp h).1), add_comm]
  · rw [ite_eq_right hc, ite_eq_right hc, add_zero]

private lemma norm_add_sq (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

set_option maxHeartbeats 800000 in
theorem dyadic_gcd_reduction {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {q h M N : ℕ} {Z : Column} (hq : 1 ≤ q) (hh : 1 ≤ h) (hM : 1 ≤ M) (hNq : q ≤ N)
    (j : ℤ) (j_arc : ℤ) (ω t : ℝ) {β : ℕ → ℂ}
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q * h))
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q * h))
    (hβ_cop : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    Pwr P h (q * h) M N Z j q j_arc ω t β ≤
      2 * ∑ g₁ ∈ q.divisors,
        let Q := (q / g₁) * h
        let N₀ := N / g₁
        let β₁ : ℕ → ℂ := fun n' =>
          if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        let β₂ : ℕ → ℂ := fun n' =>
          if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
        (UnitPwr P h Q M N₀ Z j q j_arc ω t β₁ +
          UnitPwr P h Q M (N₀ + 1) Z j q j_arc ω t β₂) := by
  have hqh_pos : 1 ≤ q * h := Nat.mul_pos hq hh
  rw [Pwr, orthogonal_gcd_split hqh_pos]
  -- Drop divisors d ∣ q * h that do not divide q (G (d * r'') = 0 since b, m, n are coprime to h)
  have hdrop :
      (∑ d ∈ (q * h).divisors, ∑ r'' ∈ (range ((q * h) / d)).filter (fun r'' => r''.Coprime ((q * h) / d)),
          ‖G P h (q * h) M N Z j q j_arc ω t β (d * r'')‖ ^ 2) =
      ∑ g₁ ∈ q.divisors, ∑ r'' ∈ (range ((q / g₁) * h)).filter (fun r'' => r''.Coprime ((q / g₁) * h)),
          ‖G P h (q * h) M N Z j q j_arc ω t β (g₁ * r'')‖ ^ 2 := by
    have hsub : q.divisors ⊆ (q * h).divisors := fun d hd => by
      rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
      exact Nat.mem_divisors.mpr ⟨hdq.trans (dvd_mul_right q h), by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun g₁ hg₁ => ?_
      have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
      have hdiv_eq : (q * h) / g₁ = (q / g₁) * h := by
        have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
        exact Nat.eq_of_mul_eq_mul_left hg₁_pos
          (by rw [Nat.mul_div_cancel' (hg₁q.trans (dvd_mul_right q h)), ← mul_assoc, Nat.mul_div_cancel' hg₁q])
      rw [hdiv_eq]
    · intro d hd hnd
      apply sum_eq_zero; intro r'' _
      have hG0 : G P h (q * h) M N Z j q j_arc ω t β (d * r'') = 0 := by
        unfold G
        refine sum_eq_zero fun b hb => sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
        by_cases hmod : (b * m * n) % (q * h) = d * r''
        · simp only [hmod, ↓reduceIte]
          by_cases hnz : m.Coprime h ∧ Z.value m ≠ 0 ∧ β n ≠ 0
          · exfalso
            have hd_qh : d ∣ q * h := (Nat.mem_divisors.mp hd).1
            have hcop_prod_h : (b * m * n).Coprime h :=
              (((hcop_b b hb).coprime_dvd_right (dvd_mul_left h q)).mul_left hnz.1).mul_left (hβ_cop n hn hnz.2.2)
            have hd_mod : d ∣ (b * m * n) % (q * h) := ⟨r'', hmod⟩
            have hd_bmn : d ∣ b * m * n := by
              have h1 := Nat.div_add_mod (b * m * n) (q * h)
              rw [← h1]
              exact dvd_add (dvd_mul_of_dvd_left hd_qh _) hd_mod
            have hd_cop_h : d.Coprime h := hcop_prod_h.coprime_dvd_left hd_bmn
            have hd_q : d ∣ q := hd_cop_h.dvd_of_dvd_mul_right hd_qh
            exact hnd (Nat.mem_divisors.mpr ⟨hd_q, by omega⟩)
          · by_cases h1 : m.Coprime h
            · by_cases h2 : Z.value m = 0
              · simp [h2]
              · have h3 : β n = 0 := by tauto
                simp [h3]
            · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
        · simp only [hmod, ↓reduceIte]
      rw [hG0, norm_zero, sq, mul_zero]
  rw [hdrop, Finset.mul_sum]
  refine sum_le_sum fun g₁ hg₁ => ?_
  dsimp only
  have hg₁q : g₁ ∣ q := (Nat.mem_divisors.mp hg₁).1
  have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁q (by omega)
  have hg₁_le : g₁ ≤ q := Nat.le_of_dvd (by omega) hg₁q
  set Q : ℕ := (q / g₁) * h
  set N₀ : ℕ := N / g₁
  have hqh_eq : q * h = g₁ * Q := by
    dsimp only [Q]; rw [← mul_assoc, Nat.mul_div_cancel' hg₁q]
  let β₁ : ℕ → ℂ := fun n' =>
    if n' ∈ Ioc N₀ (2 * N₀) ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  let β₂ : ℕ → ℂ := fun n' =>
    if n' = 2 * N₀ + 1 ∧ g₁ * n' ∈ Ioc N (2 * N) ∧ (g₁ * n').gcd q = g₁ then β (g₁ * n') else 0
  let χ := (g₁ : ℂ) ^ ((t : ℂ) * Complex.I)
  have hpoint : ∀ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
      G P h (q * h) M N Z j q j_arc ω t β (g₁ * r'') =
        χ * (G P h Q M N₀ Z j q j_arc ω t β₁ r'' +
          G P h Q M (N₀ + 1) Z j q j_arc ω t β₂ r'') := by
    intro r'' hr''
    have hr''_cop : r''.Coprime Q := (mem_filter.mp hr'').2
    unfold G
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    by_cases hm_ok : m.Coprime h ∧ Z.value m ≠ 0
    · have hbm_cop_q : (b * m).Coprime q :=
        ((hcop_b b hb).coprime_dvd_right (dvd_mul_right q h)).mul_left
          ((hcop_m m hm hm_ok.1 hm_ok.2).coprime_dvd_right (dvd_mul_right q h))
      let c : ℂ := (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * Z.value m)
      let F (n : ℕ) (z : ℂ) := c * z * ((b : ℂ) * m * n) ^ ((t : ℂ) * Complex.I)
      have hmpos : 0 < m := lt_trans hM (mem_Ioc.mp hm).1
      exact wave_row hg₁_pos hg₁q (hg₁_le.trans hNq) hqh_eq hbm_cop_q hr''_cop β F χ
        (by intro n; simp [F]) (by intro n z; unfold F χ; rw [wave_mul b m g₁ n hmpos]; ring)
    · -- α_pure m = 0, so both LHS and RHS are 0
      have hα0 : (if m.Coprime h then (1 : ℂ) else 0) * Z.value m = 0 := by
        by_cases h1 : m.Coprime h
        · have h2 : Z.value m = 0 := by tauto
          simp [h2]
        · simp [h1]
      simp only [hα0, mul_zero, zero_mul, ite_self, sum_const_zero, add_zero]
  have hχ : ‖χ‖ = 1 := by
    unfold χ
    rw [Complex.norm_natCast_cpow_of_pos hg₁_pos]
    simp
  unfold UnitPwr
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun r'' hr'' => ?_
  rw [hpoint r'' hr'', norm_mul, hχ, one_mul]
  exact norm_add_sq _ _

end OGP.Gain
end

end

section
open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain
open CU.MA

/- Adapted from the Goldbach-Proofs contributors (Apache-2.0),
   ChowlaTypicalLiouvilleCancellation, ChowlaMajor.single_dyadic_char_integral.
   We use just the finite character identity at a fixed multiplicative twist. -/

private lemma pick_residue {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (n : ℕ) (v : ℂ) (hs : v ≠ 0 → n.Coprime Q) :
    (∑ r ∈ (range Q).filter (fun r => r.Coprime Q),
      (if n % Q = r then v else 0) * χ (r : ZMod Q)) = v * χ (n : ZMod Q) := by
  by_cases hv : v = 0
  · simp [hv]
  have hcop : (n % Q).Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec Q n, Nat.gcd_comm]
    exact hs hv
  have hmem : n % Q ∈ (range Q).filter (fun r => r.Coprime Q) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (NeZero.pos Q)), hcop⟩
  rw [Finset.sum_eq_single_of_mem (n % Q) hmem]
  · simp [ZMod.natCast_mod]
  · intro r _ hr
    simp [hr.symm]

private lemma cpow_prod (b m n : ℕ) (z : ℂ) :
    ((b : ℂ) * (m : ℂ) * (n : ℂ)) ^ z =
      (b : ℂ) ^ z * (m : ℂ) ^ z * (n : ℂ) ^ z := by
  rw [← Complex.ofReal_natCast b, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg m)) (Nat.cast_nonneg n),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg m)]

theorem parseval {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    {q h Q M N' : ℕ} {Z : Column} [NeZero Q] (hM : 1 ≤ M) (hN' : 1 ≤ N')
    (j : ℤ) (j_arc : ℤ) (ω t : ℝ) {β' : ℕ → ℂ} {B_β : ℝ} (hB_nn : 0 ≤ B_β)
    (hβ_bd : ∀ n' ∈ Ioc N' (2 * N'), ‖β' n'‖ ≤ B_β)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime Q)
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → Z.value m ≠ 0 → m.Coprime Q)
    (hcop_n' : ∀ n' ∈ Ioc N' (2 * N'), β' n' ≠ 0 → n'.Coprime Q) :
    UnitPwr P h Q M N' Z j q j_arc ω t β' =
      ((2 : ℝ) ^ j * (∏ i : Fin k, P.V i) * (M : ℝ) * (N' : ℝ)) ^ 2 *
        BChar P h Q M N' Z j q j_arc ω t β' := by
  -- These bounds are only needed for the analytic version of the identity.
  have _ := hV_eq
  have _ := hB_nn
  have _ := hβ_bd
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
  let S := G P h Q M N' Z j q j_arc ω t β'
  let Gz (x : ZMod Q) := S x.val
  have hre (r : ℕ) (hr : r ∈ (range Q).filter (fun r => r.Coprime Q)) :
      Gz (r : ZMod Q) = S r := by
    dsimp only [Gz]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
  have hsum : UnitPwr P h Q M N' Z j q j_arc ω t β' =
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), ‖Gz (r : ZMod Q)‖ ^ 2 :=
    sum_congr rfl fun r hr => by rw [hre r hr]
  rw [hsum, dirichlet_orthogonality_mod_Q Gz]
  have hchar (χ : DirichletCharacter ℂ Q) :
      ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), Gz (r : ZMod Q) * χ (r : ZMod Q) =
        ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) *
          (Anorm P V j q j_arc ω Q χ t *
            (shortPoly M h Z 0 Q χ t * GoldbachQuasiRh.q30 N' β' Q χ t)) := by
    trans ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), S r * χ (r : ZMod Q)
    · exact sum_congr rfl fun r hr => by rw [hre r hr]
    dsimp only [S, G]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (range Q).filter (fun r => r.Coprime Q))]
    trans (∑ b ∈ prodSet P, (GoldbachVaughan.jv j b : ℂ) *
          GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
          χ (b : ZMod Q) * (b : ℂ) ^ ((t : ℂ) * Complex.I)) *
        ((∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
          Z.value m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ Ioc N' (2 * N'), β' n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)))
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun b hb => sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      rw [pick_residue χ (b * m * n)]
      · rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, cpow_prod]
        dsimp only [Y]
        ring
      · intro hv
        have hmh : m.Coprime h := by
          by_contra hc
          simp [hc] at hv
        have hmz : Z.value m ≠ 0 := fun e => hv (by simp [e])
        have hnz : β' n ≠ 0 := fun e => hv (by simp [e])
        exact ((hcop_b b hb).mul_left (hcop_m m hm hmh hmz)).mul_left (hcop_n' n hn hnz)
    unfold Anorm shortPoly GoldbachQuasiRh.q30
    simp only [add_zero]
    have hYV_ne : ((Y * V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hY_pos hV_pos).ne'
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hN'_ne : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'_pos.ne'
    have hcast : ((Y * V * (M : ℝ) * (N' : ℝ) : ℝ) : ℂ) =
        ((Y * V : ℝ) : ℂ) * (M : ℂ) * (N' : ℂ) := by push_cast; ring
    rw [hcast]
    dsimp only [Y] at hYV_ne ⊢
    field_simp [hYV_ne, hM_ne, hN'_ne]
  unfold BChar
  simp_rw [hchar, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Y * V * (M : ℝ) * (N' : ℝ)), ← Finset.mul_sum]
  ring

end OGP.Gain

end

end

section
/-! Frequency-integrated major-arc sums. The split by gcd and the support
arguments are adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation, major_arc_chowla_bound. -/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain
open CU.MA

private lemma reduced_coprime {q h g N : ℕ} {β : ℕ → ℂ}
    (hβ : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hg : g ∣ q) (hg0 : 0 < g) {n : ℕ} (hn : g * n ∈ Ioc N (2*N))
    (hgn : (g * n).gcd q = g) (hnz : β (g * n) ≠ 0) :
    n.Coprime ((q / g) * h) := by
  have hc : n.Coprime h := (hβ _ hn hnz).coprime_dvd_left (dvd_mul_left n g)
  have hq : n.Coprime (q / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg, hgn, mul_one]
  exact hq.mul_right hc

lemma full_at_new {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV : ∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p)
    {h q M N : ℕ} {Z : Column} (hh : 1 ≤ h) (hq : 1 ≤ q) (hM : 1 ≤ M) (hNq : q ≤ N)
    {L A U Y T B : ℝ} (hL : 8 ≤ L) (hql : (q : ℝ) ≤ L^A) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h))
    (hcop_m : ∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h))
    (β : ℕ → ℂ) (j a : ℤ) (ω : ℝ)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ B)
    (hβ_cop : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hc : ∀ s : ℕ, s ∣ q → ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → ∀ b : ℕ → ℂ,
      (∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B) →
      on (fun t => BChar P h (s*h) M n Z j q a ω t b) T ≤ L^U * Y / ((M:ℝ)*n)) :
    on (fun t => Pwr P h (q*h) M N Z j q a ω t β) T ≤
      (((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)) * L^(U + A + 10) * Y := by
  let E := (2:ℝ)^j * (∏ i : Fin k, P.V i)
  let K := E^2 * ((M:ℝ)*N)
  have hK : 0 ≤ K := by unfold K; positivity
  let b₁ (g n : ℕ) : ℂ :=
    if n ∈ Ioc (N / g) (2 * (N / g)) ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let b₂ (g n : ℕ) : ℂ :=
    if n = 2 * (N / g) + 1 ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let W (s n : ℕ) (b : ℕ → ℂ) := fun t => UnitPwr P h (s*h) M n Z j q a ω t b
  have hW (s n : ℕ) (b : ℕ → ℂ) : Continuous (W s n b) := by
    unfold W UnitPwr
    exact continuous_finsetSum _ fun r _ => (wave_continuous P h (s*h) M n Z j q a ω b r).norm.pow 2
  have hub (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B)
      (hbc : ∀ i ∈ Ioc n (2*n), b i ≠ 0 → i.Coprime (s*h)) :
      on (W s n b) T ≤ 2 * K * (L^U * Y) := by
    have hsh : s*h ∣ q*h := Nat.mul_dvd_mul_right hs h
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs hq
    let _ : NeZero (s*h) := ⟨by positivity⟩
    refine on_normalized_bound (E := E) (M := M) (N := N) (n := n)
      (by positivity) (by positivity) (by exact_mod_cast hnN)
      (by positivity) ?_ (hc s hs n hn hnN b hbn)
    intro t
    exact parseval P hV hM hn j a ω t hB hbn
      (fun i hi => (hcop_b i hi).coprime_dvd_right hsh)
      (fun m hm hmh hz => (hcop_m m hm hmh hz).coprime_dvd_right hsh) hbc
  refine le_trans ?_ (on_divisor_cost (U := U) hL hq hql hK hY)
  refine on_reduced_bound
    (G₁ := fun g => W (q/g) (N/g) (b₁ g))
    (G₂ := fun g => W (q/g) (N/g+1) (b₂ g))
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (fun _ _ => hW _ _ _) (fun _ _ => hW _ _ _)
    (fun t => dyadic_gcd_reduction P hq hh hM hNq j a ω t hcop_b hcop_m hβ_cop) ?_
  intro g hg
  have hgd := (Nat.mem_divisors.mp hg).1
  have hgp : 0 < g := Nat.pos_of_mem_divisors hg
  have hgN : g ≤ N := (Nat.le_of_dvd hq hgd).trans hNq
  have hNp : 1 ≤ N / g := Nat.div_pos hgN hgp
  have hu := Nat.div_le_self N g
  have hu' := Nat.div_dvd_of_dvd hgd
  constructor
  · refine hub _ hu' _ hNp (by omega) _ ?_ ?_
    · intro i _
      unfold b₁
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · intro i _ hi
      unfold b₁ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi
  · refine hub _ hu' _ (by omega) (by omega) _ ?_ ?_
    · intro i _
      unfold b₂
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · intro i _ hi
      unfold b₂ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi

private lemma fit {M N n h q s H : ℕ} {R : ℝ} (hh : 1 ≤ h) (hq : 1 ≤ q)
    (hMN : M*N ≤ H) (hs : s ∣ q) (hn : n ≤ 2*N) (hR : 1 ≤ R)
    (he : R = (M:ℝ)*N/h) :
    M*n ≤ 2*H ∧ R ≤ (H:ℝ) ∧ (M:ℝ)*n ≤ 2*R*((s*h:ℕ):ℝ) := by
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs hq
  have hhl : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hle : M*n ≤ 2*(M*N) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hn
  refine ⟨hle.trans (Nat.mul_le_mul_left 2 hMN), ?_, ?_⟩
  · rw [he]
    exact (div_le_self (by positivity) hhl).trans (by exact_mod_cast hMN)
  · have hm : (M:ℝ)*N = R*h := by rw [he, div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ 2*((M:ℝ)*N) := by exact_mod_cast hle
      _ = 2*R*h := by rw [hm, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hs0))
        (by positivity)


end OGP.Gain

end

end
