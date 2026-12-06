import Mathlib
import Conjectures.Goldbach.FactorableProgressionDispersionSuite

/-!
Companion 3/5-Level Bridge for Factorable-Modulus Fixed-Residue-Class Dispersion:
1. Unified end-to-end L1 Bombieri-Vinogradov bound combining fixed-class s-dispersion,
   general diagonal/non-coprime kernel envelopes, and short-modulus Moebius uncoupling.
2. Exact 3-factor CRT Kloosterman-Ramanujan product factorization of wHat, uniform
   modulus-independent norm bound ||wHat|| <= 4, and logarithmic Fourier recovery.
3. Explicit X^(2/5) * X^(1/2) = X^(9/10) << X / (log X)^A short-modulus power-saving margin.
-/

namespace DispersionFixedClass

noncomputable section

open Finset

def rPhaseFactor (r c k h₀ : ℕ) : ℂ :=
  ∑ x ∈ Finset.range r,
    (if (x * k) % r = c % r then (1 : ℂ) else 0) * star (eMod r (h₀ * x))

def sKloostermanFactor (s c k t : ℕ) : ℂ :=
  ∑ y ∈ Finset.range s,
    ((if (y * k) % s = c % s then (1 : ℂ) else 0) -
      (if Nat.Coprime y s then (1 : ℂ) else 0) / (Nat.totient s : ℂ)) *
    star (eMod s (t * y))

theorem unified_fixed_class_factorable_bv_bound
    (X M Y : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (α β B : ℕ → ℝ) (c : ℕ)
    (hvalid : ∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s))
    (hB : ∀ r ∈ R, 0 ≤ B r ∧ S r ⊆ Finset.Icc 1 Y ∧
      ∀ s ∈ S r, ∀ d ∈ s.divisors, |rDivDiscrepancy X M α β r d c| ≤ B r) :
    (∑ r ∈ R, ∑ s ∈ S r, |progSum X M α β (r * s) c - copMean X M α β (r * s)|) ≤
      Real.sqrt (((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) *
        (offDiagTotal X R S β +
          ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂),
            genKernelBound X M β r s₁ s₂)) +
      (1 + Real.log (Y : ℝ)) ^ 4 * ∑ r ∈ R, B r := by
  have hA : 0 ≤ (R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hmaster := l1_fixed_class_dispersion_master_bound X M R S α β c hvalid
  have hdiag := pairKernel_general_and_diagonal_bound.right X M R S β c hvalid
  have hrbase := rBase_moebius_uncoupling_and_transfer.right.right X M Y R S α β B c hB
  have hrad := mul_le_mul_of_nonneg_left (add_le_add_right hdiag (offDiagTotal X R S β)) hA
  exact hmaster.trans (add_le_add (Real.sqrt_le_sqrt hrad) hrbase)

private theorem br_eMod_norm (Q n : ℕ) : ‖eMod Q n‖ = 1 := by
  unfold eMod
  simpa only [mul_comm _ Complex.I] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (n : ℝ) / (Q : ℝ))

private theorem br_eMod_char (Q : ℕ) [NeZero Q] (n : ℕ) :
    eMod Q n = ZMod.stdAddChar (n : ZMod Q) := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold eMod
  push_cast
  congr 1
  ring

private theorem br_eMod_modEq {Q a b : ℕ} (hQ : 0 < Q) (h : Nat.ModEq Q a b) :
    eMod Q a = eMod Q b := by
  let : NeZero Q := ⟨hQ.ne'⟩
  rw [br_eMod_char Q a, br_eMod_char Q b, (ZMod.natCast_eq_natCast_iff a b Q).mpr h]

private theorem br_eMod_add (Q a b : ℕ) :
    eMod Q (a + b) = eMod Q a * eMod Q b := by
  unfold eMod
  rw [Nat.cast_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem br_eMod_cancel_left {q u n : ℕ} (hu : 0 < u) :
    eMod (u * q) (u * n) = eMod q n := by
  unfold eMod
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [Nat.cast_mul]
  congr 2
  by_cases hq : q = 0
  · simp [hq]
  · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    field_simp

private theorem br_sum_crt {q u : ℕ} (hq : 0 < q) (hu : 0 < u) (hqu : Nat.Coprime q u)
    (F G : ℕ → ℂ) :
    (∑ b ∈ range (q * u), F (b % q) * G (b % u)) =
      (∑ x ∈ range q, F x) * (∑ y ∈ range u, G y) := by
  rw [sum_mul_sum, ← sum_product (range q) (range u) (fun p => F p.1 * G p.2)]
  refine sum_nbij (fun b => (b % q, b % u))
    (fun b _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt b hq), mem_range.mpr (Nat.mod_lt b hu)⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have h : Nat.ModEq (q * u) a b := (Nat.modEq_and_modEq_iff_modEq_mul hqu).mp
      ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    exact h.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    let b : ℕ := Nat.chineseRemainder hqu x y
    refine ⟨b, mem_range.mpr (Nat.chineseRemainder_lt_mul hqu x y hq.ne' hu.ne'), Prod.ext ?_ ?_⟩
    · exact (show b % q = x % q from (Nat.chineseRemainder hqu x y).property.1).trans
        (Nat.mod_eq_of_lt (mem_range.mp hx))
    · exact (show b % u = y % u from (Nat.chineseRemainder hqu x y).property.2).trans
        (Nat.mod_eq_of_lt (mem_range.mp hy))

private theorem br_unique_mul_sol {q : ℕ} (hq : 0 < q) {k c : ℕ} (hk : Nat.Coprime k q) :
    ∃ a < q, (range q).filter (fun x => (x * k) % q = c % q) = {a} := by
  let b : ℕ := c % q
  have hmap : ((range q).image (fun x => (x * k) % q)) = range q := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn]
      intro x₁ hx₁ x₂ hx₂ heq
      have hm : Nat.ModEq q (x₁ * k) (x₂ * k) := heq
      exact (Nat.ModEq.cancel_right_of_coprime hk.symm hm).eq_of_lt_of_lt
        (mem_range.mp hx₁) (mem_range.mp hx₂)
  have hb : b ∈ (range q).image (fun x => (x * k) % q) := by
    rw [hmap]
    exact mem_range.mpr (Nat.mod_lt c hq)
  obtain ⟨a, ha, hab⟩ := mem_image.mp hb
  refine ⟨a, mem_range.mp ha, ?_⟩
  ext x
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hx, hxk⟩
    have hm : Nat.ModEq q (x * k) (a * k) := hxk.trans hab.symm
    exact (Nat.ModEq.cancel_right_of_coprime hk.symm hm).eq_of_lt_of_lt hx (mem_range.mp ha)
  · rintro rfl
    exact ⟨mem_range.mp ha, hab⟩

private theorem br_rPhase_norm {r c k h₀ : ℕ} (hr : 0 < r) (hk : Nat.Coprime k r) :
    ‖rPhaseFactor r c k h₀‖ = 1 := by
  obtain ⟨a, _, hsol⟩ := br_unique_mul_sol hr hk (c := c)
  unfold rPhaseFactor
  have hsum : (∑ x ∈ range r, (if (x * k) % r = c % r then (1 : ℂ) else 0) * star (eMod r (h₀ * x))) =
      ∑ x ∈ (range r).filter (fun x => (x * k) % r = c % r), star (eMod r (h₀ * x)) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hsum, hsol, sum_singleton, norm_star, br_eMod_norm]

private theorem br_sKloosterman_norm {s c k t : ℕ} (hs : 0 < s) (hk : Nat.Coprime k s) :
    ‖sKloostermanFactor s c k t‖ ≤ 2 := by
  obtain ⟨a, _, hsol⟩ := br_unique_mul_sol hs hk (c := c)
  unfold sKloostermanFactor
  have hsplit :
      (∑ y ∈ range s,
        ((if (y * k) % s = c % s then (1 : ℂ) else 0) -
          (if Nat.Coprime y s then (1 : ℂ) else 0) / (Nat.totient s : ℂ)) *
        star (eMod s (t * y))) =
      (∑ y ∈ (range s).filter (fun y => (y * k) % s = c % s), star (eMod s (t * y))) -
      (∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), star (eMod s (t * y))) /
        (Nat.totient s : ℂ) := by
    simp only [sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
    congr 1
    · rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · congr 1
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
  rw [hsplit, hsol, sum_singleton]
  have h1 : ‖star (eMod s (t * a))‖ = 1 := by rw [norm_star, br_eMod_norm]
  have hcop_card : ((range s).filter (fun y => Nat.Coprime y s)).card = s.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext y
    simp only [mem_filter, Nat.coprime_comm]
  have hφpos : (0 : ℝ) < (s.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  have h2 : ‖(∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), star (eMod s (t * y))) /
      (Nat.totient s : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    refine (div_le_one hφpos).mpr ?_
    calc
      ‖∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), star (eMod s (t * y))‖
        ≤ ∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), ‖star (eMod s (t * y))‖ :=
          norm_sum_le _ _
      _ = ∑ _y ∈ (range s).filter (fun y => Nat.Coprime y s), (1 : ℝ) := by
          refine sum_congr rfl fun y _ => ?_
          rw [norm_star, br_eMod_norm]
      _ = (s.totient : ℝ) := by simp [hcop_card]
  calc
    ‖star (eMod s (t * a)) -
        (∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), star (eMod s (t * y))) /
          (Nat.totient s : ℂ)‖
      ≤ ‖star (eMod s (t * a))‖ +
        ‖(∑ y ∈ (range s).filter (fun y => Nat.Coprime y s), star (eMod s (t * y))) /
          (Nat.totient s : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

private theorem br_crt_freq_decomp {r s₁ s₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂) (h : ℕ) :
    ∃ h₀ < r, ∃ h₁ < s₁, ∃ h₂ < s₂,
      (h₁ = 0 ↔ s₁ ∣ h) ∧
      (h₂ = 0 ↔ s₂ ∣ h) ∧
      Nat.ModEq (r * s₁ * s₂) h (h₀ * (s₁ * s₂) + h₁ * (r * s₂) + h₂ * (r * s₁)) := by
  obtain ⟨h₀, hh₀, hsol₀⟩ := br_unique_mul_sol hr (hrs₁.mul_right hrs₂).symm (c := h)
  obtain ⟨h₁, hh₁, hsol₁⟩ := br_unique_mul_sol hs₁ (hrs₁.mul_left hs₁s₂.symm) (c := h)
  obtain ⟨h₂, hh₂, hsol₂⟩ := br_unique_mul_sol hs₂ (hrs₂.mul_left hs₁s₂) (c := h)
  have hm₀ : (h₀ * (s₁ * s₂)) % r = h % r := by
    have hmem : h₀ ∈ (range r).filter (fun x => (x * (s₁ * s₂)) % r = h % r) := by
      rw [hsol₀]
      exact mem_singleton_self h₀
    exact (mem_filter.mp hmem).2
  have hm₁ : (h₁ * (r * s₂)) % s₁ = h % s₁ := by
    have hmem : h₁ ∈ (range s₁).filter (fun x => (x * (r * s₂)) % s₁ = h % s₁) := by
      rw [hsol₁]
      exact mem_singleton_self h₁
    exact (mem_filter.mp hmem).2
  have hm₂ : (h₂ * (r * s₁)) % s₂ = h % s₂ := by
    have hmem : h₂ ∈ (range s₂).filter (fun x => (x * (r * s₁)) % s₂ = h % s₂) := by
      rw [hsol₂]
      exact mem_singleton_self h₂
    exact (mem_filter.mp hmem).2
  refine ⟨h₀, hh₀, h₁, hh₁, h₂, hh₂, ?_, ?_, ?_⟩
  · constructor
    · intro hz
      rw [hz, zero_mul, Nat.zero_mod] at hm₁
      exact Nat.dvd_of_mod_eq_zero hm₁.symm
    · intro hdvd
      have hz : 0 ∈ (range s₁).filter (fun x => (x * (r * s₂)) % s₁ = h % s₁) := by
        refine mem_filter.mpr ⟨mem_range.mpr hs₁, ?_⟩
        rw [zero_mul, Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdvd]
      rw [hsol₁, mem_singleton] at hz
      exact hz.symm
  · constructor
    · intro hz
      rw [hz, zero_mul, Nat.zero_mod] at hm₂
      exact Nat.dvd_of_mod_eq_zero hm₂.symm
    · intro hdvd
      have hz : 0 ∈ (range s₂).filter (fun x => (x * (r * s₁)) % s₂ = h % s₂) := by
        refine mem_filter.mpr ⟨mem_range.mpr hs₂, ?_⟩
        rw [zero_mul, Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdvd]
      rw [hsol₂, mem_singleton] at hz
      exact hz.symm
  · let M := h₀ * (s₁ * s₂) + h₁ * (r * s₂) + h₂ * (r * s₁)
    have eq_r : Nat.ModEq r h M := by
      have hM : Nat.ModEq r M (h₀ * (s₁ * s₂) + 0 + 0) := by
        refine Nat.ModEq.add (Nat.ModEq.add rfl ?_) ?_
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₁ * s₂, by ring⟩
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₂ * s₁, by ring⟩
      have hM' : Nat.ModEq r (h₀ * (s₁ * s₂)) M := by simpa only [add_zero] using hM.symm
      exact (show Nat.ModEq r h (h₀ * (s₁ * s₂)) from hm₀.symm).trans hM'
    have eq_s₁ : Nat.ModEq s₁ h M := by
      have hM : Nat.ModEq s₁ M (0 + h₁ * (r * s₂) + 0) := by
        refine Nat.ModEq.add (Nat.ModEq.add ?_ rfl) ?_
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₀ * s₂, by ring⟩
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₂ * r, by ring⟩
      have hM' : Nat.ModEq s₁ (h₁ * (r * s₂)) M := by simpa only [zero_add, add_zero] using hM.symm
      exact (show Nat.ModEq s₁ h (h₁ * (r * s₂)) from hm₁.symm).trans hM'
    have eq_s₂ : Nat.ModEq s₂ h M := by
      have hM : Nat.ModEq s₂ M (0 + 0 + h₂ * (r * s₁)) := by
        refine Nat.ModEq.add (Nat.ModEq.add ?_ ?_) rfl
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₀ * s₁, by ring⟩
        · exact Nat.modEq_zero_iff_dvd.mpr ⟨h₁ * r, by ring⟩
      have hM' : Nat.ModEq s₂ (h₂ * (r * s₁)) M := by simpa only [zero_add] using hM.symm
      exact (show Nat.ModEq s₂ h (h₂ * (r * s₁)) from hm₂.symm).trans hM'
    have eq_rs₁ : Nat.ModEq (r * s₁) h M :=
      (Nat.modEq_and_modEq_iff_modEq_mul hrs₁).mp ⟨eq_r, eq_s₁⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hrs₂.mul_left hs₁s₂)).mp ⟨eq_rs₁, eq_s₂⟩

theorem wHat_crt_kloosterman_factorization
    (r s₁ s₂ c k₁ k₂ h : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂)
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂)) :
    (∃ h₀ < r, ∃ h₁ < s₁, ∃ h₂ < s₂,
      (h₁ = 0 ↔ s₁ ∣ h) ∧
      (h₂ = 0 ↔ s₂ ∣ h) ∧
      wHat r s₁ s₂ c k₁ k₂ h =
        rPhaseFactor r c k₁ h₀ * sKloostermanFactor s₁ c k₁ h₁ * sKloostermanFactor s₂ c k₂ h₂ ∧
      ‖rPhaseFactor r c k₁ h₀‖ = 1 ∧
      ‖sKloostermanFactor s₁ c k₁ h₁‖ ≤ 2 ∧
      ‖sKloostermanFactor s₂ c k₂ h₂‖ ≤ 2) ∧
    ‖wHat r s₁ s₂ c k₁ k₂ h‖ ≤ 4 := by
  obtain ⟨h₀, hh₀, h₁, hh₁, h₂, hh₂, hd₁, hd₂, hmod⟩ :=
    br_crt_freq_decomp hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ h
  have hQ : 0 < r * s₁ * s₂ := mul_pos (mul_pos hr hs₁) hs₂
  have hfactor : wHat r s₁ s₂ c k₁ k₂ h =
      rPhaseFactor r c k₁ h₀ * sKloostermanFactor s₁ c k₁ h₁ * sKloostermanFactor s₂ c k₂ h₂ := by
    unfold wHat
    have hphase (b : ℕ) :
        star (eMod (r * s₁ * s₂) (h * b)) =
          star (eMod r (h₀ * (b % r))) *
          star (eMod s₁ (h₁ * (b % s₁))) *
          star (eMod s₂ (h₂ * (b % s₂))) := by
      rw [br_eMod_modEq hQ (hmod.mul_right b)]
      have hexp :
          (h₀ * (s₁ * s₂) + h₁ * (r * s₂) + h₂ * (r * s₁)) * b =
            (s₁ * s₂) * (h₀ * b) + (r * s₂) * (h₁ * b) + (r * s₁) * (h₂ * b) := by ring
      rw [hexp, br_eMod_add, br_eMod_add]
      have p0 : eMod (r * s₁ * s₂) ((s₁ * s₂) * (h₀ * b)) = eMod r (h₀ * (b % r)) := by
        rw [show r * s₁ * s₂ = (s₁ * s₂) * r by ring,
          br_eMod_cancel_left (mul_pos hs₁ hs₂),
          br_eMod_modEq hr ((Nat.mod_modEq b r).mul_left h₀)]
      have p1 : eMod (r * s₁ * s₂) ((r * s₂) * (h₁ * b)) = eMod s₁ (h₁ * (b % s₁)) := by
        rw [show r * s₁ * s₂ = (r * s₂) * s₁ by ring,
          br_eMod_cancel_left (mul_pos hr hs₂),
          br_eMod_modEq hs₁ ((Nat.mod_modEq b s₁).mul_left h₁)]
      have p2 : eMod (r * s₁ * s₂) ((r * s₁) * (h₂ * b)) = eMod s₂ (h₂ * (b % s₂)) := by
        rw [br_eMod_cancel_left (mul_pos hr hs₁),
          br_eMod_modEq hs₂ ((Nat.mod_modEq b s₂).mul_left h₂)]
      rw [p0, p1, p2, star_mul, star_mul]
      ring
    let Fr (x : ℕ) : ℂ :=
      (if (x * k₁) % r = c % r then (1 : ℂ) else 0) * star (eMod r (h₀ * x))
    let Fs₁ (y : ℕ) : ℂ :=
      ((if (y * k₁) % s₁ = c % s₁ then (1 : ℂ) else 0) -
        (if Nat.Coprime y s₁ then (1 : ℂ) else 0) / (Nat.totient s₁ : ℂ)) *
      star (eMod s₁ (h₁ * y))
    let Fs₂ (z : ℕ) : ℂ :=
      ((if (z * k₂) % s₂ = c % s₂ then (1 : ℂ) else 0) -
        (if Nat.Coprime z s₂ then (1 : ℂ) else 0) / (Nat.totient s₂ : ℂ)) *
      star (eMod s₂ (h₂ * z))
    have hterm (b : ℕ) :
        (if (b * k₁) % r = c % r then (1 : ℂ) else 0) *
        ((if (b * k₁) % s₁ = c % s₁ then (1 : ℂ) else 0) -
          (if Nat.Coprime b s₁ then (1 : ℂ) else 0) / (Nat.totient s₁ : ℂ)) *
        ((if (b * k₂) % s₂ = c % s₂ then (1 : ℂ) else 0) -
          (if Nat.Coprime b s₂ then (1 : ℂ) else 0) / (Nat.totient s₂ : ℂ)) *
        star (eMod (r * s₁ * s₂) (h * b)) =
        (Fr (b % r) * Fs₁ (b % s₁)) * Fs₂ (b % s₂) := by
      have mr : (b * k₁) % r = ((b % r) * k₁) % r := ((Nat.mod_modEq b r).mul_right k₁).symm
      have ms₁ : (b * k₁) % s₁ = ((b % s₁) * k₁) % s₁ := ((Nat.mod_modEq b s₁).mul_right k₁).symm
      have ms₂ : (b * k₂) % s₂ = ((b % s₂) * k₂) % s₂ := ((Nat.mod_modEq b s₂).mul_right k₂).symm
      have cs₁ : Nat.Coprime b s₁ ↔ Nat.Coprime (b % s₁) s₁ := by
        change b.gcd s₁ = 1 ↔ (b % s₁).gcd s₁ = 1
        rw [(Nat.mod_modEq b s₁).gcd_eq]
      have cs₂ : Nat.Coprime b s₂ ↔ Nat.Coprime (b % s₂) s₂ := by
        change b.gcd s₂ = 1 ↔ (b % s₂).gcd s₂ = 1
        rw [(Nat.mod_modEq b s₂).gcd_eq]
      rw [hphase b, mr, ms₁, ms₂]
      simp only [Fr, Fs₁, Fs₂, cs₁, cs₂]
      ring
    calc
      _ = ∑ b ∈ range ((r * s₁) * s₂),
          (fun u => Fr (u % r) * Fs₁ (u % s₁)) (b % (r * s₁)) * Fs₂ (b % s₂) := by
        refine sum_congr rfl fun b _ => ?_
        dsimp only
        rw [Nat.mod_mod_of_dvd b (dvd_mul_right r s₁),
          Nat.mod_mod_of_dvd b (dvd_mul_left s₁ r)]
        exact hterm b
      _ = (∑ u ∈ range (r * s₁), Fr (u % r) * Fs₁ (u % s₁)) * ∑ z ∈ range s₂, Fs₂ z :=
        br_sum_crt (mul_pos hr hs₁) hs₂ (hrs₂.mul_left hs₁s₂) (fun u => Fr (u % r) * Fs₁ (u % s₁)) Fs₂
      _ = rPhaseFactor r c k₁ h₀ * sKloostermanFactor s₁ c k₁ h₁ * sKloostermanFactor s₂ c k₂ h₂ := by
        rw [br_sum_crt hr hs₁ hrs₁ Fr Fs₁]
        rfl
  obtain ⟨hk₁r, hk₁s⟩ := Nat.coprime_mul_iff_right.mp hk₁
  have hk₂s : Nat.Coprime k₂ s₂ := (Nat.coprime_mul_iff_right.mp hk₂).2
  have hn₀ := br_rPhase_norm hr hk₁r (c := c) (h₀ := h₀)
  have hn₁ := br_sKloosterman_norm hs₁ hk₁s (c := c) (t := h₁)
  have hn₂ := br_sKloosterman_norm hs₂ hk₂s (c := c) (t := h₂)
  have hnorm4 : ‖wHat r s₁ s₂ c k₁ k₂ h‖ ≤ 4 := by
    rw [hfactor, norm_mul, norm_mul, hn₀, one_mul]
    have hpos₁ : 0 ≤ ‖sKloostermanFactor s₁ c k₁ h₁‖ := norm_nonneg _
    have hpos₂ : 0 ≤ ‖sKloostermanFactor s₂ c k₂ h₂‖ := norm_nonneg _
    nlinarith
  exact ⟨⟨h₀, hh₀, h₁, hh₁, h₂, hh₂, hd₁, hd₂, hfactor, hn₀, hn₁, hn₂⟩, hnorm4⟩

theorem sawRem_fourier_l1_envelope
    (N₀ r s₁ s₂ c k₁ k₂ : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂)
    (hc : Nat.Coprime c (r * s₁ * s₂))
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂)) (hk : k₁ % r = k₂ % r) :
    |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤
      (8 : ℝ) * (1 + Real.log ((r * s₁ * s₂ : ℕ) : ℝ)) := by
  let Q := r * s₁ * s₂
  have hQ : 0 < Q := mul_pos (mul_pos hr hs₁) hs₂
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hfour := sawRem_fourier_kloosterman_expansion.2.1 N₀ r s₁ s₂ c k₁ k₂
    hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ hc hk₁ hk₂ hk
  have hgeom := sawRem_fourier_kloosterman_expansion.2.2 Q N₀ hQ
  have hcast : |sawRem N₀ r s₁ s₂ c k₁ k₂| = ‖(sawRem N₀ r s₁ s₂ c k₁ k₂ : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hcast, hfour, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  let F := (Finset.Ico 1 Q).filter (fun h => ¬ (s₁ ∣ h) ∧ ¬ (s₂ ∣ h))
  have hsum :
      ‖∑ h ∈ F, (∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)) * wHat r s₁ s₂ c k₁ k₂ h‖ ≤
        (4 : ℝ) * ∑ h ∈ Finset.Ico 1 Q, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖ := by
    calc
      _ ≤ ∑ h ∈ F, ‖(∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)) * wHat r s₁ s₂ c k₁ k₂ h‖ :=
        norm_sum_le _ _
      _ ≤ ∑ h ∈ F, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖ * 4 := by
        refine sum_le_sum fun h _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (wHat_crt_kloosterman_factorization r s₁ s₂ c k₁ k₂ h
            hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ hk₁ hk₂).2 (norm_nonneg _)
      _ ≤ ∑ h ∈ Finset.Ico 1 Q, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖ * 4 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by rw [← sum_mul, mul_comm]
  calc
    1 / (Q : ℝ) * ‖∑ h ∈ F, (∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)) * wHat r s₁ s₂ c k₁ k₂ h‖
      ≤ 1 / (Q : ℝ) * ((4 : ℝ) * ((2 : ℝ) * (Q : ℝ) * (1 + Real.log (Q : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (8 : ℝ) * (1 + Real.log (Q : ℝ)) := by
        field_simp [hQpos.ne']
        ring

theorem two_fifths_short_modulus_power_saving (A C : ℝ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 ≤ X ∧
      (1 + Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 5) *
        (C * (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let K : ℝ := max 0 A + 6
  have hK : 0 < K := by positivity
  let C₀ : ℝ := max 1 C
  have hC₀ : 0 < C₀ := by positivity
  let δ : ℝ := 1 / (20 * K)
  have hδ : 0 < δ := by positivity
  let M : ℝ := 16 * C₀ / δ ^ K
  have hM : 0 < M := by positivity
  refine ⟨max 3 (Nat.ceil (M ^ (20 : ℝ))), fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hX
  refine ⟨by omega, ?_⟩
  have hXM : Nat.ceil (M ^ (20 : ℝ)) ≤ X := (le_max_right 3 _).trans hX
  have hxpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hexp1 : Real.exp 1 < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (X : ℝ) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hlogA_pos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hlogpos A
  by_cases hCneg : C ≤ 0
  · have hnonpos :
        (1 + Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 5) *
          (C * (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2) ≤ 0 := by
      have p1 : 0 ≤ (1 + Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 5) := by positivity
      have p2 : C * (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hCneg (by positivity)) (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos p1 p2
    exact hnonpos.trans (by positivity)
  · have hlog_ub : Real.log (X : ℝ) ≤ (X : ℝ) ^ δ / δ := by
      have h1 : δ * Real.log (X : ℝ) ≤ (X : ℝ) ^ δ := by
        rw [← Real.log_rpow hxpos]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)]
      exact (le_div_iff₀ hδ).mpr (by linarith)
    have hlogK_ub : (Real.log (X : ℝ)) ^ K ≤ (X : ℝ) ^ ((1 : ℝ) / 20) / δ ^ K := by
      calc
        (Real.log (X : ℝ)) ^ K ≤ ((X : ℝ) ^ δ / δ) ^ K :=
          Real.rpow_le_rpow hlogpos.le hlog_ub hK.le
        _ = ((X : ℝ) ^ δ) ^ K / δ ^ K := Real.div_rpow (by positivity) hδ.le K
        _ = (X : ℝ) ^ (δ * K) / δ ^ K := by rw [← Real.rpow_mul hxpos.le]
        _ = (X : ℝ) ^ ((1 : ℝ) / 20) / δ ^ K := by
          congr 2
          show 1 / (20 * K) * K = 1 / 20
          field_simp [hK.ne']
    have h1plus : (1 + Real.log (X : ℝ)) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ ((4 : ℕ) : ℝ) := by
      have hle : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
      have hp : (1 + Real.log (X : ℝ)) ^ 4 ≤ (2 * Real.log (X : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hle 4
      calc
        (1 + Real.log (X : ℝ)) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
          linarith [hp, (show (2 * Real.log (X : ℝ)) ^ 4 = 16 * (Real.log (X : ℝ)) ^ 4 by ring)]
        _ = 16 * (Real.log (X : ℝ)) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    have hlogA_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (max 0 A) :=
      Real.rpow_le_rpow_of_exponent_le hlog1.le (le_max_right 0 A)
    have hlogs :
        (1 + Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A ≤
          16 * (Real.log (X : ℝ)) ^ K := by
      calc
        (1 + Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
          ≤ (16 * (Real.log (X : ℝ)) ^ ((4 : ℕ) : ℝ)) * (Real.log (X : ℝ)) ^ ((2 : ℕ) : ℝ) *
              (Real.log (X : ℝ)) ^ (max 0 A) := by
            have h2 : (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ ((2 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            rw [h2]
            refine mul_le_mul (mul_le_mul_of_nonneg_right h1plus (by positivity))
              hlogA_le (by positivity) (by positivity)
        _ = 16 * ((Real.log (X : ℝ)) ^ ((4 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ ((2 : ℕ) : ℝ) *
              (Real.log (X : ℝ)) ^ (max 0 A)) := by ring
        _ = 16 * (Real.log (X : ℝ)) ^ K := by
          rw [← Real.rpow_add hlogpos, ← Real.rpow_add hlogpos]
          congr 2
          show ((4 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + max 0 A = max 0 A + 6
          push_cast
          ring
    have hMx : M ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := by
      have hceil : M ^ (20 : ℝ) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hXM)
      calc
        M = (M ^ (20 : ℝ)) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_mul hM.le]
          norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hceil (by positivity)
    have hCle : C ≤ C₀ := le_max_right 1 C
    rw [le_div_iff₀ hlogA_pos]
    calc
      (1 + Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 5) *
          (C * (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ)) ^ A
        = C * ((X : ℝ) ^ ((2 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 2)) *
            ((1 + Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ C₀ * (X : ℝ) ^ ((9 : ℝ) / 10) * (16 * (Real.log (X : ℝ)) ^ K) := by
        have hx9 : (X : ℝ) ^ ((2 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [← Real.rpow_add hxpos]
          norm_num
        rw [hx9]
        refine mul_le_mul (mul_le_mul_of_nonneg_right hCle (by positivity))
          hlogs (by positivity) (by positivity)
      _ ≤ C₀ * (X : ℝ) ^ ((9 : ℝ) / 10) * (16 * ((X : ℝ) ^ ((1 : ℝ) / 20) / δ ^ K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogK_ub (by positivity)) (by positivity)
      _ = M * ((X : ℝ) ^ ((9 : ℝ) / 10) * (X : ℝ) ^ ((1 : ℝ) / 20)) := by
        show C₀ * _ * (16 * (_ / δ ^ K)) = (16 * C₀ / δ ^ K) * _
        ring
      _ = M * (X : ℝ) ^ ((19 : ℝ) / 20) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((19 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right hMx (by positivity)
      _ = (X : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num

end

end DispersionFixedClass
