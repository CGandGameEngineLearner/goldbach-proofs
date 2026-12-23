import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_027
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_024

section BaysSec_242




 



































































































































































 

 public section

open Finset Module

universe u v

noncomputable section

namespace NumberField.PenultimateMinimum

 
set_option maxHeartbeats 800000 in
theorem le_mul_of_le_mul_div_add_one {ε Scard Qlow D q dh Mh K₁ C₅ C₅' L : ℝ}
    (hε : 0 < ε) (hS : 0 < Scard) (hQlow : 0 < Qlow) (hD : 0 < D) (hq : 0 < q)
    (hQq : Qlow ≤ q) (hMh : 0 ≤ Mh) (hC₅ : C₅ ≤ C₅') (hC₅0 : 0 ≤ C₅')
    (hQbig : 8 * Scard * (K₁ + C₅') / ε ≤ Qlow) (hDbig : 8 * Scard * K₁ / ε ≤ D)
    (hlow : ε * q / (4 * Scard) - C₅ ≤ Mh) (hdh : D / q ≤ dh)
    (hL : L ≤ K₁ * (D / Qlow + 1)) :
    L ≤ dh * Mh := by
  have hεne : ε ≠ 0 := hε.ne'
  have hSne : Scard ≠ 0 := hS.ne'
  have hQne : Qlow ≠ 0 := hQlow.ne'
  have hqne : q ≠ 0 := hq.ne'
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD hQlow).le
  have hDq0 : (0 : ℝ) ≤ D / q := (div_pos hD hq).le
  have h8S : (0 : ℝ) < 8 * Scard := by linarith
  set G : ℝ := ε / (8 * Scard) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8S
  have hKQ : K₁ + C₅' ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQbig hG0.le
    have he : G * (8 * Scard * (K₁ + C₅') / ε) = K₁ + C₅' := by rw [hGdef]; field_simp
    rwa [he] at h
  have hKD : K₁ ≤ G * D := by
    have h := mul_le_mul_of_nonneg_left hDbig hG0.le
    have he : G * (8 * Scard * K₁ / ε) = K₁ := by rw [hGdef]; field_simp
    rwa [he] at h
  have hprod : (K₁ + C₅') * (D / Qlow) ≤ G * D := by
    have h1 : (K₁ + C₅') * (D / Qlow) ≤ G * Qlow * (D / Qlow) :=
      mul_le_mul_of_nonneg_right hKQ hr0
    have h2 : G * Qlow * (D / Qlow) = G * D := by field_simp
    rwa [h2] at h1
  have heq : D / q * (ε * q / (4 * Scard) - C₅) = 2 * (G * D) - D / q * C₅ := by
    rw [hGdef]; field_simp; ring
  have hCb : D / q * C₅ ≤ C₅' * (D / Qlow) := by
    have h1 : D / q * C₅ ≤ D / q * C₅' := mul_le_mul_of_nonneg_left hC₅ hDq0
    have h2 : D / q ≤ D / Qlow := div_le_div_of_nonneg_left hD.le hQlow hQq
    have h3 : D / q * C₅' ≤ D / Qlow * C₅' := mul_le_mul_of_nonneg_right h2 hC₅0
    calc D / q * C₅ ≤ D / q * C₅' := h1
      _ ≤ D / Qlow * C₅' := h3
      _ = C₅' * (D / Qlow) := by ring
  have hstep2 : D / q * (ε * q / (4 * Scard) - C₅) ≤ D / q * Mh :=
    mul_le_mul_of_nonneg_left hlow hDq0
  have hstep1 : D / q * Mh ≤ dh * Mh := mul_le_mul_of_nonneg_right hdh hMh
  linarith only [hL, hprod, hKD, heq, hCb, hstep2, hstep1]


 
set_option maxHeartbeats 800000 in
theorem not_of_key_inequality {tw n₁ m₁ Ca Cb C₂ Hb bl Ls Dsum D Qlow rr lg ε Qsum AW mixed
    Ph : ℝ}
    (htw0 : 0 ≤ tw) (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hCb0 : 0 ≤ Cb)
    (hDsum0 : 0 ≤ Dsum) (hD0 : 0 < D) (hε : 0 < ε) (hrr0 : 0 ≤ rr) (hrr : rr * Qlow = D)
    (hCa : Ca = 2 * tw * n₁) (hCble : tw * bl + C₂ + 2 * Hb ≤ Cb)
    (hLsle : Ls ≤ m₁ * lg) (hDsumle : Dsum ≤ m₁ * (rr + 1)) (hPh : Ph ≤ C₂ * Dsum)
    (hQlowCb : 8 * n₁ * Cb / ε ≤ Qlow) (hmix : mixed ≤ -(m₁ * ε / (4 * n₁)))
    (hkey : 0 ≤ 2 * tw * n₁ * Ls + tw * Dsum * bl + Ph + 2 * Dsum * Hb + D * mixed + Qsum * AW)
    (hDlog : Ca * lg + (Cb + Qsum * AW / m₁) < ε / (8 * n₁) * D) :
    False := by
  subst hCa
  have hεne : ε ≠ 0 := hε.ne'
  have hn₁ne : n₁ ≠ 0 := hn₁.ne'
  have hm₁ne : m₁ ≠ 0 := hm₁.ne'
  have h8n : (0 : ℝ) < 8 * n₁ := by linarith
  set G : ℝ := ε / (8 * n₁) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8n
  have h1 : 2 * tw * n₁ * Ls ≤ 2 * tw * n₁ * (m₁ * lg) :=
    mul_le_mul_of_nonneg_left hLsle (by positivity)
  have h2 : tw * Dsum * bl + Ph + 2 * Dsum * Hb ≤ Dsum * Cb := by
    have hA : Dsum * (tw * bl + C₂ + 2 * Hb) ≤ Dsum * Cb :=
      mul_le_mul_of_nonneg_left hCble hDsum0
    linarith only [hA, hPh]
  have h3 : Dsum * Cb ≤ m₁ * (rr + 1) * Cb := mul_le_mul_of_nonneg_right hDsumle hCb0
  have h4 : D * mixed ≤ D * -(m₁ * ε / (4 * n₁)) := mul_le_mul_of_nonneg_left hmix hD0.le
  have hCbG : Cb ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQlowCb hG0.le
    have he : G * (8 * n₁ * Cb / ε) = Cb := by rw [hGdef]; field_simp
    rwa [he] at h
  have h5 : Cb * rr ≤ G * D := by
    have h := mul_le_mul_of_nonneg_right hCbG hrr0
    rwa [show G * Qlow * rr = G * D by rw [← hrr]; ring] at h
  have h6 : m₁ * (Cb * rr) ≤ m₁ * (G * D) := mul_le_mul_of_nonneg_left h5 hm₁.le
  have h7 := mul_lt_mul_of_pos_left hDlog hm₁
  have he7 : m₁ * (2 * tw * n₁ * lg + (Cb + Qsum * AW / m₁))
      = 2 * tw * n₁ * (m₁ * lg) + m₁ * Cb + Qsum * AW := by field_simp; ring
  rw [he7] at h7
  have he8 : m₁ * (G * D) = m₁ * (ε / (8 * n₁) * D) := by rw [hGdef]
  have hmixeq : D * -(m₁ * ε / (4 * n₁)) = -(2 * (m₁ * (G * D))) := by
    rw [hGdef]; field_simp; ring
  rw [hmixeq] at h4
  rw [← he8] at h7
  linarith only [hkey, h1, h2, h3, h4, h6, h7]


 
set_option maxHeartbeats 800000 in
theorem two_mul_mul_le_div {ε AW η n : ℝ} (hε : 0 < ε) (hAW : 0 ≤ AW) (hn : 0 ≤ n)
    (hη0 : 0 < η) (hle : η ≤ ε / (8 * (n + 1) ^ 2 * (AW + 1))) :
    2 * n * η * AW ≤ ε / (4 * (n + 1)) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hA1 : (0 : ℝ) < AW + 1 := by linarith
  have hn1ne : n + 1 ≠ 0 := hn1.ne'
  have hA1ne : AW + 1 ≠ 0 := hA1.ne'
  have hηAW : (0 : ℝ) ≤ η * AW := mul_nonneg hη0.le hAW
  have hs1 : 2 * n * η * AW ≤ 2 * (n + 1) * (η * AW) := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) * n ≤ 2 * (n + 1) by linarith) hηAW
    linarith only [h]
  have hs2 : 2 * (n + 1) * (η * AW)
      ≤ 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hAW) (by linarith)
  have heq : 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW)
      = ε / (4 * (n + 1)) * (AW / (AW + 1)) := by field_simp; ring
  have h3 : AW / (AW + 1) ≤ 1 := by rw [div_le_one hA1]; linarith
  have h4 : (0 : ℝ) ≤ ε / (4 * (n + 1)) := by positivity
  have h5 : ε / (4 * (n + 1)) * (AW / (AW + 1)) ≤ ε / (4 * (n + 1)) * 1 :=
    mul_le_mul_of_nonneg_left h3 h4
  linarith only [hs1, hs2, heq, h5]

 
set_option maxHeartbeats 800000 in
theorem ceil_div_le_mul_ceil_div {σ D a b : ℝ} (hσ0 : 0 < σ) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * σ⁻¹ * a ≤ b) (hDa : 2 * a ≤ σ * D) :
    ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := by
  have hσne : σ ≠ 0 := hσ0.ne'
  have hane : a ≠ 0 := ha.ne'
  have hqsσ : 2 * a ≤ σ * b := by
    have h0 := mul_le_mul_of_nonneg_left hab hσ0.le
    rwa [show σ * (2 * σ⁻¹ * a) = 2 * a by field_simp] at h0
  have hqc2 : (0 : ℝ) < 2 * a := by linarith
  have hdiv : D / b ≤ σ * D / (2 * a) := by
    rw [div_le_div_iff₀ hb hqc2]
    have h := mul_le_mul_of_nonneg_left hqsσ hD.le
    linarith only [h]
  have h1 : ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := (Nat.ceil_lt_add_one (div_pos hD hb).le).le
  have h2 : D / a ≤ ((⌈D / a⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : (1 : ℝ) ≤ σ * D / (2 * a) := by rw [le_div_iff₀ hqc2]; linarith
  calc ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := h1
    _ ≤ σ * D / (2 * a) + σ * D / (2 * a) := by linarith
    _ = σ * (D / a) := by field_simp; ring
    _ ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hσ0.le

 
set_option maxHeartbeats 800000 in
theorem log_box_eq {ι ρ : Type*} [Fintype ι] [Fintype ρ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hcardρ : Fintype.card ρ = n) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Real.log ((∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ^ 2
        * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      = 2 * (((n : ℝ) + 1) * ∑ h, Real.log ((d h : ℝ) + 1))
        + (∑ h, (d h : ℝ)) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  have hne : ∀ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1) ≠ 0 := fun p ↦ by positivity
  have hprodne : (∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ hne p
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbaseeq : (2 * (Fintype.card ι : ℝ) * (Fintype.card ρ : ℝ))
      = 2 * ((n : ℝ) + 1) * (n : ℝ) := by
    rw [hcard, hcardρ]; push_cast; ring
  have hbasepos : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (n : ℝ) :=
    mul_pos (by linarith) (by linarith)
  rw [hbaseeq, Real.log_mul (pow_ne_zero 2 hprodne) (pow_ne_zero _ hbasepos.ne'), Real.log_pow,
    Real.log_pow, Real.log_prod (fun p _ ↦ hne p), Fintype.sum_prod_type]
  have hinner : ∀ h : Fin (m + 1), ∑ _i : ι, Real.log ((d h : ℝ) + 1)
      = ((n : ℝ) + 1) * Real.log ((d h : ℝ) + 1) := by
    intro h
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun h _ ↦ hinner h, ← Finset.mul_sum]
  push_cast
  ring






 
set_option maxHeartbeats 800000 in
theorem sum_mul_le_of_pattern {ι : Type*} [Fintype ι] [Nonempty ι] {c ρ : ι → ℝ}
    {m₁ η t : ℝ} (hlo : ∀ j, m₁ / Fintype.card ι - 2 * m₁ * η < ρ j)
    (hup : ∑ j, ρ j ≤ m₁) (hdown : m₁ - t ≤ ∑ j, ρ j) (ht : t ≤ m₁ * η) :
    ∑ j, c j * ρ j ≤ m₁ / Fintype.card ι * ∑ j, c j + m₁ * η * rowDev c := by
  rw [rowDev]
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set s : ℝ := ⨆ i, c i with hs
  have hcs : ∀ j, c j ≤ s := fun j ↦ le_ciSup (Finite.bddAbove_range c) j
  set lo : ℝ := m₁ / N - 2 * m₁ * η with hlodef
  have hNlo : N * lo = m₁ - 2 * N * m₁ * η := by rw [hlodef]; field_simp
  have h1 : ∑ j, c j * ρ j = ∑ j, c j * (ρ j - lo) + lo * ∑ j, c j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j, c j * (ρ j - lo) ≤ s * (∑ j, ρ j - N * lo) := by
    have h : ∑ j, c j * (ρ j - lo) ≤ ∑ j, s * (ρ j - lo) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcs j) (by linarith [hlo j])
    refine h.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have e2 : m₁ / N * ∑ j, c j = lo * ∑ j, c j + 2 * m₁ * η * ∑ j, c j := by rw [hlodef]; ring
  rcases le_total 0 s with hs0 | hs0
  · rw [max_eq_right (by linarith)]
    have h3 : s * (∑ j, ρ j - N * lo) ≤ s * (m₁ - N * lo) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have e3 : s * (m₁ - N * lo) = 2 * N * m₁ * η * s := by rw [hNlo]; ring
    nlinarith
  · rw [max_eq_left (by linarith)]
    have h3 : s * (∑ j, ρ j - N * lo) ≤ s * (m₁ - t - N * lo) :=
      mul_le_mul_of_nonpos_left (by linarith) hs0
    have e3 : s * (m₁ - t - N * lo) = 2 * N * m₁ * η * s - t * s := by rw [hNlo]; ring
    have h4 : 0 ≤ (m₁ * η - t) * -s := mul_nonneg (by linarith) (by linarith)
    nlinarith

end NumberField.PenultimateMinimum

namespace Set






 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_Ico_of_not_exists_chain {T : Set ℝ} {a₀ R : ℝ} (ha₀ : 0 < a₀)
    (hT : ∀ x ∈ T, a₀ ≤ x) :
    ∀ m : ℕ, (¬ ∃ s : Fin (m + 1) → ℝ, (∀ j, s j ∈ T) ∧
        ∀ j : Fin m, R * s j.castSucc ≤ s j.succ) →
      ∃ k ≤ m, ∃ t : Fin k → ℝ, (∀ i, a₀ ≤ t i) ∧ ∀ x ∈ T, ∃ i, t i ≤ x ∧ x < 2 * R * t i := by
  intro m
  induction m generalizing T with
  | zero =>
      intro hchain
      refine ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun x hx ↦ ?_⟩
      exact absurd ⟨fun _ ↦ x, fun _ ↦ hx, fun j ↦ j.elim0⟩ hchain
  | succ m ih =>
      intro hchain
      rcases T.eq_empty_or_nonempty with hT0 | hTne
      · exact ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun x hx ↦ by simp [hT0] at hx⟩
      have hbdd : BddBelow T := ⟨a₀, hT⟩
      set a := sInf T with hadef
      have ha : a₀ ≤ a := le_csInf hTne hT
      obtain ⟨t₀, ht₀, ht₀a⟩ := exists_lt_of_csInf_lt hTne (by linarith : a < 2 * a)
      obtain ⟨k, hk, t, hta, ht⟩ := ih (T := {x ∈ T | R * t₀ ≤ x}) (fun x hx ↦ hT x hx.1)
        fun ⟨s, hsT, hs⟩ ↦ by
          refine hchain ⟨Fin.cons t₀ s, fun j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.cases ?_ (fun j ↦ ?_) j
            · simpa using ht₀
            · simpa using (hsT j).1
          · refine Fin.cases ?_ (fun j ↦ ?_) j
            · simpa using (hsT 0).2
            · simpa [← Fin.succ_castSucc] using hs j
      refine ⟨k + 1, by omega, Fin.cons a t, fun i ↦ Fin.cases ha (fun i ↦ hta i) i,
        fun x hx ↦ ?_⟩
      by_cases hRx : R * t₀ ≤ x
      · obtain ⟨i, hi⟩ := ht x ⟨hx, hRx⟩
        exact ⟨i.succ, by simpa using hi⟩
      · push Not at hRx
        have hx0 : 0 < x := lt_of_lt_of_le ha₀ (hT x hx)
        have ht₀0 : 0 < t₀ := lt_of_lt_of_le ha₀ (hT t₀ ht₀)
        have hR : 0 ≤ R := by
          by_contra hR
          push Not at hR
          nlinarith
        refine ⟨0, ?_⟩
        simp only [Fin.cons_zero]
        refine ⟨csInf_le hbdd hx, lt_of_lt_of_le hRx ?_⟩
        nlinarith

end Set

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*}

 
set_option maxHeartbeats 800000 in
theorem exists_basis_subset [Finite ι] {V : Submodule K (ι → K)} {s : Set (ι → K)}
    (hs : Submodule.span K s = V) {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ y : Fin n → ι → K, LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V ∧ ∀ l, y l ∈ s := by
  classical
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have hfin : t.Finite := hli.finite
  have : Fintype t := hfin.fintype
  have hspanV : Submodule.span K t = V := by rw [hspan, hs]
  have hcard : Fintype.card t = n := by
    rw [← hn, ← hspanV, finrank_span_set_eq_card hli]
    exact (Set.toFinset_card t).symm
  obtain ⟨e⟩ : Nonempty (t ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨fun l ↦ (e.symm l : ι → K), hli.comp e.symm e.symm.injective, ?_, ?_⟩
  · rw [← hspanV]
    congr 1
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  · intro l
    exact hts (e.symm l).2

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Height.AdmissibleAbsValues K]

omit [DecidableEq ι] in

 
set_option maxHeartbeats 800000 in
theorem logHeight_eq_logHeight_of_forall_dotProduct {V : Submodule K (ι → K)} {ζ : ι → K}
    (hζ : ζ ≠ 0) (hV : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) :
    V.logHeight = Height.logHeight ζ := by
  classical
  set A : Matrix Unit ι K := fun _ ↦ ζ with hA
  have hker : LinearMap.ker A.mulVecLin = V := by
    ext x
    rw [LinearMap.mem_ker, hV x]
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      exact h
  have hrow : Submodule.span K (Set.range A.row) = Submodule.span K {ζ} := by
    congr 1
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact rfl
    · intro hx
      exact ⟨(), hx.symm ▸ rfl⟩
  have := Matrix.logHeight_ker_mulVecLin (K := K) A
  rw [hker, hrow, Submodule.logHeight_span_singleton hζ] at this
  exact this

end Submodule

namespace NumberField

open MvPolynomial Height exteriorPower PenultimateMinimum

variable {K : Type*} [Field K] [NumberField K] {ι : Type u} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι] in

 
set_option maxHeartbeats 800000 in
theorem logHeight_approxSpan_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ} {n : ℕ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1)) :
    ∃ C₆ : ℝ, ∀ Q : ℝ, 1 ≤ Q → Module.finrank K (approxSpan Sfin L cf Q) = n →
      (approxSpan Sfin L cf Q).logHeight
        ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
            + ∑ w ∈ Sfin, cMax cf w.1) * Real.log Q + C₆ := by
  obtain ⟨C, hC1, hC⟩ := exists_one_le_forall_mulHeight_plucker_le (c := cf) (n := n) hLinf hLfin
  refine ⟨Real.log C, fun Q hQ hrank ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain Sfin L cf Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan Sfin L cf Q := hyspan
  have hHeq : (approxSpan Sfin L cf Q).logHeight
      = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  have hH1 : 1 ≤ Height.mulHeight (plucker n y) := Height.one_le_mulHeight _
  rw [hHeq]
  refine le_trans (Real.log_le_log (by linarith) (hC Q hQ y hyli hymem)) (le_of_eq ?_)
  rw [Real.log_mul (by linarith : C ≠ 0) (Real.rpow_pos_of_pos hQ0 _).ne', Real.log_rpow hQ0]
  ring








 


 
noncomputable def subspaceEta (n : ℕ) (ε A : ℝ) : ℝ :=
  min 1 (ε / (8 * ((n : ℝ) + 1) ^ 2 * (A + 1)))



 
noncomputable def subspaceChainLength (n s : ℕ) (ε A : ℝ) : ℕ :=
  ⌈4 * Real.log (2 * ((n : ℝ) + 1) * s)
    / (((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2)⌉₊


 
noncomputable def subspaceRatio (n s : ℕ) (ε A : ℝ) : ℝ :=
  (subspaceEta n ε A / 4) ^ 2 ^ subspaceChainLength n s ε A

 
set_option maxHeartbeats 800000 in
theorem subspaceEta_pos {n : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) : 0 < subspaceEta n ε A :=
  lt_min zero_lt_one (div_pos hε (by positivity))

 
set_option maxHeartbeats 800000 in
theorem subspaceRatio_pos {n s : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    0 < subspaceRatio n s ε A :=
  pow_pos (div_pos (subspaceEta_pos hε hA) four_pos) _

 
set_option maxHeartbeats 800000 in
theorem subspaceRatio_le_one {n s : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    subspaceRatio n s ε A ≤ 1 := by
  have h0 := subspaceEta_pos (n := n) hε hA
  have h1 : subspaceEta n ε A ≤ 1 := min_le_left _ _
  exact pow_le_one₀ (by positivity) (by linarith)

set_option maxHeartbeats 800000 in
theorem subspaceChainLength_mono {n s s' : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hs : 1 ≤ s)
    (hss : s ≤ s') : subspaceChainLength n s ε A ≤ subspaceChainLength n s' ε A := by
  have hη := subspaceEta_pos (n := n) hε hA
  refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have : (s : ℝ) ≤ s' := by exact_mod_cast hss
  gcongr

set_option maxHeartbeats 800000 in
theorem subspaceRatio_anti {n s s' : ℕ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hs : 1 ≤ s)
    (hss : s ≤ s') : subspaceRatio n s' ε A ≤ subspaceRatio n s ε A := by
  have hη := subspaceEta_pos (n := n) hε hA
  have h1 : subspaceEta n ε A ≤ 1 := min_le_left _ _
  exact pow_le_pow_of_le_one (by positivity) (by linarith)
    (Nat.pow_le_pow_right two_pos (subspaceChainLength_mono hε hA hs hss))



 
set_option maxHeartbeats 800000 in
theorem subspaceChainLength_spec (n s : ℕ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    4 * Real.log (2 * (((n + 1) * s : ℕ) : ℝ)) < ((n : ℝ) + 1) * ((n : ℝ) + 2)
      * subspaceEta n ε A ^ 2 * ((subspaceChainLength n s ε A : ℝ) + 1) := by
  have hη := subspaceEta_pos (n := n) hε hA
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2 := by positivity
  have hmm : 4 * Real.log (2 * ((n : ℝ) + 1) * s)
      / (((n : ℝ) + 1) * ((n : ℝ) + 2) * subspaceEta n ε A ^ 2)
        < (subspaceChainLength n s ε A : ℝ) + 1 :=
    lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  rw [div_lt_iff₀ hpos] at hmm
  have e : 2 * (((n + 1) * s : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) * s := by push_cast; ring
  rw [e]
  linarith only [hmm, hpos]









 





 
structure RothParams where
   
  ratio : ℕ → ℕ → ℝ → ℝ → ℝ
   
  factor : ℕ → ℕ → ℝ → ℝ → ℝ
   
  shift : ℕ → ℕ → ℝ → ℝ → ℝ
  ratio_pos {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 < ratio n s ε A
  ratio_le_one {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → ratio n s ε A ≤ 1
  ratio_anti {n s s' : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 1 ≤ s → s ≤ s' →
    ratio n s' ε A ≤ ratio n s ε A
  factor_nonneg {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 ≤ factor n s ε A
  shift_nonneg {n s : ℕ} {ε A : ℝ} : 0 < ε → 0 ≤ A → 0 ≤ shift n s ε A






 
structure SubspaceRoth (K : Type v) [Field K] [NumberField K] extends RothParams where
   
  formIndex_le {ι : Type u} [Fintype ι] [DecidableEq ι] {n s : ℕ} {ε A : ℝ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hε : 0 < ε) (hA : 0 ≤ A)
    {d : Fin (subspaceChainLength n s ε A + 1) → ℕ} (hd : ∀ h, 1 ≤ d h)
    (hratio : ∀ h : Fin (subspaceChainLength n s ε A),
      (d h.succ : ℝ) ≤ ratio n s ε A * d h.castSucc)
    {P : MvPolynomial (Fin (subspaceChainLength n s ε A + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : MvPolynomial.IsMultiHomogeneous d P)
    {M : Fin (subspaceChainLength n s ε A + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, factor n s ε A * (P.logHeight + shift n s ε A
        * ((subspaceChainLength n s ε A : ℝ) + 1) * d 0 * Height.totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((subspaceChainLength n s ε A : ℝ) + 1) * subspaceEta n ε A / 2)


 
noncomputable def RothParams.bombieriGubler : RothParams where
  ratio := subspaceRatio
  factor n s ε A := n * (subspaceRatio n s ε A)⁻¹
  shift _ _ _ _ := 4
  ratio_pos := subspaceRatio_pos
  ratio_le_one := subspaceRatio_le_one
  ratio_anti := subspaceRatio_anti
  factor_nonneg hε hA := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (subspaceRatio_pos hε hA).le)
  shift_nonneg _ _ := by norm_num


 
noncomputable def SubspaceRoth.bombieriGubler (K : Type v) [Field K] [NumberField K] :
    SubspaceRoth.{u} K where
  toRothParams := RothParams.bombieriGubler
  formIndex_le {ι} _ _ n s ε A hn hcard hε hA d hd hratio P hP0 hP M hM hheight := by
    dsimp only [RothParams.bombieriGubler] at hratio hheight
    set m := subspaceChainLength n s ε A
    set η := subspaceEta n ε A
    set σ := subspaceRatio n s ε A
    have hη0 : 0 < η := subspaceEta_pos hε hA
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη40 : (0 : ℝ) < η / 4 := by linarith
    have hσ0 : 0 < σ := subspaceRatio_pos hε hA
    have hσ1 : σ ≤ 1 / 2 := by
      have h1 : σ ≤ (η / 4) ^ 1 :=
        pow_le_pow_of_le_one hη40.le (by linarith) Nat.one_le_two_pow
      rw [pow_one] at h1
      linarith
    have hσrpow : σ ^ ((1 / 2 : ℝ) ^ m) = η / 4 := by
      rw [show σ = (η / 4) ^ (2 ^ m) from rfl, ← Real.rpow_natCast (η / 4) (2 ^ m),
        ← Real.rpow_mul hη40.le]
      have hmul : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [hmul, Real.rpow_one]
    have h := MvPolynomial.formIndex_le_of_degree_ratio hn hcard hd hσ0 hσ1 hratio hP0 hP
      (fun h ↦ le_rfl) hM fun h ↦ (le_of_eq (by ring)).trans (hheight h)
    rw [hσrpow] at h
    exact h.trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))






 
def RothLemmaAt (K : Type v) [Field K] [NumberField K] (n m : ℕ) (η σ F g : ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], Fintype.card ι = n + 1 →
    ∀ {d : Fin (m + 1) → ℕ}, (∀ h, 1 ≤ d h) →
    (∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc) →
    ∀ {P : MvPolynomial (Fin (m + 1) × ι) K}, P ≠ 0 → MvPolynomial.IsMultiHomogeneous d P →
    ∀ {M : Fin (m + 1) → ι → K}, (∀ h, M h ≠ 0) →
    (∀ h, F * (P.logHeight + g * ((m : ℝ) + 1) * d 0 * Height.totalWeight K)
      ≤ d h * Height.logHeight (M h)) →
    MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2)


 
set_option maxHeartbeats 800000 in
theorem SubspaceRoth.rothLemmaAt (R : SubspaceRoth.{u} K) {n s : ℕ} {ε A : ℝ} (hn : 1 ≤ n)
    (hε : 0 < ε) (hA : 0 ≤ A) :
    RothLemmaAt.{u} K n (subspaceChainLength n s ε A) (subspaceEta n ε A) (R.ratio n s ε A)
      (R.factor n s ε A) (R.shift n s ε A) :=
  fun _ _ _ hcard _ hd hratio _ hP0 hP _ hM hheight ↦
    R.formIndex_le hn hcard hε hA hd hratio hP0 hP hM hheight

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in

 
noncomputable def formCount : ℕ :=
  (Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2).ncard

omit [DecidableEq ι] [LinearOrder ι] [Nonempty ι] in
 
set_option maxHeartbeats 800000 in
theorem formCount_le (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) :
    formCount Sfin L ≤ Fintype.card ι * (Fintype.card (InfinitePlace K) + #Sfin) := by
  classical
  rw [formCount, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_coe, mul_comm]

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in


 
noncomputable def auxHeightConst : ℝ :=
  2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
    + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
      + Height.totalWeight K * Real.log (Fintype.card ι)
      + Real.log (Height.mulHeight
          (Sum.elim (fun p : (InfinitePlace K ⊕ ↥Sfin) × ι × ι ↦
            ((formMatrix L (sPlace Sfin p.1))⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ (1 : K)))))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in



 
noncomputable def chainThresholdAt (n m : ℕ) (η q ε F g C₅ : ℝ) : ℝ :=
  max 1 (max (8 * ((n : ℝ) + 1) *
      max ((Height.totalWeight K : ℝ) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ))
        + max (q * auxHeightConst Sfin L) 0
        + 2 * ∑ θ, Real.log (Height.mulHeight₁
            (refFamily L Sfin ⌈2 * (n : ℝ) / η + 1⌉₊ θ))) 0 / ε)
    (8 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) *
      (F * ((m : ℝ) + 1) * (max (q * auxHeightConst Sfin L) 0 + g * (Height.totalWeight K : ℝ))
        + max C₅ 0) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in



 
noncomputable def chainThreshold (R : RothParams) (n s : ℕ) (ε A C₅ : ℝ) : ℝ :=
  max 1 (max (8 * ((n : ℝ) + 1) *
      max ((Height.totalWeight K : ℝ) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ))
        + max (auxHeightConst Sfin L) 0
        + 2 * ∑ θ, Real.log (Height.mulHeight₁
            (refFamily L Sfin ⌈2 * (n : ℝ) / subspaceEta n ε A + 1⌉₊ θ))) 0 / ε)
    (8 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) *
      (R.factor n s ε A * ((subspaceChainLength n s ε A : ℝ) + 1) *
          (max (auxHeightConst Sfin L) 0 + R.shift n s ε A * (Height.totalWeight K : ℝ))
        + max C₅ 0) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in


 
noncomputable def penultimateThreshold (R : RothParams) (n s : ℕ) (ε A : ℝ) : ℝ :=
  max 1 (max (chainThreshold Sfin L R n s ε A
      |((Fintype.card (InfinitePlace K) + #Sfin : ℕ) : ℝ) * Real.log (normalKappa n Sfin L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial|)
    ((4 * ((Height.totalWeight K + #Sfin : ℕ) * Real.log (patternConst Sfin L)
      + Real.log (2 * patternHeightBound Sfin L)) + 1) / ε))

variable (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) in


 
noncomputable def penultimateThresholdAt (n m : ℕ) (η q ε F g : ℝ) : ℝ :=
  max 1 (max (chainThresholdAt Sfin L n m η q ε F g
      |((Fintype.card (InfinitePlace K) + #Sfin : ℕ) : ℝ) * Real.log (normalKappa n Sfin L)⁻¹
        + (Height.totalWeight K : ℝ) * Real.log n.factorial|)
    ((4 * ((Height.totalWeight K + #Sfin : ℕ) * Real.log (patternConst Sfin L)
      + Real.log (2 * patternHeightBound Sfin L)) + 1) / ε))

omit [LinearOrder ι] [Nonempty ι] in
 
set_option maxHeartbeats 800000 in
theorem chainThreshold_eq_at (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (n s : ℕ) (ε A C₅ : ℝ) :
    chainThreshold Sfin L R n s ε A C₅ = chainThresholdAt Sfin L n (subspaceChainLength n s ε A)
      (subspaceEta n ε A) 1 ε (R.factor n s ε A) (R.shift n s ε A) C₅ := by
  simp only [chainThreshold, chainThresholdAt, one_mul]

omit [Nonempty ι] in
 
set_option maxHeartbeats 800000 in
theorem penultimateThreshold_eq_at (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (n s : ℕ) (ε A : ℝ) :
    penultimateThreshold Sfin L R n s ε A = penultimateThresholdAt Sfin L n
      (subspaceChainLength n s ε A) (subspaceEta n ε A) 1 ε (R.factor n s ε A)
      (R.shift n s ε A) := by
  rw [penultimateThreshold, chainThreshold_eq_at]; rfl
















 
set_option maxHeartbeats 800000 in
theorem exists_forall_not_chain_of_rothLemmaAt {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {η σ F g : ℝ} (hη0 : 0 < η) (hσ0 : 0 < σ) (hF0 : 0 ≤ F)
    (hg0 : 0 ≤ g) (hR : RothLemmaAt.{u} K n m η σ F g)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {f : ℕ} (hf : formCount Sfin L ≤ f) {q : ℝ} (hq : 1 ≤ q)
    (hm : Real.log ((q + 1) / q * (f : ℝ)) < ((m : ℝ) + 1) * Finset.layerRate n η)
    (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThresholdAt Sfin L n m η q ε F g C₅ ∧
      ∀ Q : Fin (m + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin m, 2 * σ⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  classical
  set AW : ℝ := approxAbsWeight Sfin cf with hAWdef
  have hAW0 : 0 ≤ AW := approxAbsWeight_nonneg Sfin cf
  
  set Af : (InfinitePlace K ⊕ ↥Sfin) → Matrix ι ι K :=
    fun a ↦ formMatrix L (sPlace Sfin a) with hAfdef
  have hAf : ∀ a, IsUnit (Af a).det := by
    rintro (w | w)
    · exact isUnit_det_formMatrix (hLinf w)
    · exact isUnit_det_formMatrix (hLfin w w.2)
  
  set Scard : ℝ := ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) with hScard
  set Fset : Set (Dual K (ι → K)) :=
    Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2 with hFset
  set rep : ↥Fset → (InfinitePlace K ⊕ ↥Sfin) × ι := fun f ↦ f.2.choose with hrepdef
  have hrep : ∀ v i, ∃ f, Af (rep f).1 (rep f).2 = Af v i := by
    intro v i
    set f₀ : ↥Fset := ⟨L (sPlace Sfin v) i, (v, i), rfl⟩
    have h : L (sPlace Sfin (rep f₀).1) (rep f₀).2 = L (sPlace Sfin v) i := f₀.2.choose_spec
    refine ⟨f₀, funext fun j ↦ ?_⟩
    rw [hAfdef]
    simp only [formMatrix_apply]
    rw [h]
  have hFcard : (Fintype.card ↥Fset : ℝ) ≤ f := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact_mod_cast hf
  have hFpos : (0 : ℝ) < Fintype.card ↥Fset := by
    have : Nonempty ↥Fset := ⟨⟨_, ⟨(Sum.inl (Classical.arbitrary _), Classical.arbitrary ι),
      rfl⟩⟩⟩
    exact_mod_cast Fintype.card_pos
  
  have hq0 : 0 < q := by linarith
  have hmκ : Real.log ((q + 1) / q * (Fintype.card ↥Fset : ℝ))
      < (Fintype.card (Fin (m + 1)) : ℕ) * Finset.layerRate n η := by
    rw [Fintype.card_fin]
    push_cast
    refine lt_of_le_of_lt ?_ hm
    have h2 : (q + 1) / q * (Fintype.card ↥Fset : ℝ) ≤ (q + 1) / q * (f : ℝ) :=
      mul_le_mul_of_nonneg_left hFcard (by positivity)
    linarith only [Real.log_le_log (by positivity) h2]
  obtain ⟨C₂₀, C₃, hC₂eq, D₀, haux⟩ :=
    MvPolynomial.exists_ne_zero_isMultiHomogeneous_hasseDeriv_eq_zero_of_layerRate
      (κ := Fin (m + 1)) hn hcard Af hAf rep hrep hη0 hq0 hmκ
  
  set C₂ : ℝ := q * auxHeightConst Sfin L with hC₂def
  have hC₂le : C₂₀ ≤ C₂ := by
    have hdisc0 : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
      refine Real.log_nonneg ?_
      have h : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero (K := K))
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
    rw [hC₂eq, hC₂def, auxHeightConst]
    nlinarith
  
  set tw : ℝ := (Height.totalWeight K : ℝ) with htwdef
  set B : ℕ := ⌈2 * (n : ℝ) / η + 1⌉₊ with hBdef
  set Hβ : ℝ := ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ)) with hHβdef
  set Ca : ℝ := 2 * tw * ((n : ℝ) + 1) with hCadef
  set Cb : ℝ :=
    max (tw * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) + max C₂ 0 + 2 * Hβ) 0 with hCbdef
  set K₁ : ℝ := F * ((m : ℝ) + 1) * (max C₂ 0 + g * tw) with hK1def
  set Qlow : ℝ :=
    max 1 (max (8 * ((n : ℝ) + 1) * Cb / ε) (8 * Scard * (K₁ + max C₅ 0) / ε)) with hQlowdef
  refine ⟨Qlow, by rw [hQlowdef, hK1def, hCbdef, hC₂def]; rfl, ?_⟩
  intro Q hQ1 hQlowh hgrow hrank hhgt
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  set q : Fin (m + 1) → ℝ := fun h ↦ Real.log (Q h) with hqdef
  have hq0 : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ1 h)
  have hQlow1 : (1 : ℝ) ≤ Qlow := le_max_left _ _
  set Qsum : ℝ := ∑ h, q h with hQsumdef
  have hqQsum : ∀ h, q h ≤ Qsum :=
    fun h ↦ Finset.single_le_sum (fun h' _ ↦ (hq0 h').le) (Finset.mem_univ h)
  
  have hbasis : ∀ h, ∃ yb : Fin n → ι → K, LinearIndependent K yb ∧
      Submodule.span K (Set.range yb) = approxSpan Sfin L cf (Q h) ∧
      ∀ l, yb l ∈ approxDomain Sfin L cf (Q h) :=
    fun h ↦ Submodule.exists_basis_subset rfl (hrank h)
  choose yb hyb_li hyb_span hyb_mem using hbasis
  have hnormal : ∀ h, ∃ ζ : ι → K, ζ ≠ 0 ∧
      ∀ x, x ∈ approxSpan Sfin L cf (Q h) ↔ ζ ⬝ᵥ x = 0 := by
    intro h
    obtain ⟨ζ, hζ0, hζV, -⟩ := Submodule.exists_normal (hyb_li h) (hyb_span h) hlk
    exact ⟨ζ, hζ0, hζV⟩
  choose M hM0 hMV using hnormal
  have hMh : ∀ h, Height.logHeight (M h) = (approxSpan Sfin L cf (Q h)).logHeight :=
    fun h ↦ (Submodule.logHeight_eq_logHeight_of_forall_dotProduct (hM0 h) (hMV h)).symm
  
  set D₁ : ℝ := max (max ((D₀ : ℝ) * Qsum) (2 * Qsum / σ)) (8 * Scard * K₁ / ε) with hD1def
  have htw0 : (0 : ℝ) ≤ tw := Nat.cast_nonneg _
  have hCa0 : (0 : ℝ) ≤ Ca := by positivity
  have hεc : (0 : ℝ) < ε / (8 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨D, hDD₁, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := Ca) (E := Cb + Qsum * AW / ((m : ℝ) + 1)) (D₁ := D₁) hCa0 hεc
  
  set d : Fin (m + 1) → ℕ := fun h ↦ ⌈D / q h⌉₊ with hddef
  have hdq : ∀ h, D ≤ (d h : ℝ) * q h := by
    intro h
    have h1 : D / q h ≤ (d h : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ (hq0 h)] at h1
  have hdq' : ∀ h, (d h : ℝ) * q h ≤ D + q h := by
    intro h
    have hqne : q h ≠ 0 := (hq0 h).ne'
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : ((d h : ℝ)) * q h ≤ (D / q h + 1) * q h :=
      mul_le_mul_of_nonneg_right h1.le (hq0 h).le
    have h3 : (D / q h + 1) * q h = D + q h := by field_simp
    linarith
  have hdpos : ∀ h, 0 < d h := fun h ↦ Nat.ceil_pos.mpr (div_pos hD0 (hq0 h))
  have hd1 : ∀ h, 1 ≤ d h := hdpos
  have hdD₀ : ∀ h, D₀ ≤ d h := by
    intro h
    have hbig : (D₀ : ℝ) * Qsum ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDD₁
    have h1 : (D₀ : ℝ) ≤ D / q h := by
      rw [le_div_iff₀ (hq0 h)]
      have : (D₀ : ℝ) * q h ≤ (D₀ : ℝ) * Qsum :=
        mul_le_mul_of_nonneg_left (hqQsum h) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc := by
    intro h
    have hDσ : 2 * Qsum / σ ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDD₁
    have hA2 : 2 * Qsum ≤ σ * D := by
      rw [div_le_iff₀ hσ0, mul_comm] at hDσ
      linarith
    have h2qc : 2 * q h.castSucc ≤ σ * D := by linarith [hqQsum h.castSucc]
    exact ceil_div_le_mul_ceil_div hσ0 hD0 (hq0 h.castSucc) (hq0 h.succ) (hgrow h) h2qc
  
  obtain ⟨P, hP0, hPhom, hPh₀, -, hPvan⟩ := haux d hdD₀
  have hPh : P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) :=
    hPh₀.trans (mul_le_mul_of_nonneg_right hC₂le
      (Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _))
  set Dsum : ℝ := ∑ h, (d h : ℝ) with hDsumdef
  have hQlowpos : (0 : ℝ) < Qlow := lt_of_lt_of_le zero_lt_one hQlow1
  have hdle : ∀ h, (d h : ℝ) ≤ D / Qlow + 1 := by
    intro h
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : D / q h ≤ D / Qlow := div_le_div_of_nonneg_left hD0.le hQlowpos (hQlowh h)
    linarith
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  have hDsumle : Dsum ≤ ((m : ℝ) + 1) * (D / Qlow + 1) := by
    calc Dsum ≤ ∑ _h : Fin (m + 1), (D / Qlow + 1) := Finset.sum_le_sum fun h _ ↦ hdle h
      _ = ((m : ℝ) + 1) * (D / Qlow + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hK10 : 0 ≤ K₁ := by
    rw [hK1def]
    have : (0 : ℝ) ≤ max C₂ 0 + g * tw := by positivity
    positivity
  have hScard0 : (0 : ℝ) < Scard := by
    rw [hScard]
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have hc : 0 < Fintype.card (InfinitePlace K) + Sfin.card := by omega
    exact_mod_cast hc
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD0 hQlowpos).le
  have hQne : Qlow ≠ 0 := hQlowpos.ne'
  have hrrQ : D / Qlow * Qlow = D := by field_simp
  have hPle : P.logHeight ≤ max C₂ 0 * Dsum :=
    le_trans hPh (mul_le_mul_of_nonneg_right (le_max_left _ _) hDsum0)
  have hQbig : 8 * Scard * (K₁ + max C₅ 0) / ε ≤ Qlow :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hDbig : 8 * Scard * K₁ / ε ≤ D := le_trans (le_max_right _ _) hDD₁
  
  have hheight53 : ∀ h, F * (P.logHeight + g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
      ≤ (d h : ℝ) * Height.logHeight (M h) := by
    intro h
    have hlow : ε * q h / (4 * Scard) - C₅ ≤ Height.logHeight (M h) := by
      rw [hMh h]; exact hhgt h
    have hlhs : F * (P.logHeight + g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
        ≤ K₁ * (D / Qlow + 1) := by
      have hPle2 : P.logHeight ≤ max C₂ 0 * (((m : ℝ) + 1) * (D / Qlow + 1)) :=
        le_trans hPle (mul_le_mul_of_nonneg_left hDsumle (le_max_right _ _))
      have hd0 : g * ((m : ℝ) + 1) * (d 0 : ℝ) * tw
          ≤ g * ((m : ℝ) + 1) * (D / Qlow + 1) * tw :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdle 0) (by positivity)) htw0
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hPle2 hd0) hF0
      refine le_trans hmul (le_of_eq ?_)
      rw [hK1def]; ring
    exact le_mul_of_le_mul_div_add_one hε hScard0 hQlowpos hD0 (hq0 h) (hQlowh h)
      (Height.logHeight_nonneg _) (le_max_left C₅ 0) (le_max_right C₅ 0) hQbig hDbig hlow
      (Nat.le_ceil _) hlhs
  
  have hindex2 : MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2) :=
    hR ι hcard hd1 hratio hP0 hPhom hM0 hheight53
  have ht0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * η / 2 := by positivity
  
  have hyspan : ∀ (h : Fin (m + 1)) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (yb h)) := by
    intro h x hx
    rw [hyb_span h, hMV h]
    exact hx
  obtain ⟨I, hIsum, hIne⟩ :=
    MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
      (fun h ↦ (Nat.cast_nonneg (d h) : (0 : ℝ) ≤ (d h : ℝ))) hM0 hyspan hP0 ht0 hindex2
  
  have hI2 : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ)
      ≤ (Fintype.card (Fin (m + 1)) : ℝ) * η / 2 := by
    rw [Fintype.card_fin]
    push_cast
    linarith only [hIsum]
  obtain ⟨z, hz, I', -, hI'sum, hne'⟩ :=
    MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_sum_div_le hPhom yb hη0 I hI2 hIne
  have hzB : ∀ h l, (z h l).natAbs ≤ B := by
    intro h l
    have h1 : ((z h l).natAbs : ℝ) ≤ 2 * (Fintype.card (Fin n) : ℝ) / η + 1 := hz h l
    rw [Fintype.card_fin] at h1
    have h2 : 2 * (n : ℝ) / η + 1 ≤ (B : ℝ) := by rw [hBdef]; exact Nat.le_ceil _
    exact_mod_cast le_trans h1 h2
  
  
  have hcardR : (Fintype.card ι : ℝ) = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
  set t : ℝ := ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) with htdef
  have htη : t ≤ ((m : ℝ) + 1) * η := by
    have h := hI'sum
    rw [Fintype.card_fin] at h
    push_cast at h
    linarith
  have hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : Fin (m + 1) × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I' P)).coeff J ≠ 0 →
      ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)
        ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf (sPlace Sfin a) j
          + ((m : ℝ) + 1) * η * rowDev (cf (sPlace Sfin a)) := by
    intro a J hJ
    have hJdeg : ∀ h, ∑ j, J (h, j) = d h - ∑ i, I' (h, i) :=
      fun h ↦ ((hPhom.hasseDeriv I').blockSubst _) hJ h
    have hlo : ∀ j, ((m : ℝ) + 1) / Fintype.card ι - 2 * ((m : ℝ) + 1) * η
        < ∑ h, (J (h, j) : ℝ) / (d h : ℝ) := by
      intro j
      by_contra hc
      refine hJ (hPvan a I' J hI'sum ⟨j, Or.inl ?_⟩)
      rw [hcardR] at hc
      rw [Fintype.card_fin]
      push_cast
      linarith
    have hswap : ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ)
        = ∑ h, ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_div]
    have hup : ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ (m : ℝ) + 1 := by
      rw [hswap]
      calc ∑ h, ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) ≤ ∑ _h : Fin (m + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun h _ ↦ by
              rw [div_le_one (by exact_mod_cast hdpos h), hJdeg h]
              exact_mod_cast Nat.sub_le _ _
        _ = (m : ℝ) + 1 := by simp
    have hdown : ((m : ℝ) + 1) - t ≤ ∑ j, ∑ h, (J (h, j) : ℝ) / (d h : ℝ) := by
      rw [hswap, htdef]
      have hterm : ∀ h : Fin (m + 1), 1 - (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)
          ≤ ((∑ j, J (h, j) : ℕ) : ℝ) / (d h : ℝ) := by
        intro h
        have hd0 : (0 : ℝ) < d h := by exact_mod_cast hdpos h
        rw [hJdeg h, one_sub_div hd0.ne']
        refine div_le_div_of_nonneg_right ?_ hd0.le
        have hsub : ((d h : ℕ) : ℝ) - ((∑ i, I' (h, i) : ℕ) : ℝ)
            ≤ ((d h - ∑ i, I' (h, i) : ℕ) : ℝ) := by
          rcases le_total (∑ i, I' (h, i)) (d h) with hle | hle
          · rw [Nat.cast_sub hle]
          · have h1 : ((d h : ℕ) : ℝ) ≤ ((∑ i, I' (h, i) : ℕ) : ℝ) := by exact_mod_cast hle
            have h0 : (0 : ℝ) ≤ ((d h - ∑ i, I' (h, i) : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
        rwa [Nat.cast_sum] at hsub
      calc ((m : ℝ) + 1) - ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)
          = ∑ h : Fin (m + 1), (1 - (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ)) := by
            rw [Finset.sum_sub_distrib]
            simp
        _ ≤ _ := Finset.sum_le_sum fun h _ ↦ hterm h
    have h := PenultimateMinimum.sum_mul_le_of_pattern (c := cf (sPlace Sfin a)) hlo hup hdown htη
    rwa [hcardR] at h
  
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hkey := subspace_key_inequality_of_sum_le hLinf hLfin hQ1 hyb_mem hzB hdpos hD0.le hdq
    hdq' hP0 hPhom hne' (fun v ↦ ((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf v j
      + ((m : ℝ) + 1) * η * rowDev (cf v)) hpat
  beta_reduce at hkey
  have hGsum : ∑ v : InfinitePlace K, (v.mult : ℝ) * (((m : ℝ) + 1) / ((n : ℝ) + 1)
        * ∑ j, cf v.1 j + ((m : ℝ) + 1) * η * rowDev (cf v.1))
      + ∑ v ∈ Sfin, (((m : ℝ) + 1) / ((n : ℝ) + 1) * ∑ j, cf v.1 j
        + ((m : ℝ) + 1) * η * rowDev (cf v.1))
      = ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
        + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf := by
    have h1 : ∀ v : InfinitePlace K, (v.mult : ℝ) * (((m : ℝ) + 1) / ((n : ℝ) + 1)
          * ∑ j, cf v.1 j + ((m : ℝ) + 1) * η * rowDev (cf v.1))
        = ((m : ℝ) + 1) / ((n : ℝ) + 1) * ((v.mult : ℝ) * ∑ j, cf v.1 j)
          + ((m : ℝ) + 1) * η * ((v.mult : ℝ) * rowDev (cf v.1)) := fun v ↦ by ring
    simp only [approxWeight, approxDevWeight, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hcastDsum : ((∑ h, d h : ℕ) : ℝ) = Dsum := by rw [hDsumdef]; push_cast; ring
  have hQsumeq : Qsum = ∑ h, Real.log (Q h) := rfl
  rw [hGsum, hcastDsum, log_box_eq hn hcard (Fintype.card_fin n) d, ← hDsumdef, ← hAWdef,
    ← htwdef, ← hHβdef, ← hQsumeq] at hkey
  
  have hLsle : ∑ h, Real.log ((d h : ℝ) + 1) ≤ ((m : ℝ) + 1) * Real.log (D + 2) := by
    have hterm : ∀ h : Fin (m + 1), Real.log ((d h : ℝ) + 1) ≤ Real.log (D + 2) := by
      intro h
      refine Real.log_le_log (by positivity) ?_
      have h1 := hdle h
      have h2 : D / Qlow ≤ D := div_le_self hD0.le hQlow1
      linarith
    calc ∑ h, Real.log ((d h : ℝ) + 1) ≤ ∑ _h : Fin (m + 1), Real.log (D + 2) :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = ((m : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hmix : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf
      ≤ -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by
    have h := mul_le_mul_of_nonneg_left hbudget (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have e1 : ((m : ℝ) + 1) * (approxWeight Sfin cf / ((n : ℝ) + 1)
          + η * approxDevWeight Sfin cf)
        = ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
          + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf := by ring
    have e2 : ((m : ℝ) + 1) * -(ε / (4 * ((n : ℝ) + 1)))
        = -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by ring
    linarith
  exact not_of_key_inequality (tw := tw) (n₁ := (n : ℝ) + 1) (m₁ := (m : ℝ) + 1) (Ca := Ca)
    (Cb := Cb) (C₂ := max C₂ 0) (Hb := Hβ)
    (bl := Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)))
    (Ls := ∑ h, Real.log ((d h : ℝ) + 1)) (Dsum := Dsum) (D := D) (Qlow := Qlow)
    (rr := D / Qlow) (lg := Real.log (D + 2)) (ε := ε) (Qsum := Qsum) (AW := AW)
    (mixed := ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + ((m : ℝ) + 1) * η * approxDevWeight Sfin cf)
    (Ph := P.logHeight)
    htw0 (by positivity) (by positivity) (le_max_right _ _) hDsum0 hD0 hε hr0 hrrQ hCadef
    (le_max_left _ _) hLsle hDsumle hPle (le_trans (le_max_left _ _) (le_max_right _ _)) hmix
    (by linarith only [hkey]) hDlog

omit [DecidableEq ι] [LinearOrder ι] in

 
set_option maxHeartbeats 800000 in
theorem budget_dev_of_abs {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {cf : AbsoluteValue K ℝ → ι → ℝ} {η ε : ℝ} (hη : 0 ≤ η)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * η * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1)))) :
    approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))) := by
  have h := mul_le_mul_of_nonneg_left (approxDevWeight_le hn hcard Sfin cf) hη
  linarith










 
set_option maxHeartbeats 800000 in
theorem exists_forall_not_chain_of_budget (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA0 : 0 ≤ A)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThreshold Sfin L R.toRothParams n s ε A C₅ ∧
      ∀ Q : Fin (subspaceChainLength n s ε A + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin (subspaceChainLength n s ε A),
          2 * (R.ratio n s ε A)⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  rw [chainThreshold_eq_at]
  exact exists_forall_not_chain_of_rothLemmaAt hn hcard hLinf hLfin hε (subspaceEta_pos hε hA0)
    (R.ratio_pos hε hA0) (R.factor_nonneg hε hA0) (R.shift_nonneg hε hA0)
    (R.rothLemmaAt hn hε hA0) (budget_dev_of_abs hn hcard (subspaceEta_pos hε hA0).le hbudget)
    hs le_rfl (by
      have h := Finset.lt_mul_layerRate (subspaceChainLength_spec n s hε hA0) (by positivity)
      norm_num at h ⊢
      exact h) C₅

omit [DecidableEq ι] [LinearOrder ι] [Nonempty ι] in


 
set_option maxHeartbeats 800000 in
theorem budget_of_weight_le {Sfin : Finset (FinitePlace K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) :
    approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf
      ≤ -(ε / (4 * ((n : ℝ) + 1))) := by
  have hAW0 : 0 ≤ approxAbsWeight Sfin cf := approxAbsWeight_nonneg Sfin cf
  have hA0 : 0 ≤ A := hAW0.trans hA
  have hη0 : 0 < subspaceEta n ε A := subspaceEta_pos hε hA0
  have hηW : 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf
      ≤ ε / (4 * ((n : ℝ) + 1)) := by
    refine two_mul_mul_le_div hε hAW0 (Nat.cast_nonneg n) hη0 ((min_le_right _ _).trans ?_)
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : approxWeight Sfin cf / ((n : ℝ) + 1) ≤ (-ε / 2) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hweight hn1.le
  have e : (-ε / 2) / ((n : ℝ) + 1) + ε / (4 * ((n : ℝ) + 1)) = -(ε / (4 * ((n : ℝ) + 1))) := by
    field_simp; ring
  linarith







 
set_option maxHeartbeats 800000 in
theorem exists_forall_not_chain (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) (C₅ : ℝ) :
    ∃ Qlow : ℝ, Qlow = chainThreshold Sfin L R.toRothParams n s ε A C₅ ∧
      ∀ Q : Fin (subspaceChainLength n s ε A + 1) → ℝ, (∀ h, 1 < Q h) →
        (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin (subspaceChainLength n s ε A),
          2 * (R.ratio n s ε A)⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  exact exists_forall_not_chain_of_budget R hn hcard hLinf hLfin hε
    ((approxAbsWeight_nonneg Sfin cf).trans hA) (budget_of_weight_le hε hweight hA) hs C₅




 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_interval_approxSpan_of_rothLemmaAt {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {m : ℕ} {η σ F g : ℝ}
    (hη0 : 0 < η) (hσ0 : 0 < σ) (hF0 : 0 ≤ F) (hg0 : 0 ≤ g) (hR : RothLemmaAt.{u} K n m η σ F g)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + η * approxDevWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {f : ℕ} (hf : formCount Sfin L ≤ f) {q : ℝ} (hq : 1 ≤ q)
    (hm : Real.log ((q + 1) / q * (f : ℝ)) < ((m : ℝ) + 1) * Finset.layerRate n η) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThresholdAt Sfin L n m η q ε F g ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ m, ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * σ⁻¹ * t i := by
  classical
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  obtain ⟨𝒲, C₄, C₅, C₆, h𝒲fin, h𝒲card, hC₄eq, hC₅eq, hdich⟩ :=
    exists_finite_forall_logHeight_approxSpan hlk hLinf hLfin hε hweight
  obtain ⟨Qlow, hQloweq, hchain⟩ :=
    exists_forall_not_chain_of_rothLemmaAt hn hcard hLinf hLfin hε hη0 hσ0 hF0 hg0 hR hbudget hf
      hq hm C₅
  set Q₀ : ℝ := max 1 (max Qlow (C₄ / ε)) with hQ₀def
  have hQ₀1 : 1 ≤ Q₀ := le_max_left _ _
  refine ⟨𝒲, Q₀, h𝒲fin, h𝒲card, by linarith,
    by rw [hQ₀def, hQloweq, hC₄eq, hC₅eq, penultimateThresholdAt], fun Q₀' hQ₀' ↦ ?_⟩
  set T : Set ℝ := {q : ℝ | Q₀' ≤ q ∧ Module.finrank K (approxSpan Sfin L cf (Real.exp q)) = n ∧
    approxSpan Sfin L cf (Real.exp q) ∉ 𝒲} with hTdef
  obtain ⟨k, hk, t, hta, ht⟩ := Set.exists_forall_mem_Ico_of_not_exists_chain
    (T := T) (R := 2 * σ⁻¹) (by linarith) (fun q hq ↦ hq.1) m fun ⟨u, hsT, hu⟩ ↦ by
      have hs1 : ∀ h, 1 ≤ u h := fun h ↦ hQ₀1.trans (hQ₀'.trans (hsT h).1)
      refine hchain (fun h ↦ Real.exp (u h)) (fun h ↦ Real.one_lt_exp_iff.mpr (by linarith [hs1 h]))
        (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ (hsT h).2.1) fun h ↦ ?_
      · rw [Real.log_exp]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hQ₀'.trans (hsT h).1)
      · rw [Real.log_exp, Real.log_exp]
        exact hu h
      · refine ((hdich _ (Real.one_le_exp (by linarith [hs1 h])) ?_ (hsT h).2.1).resolve_left
          (hsT h).2.2).1
        rw [Real.log_exp]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hQ₀'.trans (hsT h).1)
  refine ⟨k, hk, t, hta, fun Q hQ1 hQlog hrank hnot ↦ ?_⟩
  have hQexp : Real.exp (Real.log Q) = Q := Real.exp_log (by linarith)
  obtain ⟨i, hi⟩ := ht (Real.log Q) ⟨hQlog, by rwa [hQexp], by rwa [hQexp]⟩
  exact ⟨i, hi.1, by linarith [hi.2]⟩




 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_interval_approxSpan_of_budget (R : SubspaceRoth.{u} K) {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ} (hA0 : 0 ≤ A)
    (hbudget : approxWeight Sfin cf / ((n : ℝ) + 1)
      + 2 * (n : ℝ) * subspaceEta n ε A * approxAbsWeight Sfin cf ≤ -(ε / (4 * ((n : ℝ) + 1))))
    {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThreshold Sfin L R.toRothParams n s ε A ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ subspaceChainLength n s ε A,
        ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * (R.ratio n s ε A)⁻¹ * t i := by
  rw [penultimateThreshold_eq_at]
  exact exists_forall_mem_interval_approxSpan_of_rothLemmaAt hn hcard hLinf hLfin hε hweight
    (subspaceEta_pos hε hA0) (R.ratio_pos hε hA0) (R.factor_nonneg hε hA0)
    (R.shift_nonneg hε hA0) (R.rothLemmaAt hn hε hA0)
    (budget_dev_of_abs hn hcard (subspaceEta_pos hε hA0).le hbudget) hs le_rfl (by
      have h := Finset.lt_mul_layerRate (subspaceChainLength_spec n s hε hA0) (by positivity)
      norm_num at h ⊢
      exact h)














 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_interval_approxSpan (R : SubspaceRoth.{u} K) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) {A : ℝ}
    (hA : approxAbsWeight Sfin cf ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ (n + 1) * s) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (Q₀ : ℝ), 𝒲.Finite ∧
      𝒲.ncard ≤ 1 ∧ 0 < Q₀ ∧
      Q₀ = penultimateThreshold Sfin L R.toRothParams n s ε A ∧ ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
        ∃ k ≤ subspaceChainLength n s ε A,
        ∃ t : Fin k → ℝ, (∀ i, Q₀' ≤ t i) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∉ 𝒲 →
          ∃ i, t i ≤ Real.log Q ∧ Real.log Q < 4 * (R.ratio n s ε A)⁻¹ * t i := by
  exact exists_forall_mem_interval_approxSpan_of_budget R hn hcard hLinf hLfin hε hweight
    ((approxAbsWeight_nonneg Sfin cf).trans hA) (budget_of_weight_le hε hweight hA) hs

omit [DecidableEq ι] in



 
set_option maxHeartbeats 800000 in
theorem exists_forall_approxSpan_mem {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    ∃ 𝒲 : Set (Submodule K (ι → K)), 𝒲.Finite ∧ ∃ Q₀ : ℝ, ∀ Q : ℝ, 1 < Q → Q₀ ≤ Real.log Q →
      Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∈ 𝒲 := by
  classical
  obtain ⟨𝒲, Q₀, h𝒲fin, -, hQ₀, -, hint⟩ :=
    exists_forall_mem_interval_approxSpan (SubspaceRoth.bombieriGubler K) hn hcard hLinf hLfin hε
      hweight le_rfl (s := Fintype.card (InfinitePlace K) + Sfin.card)
      ((formCount_le Sfin L).trans_eq (by rw [hcard]))
  obtain ⟨k, -, t, -, ht⟩ := hint Q₀ le_rfl
  set σ := (SubspaceRoth.bombieriGubler K).ratio n (Fintype.card (InfinitePlace K) + Sfin.card) ε
    (approxAbsWeight Sfin cf)
  have hsum0 : 0 ≤ ∑ i, |4 * σ⁻¹ * t i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨𝒲, h𝒲fin, Q₀ + ∑ i, |4 * σ⁻¹ * t i|, fun Q hQ1 hQ hrank ↦ ?_⟩
  by_contra hnot
  obtain ⟨i, -, hi⟩ := ht Q hQ1 (by linarith) hrank hnot
  have h1 : 4 * σ⁻¹ * t i ≤ ∑ i, |4 * σ⁻¹ * t i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |4 * σ⁻¹ * t i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))
  linarith

omit [DecidableEq ι] in


 
set_option maxHeartbeats 800000 in
theorem finite_setOf_approxSpan {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    {V : Submodule K (ι → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      Module.finrank K (approxSpan Sfin L cf Q) = n ∧ V = approxSpan Sfin L cf Q}.Finite := by
  classical
  obtain ⟨𝒲, h𝒲fin, Q₀, hmem⟩ := exists_forall_approxSpan_mem hn hcard hLinf hLfin hε hweight
  obtain ⟨C₆, hC₆⟩ := logHeight_approxSpan_le (cf := cf) (n := n) hLinf hLfin
  set W' : ℝ := (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
    + ∑ w ∈ Sfin, cMax cf w.1) with hW'def
  refine Set.Finite.subset
    (h𝒲fin.union (Submodule.finite_setOf_logHeight_le (|W'| * max Q₀ 1 + C₆))) ?_
  rintro V ⟨Q, hQ1, hrank, rfl⟩
  rcases le_or_gt (max Q₀ 1) (Real.log Q) with hbig | hsmall
  · refine Or.inl (hmem Q ?_ (le_trans (le_max_left _ _) hbig) hrank)
    rcases eq_or_lt_of_le hQ1 with he | hlt
    · exfalso
      rw [← he, Real.log_one] at hbig
      have h1 : (1 : ℝ) ≤ max Q₀ 1 := le_max_right _ _
      linarith
    · exact hlt
  · refine Or.inr ?_
    have hlog0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have h1 := hC₆ Q hQ1 hrank
    have h2 : W' * Real.log Q ≤ |W'| * Real.log Q :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
    have h3 : |W'| * Real.log Q ≤ |W'| * max Q₀ 1 :=
      mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg _)
    exact le_trans h1 (by linarith)

end NumberField

end

end
end BaysSec_242
