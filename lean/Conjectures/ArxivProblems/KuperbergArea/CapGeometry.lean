import Conjectures.ArxivProblems.KuperbergArea.CapGeometryBase

open scoped BigOperators

namespace KuperbergArea

/-! ### Section 5: Tangent Strip Formula (5.10), Lemma 5.3, Double Contact (5.12), and (5.11) -/

noncomputable def stripDelta (U0 c0 r0 δ τ y0 m : ℝ) : ℝ :=
  U0 * (y0 + m * (c0 - τ)) + δ * (y0 - m * (τ + r0)) ^ 2 / (2 * (1 + δ * m))

lemma tangent_strip_formula {L0 r0 δ τ y0 m : ℝ} (hden : 1 + δ * m ≠ 0) :
    let U0 := L0 + r0
    let c0 := (L0 - r0) / 2
    let A := (y0 - m * (τ + r0)) / (1 + δ * m)
    let B := y0 + m * (L0 - τ)
    (U0 * (A + B) + δ * A * B) / 2 = stripDelta U0 c0 r0 δ τ y0 m := by
  intro U0 c0 A B
  unfold stripDelta
  dsimp only [U0, c0, A, B]
  set d := 1 + δ * m
  field_simp
  dsimp only [d]
  ring

lemma tangent_strip_shoelace {L0 r0 δ τ y0 m : ℝ} (hden : 1 + δ * m ≠ 0) :
    let U0 := L0 + r0
    let c0 := (L0 - r0) / 2
    let A := (y0 - m * (τ + r0)) / (1 + δ * m)
    let B := y0 + m * (L0 - τ);
    -quadDoubleArea (-r0, 0) (-r0 - δ * A, A) (L0, B) (L0, 0) / 2 =
      stripDelta U0 c0 r0 δ τ y0 m := by
  intro U0 c0 A B
  have hsh : -quadDoubleArea (-r0, 0) (-r0 - δ * A, A) (L0, B) (L0, 0) =
      U0 * (A + B) + δ * A * B := by
    unfold quadDoubleArea det2
    dsimp only [U0]
    ring
  rw [hsh]
  exact tangent_strip_formula hden

lemma tangent_strip_complete_sq {L0 r0 δ τ y0 m : ℝ} (hδ : δ ≠ 0) (hden : 1 + δ * m ≠ 0) :
    let U0 := L0 + r0
    let c0 := (L0 - r0) / 2
    stripDelta U0 c0 r0 δ τ y0 m =
      2 * (L0 - τ) * y0 - 2 * (τ - c0) ^ 2 / δ +
      (δ * ((L0 - τ) * m - y0) - 2 * (τ - c0)) ^ 2 / (2 * δ * (1 + δ * m)) := by
  intro U0 c0
  unfold stripDelta
  dsimp only [U0, c0]
  set d := 1 + δ * m
  field_simp
  dsimp only [d]
  ring

lemma support_cap_implies_support_all {C : Set Pt} {mP D1 τ y0 m : ℝ}
    (h00 : (0, 0) ∈ C) (h10 : (1, 0) ∈ C)
    (hm_lo : -D1 ≤ m) (hm_hi : m ≤ mP)
    (hSuppC : ∀ p ∈ C, p.2 ≤ y0 + m * (p.1 - τ))
    {p : Pt} (hleft : p.2 ≤ mP * p.1) (hright : p.2 ≤ D1 * (1 - p.1))
    (hpos_mem : 0 ≤ p.2 → p ∈ C) :
    p.2 ≤ y0 + m * (p.1 - τ) := by
  by_cases hy : 0 ≤ p.2
  · exact hSuppC p (hpos_mem hy)
  · have h0 := hSuppC (0, 0) h00; have h1 := hSuppC (1, 0) h10
    dsimp only at h0 h1
    by_cases ht0 : p.1 < 0
    · nlinarith [hleft, hm_hi, ht0, h0]
    · by_cases ht1 : 1 < p.1
      · nlinarith [hright, hm_lo, ht1, h1]
      · have hlo : 0 ≤ p.1 := le_of_not_gt ht0
        have hhi : p.1 ≤ 1 := le_of_not_gt ht1
        have hlin : 0 ≤ (1 - p.1) * (y0 + m * (0 - τ)) + p.1 * (y0 + m * (1 - τ)) := by
          exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hlo h1)
        linarith

private lemma support_slope_bounds {C : Set Pt} {mP D1 τ y0 m : ℝ}
    (h00 : (0, 0) ∈ C) (h10 : (1, 0) ∈ C)
    (hleft : ∀ p ∈ C, p.2 ≤ mP * p.1) (hright : ∀ p ∈ C, p.2 ≤ D1 * (1 - p.1))
    (hmem : (τ, y0) ∈ C) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hSupp : ∀ p ∈ C, p.2 ≤ y0 + m * (p.1 - τ)) :
    -D1 ≤ m ∧ m ≤ mP := by
  have h0 := hSupp (0, 0) h00; have h1 := hSupp (1, 0) h10
  have hl := hleft (τ, y0) hmem; have hr := hright (τ, y0) hmem
  dsimp only at h0 h1 hl hr; constructor <;> nlinarith

private lemma exists_support_at_interior {C : Set Pt} {mP D1 : ℝ}
    (hConv : Convex ℝ C) (hComp : IsCompact C)
    (h00 : (0, 0) ∈ C) (h10 : (1, 0) ∈ C)
    (hleft : ∀ p ∈ C, p.2 ≤ mP * p.1) (hright : ∀ p ∈ C, p.2 ≤ D1 * (1 - p.1))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ y0 m : ℝ, (τ, y0) ∈ C ∧ -D1 ≤ m ∧ m ≤ mP ∧
      ∀ p ∈ C, p.2 ≤ y0 + m * (p.1 - τ) := by
  let S := { p ∈ C | p.1 = τ }
  have hτ0_mem : (τ, (0 : ℝ)) ∈ S := ⟨by
    convert hConv h00 h10 (by linarith : 0 ≤ 1 - τ) (le_of_lt hτ0) (by ring) using 1; ext <;> simp, rfl⟩
  rcases (hComp.inter_right (isClosed_eq continuous_fst continuous_const)).exists_isMaxOn
    ⟨(τ, 0), hτ0_mem⟩ continuous_snd.continuousOn with ⟨q0, hq0S, hq0max⟩
  let y0 := q0.2
  have hq0eq : q0 = (τ, y0) := Prod.ext hq0S.2 rfl
  have hmem : (τ, y0) ∈ C := by rw [← hq0eq]; exact hq0S.1
  have hslice_max : ∀ p ∈ C, p.1 = τ → p.2 ≤ y0 := fun p hp hpt => hq0max ⟨hp, hpt⟩
  let Rslopes := { s : ℝ | ∃ p ∈ C, τ < p.1 ∧ s = (p.2 - y0) / (p.1 - τ) }
  have hR_ne : Rslopes.Nonempty := ⟨(0 - y0) / (1 - τ), (1, 0), h10, hτ1, rfl⟩
  have hsec : ∀ p ∈ C, τ < p.1 → ∀ q ∈ C, q.1 < τ →
      (p.2 - y0) / (p.1 - τ) ≤ (y0 - q.2) / (τ - q.1) := by
    intro p hp hpt q hq hqt
    have hden : 0 < p.1 - q.1 := by linarith
    let α := (p.1 - τ) / (p.1 - q.1); let β := (τ - q.1) / (p.1 - q.1)
    have hmid : α • q + β • p ∈ C := hConv hq hp (div_nonneg (by linarith) (le_of_lt hden))
      (div_nonneg (by linarith) (le_of_lt hden))
      (by dsimp only [α, β]; rw [← add_div]; field_simp [ne_of_gt hden]; ring)
    have hmid1 : (α • q + β • p).1 = τ := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β]; field_simp [ne_of_gt hden]; ring
    have hmid2 := hslice_max _ hmid hmid1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β] at hmid2
    rw [div_le_div_iff₀ (by linarith : 0 < p.1 - τ) (by linarith : 0 < τ - q.1)]
    have hmul := mul_le_mul_of_nonneg_right hmid2 (le_of_lt hden)
    field_simp [ne_of_gt hden] at hmul; linarith
  have hR_bdd : BddAbove Rslopes :=
    ⟨(y0 - 0) / (τ - 0), fun _ ⟨p, hp, hpt, h⟩ => h ▸ hsec p hp hpt (0, 0) h00 hτ0⟩
  let m := sSup Rslopes
  have hSupp : ∀ p ∈ C, p.2 ≤ y0 + m * (p.1 - τ) := by
    intro p hp
    rcases lt_trichotomy p.1 τ with hlt | heq | hgt
    · have hm_le : m ≤ (y0 - p.2) / (τ - p.1) :=
        csSup_le hR_ne fun _ ⟨r, hr, hrt, h⟩ => h ▸ hsec r hr hrt p hp hlt
      rw [le_div_iff₀ (by linarith : 0 < τ - p.1)] at hm_le; linarith
    · rw [heq]; linarith [hslice_max p hp heq]
    · have hle_m : (p.2 - y0) / (p.1 - τ) ≤ m := le_csSup hR_bdd ⟨p, hp, hgt, rfl⟩
      rw [div_le_iff₀ (by linarith : 0 < p.1 - τ)] at hle_m; linarith
  have hmb := support_slope_bounds h00 h10 hleft hright hmem hτ0 hτ1 hSupp
  exact ⟨y0, m, hmem, hmb.1, hmb.2, hSupp⟩

lemma lemma_5_3_choice {C : Set Pt} {H mP D1 r0 L0 δ : ℝ}
    (hConv : Convex ℝ C) (hComp : IsCompact C)
    (h00 : (0, 0) ∈ C) (h10 : (1, 0) ∈ C)
    (hy0 : ∀ p ∈ C, 0 ≤ p.2) (hyH : ∀ p ∈ C, p.2 ≤ H)
    (hleft : ∀ p ∈ C, p.2 ≤ mP * p.1) (hright : ∀ p ∈ C, p.2 ≤ D1 * (1 - p.1))
    (hmP : 0 < mP) (hD1 : 0 < D1)
    (hr0 : 0 < r0) (hL0 : 1 ≤ L0)
    (hc0 : (L0 - r0) / 2 < 1)
    (hDenom : ∀ m : ℝ, -D1 ≤ m → m ≤ mP → 0 < 1 + δ * m) :
    let U0 := L0 + r0
    let c0 := (L0 - r0) / 2
    ∃ τ y0 m : ℝ,
      (τ, y0) ∈ C ∧ 0 ≤ y0 ∧ y0 ≤ H ∧ -D1 ≤ m ∧ m ≤ mP ∧
      (∀ p ∈ C, p.2 ≤ y0 + m * (p.1 - τ)) ∧
      ((τ = 0 ∧ c0 ≤ 0 ∧ y0 = 0 ∧ stripDelta U0 c0 r0 δ τ y0 m ≤ 0) ∨
       (0 < τ ∧ τ < 1 ∧ (δ ≤ 0 → τ = c0) ∧
         stripDelta U0 c0 r0 δ τ y0 m ≤
           U0 * y0 - 2 * (τ - c0) * y0 - 2 * (τ - c0) ^ 2 / max δ 0)) := by
  intro U0 c0
  have hU0 : 0 < U0 := by dsimp only [U0]; linarith
  have hc0_lt : c0 < 1 := hc0
  by_cases hδ : δ ≤ 0
  · by_cases hc0_pos : 0 < c0
    · rcases exists_support_at_interior hConv hComp h00 h10 hleft hright hc0_pos hc0_lt with
        ⟨y0, m, hmem, hmlo, hmhi, hSupp⟩
      have hden := hDenom m hmlo hmhi
      refine ⟨c0, y0, m, hmem, hy0 _ hmem, hyH _ hmem, hmlo, hmhi, hSupp,
        Or.inr ⟨hc0_pos, hc0_lt, fun _ => rfl, ?_⟩⟩
      rw [max_eq_right hδ, div_zero, sub_zero]; unfold stripDelta
      have hsq : δ * (y0 - m * (c0 + r0)) ^ 2 / (2 * (1 + δ * m)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hδ (sq_nonneg _))
          (by linarith)
      linarith
    · have hc0_le : c0 ≤ 0 := le_of_not_gt hc0_pos
      have hden := hDenom mP (by linarith) le_rfl
      refine ⟨0, 0, mP, h00, le_rfl, hyH _ h00, by linarith, le_rfl,
        fun p hp => by simpa using hleft p hp, Or.inl ⟨rfl, hc0_le, rfl, ?_⟩⟩
      unfold stripDelta
      have ht1 : U0 * (0 + mP * (c0 - 0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hU0) (by nlinarith)
      have ht2 : δ * (0 - mP * (0 + r0)) ^ 2 / (2 * (1 + δ * mP)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hδ (sq_nonneg _))
          (by linarith)
      linarith
  · have hδ_pos : 0 < δ := lt_of_not_ge hδ
    let φ : Pt → ℝ := fun p => δ * (L0 - p.1) * p.2 - (p.1 - c0) ^ 2
    have hφ_cont : Continuous φ := by unfold φ; fun_prop
    rcases hComp.exists_isMaxOn ⟨(0, 0), h00⟩ hφ_cont.continuousOn with ⟨⟨τ, y0⟩, hmem, hmax⟩
    have hτ_ge : 0 ≤ τ := by
      have hl : y0 ≤ mP * τ := hleft (τ, y0) hmem
      have hy : 0 ≤ y0 := hy0 (τ, y0) hmem
      nlinarith
    have hτ_le : τ ≤ 1 := by
      have hr : y0 ≤ D1 * (1 - τ) := hright (τ, y0) hmem
      have hy : 0 ≤ y0 := hy0 (τ, y0) hmem
      nlinarith
    have hτ_lt : τ < 1 := by
      by_contra hge
      have hτ1 : τ = 1 := by linarith
      have hy_zero : y0 = 0 := by
        have hr : y0 ≤ D1 * (1 - τ) := hright (τ, y0) hmem
        have hy : 0 ≤ y0 := hy0 (τ, y0) hmem
        rw [hτ1] at hr; linarith
      let tcmp := max c0 0
      have htcmp_mem : (tcmp, (0 : ℝ)) ∈ C := by
        have ht0 : 0 ≤ tcmp := le_max_right c0 0
        have ht1 : tcmp ≤ 1 := max_le (le_of_lt hc0_lt) zero_le_one
        convert hConv h00 h10 (by linarith : 0 ≤ 1 - tcmp) ht0 (by ring) using 1; ext <;> simp
      have hle : φ (tcmp, 0) ≤ φ (τ, y0) := hmax htcmp_mem
      simp only [φ, hτ1, hy_zero, mul_zero, zero_sub] at hle
      by_cases hc0_nn : 0 ≤ c0
      · rw [show tcmp = c0 from max_eq_left hc0_nn] at hle; nlinarith [hc0_lt]
      · rw [show tcmp = 0 from max_eq_right (le_of_not_ge hc0_nn)] at hle; nlinarith [hc0_lt]
    have hLτ : 0 < L0 - τ := by linarith
    let mstar := (δ * y0 + 2 * (τ - c0)) / (δ * (L0 - τ))
    have hSupp_star : ∀ p ∈ C, p.2 ≤ y0 + mstar * (p.1 - τ) := by
      intro p hp
      let dt := p.1 - τ; let dy := p.2 - y0
      let Alin := δ * (L0 - τ) * dy - (δ * y0 + 2 * (τ - c0)) * dt
      let Bquad := δ * dt * dy + dt ^ 2
      have hAlin : Alin ≤ 0 := by
        by_contra hpos; push Not at hpos
        let s := min (1 : ℝ) (Alin / (2 * (|Bquad| + 1)))
        have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hpos (by positivity))
        have hs_le1 : s ≤ 1 := min_le_left _ _
        have hle : φ ((1 - s) • (τ, y0) + s • p) ≤ φ (τ, y0) :=
          hmax (hConv hmem hp (by linarith : 0 ≤ 1 - s) (le_of_lt hs_pos) (by ring))
        have hexp : φ ((1 - s) • (τ, y0) + s • p) - φ (τ, y0) = s * Alin - s ^ 2 * Bquad := by
          simp only [φ, Alin, Bquad, dt, dy, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]; ring
        have h2 : Alin ≤ s * Bquad := by
          have hmul : s * (Alin - s * Bquad) ≤ 0 := by nlinarith [hle, hexp]
          nlinarith [hs_pos, hmul]
        have h3 : s * Bquad ≤ s * (|Bquad| + 1) := by nlinarith [le_abs_self Bquad, hs_pos]
        have h4 : s ≤ Alin / (2 * (|Bquad| + 1)) := min_le_right _ _
        have h5 : s * (|Bquad| + 1) ≤ Alin / 2 := by
          have hbpos : (0 : ℝ) < |Bquad| + 1 := by positivity
          calc s * (|Bquad| + 1)
              ≤ Alin / (2 * (|Bquad| + 1)) * (|Bquad| + 1) :=
                mul_le_mul_of_nonneg_right h4 (le_of_lt hbpos)
            _ = Alin / 2 := by field_simp [ne_of_gt hbpos]
        linarith
      have hden_pos : 0 < δ * (L0 - τ) := mul_pos hδ_pos hLτ
      have hmul : δ * (L0 - τ) * (p.2 - y0) ≤ (δ * y0 + 2 * (τ - c0)) * (p.1 - τ) := by
        dsimp only [Alin, dt, dy] at hAlin; linarith
      have hdiv : p.2 - y0 ≤ mstar * (p.1 - τ) := by
        dsimp only [mstar]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
      linarith
    by_cases hτ0 : 0 < τ
    · have hmb := support_slope_bounds h00 h10 hleft hright hmem hτ0 hτ_lt hSupp_star
      have hden := hDenom mstar hmb.1 hmb.2
      refine ⟨τ, y0, mstar, hmem, hy0 _ hmem, hyH _ hmem, hmb.1, hmb.2, hSupp_star,
        Or.inr ⟨hτ0, hτ_lt, fun h => absurd h (not_le_of_gt hδ_pos), ?_⟩⟩
      have hcsq := tangent_strip_complete_sq (L0 := L0) (r0 := r0) (δ := δ) (τ := τ) (y0 := y0)
        (m := mstar) (ne_of_gt hδ_pos) (ne_of_gt hden)
      dsimp only at hcsq
      have hsq0 : δ * ((L0 - τ) * mstar - y0) - 2 * (τ - c0) = 0 := by
        dsimp only [mstar]
        have hδne : δ ≠ 0 := ne_of_gt hδ_pos
        have hLne : L0 - τ ≠ 0 := ne_of_gt hLτ
        field_simp; ring
      rw [max_eq_left (le_of_lt hδ_pos), hcsq, hsq0,
        show 2 * (L0 - τ) * y0 = U0 * y0 - 2 * (τ - c0) * y0 by dsimp only [U0, c0]; ring]
      simp only [zero_pow two_ne_zero, zero_div, add_zero]
      exact le_rfl
    · have hτ_eq0 : τ = 0 := by linarith
      have hy_eq0 : y0 = 0 := by
        have hl : y0 ≤ mP * τ := hleft (τ, y0) hmem
        have hy : 0 ≤ y0 := hy0 (τ, y0) hmem
        rw [hτ_eq0] at hl; linarith
      have hmstar_nn : 0 ≤ mstar := by
        have h1 := hSupp_star (1, 0) h10; dsimp only at h1; rw [hτ_eq0, hy_eq0] at h1; linarith
      have hmstar_eq : mstar = -2 * c0 / (δ * L0) := by
        dsimp only [mstar]; rw [hτ_eq0, hy_eq0]; ring
      have hc0_le : c0 ≤ 0 := by
        rw [hmstar_eq, div_nonneg_iff] at hmstar_nn
        have hpos : 0 < δ * L0 := mul_pos hδ_pos (by linarith)
        rcases hmstar_nn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      let m := min mstar mP
      have hm_nn : 0 ≤ m := le_min hmstar_nn (le_of_lt hmP)
      have hm_lo : -D1 ≤ m := by linarith
      have hm_hi : m ≤ mP := min_le_right _ _
      have hden := hDenom m hm_lo hm_hi
      have hSupp_m : ∀ p ∈ C, p.2 ≤ 0 + m * (p.1 - 0) := by
        intro p hp
        have hp1 : 0 ≤ p.1 := by nlinarith [hleft p hp, hy0 p hp]
        have h1 : p.2 ≤ mstar * p.1 := by
          have := hSupp_star p hp; rw [hτ_eq0, hy_eq0] at this; linarith
        simp only [zero_add, sub_zero]; dsimp only [m]
        rcases le_total mstar mP with hle | hle
        · rw [min_eq_left hle]; exact h1
        · rw [min_eq_right hle]; exact hleft p hp
      refine ⟨0, 0, m, h00, le_rfl, hyH _ h00, hm_lo, hm_hi, hSupp_m,
        Or.inl ⟨rfl, hc0_le, rfl, ?_⟩⟩
      have hδL0m : δ * L0 * m ≤ -2 * c0 := by
        have hm_le : m ≤ -2 * c0 / (δ * L0) := by rw [← hmstar_eq]; exact min_le_left _ _
        rw [le_div_iff₀ (mul_pos hδ_pos (by linarith : 0 < L0))] at hm_le; linarith
      have halg : 2 * (1 + δ * m) * stripDelta U0 c0 r0 δ 0 0 m =
          m * (2 * U0 * c0 + δ * m * L0 ^ 2) := by
        unfold stripDelta; dsimp only [U0, c0]
        have hne : 1 + δ * m ≠ 0 := ne_of_gt hden
        field_simp; ring
      have hbound : 2 * U0 * c0 + δ * m * L0 ^ 2 ≤ 2 * r0 * c0 := by
        have hmul : δ * m * L0 ^ 2 ≤ -2 * c0 * L0 := by nlinarith [hδL0m, hL0]
        have hUr : U0 - L0 = r0 := by dsimp only [U0]; ring
        nlinarith [hmul, hUr]
      have hprod : 2 * (1 + δ * m) * stripDelta U0 c0 r0 δ 0 0 m ≤ 0 := by
        rw [halg]; nlinarith [hm_nn, hbound, show 2 * r0 * c0 ≤ 0 by nlinarith]
      nlinarith [hden, hprod]

lemma double_contact_bound {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V) (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0)
    (j : Fin 5) {Y1 Y2 : Pt} (hY1 : Y1 ∈ closedCap K V j) (hY2 : Y2 ∈ closedCap K V j) :
    let τ := (toLocal V j Y1).1
    let y := (toLocal V j Y1).2
    let τ' := (toLocalRev V j Y2).1
    let y' := (toLocalRev V j Y2).2
    (1 - τ') * y + (1 - τ) * y' + earLambda V j * y * y' ≤ capB K V j := by
  intro τ y τ' y'
  let σ := (toLocal V j Y2).1
  have hσ_eq : σ = 1 - τ' + earLambda V j * y' := by
    have h := congr_arg Prod.fst (toLocal_fromLocalRev hP j (toLocalRev V j Y2))
    rwa [fromLocalRev_toLocalRev hP j Y2] at h
  rw [show (1 - τ') * y + (1 - τ) * y' + earLambda V j * y * y' = σ * y + (1 - τ) * y' by
    rw [hσ_eq]; ring]
  have hb1 := cap_coords_bounds hP j (hSupp j Y1 hY1.1) (hSupp (j + 1) Y1 hY1.1)
  have hb2 := cap_coords_bounds hP j (hSupp j Y2 hY2.1) (hSupp (j + 1) Y2 hY2.1)
  have hy_nn : 0 ≤ y := hY1.2; have hy'_nn : 0 ≤ y' := hY2.2
  have hy'2 : (toLocal V j Y2).2 = y' := rfl
  have hτ_nn : 0 ≤ τ := by nlinarith [hb1.1, mPlus_pos hP j]
  have hτ_le1 : τ ≤ 1 := by nlinarith [hb1.2.1, hP.hD (j + 1)]
  have hσ_nn : 0 ≤ σ := by nlinarith [hb2.1, hy'2, mPlus_pos hP j]
  have hσ_le1 : σ ≤ 1 := by nlinarith [hb2.2.1, hy'2, hP.hD (j + 1)]
  rcases exists_capH_attained hK hVK j with ⟨_, _, _, hHmax⟩
  have hHB := capH_nonneg_le_capB hK hVK j
  by_cases hord : τ ≤ σ
  · let C := toLocal V j '' closedCap K V j
    have hC_area : area C = capB K V j / 2 := by
      unfold capB; rw [area_image_toLocal hP j]; ring
    have hC_fin : MeasureTheory.volume C ≠ ⊤ :=
      ((hK.compact.inter_right (isClosed_le continuous_const (cg_continuous_yHeight V j))).image
        (cg_continuous_toLocal V j)).measure_lt_top.ne
    have hC_conv : Convex ℝ C := by
      have hc := hK.convex.inter (cg_convex_det2_ge (V j) (edgeVec V j) 0)
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Z, hZ, rfl⟩ s t hs ht hst
      refine ⟨s • X + t • Z, hc hX hZ hs ht hst, ?_⟩
      ext
      · simp only [toLocal, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [cg_affine_comb_sub (V j) X Z hst, det2_add_left, det2_smul_left, det2_smul_left]; ring
      · simp only [toLocal, yHeight, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [cg_affine_comb_sub (V j) X Z hst, det2_add_left, det2_smul_left, det2_smul_left]
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ C :=
      ⟨V j, ⟨hVK j, by simp [yHeight, det2]⟩, by simp [toLocal, yHeight, det2]⟩
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ C := by
      refine ⟨V (j + 1), ⟨hVK (j + 1), by unfold yHeight edgeVec; rw [det2_self]⟩, ?_⟩
      ext
      · simp only [toLocal]
        rw [show V (j + 1) - V j = edgeVec V j from rfl,
          show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
            unfold earD; rw [cg_fin5_add1_sub1],
          div_self (ne_of_gt (hP.hD (j + 1)))]
      · simp only [toLocal, yHeight]; unfold edgeVec; rw [det2_self]
    have hτ0 : (τ, (0 : ℝ)) ∈ C := by
      convert hC_conv h00 h10 (by linarith : 0 ≤ 1 - τ) hτ_nn (by ring) using 1; ext <;> simp
    have hσ0 : (σ, (0 : ℝ)) ∈ C := by
      convert hC_conv h00 h10 (by linarith : 0 ≤ 1 - σ) hσ_nn (by ring) using 1; ext <;> simp
    have hP1 : (τ, y) ∈ C := ⟨Y1, hY1, rfl⟩
    have hP2 : (σ, y') ∈ C := ⟨Y2, hY2, rfl⟩
    let T1 := convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (τ, 0), (τ, y)} : Set Pt)
    let T2 := convexHull ℝ ({(τ, (0 : ℝ)), (σ, 0), (σ, y')} : Set Pt)
    let T3 := convexHull ℝ ({(τ, (0 : ℝ)), (σ, y'), (τ, y)} : Set Pt)
    let T4 := convexHull ℝ ({(σ, (0 : ℝ)), (1, 0), (σ, y')} : Set Pt)
    have hT1C : T1 ⊆ C := convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hC_conv
    have hT2C : T2 ⊆ C := convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hC_conv
    have hT3C : T3 ⊆ C := convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hC_conv
    have hT4C : T4 ⊆ C := convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hC_conv
    have hT1_le : T1 ⊆ { p : Pt | p.1 ≤ τ } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hτ_nn]) (cg_convex_fst_le τ)
    have hT2_ge : T2 ⊆ { p : Pt | τ ≤ p.1 } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hord]) (cg_convex_fst_ge τ)
    have hT3_ge : T3 ⊆ { p : Pt | τ ≤ p.1 } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hord]) (cg_convex_fst_ge τ)
    have hT2_le : T2 ⊆ { p : Pt | p.1 ≤ σ } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hord]) (cg_convex_fst_le σ)
    have hT3_le : T3 ⊆ { p : Pt | p.1 ≤ σ } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hord]) (cg_convex_fst_le σ)
    have hT4_ge : T4 ⊆ { p : Pt | σ ≤ p.1 } :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp [hσ_le1]) (cg_convex_fst_ge σ)
    have hM_area : area (T2 ∪ T3) = (σ - τ) * (y' + y) / 2 := by
      have hd2 : det2 ((σ, (0 : ℝ)) - (τ, 0)) ((σ, y') - (τ, 0)) = (σ - τ) * y' := by simp [det2]
      have hd3 : det2 ((σ, y') - (τ, (0 : ℝ))) ((τ, y) - (τ, 0)) = (σ - τ) * y := by simp [det2]
      by_cases hts : τ = σ
      · rw [hts, sub_self, zero_mul, zero_div]
        have hnull : MeasureTheory.volume (T2 ∪ T3) = 0 := by
          apply MeasureTheory.measure_mono_null _ (cg_volume_line_zero (σ, 0) (0, 1) (by simp))
          rintro p (hp | hp)
          · change det2 (p - (σ, 0)) (0, 1) = 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
            have h1 : τ ≤ p.1 := hT2_ge hp; have h2 : p.1 ≤ σ := hT2_le hp; linarith
          · change det2 (p - (σ, 0)) (0, 1) = 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
            have h1 : τ ≤ p.1 := hT3_ge hp; have h2 : p.1 ≤ σ := hT3_le hp; linarith
        unfold area; rw [hnull]; simp
      · have hv : (σ, y') - (τ, 0) ≠ 0 :=
          fun h0 => hts (by have := congr_arg Prod.fst h0; simp at this; linarith)
        rw [cg_area_union_of_sep_line hv (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet
          (cg_volume_convexHull_triple_ne_top _ _ _) (cg_volume_convexHull_triple_ne_top _ _ _)]
        · rw [cg_area_triangle_of_nonneg (by rw [hd2]; exact mul_nonneg (by linarith) hy'_nn),
            cg_area_triangle_of_nonneg (by rw [hd3]; exact mul_nonneg (by linarith) hy_nn), hd2, hd3]
          ring
        · apply convexHull_min _ (cg_convex_det2_ge (τ, 0) ((σ, y') - (τ, 0)) 0)
          rintro x (rfl | rfl | rfl)
          · change 0 ≤ det2 ((τ, 0) - (τ, 0)) _; simp [det2]
          · change 0 ≤ det2 ((σ, 0) - (τ, 0)) ((σ, y') - (τ, 0))
            rw [hd2]; exact mul_nonneg (by linarith) hy'_nn
          · change 0 ≤ det2 ((σ, y') - (τ, 0)) ((σ, y') - (τ, 0)); rw [det2_self]
        · apply convexHull_min _ (cg_convex_det2_le (τ, 0) ((σ, y') - (τ, 0)) 0)
          rintro x (rfl | rfl | rfl)
          · change det2 ((τ, 0) - (τ, 0)) _ ≤ 0; simp [det2]
          · change det2 ((σ, y') - (τ, 0)) ((σ, y') - (τ, 0)) ≤ 0; rw [det2_self]
          · change det2 ((τ, y) - (τ, 0)) ((σ, y') - (τ, 0)) ≤ 0
            rw [det2_antisymm, hd3]; nlinarith
    have hM_fin : MeasureTheory.volume (T2 ∪ T3) ≠ ⊤ :=
      ((cg_isCompact_convexHull_triple _ _ _).union (cg_isCompact_convexHull_triple _ _ _)).measure_lt_top.ne
    have hM_meas : MeasurableSet (T2 ∪ T3) :=
      (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet.union
        (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet
    have hM4_area : area ((T2 ∪ T3) ∪ T4) = ((σ - τ) * (y' + y) + (1 - σ) * y') / 2 := by
      rw [cg_area_union_of_sep_line (show ((0 : ℝ), (-1 : ℝ)) ≠ 0 by simp)
        (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet hM_fin
        (cg_volume_convexHull_triple_ne_top _ _ _)]
      · have hd4 : det2 (((1 : ℝ), (0 : ℝ)) - (σ, 0)) ((σ, y') - (σ, 0)) = (1 - σ) * y' := by
          simp [det2]
        rw [hM_area, cg_area_triangle_of_nonneg (by rw [hd4]; exact mul_nonneg (by linarith) hy'_nn),
          hd4]; ring
      · rintro p (hp | hp)
        · change 0 ≤ det2 (p - (σ, 0)) (0, -1); simp only [det2, Prod.fst_sub, Prod.snd_sub]
          have : p.1 ≤ σ := hT2_le hp; linarith
        · change 0 ≤ det2 (p - (σ, 0)) (0, -1); simp only [det2, Prod.fst_sub, Prod.snd_sub]
          have : p.1 ≤ σ := hT3_le hp; linarith
      · intro p hp
        change det2 (p - (σ, 0)) (0, -1) ≤ 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
        have : σ ≤ p.1 := hT4_ge hp; linarith
    have hM4_fin : MeasureTheory.volume ((T2 ∪ T3) ∪ T4) ≠ ⊤ :=
      (((cg_isCompact_convexHull_triple _ _ _).union (cg_isCompact_convexHull_triple _ _ _)).union
        (cg_isCompact_convexHull_triple _ _ _)).measure_lt_top.ne
    have hU_le := cg_area_mono
      (Set.union_subset hT1C (Set.union_subset (Set.union_subset hT2C hT3C) hT4C)) hC_fin
    rw [cg_area_union_of_sep_line (show ((0 : ℝ), (-1 : ℝ)) ≠ 0 by simp)
      (hM_meas.union (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet)
      (cg_volume_convexHull_triple_ne_top _ _ _) hM4_fin, hM4_area, hC_area] at hU_le
    · have hd1 : det2 ((τ, (0 : ℝ)) - (0, 0)) ((τ, y) - (0, 0)) = τ * y := by simp [det2]
      rw [cg_area_triangle_of_nonneg (by rw [hd1]; exact mul_nonneg hτ_nn hy_nn), hd1] at hU_le
      linarith
    · intro p hp
      change 0 ≤ det2 (p - (τ, 0)) (0, -1); simp only [det2, Prod.fst_sub, Prod.snd_sub]
      have : p.1 ≤ τ := hT1_le hp; linarith
    · rintro p ((hp | hp) | hp)
      · change det2 (p - (τ, 0)) (0, -1) ≤ 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
        have : τ ≤ p.1 := hT2_ge hp; linarith
      · change det2 (p - (τ, 0)) (0, -1) ≤ 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
        have : τ ≤ p.1 := hT3_ge hp; linarith
      · change det2 (p - (τ, 0)) (0, -1) ≤ 0; simp only [det2, Prod.fst_sub, Prod.snd_sub]
        have : σ ≤ p.1 := hT4_ge hp; linarith
  · have hlt : σ < τ := lt_of_not_ge hord
    have hy1 : yHeight V j Y1 = y := rfl
    have hy2 : yHeight V j Y2 = y' := rfl
    have h1 : σ * y ≤ σ * capH K V j := by
      rw [← hy1]; exact mul_le_mul_of_nonneg_left (hHmax Y1 hY1.1) hσ_nn
    have h2 : (1 - τ) * y' ≤ (1 - τ) * capH K V j := by
      rw [← hy2]; exact mul_le_mul_of_nonneg_left (hHmax Y2 hY2.1) (by linarith : 0 ≤ 1 - τ)
    have hsum : (1 - τ') * y + (1 - τ) * y' + earLambda V j * y * y' = σ * y + (1 - τ) * y' := by
      rw [hσ_eq]; ring
    nlinarith [hHB.1, hHB.2, h1, h2, hlt, hsum]

/-! ### Four-Tangent Enclosure Bound (5.11) -/

private lemma fin4_dirs_pos_cone {u : Fin 4 → Pt}
    (hu : ∀ k : Fin 4, 0 < det2 (u k) (u (k + 1))) {v : Pt}
    (hv : ∀ k : Fin 4, 0 ≤ det2 (u k) v) : v = 0 := by
  have h01 : 0 < det2 (u 0) (u 1) := hu 0
  have h12 : 0 < det2 (u 1) (u 2) := hu 1
  have h23 : 0 < det2 (u 2) (u 3) := hu 2
  have h30 : 0 < det2 (u 3) (u 0) := hu 3
  have hv0 : 0 ≤ det2 (u 0) v := hv 0
  have hv1 : 0 ≤ det2 (u 1) v := hv 1
  have hv2 : 0 ≤ det2 (u 2) v := hv 2
  have hv3 : 0 ≤ det2 (u 3) v := hv 3
  have hvec_zero : ∀ a b : Pt, det2 a b ≠ 0 → det2 a v = 0 → det2 b v = 0 → v = 0 := by
    intro a b hab hav hbv
    have hc := cg_det2_cramer v a b
    rw [det2_antisymm v b, det2_antisymm v a, hav, hbv] at hc
    simp only [neg_zero, zero_smul, sub_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left hab
  by_cases hs02 : det2 (u 0) (u 2) ≤ 0
  · have hcomb : det2 (u 1) (u 2) • u 0 + (-det2 (u 0) (u 2)) • u 1 + det2 (u 0) (u 1) • u 2 = 0 := by
      rw [cg_det2_cramer (u 0) (u 1) (u 2)]; module
    have h0 := congr_arg (fun w => det2 w v) hcomb
    rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left] at h0
    rw [show det2 (0 : Pt) v = 0 by simp [det2]] at h0
    have h0v : det2 (u 0) v = 0 := by nlinarith
    have h2v : det2 (u 2) v = 0 := by nlinarith
    by_cases hs02_eq : det2 (u 0) (u 2) = 0
    · have hv_eq := cg_parallel_of_det2_zero (show det2 (u 1) (u 0) ≠ 0 by
        rw [det2_antisymm]; exact neg_ne_zero.mpr (ne_of_gt h01)) h0v
      have h3v := congr_arg (det2 (u 3)) hv_eq
      rw [det2_smul_right, det2_antisymm (u 1) (u 0)] at h3v
      have hmul : det2 (u 3) v * det2 (u 0) (u 1) = -det2 (u 1) v * det2 (u 3) (u 0) := by
        have hne : det2 (u 0) (u 1) ≠ 0 := ne_of_gt h01
        field_simp at h3v; linarith
      have hd1 : det2 (u 1) v = 0 := by nlinarith
      rw [hd1, zero_div, zero_smul] at hv_eq; exact hv_eq
    · exact hvec_zero (u 0) (u 2) hs02_eq h0v h2v
  · have hs02_pos : 0 < det2 (u 0) (u 2) := lt_of_not_ge hs02
    have hcomb : det2 (u 3) (u 0) • u 2 + det2 (u 0) (u 2) • u 3 + det2 (u 2) (u 3) • u 0 = 0 := by
      rw [cg_det2_cramer (u 2) (u 3) (u 0), det2_antisymm (u 2) (u 0)]; module
    have h0 := congr_arg (fun w => det2 w v) hcomb
    rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left] at h0
    rw [show det2 (0 : Pt) v = 0 by simp [det2]] at h0
    exact hvec_zero (u 2) (u 3) (ne_of_gt h23) (by nlinarith) (by nlinarith)

noncomputable def cgLineInter (P1 u1 P2 u2 : Pt) : Pt :=
  P1 + (det2 (P2 - P1) u2 / det2 u1 u2) • u1

private lemma cgLineInter_det_left {P1 u1 P2 u2 : Pt} :
    det2 u1 (cgLineInter P1 u1 P2 u2 - P1) = 0 := by
  unfold cgLineInter; rw [add_sub_cancel_left, det2_smul_right, det2_self, mul_zero]

private lemma cgLineInter_det_right {P1 u1 P2 u2 : Pt} (h : det2 u1 u2 ≠ 0) :
    det2 u2 (cgLineInter P1 u1 P2 u2 - P2) = 0 := by
  unfold cgLineInter
  rw [show P1 + (det2 (P2 - P1) u2 / det2 u1 u2) • u1 - P2 =
      -(P2 - P1) + (det2 (P2 - P1) u2 / det2 u1 u2) • u1 by abel,
    det2_add_right, cg_det2_neg_right, det2_smul_right, det2_antisymm u2 u1,
    det2_antisymm u2 (P2 - P1)]
  field_simp [h]; ring

private lemma cgLineInter_unique {P1 u1 P2 u2 Q : Pt} (h : det2 u1 u2 ≠ 0)
    (h1 : det2 u1 (Q - P1) = 0) (h2 : det2 u2 (Q - P2) = 0) :
    Q = cgLineInter P1 u1 P2 u2 := by
  let X := cgLineInter P1 u1 P2 u2
  have hx1 : det2 u1 (Q - X) = 0 := by
    rw [show Q - X = (Q - P1) - (X - P1) by abel, det2_sub_right, h1, cgLineInter_det_left, sub_zero]
  have hx2 : det2 u2 (Q - X) = 0 := by
    rw [show Q - X = (Q - P2) - (X - P2) by abel, det2_sub_right, h2, cgLineInter_det_right h, sub_zero]
  have hc := cg_det2_cramer (Q - X) u1 u2
  rw [det2_antisymm (Q - X) u2, det2_antisymm (Q - X) u1, hx1, hx2] at hc
  simp only [neg_zero, zero_smul, sub_zero] at hc
  exact sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_left h)

private lemma four_tangent_vertices_in_halfPlanes {K : Set Pt} {u P : Fin 4 → Pt}
    (hPK : ∀ k : Fin 4, P k ∈ K)
    (hSupp : ∀ k : Fin 4, ∀ Y ∈ K, 0 ≤ det2 (u k) (Y - P k))
    (hu : ∀ k : Fin 4, 0 < det2 (u k) (u (k + 1))) (k m : Fin 4) :
    0 ≤ det2 (u m) (cgLineInter (P k) (u k) (P (k + 1)) (u (k + 1)) - P m) := by
  let X := cgLineInter (P k) (u k) (P (k + 1)) (u (k + 1))
  have hXl : det2 (u k) (X - P k) = 0 := cgLineInter_det_left
  have hXr : det2 (u (k + 1)) (X - P (k + 1)) = 0 := cgLineInter_det_right (ne_of_gt (hu k))
  have hcases : m = k ∨ m = k + 1 ∨ m = k + 2 ∨ m = k + 3 := by
    fin_cases k <;> fin_cases m <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hXl]
  · rw [hXr]
  · have hpar : det2 (u (k + 1)) (P (k + 1) - X) = 0 := by
      rw [show P (k + 1) - X = -(X - P (k + 1)) by abel, cg_det2_neg_right, hXr, neg_zero]
    have ht_eq := cg_parallel_of_det2_zero (ne_of_gt (hu k)) hpar
    set t := det2 (u k) (P (k + 1) - X) / det2 (u k) (u (k + 1))
    have ht_nn : 0 ≤ t := div_nonneg (by
      rw [show P (k + 1) - X = (P (k + 1) - P k) - (X - P k) by abel, det2_sub_right, hXl, sub_zero]
      exact hSupp k (P (k + 1)) (hPK (k + 1))) (le_of_lt (hu k))
    rw [show X - P (k + 2) = (P (k + 1) - P (k + 2)) - t • u (k + 1) by rw [← ht_eq]; abel,
      det2_sub_right, det2_smul_right, det2_antisymm (u (k + 2)) (u (k + 1))]
    have h2 : 0 < det2 (u (k + 1)) (u (k + 2)) := by
      have := hu (k + 1); rwa [show (k + 1) + 1 = k + 2 by fin_cases k <;> decide] at this
    nlinarith [hSupp (k + 2) (P (k + 1)) (hPK (k + 1)), ht_nn, h2]
  · have hs_eq := cg_parallel_of_det2_zero (show det2 (u (k + 1)) (u k) ≠ 0 by
      rw [det2_antisymm]; exact neg_ne_zero.mpr (ne_of_gt (hu k))) hXl
    set s := det2 (u (k + 1)) (X - P k) / det2 (u (k + 1)) (u k)
    have hs_nn : 0 ≤ s := by
      dsimp only [s]; rw [det2_antisymm (u (k + 1)) (u k)]
      have hnum : det2 (u (k + 1)) (X - P k) ≤ 0 := by
        rw [show X - P k = (X - P (k + 1)) - (P k - P (k + 1)) by abel, det2_sub_right, hXr, zero_sub]
        linarith [hSupp (k + 1) (P k) (hPK k)]
      exact div_nonneg_of_nonpos hnum (by linarith [hu k])
    rw [show X - P (k + 3) = (P k - P (k + 3)) + s • u k by rw [← hs_eq]; abel,
      det2_add_right, det2_smul_right]
    have h2 : 0 < det2 (u (k + 3)) (u k) := by
      have := hu (k + 3); rwa [show (k + 3) + 1 = k by fin_cases k <;> decide] at this
    nlinarith [hSupp (k + 3) (P k) (hPK k), hs_nn, h2]

private lemma degenerate_pair_mem_seg {u : Fin 4 → Pt} {A B Y : Pt} {La Lb : ℝ}
    (hAB : B - A = La • u 2) (hrel : La • u 2 + Lb • u 0 = 0)
    (hLa : 0 < La) (hLb_nn : 0 ≤ Lb)
    (hu12 : 0 < det2 (u 1) (u 2)) (hu23 : 0 < det2 (u 2) (u 3))
    (hY0 : 0 ≤ det2 (u 0) (Y - A)) (hY1 : 0 ≤ det2 (u 1) (Y - A))
    (hY2 : 0 ≤ det2 (u 2) (Y - A)) (hY3 : 0 ≤ det2 (u 3) (Y - B)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y = (1 - t) • A + t • B := by
  have hLb : 0 < Lb := by
    by_contra hle
    have h0 : Lb = 0 := le_antisymm (le_of_not_gt hle) hLb_nn
    rw [h0, zero_smul, add_zero] at hrel
    have hu2 : u 2 = 0 := (smul_eq_zero.mp hrel).resolve_left (ne_of_gt hLa)
    rw [hu2] at hu12; simp [det2] at hu12
  have hpar : det2 (u 2) (Y - A) = 0 := by
    have h0 := congr_arg (fun w => det2 w (Y - A)) hrel
    rw [det2_add_left, det2_smul_left, det2_smul_left] at h0
    rw [show det2 (0 : Pt) (Y - A) = 0 by simp [det2]] at h0
    nlinarith
  have hYs := cg_parallel_of_det2_zero (ne_of_gt hu12) hpar
  set s := det2 (u 1) (Y - A) / det2 (u 1) (u 2)
  have hs0 : 0 ≤ s := div_nonneg hY1 (le_of_lt hu12)
  have hs1 : s ≤ La := by
    have hsub : Y - B = (s - La) • u 2 := by
      calc Y - B = (Y - A) - (B - A) := by abel
        _ = s • u 2 - La • u 2 := by rw [hYs, hAB]
        _ = (s - La) • u 2 := by module
    rw [hsub, det2_smul_right, det2_antisymm (u 3) (u 2)] at hY3
    nlinarith
  refine ⟨s / La, div_nonneg hs0 (le_of_lt hLa), (div_le_one hLa).mpr hs1, ?_⟩
  have h1 := congr_arg Prod.fst hYs; have h2 := congr_arg Prod.fst hAB
  have h3 := congr_arg Prod.snd hYs; have h4 := congr_arg Prod.snd hAB
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [ne_of_gt hLa]; linear_combination La * h1 - s * h2
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [ne_of_gt hLa]; linear_combination La * h3 - s * h4

lemma four_tangent_enclosure {K : Set Pt} {u P : Fin 4 → Pt}
    (hPK : ∀ k : Fin 4, P k ∈ K)
    (hSupp : ∀ k : Fin 4, ∀ Y ∈ K, 0 ≤ det2 (u k) (Y - P k))
    (hu : ∀ k : Fin 4, 0 < det2 (u k) (u (k + 1))) :
    let X : Fin 4 → Pt := fun k => cgLineInter (P k) (u k) (P (k + 1)) (u (k + 1))
    K ⊆ convexHull ℝ (Set.range X) ∧
    area (convexHull ℝ (Set.range X)) = quadDoubleArea (X 0) (X 1) (X 2) (X 3) / 2 ∧
    qVal K ≤ quadDoubleArea (X 0) (X 1) (X 2) (X 3) / 2 := by
  intro X
  have hXl : ∀ k : Fin 4, det2 (u k) (X k - P k) = 0 := fun _ => cgLineInter_det_left
  have hXr : ∀ k : Fin 4, det2 (u (k + 1)) (X k - P (k + 1)) = 0 := fun k =>
    cgLineInter_det_right (ne_of_gt (hu k))
  have hXin := four_tangent_vertices_in_halfPlanes hPK hSupp hu
  let L : Fin 4 → ℝ := fun k => det2 (u k) (X (k + 1) - X k) / det2 (u k) (u (k + 1))
  have hL_nn : ∀ k : Fin 4, 0 ≤ L k := fun k => div_nonneg (by
    rw [show X (k + 1) - X k = (X (k + 1) - P k) - (X k - P k) by abel,
      det2_sub_right, hXl k, sub_zero]; exact hXin (k + 1) k) (le_of_lt (hu k))
  have hEdge : ∀ k : Fin 4, X (k + 1) - X k = L k • u (k + 1) := fun k =>
    cg_parallel_of_det2_zero (ne_of_gt (hu k)) (by
      rw [show X (k + 1) - X k = (X (k + 1) - P (k + 1)) - (X k - P (k + 1)) by abel,
        det2_sub_right, hXl (k + 1), hXr k, sub_zero])
  have hE0 : X 1 - X 0 = L 0 • u 1 := hEdge 0
  have hE1 : X 2 - X 1 = L 1 • u 2 := hEdge 1
  have hE2 : X 3 - X 2 = L 2 • u 3 := hEdge 2
  have hE3 : X 0 - X 3 = L 3 • u 0 := hEdge 3
  have hu01 : 0 < det2 (u 0) (u 1) := hu 0
  have hu12 : 0 < det2 (u 1) (u 2) := hu 1
  have hu23 : 0 < det2 (u 2) (u 3) := hu 2
  have hu30 : 0 < det2 (u 3) (u 0) := hu 3
  have ha_eq : det2 (X 1 - X 0) (X 2 - X 0) = L 0 * L 1 * det2 (u 1) (u 2) := by
    rw [show X 2 - X 0 = (X 1 - X 0) + (X 2 - X 1) by abel, det2_add_right, det2_self, zero_add,
      hE0, hE1, det2_smul_left, det2_smul_right]; ring
  have hb_eq : det2 (X 2 - X 0) (X 3 - X 0) = L 2 * L 3 * det2 (u 3) (u 0) := by
    rw [show det2 (X 2 - X 0) (X 3 - X 0) = det2 (X 3 - X 2) (X 0 - X 3) by unfold det2; simp; ring,
      hE2, hE3, det2_smul_left, det2_smul_right]; ring
  have ha_nn : 0 ≤ det2 (X 1 - X 0) (X 2 - X 0) := by
    rw [ha_eq]; exact mul_nonneg (mul_nonneg (hL_nn 0) (hL_nn 1)) (le_of_lt hu12)
  have hb_nn : 0 ≤ det2 (X 2 - X 0) (X 3 - X 0) := by
    rw [hb_eq]; exact mul_nonneg (mul_nonneg (hL_nn 2) (hL_nn 3)) (le_of_lt hu30)
  have hHalf_mem : ∀ Y : Pt, (∀ k : Fin 4, 0 ≤ det2 (u k) (Y - P k)) →
      Y ∈ convexHull ℝ (Set.range X) ∧
      (0 < det2 (X 1 - X 0) (X 2 - X 0) + det2 (X 2 - X 0) (X 3 - X 0) →
        Y ∈ convexHull ℝ ({X 0, X 1, X 2} : Set Pt) ∪ convexHull ℝ ({X 0, X 2, X 3} : Set Pt)) := by
    intro Y hY
    have hYl : ∀ k : Fin 4, 0 ≤ det2 (u k) (Y - X k) := fun k => by
      rw [show Y - X k = (Y - P k) - (X k - P k) by abel, det2_sub_right, hXl k, sub_zero]; exact hY k
    have hYr : ∀ k : Fin 4, 0 ≤ det2 (u (k + 1)) (Y - X k) := fun k => by
      rw [show Y - X k = (Y - P (k + 1)) - (X k - P (k + 1)) by abel, det2_sub_right, hXr k, sub_zero]
      exact hY (k + 1)
    have hYr0 : 0 ≤ det2 (u 1) (Y - X 0) := hYr 0
    have hYr1 : 0 ≤ det2 (u 2) (Y - X 1) := hYr 1
    have hYr2 : 0 ≤ det2 (u 3) (Y - X 2) := hYr 2
    have hYr3 : 0 ≤ det2 (u 0) (Y - X 3) := hYr 3
    have htriA : 0 < det2 (X 1 - X 0) (X 2 - X 0) → det2 (X 2 - X 0) (Y - X 0) ≤ 0 →
        Y ∈ convexHull ℝ ({X 0, X 1, X 2} : Set Pt) := by
      intro hpos hdiag; rw [cg_mem_convexHull_triangle_iff hpos]
      refine ⟨?_, ?_, ?_⟩
      · rw [det2_antisymm, hE0, det2_smul_left]; nlinarith [hL_nn 0, hYr0]
      · rw [det2_antisymm, hE1, det2_smul_left]; nlinarith [hL_nn 1, hYr1]
      · rw [show det2 (Y - X 2) (X 0 - X 2) = det2 (X 2 - X 0) (Y - X 0) by unfold det2; simp; ring]
        exact hdiag
    have htriB : 0 < det2 (X 2 - X 0) (X 3 - X 0) → 0 ≤ det2 (X 2 - X 0) (Y - X 0) →
        Y ∈ convexHull ℝ ({X 0, X 2, X 3} : Set Pt) := by
      intro hpos hdiag; rw [cg_mem_convexHull_triangle_iff hpos]
      refine ⟨by rw [det2_antisymm]; linarith, ?_, ?_⟩
      · rw [det2_antisymm, hE2, det2_smul_left]; nlinarith [hL_nn 2, hYr2]
      · rw [det2_antisymm, hE3, det2_smul_left]; nlinarith [hL_nn 3, hYr3]
    have hA_sub : convexHull ℝ ({X 0, X 1, X 2} : Set Pt) ⊆ convexHull ℝ (Set.range X) :=
      convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
    have hB_sub : convexHull ℝ ({X 0, X 2, X 3} : Set Pt) ⊆ convexHull ℝ (Set.range X) :=
      convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
    have hdiag_ge_a0 : det2 (X 1 - X 0) (X 2 - X 0) = 0 → 0 ≤ det2 (X 2 - X 0) (Y - X 0) := by
      intro ha0; rw [ha_eq] at ha0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_right (ne_of_gt hu12)) with h0 | h1
      · have hX1 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, h0, zero_smul])
        rw [← hX1, hE1, det2_smul_left]; exact mul_nonneg (hL_nn 1) hYr1
      · have hX2 : X 2 = X 1 := sub_eq_zero.mp (by rw [hE1, h1, zero_smul])
        rw [hX2, hE0, det2_smul_left]; exact mul_nonneg (hL_nn 0) hYr0
    have hdiag_le_b0 : det2 (X 2 - X 0) (X 3 - X 0) = 0 → det2 (X 2 - X 0) (Y - X 0) ≤ 0 := by
      intro hb0; rw [hb_eq] at hb0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right (ne_of_gt hu30)) with h2 | h3
      · have hX3 : X 3 = X 2 := sub_eq_zero.mp (by rw [hE2, h2, zero_smul])
        rw [show det2 (X 2 - X 0) (Y - X 0) = -det2 (X 0 - X 3) (Y - X 3) by
          rw [hX3]; unfold det2; simp; ring, hE3, det2_smul_left]
        nlinarith [hL_nn 3, hYr3]
      · have hX0 : X 0 = X 3 := sub_eq_zero.mp (by rw [hE3, h3, zero_smul])
        rw [show det2 (X 2 - X 0) (Y - X 0) = -det2 (X 3 - X 2) (Y - X 2) by
          rw [hX0]; unfold det2; simp; ring, hE2, det2_smul_left]
        nlinarith [hL_nn 2, hYr2]
    rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
    · rcases lt_or_eq_of_le hb_nn with hb_pos | hb_zero
      · rcases le_total (det2 (X 2 - X 0) (Y - X 0)) 0 with hle | hge
        · have h := htriA ha_pos hle; exact ⟨hA_sub h, fun _ => Or.inl h⟩
        · have h := htriB hb_pos hge; exact ⟨hB_sub h, fun _ => Or.inr h⟩
      · have h := htriA ha_pos (hdiag_le_b0 hb_zero.symm); exact ⟨hA_sub h, fun _ => Or.inl h⟩
    · rcases lt_or_eq_of_le hb_nn with hb_pos | hb_zero
      · have h := htriB hb_pos (hdiag_ge_a0 ha_zero.symm); exact ⟨hB_sub h, fun _ => Or.inr h⟩
      · refine ⟨?_, fun hpos => by linarith⟩
        have hall_eq : X 0 = X 1 ∧ X 1 = X 2 ∧ X 2 = X 3 → Y ∈ convexHull ℝ (Set.range X) := by
          rintro ⟨h01, h12, h23⟩
          have hv : ∀ k : Fin 4, 0 ≤ det2 (u k) (Y - X 0) := fun k => by
            have hXk : X k = X 0 := by fin_cases k <;> simp_all
            rw [← hXk]; exact hYl k
          rw [sub_eq_zero.mp (fin4_dirs_pos_cone hu hv)]; exact subset_convexHull ℝ _ ⟨0, rfl⟩
        have hsumL : L 0 • u 1 + L 1 • u 2 + L 2 • u 3 + L 3 • u 0 = 0 := by
          rw [← hE0, ← hE1, ← hE2, ← hE3]; abel
        have h01 : L 0 = 0 ∨ L 1 = 0 :=
          mul_eq_zero.mp ((mul_eq_zero.mp (ha_eq ▸ ha_zero.symm)).resolve_right (ne_of_gt hu12))
        have h23 : L 2 = 0 ∨ L 3 = 0 :=
          mul_eq_zero.mp ((mul_eq_zero.mp (hb_eq ▸ hb_zero.symm)).resolve_right (ne_of_gt hu30))
        rcases h01 with hL0 | hL1 <;> rcases h23 with hL2 | hL3
        · have hX10 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, hL0, zero_smul])
          have hX32 : X 3 = X 2 := sub_eq_zero.mp (by rw [hE2, hL2, zero_smul])
          by_cases hL1_0 : L 1 = 0
          · exact hall_eq ⟨hX10.symm, (sub_eq_zero.mp (by rw [hE1, hL1_0, zero_smul])).symm, hX32.symm⟩
          · rcases degenerate_pair_mem_seg (u := u) (by rw [← hX10]; exact hE1)
              (by rw [hL0, hL2, zero_smul, zero_smul, zero_add, add_zero] at hsumL; exact hsumL)
              (lt_of_le_of_ne (hL_nn 1) (Ne.symm hL1_0)) (hL_nn 3) hu12 hu23
              (hYl 0) hYr0 (by rw [← hX10]; exact hYr1) hYr2 with ⟨t, ht0, ht1, rfl⟩
            have hX0m : X 0 ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨0, rfl⟩
            have hX2m : X 2 ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨2, rfl⟩
            exact convex_convexHull ℝ _ hX0m hX2m (by linarith) ht0 (by ring)
        · have hrel : L 1 • u 2 + L 2 • u 3 = 0 := by
            rw [hL0, hL3, zero_smul, zero_smul, zero_add, add_zero] at hsumL; exact hsumL
          have hL2_0 : L 2 = 0 := by
            have h0 := congr_arg (det2 (u 2)) hrel
            rw [det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add, det2_smul_right] at h0
            simp only [det2, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self] at h0
            exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hu23)
          have hL1_0 : L 1 = 0 := by
            rw [hL2_0, zero_smul, add_zero] at hrel
            by_contra hne
            have hu2 : u 2 = 0 := (smul_eq_zero.mp hrel).resolve_left hne
            rw [hu2] at hu12; simp [det2] at hu12
          exact hall_eq ⟨(sub_eq_zero.mp (by rw [hE0, hL0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE1, hL1_0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE2, hL2_0, zero_smul])).symm⟩
        · have hrel : L 0 • u 1 + L 3 • u 0 = 0 := by
            rw [hL1, hL2, zero_smul, zero_smul, add_zero, add_zero] at hsumL; exact hsumL
          have hL0_0 : L 0 = 0 := by
            have h0 := congr_arg (det2 (u 0)) hrel
            rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero] at h0
            simp only [det2, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self] at h0
            exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hu01)
          have hL3_0 : L 3 = 0 := by
            rw [hL0_0, zero_smul, zero_add] at hrel
            by_contra hne
            have hu0 : u 0 = 0 := (smul_eq_zero.mp hrel).resolve_left hne
            rw [hu0] at hu01; simp [det2] at hu01
          exact hall_eq ⟨(sub_eq_zero.mp (by rw [hE0, hL0_0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE1, hL1, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE2, hL2, zero_smul])).symm⟩
        · have hX21 : X 2 = X 1 := sub_eq_zero.mp (by rw [hE1, hL1, zero_smul])
          have hX03 : X 0 = X 3 := sub_eq_zero.mp (by rw [hE3, hL3, zero_smul])
          by_cases hL0_0 : L 0 = 0
          · have hX10 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, hL0_0, zero_smul])
            exact hall_eq ⟨hX10.symm, hX21.symm, by rw [hX21, hX10, hX03]⟩
          · let u' : Fin 4 → Pt := ![u 3, u 0, u 1, u 2]
            rcases degenerate_pair_mem_seg (u := u') hE0
              (by rw [hL1, hL3, zero_smul, zero_smul, add_zero, add_zero] at hsumL
                  simpa [u', add_comm] using hsumL)
              (lt_of_le_of_ne (hL_nn 0) (Ne.symm hL0_0)) (hL_nn 2) hu01 hu12
              (by rw [hX03]; exact hYl 3) (hYl 0) hYr0 hYr1 with ⟨t, ht0, ht1, rfl⟩
            have hX0m : X 0 ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨0, rfl⟩
            have hX1m : X 1 ∈ convexHull ℝ (Set.range X) := subset_convexHull ℝ _ ⟨1, rfl⟩
            exact convex_convexHull ℝ _ hX0m hX1m (by linarith) ht0 (by ring)
  have hSub : K ⊆ convexHull ℝ (Set.range X) := fun Y hYK => (hHalf_mem Y (fun k => hSupp k Y hYK)).1
  have hArea : area (convexHull ℝ (Set.range X)) = quadDoubleArea (X 0) (X 1) (X 2) (X 3) / 2 := by
    rw [cg_quadDoubleArea_eq_tri_sum]
    by_cases hpos : 0 < det2 (X 1 - X 0) (X 2 - X 0) + det2 (X 2 - X 0) (X 3 - X 0)
    · have hEq : convexHull ℝ (Set.range X) =
          convexHull ℝ ({X 0, X 1, X 2} : Set Pt) ∪ convexHull ℝ ({X 0, X 2, X 3} : Set Pt) := by
        apply Set.Subset.antisymm
        · intro Y hY
          have hY_all : ∀ k : Fin 4, 0 ≤ det2 (u k) (Y - P k) := fun k => by
            have hsub : convexHull ℝ (Set.range X) ⊆ { Z : Pt | det2 (Z - P k) (u k) ≤ 0 } :=
              convexHull_min (by rintro _ ⟨m, rfl⟩; change det2 (X m - P k) (u k) ≤ 0
                                 rw [det2_antisymm]; linarith [hXin m k])
                (cg_convex_det2_le (P k) (u k) 0)
            have hle : det2 (Y - P k) (u k) ≤ 0 := hsub hY
            rw [det2_antisymm]; linarith
          exact (hHalf_mem Y hY_all).2 hpos
        · exact Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
            (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
      have hv : X 2 - X 0 ≠ 0 := fun h0 => by rw [h0] at hpos; simp [det2] at hpos
      rw [hEq, cg_area_union_of_sep_line hv (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet
        (cg_volume_convexHull_triple_ne_top _ _ _) (cg_volume_convexHull_triple_ne_top _ _ _)]
      · rw [cg_area_triangle_of_nonneg ha_nn, cg_area_triangle_of_nonneg hb_nn]; ring
      · apply convexHull_min _ (cg_convex_det2_ge (X 0) (X 2 - X 0) 0)
        rintro x (rfl | rfl | rfl)
        · change 0 ≤ det2 (X 0 - X 0) _; simp [det2]
        · exact ha_nn
        · change 0 ≤ det2 (X 2 - X 0) (X 2 - X 0); rw [det2_self]
      · apply convexHull_min _ (cg_convex_det2_le (X 0) (X 2 - X 0) 0)
        rintro x (rfl | rfl | rfl)
        · change det2 (X 0 - X 0) _ ≤ 0; simp [det2]
        · change det2 (X 2 - X 0) (X 2 - X 0) ≤ 0; rw [det2_self]
        · change det2 (X 3 - X 0) (X 2 - X 0) ≤ 0; rw [det2_antisymm]; linarith
    · have ha0 : det2 (X 1 - X 0) (X 2 - X 0) = 0 := by linarith
      have hb0 : det2 (X 2 - X 0) (X 3 - X 0) = 0 := by linarith
      rw [ha0, hb0, add_zero, zero_div]
      have h01 : L 0 = 0 ∨ L 1 = 0 :=
        mul_eq_zero.mp ((mul_eq_zero.mp (ha_eq ▸ ha0)).resolve_right (ne_of_gt hu12))
      have h23 : L 2 = 0 ∨ L 3 = 0 :=
        mul_eq_zero.mp ((mul_eq_zero.mp (hb_eq ▸ hb0)).resolve_right (ne_of_gt hu30))
      have hsub_tri : ∃ A B C : Pt, convexHull ℝ (Set.range X) ⊆ convexHull ℝ ({A, B, C} : Set Pt) ∧
          det2 (B - A) (C - A) = 0 := by
        rcases h01 with h0 | h1
        · have hX1 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, h0, zero_smul])
          exact ⟨X 0, X 2, X 3, convexHull_mono (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [hX1]), hb0⟩
        · have hX2 : X 2 = X 1 := sub_eq_zero.mp (by rw [hE1, h1, zero_smul])
          rcases h23 with h2 | h3
          · have hX3 : X 3 = X 2 := sub_eq_zero.mp (by rw [hE2, h2, zero_smul])
            exact ⟨X 0, X 1, X 2, convexHull_mono (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [hX2, hX3]), ha0⟩
          · have hX0 : X 0 = X 3 := sub_eq_zero.mp (by rw [hE3, h3, zero_smul])
            exact ⟨X 0, X 1, X 2, convexHull_mono (by rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [hX0]), ha0⟩
      rcases hsub_tri with ⟨A, B, C, hsub, hdet0⟩
      have hle := cg_area_mono hsub (cg_volume_convexHull_triple_ne_top A B C)
      rw [cg_area_triangle, hdet0, abs_zero, zero_div] at hle
      exact le_antisymm hle (cg_area_nonneg _)
  exact ⟨hSub, hArea, by rw [← hArea]; exact cg_qVal_le_of_subset hSub⟩

/-! ### Local Strip Parameters, Lemma 5.3 Wrappers, and Bound (5.11) -/

def capZ (V : Fin 5 → Pt) (j : Fin 5) : ℝ := Rminus V (j - 1)
noncomputable def capR0 (V : Fin 5 → Pt) (j : Fin 5) : ℝ := earD V (j - 1) / capZ V j
noncomputable def capDelta (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  (earD V (j + 1) - earD V (j + 2)) / (earD V (j + 1) * capZ V j)
noncomputable def capL0 (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  1 + capH K V (j + 1) / earD V (j + 1)
noncomputable def capU0 (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  capL0 K V j + capR0 V j
noncomputable def capC0 (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  (capL0 K V j - capR0 V j) / 2
noncomputable def capR0Rev (V : Fin 5 → Pt) (j : Fin 5) : ℝ := earD V (j + 2) / capZ V j
noncomputable def capDeltaRev (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  (earD V j - earD V (j - 1)) / (earD V j * capZ V j)
noncomputable def capL0Rev (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  1 + capH K V (j - 1) / earD V j
noncomputable def capU0Rev (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  capL0Rev K V j + capR0Rev V j
noncomputable def capC0Rev (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  (capL0Rev K V j - capR0Rev V j) / 2

lemma capZ_eq_Rplus_add2 (V : Fin 5 → Pt) (j : Fin 5) : capZ V j = Rplus V (j + 2) := by
  unfold capZ; rw [Rplus_eq_Rminus_add2, cg_fin5_add2_add2]

lemma capZ_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) : 0 < capZ V j :=
  hP.Rminus_pos (j - 1)

lemma one_add_capDelta_mul_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) {m : ℝ}
    (hlo : -earD V (j + 1) ≤ m) (hhi : m ≤ mPlus V j) :
    0 < 1 + capDelta V j * m := by
  have hZ : 0 < Rminus V (j - 1) := capZ_pos hP j
  have hD0 := hP.hD j; have hD1 := hP.hD (j + 1)
  have hRm : 0 < earD V (j + 1) + earT V j := by
    rw [← Rminus_eq_earD_add_earT]; exact hP.Rminus_pos j
  have hlo_val : 0 < 1 + capDelta V j * (-earD V (j + 1)) := by
    unfold capDelta capZ
    have hnum : Rminus V (j - 1) - (earD V (j + 1) - earD V (j + 2)) = Rplus V (j - 1) := by
      unfold Rminus Rplus
      rw [show (j - 1) - 2 = j + 2 by fin_cases j <;> decide,
        show (j - 1) + 2 = j + 1 by fin_cases j <;> decide]; ring
    rw [show 1 + (earD V (j + 1) - earD V (j + 2)) / (earD V (j + 1) * Rminus V (j - 1)) *
        (-earD V (j + 1)) = Rplus V (j - 1) / Rminus V (j - 1) by
      field_simp [ne_of_gt hD1, ne_of_gt hZ]; linear_combination hnum]
    exact div_pos (hP.Rplus_pos (j - 1)) hZ
  have hhi_val : 0 < 1 + capDelta V j * mPlus V j := by
    unfold capDelta mPlus capZ
    have hpl := cg_det2_plucker (diagVec V (j - 1)) (diagVec V j) (edgeVec V j) (edgeVec V (j + 1))
    rw [det2_diagVec_diagVec,
      show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
        unfold earD; rw [cg_fin5_add1_sub1],
      show det2 (diagVec V (j - 1)) (edgeVec V j) = Rminus V (j - 1) by
        have := det2_diagVec_edgeVec_succ_eq_Rminus V (j - 1); rwa [cg_fin5_sub1_add1] at this,
      det2_diagVec_edgeVec_succ, det2_diagVec_edgeVec_add2,
      show det2 (diagVec V j) (edgeVec V j) = earD V j by
        unfold diagVec earD; rw [det2_add_left, det2_self, add_zero]] at hpl
    rw [show 1 + (earD V (j + 1) - earD V (j + 2)) / (earD V (j + 1) * Rminus V (j - 1)) *
        (earD V j * earD V (j + 1) / (earD V (j + 1) + earT V j)) =
        (Rplus V j + earD V j) * earD V (j + 1) / (Rminus V (j - 1) * (earD V (j + 1) + earT V j)) by
      field_simp [ne_of_gt hD1, ne_of_gt hZ, ne_of_gt hRm]; linear_combination -hpl]
    exact div_pos (mul_pos (add_pos (hP.Rplus_pos j) hD0) hD1) (mul_pos hZ hRm)
  by_cases hδ : 0 ≤ capDelta V j <;> nlinarith

lemma one_add_capDeltaRev_mul_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) {m' : ℝ}
    (hlo : -earD V j ≤ m') (hhi : m' ≤ mPlusRev V j) :
    0 < 1 + capDeltaRev V j * m' := by
  have hZ : 0 < Rminus V (j - 1) := capZ_pos hP j
  have hD0 := hP.hD j
  have hRp : 0 < earD V j + earT V j := by
    rw [show earD V j + earT V j = Rplus V (j + 1) by rw [Rplus_eq_earD_add_earT, cg_fin5_add1_sub1]]
    exact hP.Rplus_pos (j + 1)
  have hlo_val : 0 < 1 + capDeltaRev V j * (-earD V j) := by
    unfold capDeltaRev capZ
    have hnum : Rminus V (j - 1) - (earD V j - earD V (j - 1)) = Rminus V (j + 2) := by
      unfold Rminus
      rw [show (j - 1) - 2 = j + 2 by fin_cases j <;> decide,
        show (j + 2) - 2 = j by fin_cases j <;> decide]; ring
    rw [show 1 + (earD V j - earD V (j - 1)) / (earD V j * Rminus V (j - 1)) * (-earD V j) =
        Rminus V (j + 2) / Rminus V (j - 1) by
      field_simp [ne_of_gt hD0, ne_of_gt hZ]; linear_combination hnum]
    exact div_pos (hP.Rminus_pos (j + 2)) hZ
  have hhi_val : 0 < 1 + capDeltaRev V j * mPlusRev V j := by
    unfold capDeltaRev mPlusRev capZ
    have hpl := cg_det2_plucker (diagVec V (j + 1)) (diagVec V (j + 2)) (edgeVec V (j - 1)) (edgeVec V j)
    rw [show det2 (diagVec V (j + 1)) (diagVec V (j + 2)) = Rplus V (j + 2) + earD V (j + 2) by
        have := det2_diagVec_diagVec V (j + 2); rwa [cg_fin5_add2_sub1] at this,
      show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl,
      show det2 (diagVec V (j + 1)) (edgeVec V (j - 1)) = -(earD V j + earT V j) by
        rw [det2_antisymm]; unfold diagVec earD earT; rw [cg_fin5_add1_sub1, det2_add_right],
      show det2 (diagVec V (j + 2)) (edgeVec V j) = -Rminus V (j - 1) by
        rw [det2_antisymm]
        have := det2_edgeVec_add3_diagVec_eq_Rplus V (j + 2)
        rw [show (j + 2) + 3 = j by fin_cases j <;> decide] at this
        rw [this, Rplus_eq_Rminus_add2, cg_fin5_add2_add2],
      show det2 (diagVec V (j + 1)) (edgeVec V j) = -earD V (j + 1) by
        unfold diagVec earD; rw [cg_fin5_add1_sub1, det2_add_left, det2_self, zero_add, det2_antisymm],
      show det2 (diagVec V (j + 2)) (edgeVec V (j - 1)) = earD V j - earD V (j - 1) by
        rw [det2_antisymm, det2_edgeVec_pred_diagVec_add2]; ring] at hpl
    rw [show 1 + (earD V j - earD V (j - 1)) / (earD V j * Rminus V (j - 1)) *
        (earD V j * earD V (j + 1) / (earD V j + earT V j)) =
        (Rplus V (j + 2) + earD V (j + 2)) * earD V j / (Rminus V (j - 1) * (earD V j + earT V j)) by
      field_simp [ne_of_gt hD0, ne_of_gt hZ, ne_of_gt hRp]; linear_combination -hpl]
    exact div_pos (mul_pos (add_pos (hP.Rplus_pos (j + 2)) (hP.hD (j + 2))) hD0) (mul_pos hZ hRp)
  by_cases hδ : 0 ≤ capDeltaRev V j <;> nlinarith

lemma fixed_support_in_local {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    det2 (diagVec V (j - 1)) (fromLocal V j p - V (j - 1)) =
      capZ V j * (p.1 + capR0 V j + capDelta V j * p.2) := by
  have hsub : fromLocal V j p - V (j - 1) =
      edgeVec V (j - 1) + p.1 • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by
    have : fromLocal V j p - V (j - 1) = (fromLocal V j p - V j) + edgeVec V (j - 1) := by
      unfold edgeVec; rw [cg_fin5_sub1_add1]; abel
    rw [this, cg_fromLocal_sub_Vj]; abel
  rw [hsub, det2_sub_right, det2_add_right, det2_smul_right, det2_smul_right,
    show det2 (diagVec V (j - 1)) (edgeVec V (j - 1)) = earD V (j - 1) by
      unfold diagVec earD; rw [det2_add_left, det2_self, add_zero],
    show det2 (diagVec V (j - 1)) (edgeVec V j) = capZ V j by
      unfold capZ; have := det2_diagVec_edgeVec_succ_eq_Rminus V (j - 1); rwa [cg_fin5_sub1_add1] at this,
    det2_diagVec_edgeVec_add2]
  unfold capR0 capDelta
  field_simp [ne_of_gt (hP.hD (j + 1)), ne_of_gt (capZ_pos hP j)]; ring

lemma fixed_support_in_localRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    det2 (diagVec V (j + 2)) (fromLocalRev V j p - V (j + 2)) =
      capZ V j * (p.1 + capR0Rev V j + capDeltaRev V j * p.2) := by
  have hsub : fromLocalRev V j p - V (j + 2) =
      -edgeVec V (j + 1) - p.1 • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) := by
    have : fromLocalRev V j p - V (j + 2) = (fromLocalRev V j p - V (j + 1)) - edgeVec V (j + 1) := by
      unfold edgeVec; rw [cg_fin5_add1_add1]; abel
    rw [this, cg_fromLocalRev_sub_Vj1]; module
  rw [hsub, det2_add_right, det2_sub_right, cg_det2_neg_right, det2_smul_right, det2_smul_right,
    show det2 (diagVec V (j + 2)) (edgeVec V (j + 1)) = -earD V (j + 2) by
      unfold diagVec earD; rw [cg_fin5_add2_sub1, det2_add_left, det2_self, zero_add, det2_antisymm],
    show det2 (diagVec V (j + 2)) (edgeVec V j) = -capZ V j by
      rw [capZ_eq_Rplus_add2, det2_antisymm]
      have := det2_edgeVec_add3_diagVec_eq_Rplus V (j + 2)
      rw [show (j + 2) + 3 = j by fin_cases j <;> decide] at this; linarith,
    show det2 (diagVec V (j + 2)) (edgeVec V (j - 1)) = earD V j - earD V (j - 1) by
      rw [det2_antisymm, det2_edgeVec_pred_diagVec_add2]; ring]
  unfold capR0Rev capDeltaRev
  field_simp [ne_of_gt (hP.hD j), ne_of_gt (capZ_pos hP j)]; ring

lemma lemma_5_3_forward {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V) (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0)
    (j : Fin 5) (hc0 : capC0 K V j < 1) :
    ∃ τ y0 m : ℝ,
      fromLocal V j (τ, y0) ∈ closedCap K V j ∧ 0 ≤ y0 ∧ y0 ≤ capH K V j ∧
      -earD V (j + 1) ≤ m ∧ m ≤ mPlus V j ∧
      (∀ Y ∈ closedCap K V j, (toLocal V j Y).2 ≤ y0 + m * ((toLocal V j Y).1 - τ)) ∧
      ((τ = 0 ∧ capC0 K V j ≤ 0 ∧ y0 = 0 ∧
          stripDelta (capU0 K V j) (capC0 K V j) (capR0 V j) (capDelta V j) τ y0 m ≤ 0) ∨
       (0 < τ ∧ τ < 1 ∧ (capDelta V j ≤ 0 → τ = capC0 K V j) ∧
          stripDelta (capU0 K V j) (capC0 K V j) (capR0 V j) (capDelta V j) τ y0 m ≤
            capU0 K V j * y0 - 2 * (τ - capC0 K V j) * y0 -
              2 * (τ - capC0 K V j) ^ 2 / max (capDelta V j) 0)) := by
  let C := toLocal V j '' closedCap K V j
  have hConv : Convex ℝ C := by
    have hc := hK.convex.inter (cg_convex_det2_ge (V j) (edgeVec V j) 0)
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Z, hZ, rfl⟩ a b ha hb hab
    refine ⟨a • X + b • Z, hc hX hZ ha hb hab, ?_⟩
    ext
    · simp only [toLocal, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [cg_affine_comb_sub (V j) X Z hab, det2_add_left, det2_smul_left, det2_smul_left]; ring
    · simp only [toLocal, yHeight, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [cg_affine_comb_sub (V j) X Z hab, det2_add_left, det2_smul_left, det2_smul_left]
  have hComp : IsCompact C :=
    (hK.compact.inter_right (isClosed_le continuous_const (cg_continuous_yHeight V j))).image
      (cg_continuous_toLocal V j)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ C :=
    ⟨V j, ⟨hVK j, by simp [yHeight, det2]⟩, by simp [toLocal, yHeight, det2]⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ C := by
    refine ⟨V (j + 1), ⟨hVK (j + 1), by unfold yHeight edgeVec; rw [det2_self]⟩, ?_⟩
    ext
    · simp only [toLocal]; rw [show V (j + 1) - V j = edgeVec V j from rfl,
        show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
          unfold earD; rw [cg_fin5_add1_sub1],
        div_self (ne_of_gt (hP.hD (j + 1)))]
    · simp only [toLocal, yHeight]; unfold edgeVec; rw [det2_self]
  rcases exists_capH_attained hK hVK j with ⟨_, _, _, hHmax⟩
  have hL0 : 1 ≤ capL0 K V j := by
    unfold capL0
    linarith [div_nonneg (capH_nonneg_le_capB hK hVK (j + 1)).1 (le_of_lt (hP.hD (j + 1)))]
  rcases lemma_5_3_choice hConv hComp h00 h10
    (by rintro _ ⟨Y, hY, rfl⟩; exact hY.2)
    (by rintro _ ⟨Y, hY, rfl⟩; exact hHmax Y hY.1)
    (by rintro _ ⟨Y, hY, rfl⟩; exact (cap_coords_bounds hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)).1)
    (by rintro _ ⟨Y, hY, rfl⟩; exact (cap_coords_bounds hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)).2.1)
    (mPlus_pos hP j) (hP.hD (j + 1)) (div_pos (hP.hD (j - 1)) (capZ_pos hP j)) hL0 hc0
    (fun m hlo hhi => one_add_capDelta_mul_pos hP j hlo hhi) with
    ⟨τ, y0, m, ⟨Y0, hY0, hY0eq⟩, hy0, hyH, hmlo, hmhi, hSuppC, hAlt⟩
  refine ⟨τ, y0, m, ?_, hy0, hyH, hmlo, hmhi, fun Y hY => hSuppC _ ⟨Y, hY, rfl⟩, hAlt⟩
  rw [← hY0eq, fromLocal_toLocal hP j Y0]; exact hY0

lemma lemma_5_3_reverse {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V) (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0)
    (j : Fin 5) (hc0 : capC0Rev K V j < 1) :
    ∃ τ' y0' m' : ℝ,
      fromLocalRev V j (τ', y0') ∈ closedCap K V j ∧ 0 ≤ y0' ∧ y0' ≤ capH K V j ∧
      -earD V j ≤ m' ∧ m' ≤ mPlusRev V j ∧
      (∀ Y ∈ closedCap K V j, (toLocalRev V j Y).2 ≤ y0' + m' * ((toLocalRev V j Y).1 - τ')) ∧
      ((τ' = 0 ∧ capC0Rev K V j ≤ 0 ∧ y0' = 0 ∧
          stripDelta (capU0Rev K V j) (capC0Rev K V j) (capR0Rev V j) (capDeltaRev V j) τ' y0' m' ≤ 0) ∨
       (0 < τ' ∧ τ' < 1 ∧ (capDeltaRev V j ≤ 0 → τ' = capC0Rev K V j) ∧
          stripDelta (capU0Rev K V j) (capC0Rev K V j) (capR0Rev V j) (capDeltaRev V j) τ' y0' m' ≤
            capU0Rev K V j * y0' - 2 * (τ' - capC0Rev K V j) * y0' -
              2 * (τ' - capC0Rev K V j) ^ 2 / max (capDeltaRev V j) 0)) := by
  let C := toLocalRev V j '' closedCap K V j
  have hConv : Convex ℝ C := by
    have hc := hK.convex.inter (cg_convex_det2_ge (V j) (edgeVec V j) 0)
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Z, hZ, rfl⟩ a b ha hb hab
    refine ⟨a • X + b • Z, hc hX hZ ha hb hab, ?_⟩
    ext
    · simp only [toLocalRev, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [cg_affine_comb_sub (V (j + 1)) X Z hab, det2_add_left, det2_smul_left, det2_smul_left]; ring
    · simp only [toLocalRev, yHeight, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [cg_affine_comb_sub (V j) X Z hab, det2_add_left, det2_smul_left, det2_smul_left]
  have hComp : IsCompact C :=
    (hK.compact.inter_right (isClosed_le continuous_const (cg_continuous_yHeight V j))).image
      (cg_continuous_toLocalRev V j)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ C :=
    ⟨V (j + 1), ⟨hVK (j + 1), by unfold yHeight edgeVec; rw [det2_self]⟩,
      by ext <;> simp [toLocalRev, yHeight, edgeVec, det2]; ring⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ C := by
    refine ⟨V j, ⟨hVK j, by simp [yHeight, det2]⟩, ?_⟩
    ext
    · simp only [toLocalRev]; rw [show V j - V (j + 1) = -edgeVec V j by unfold edgeVec; abel,
        cg_det2_neg_left, det2_antisymm, show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl,
        neg_neg, div_self (ne_of_gt (hP.hD j))]
    · simp [toLocalRev, yHeight, det2]
  rcases exists_capH_attained hK hVK j with ⟨_, _, _, hHmax⟩
  have hL0 : 1 ≤ capL0Rev K V j := by
    unfold capL0Rev
    linarith [div_nonneg (capH_nonneg_le_capB hK hVK (j - 1)).1 (le_of_lt (hP.hD j))]
  rcases lemma_5_3_choice hConv hComp h00 h10
    (by rintro _ ⟨Y, hY, rfl⟩; exact hY.2)
    (by rintro _ ⟨Y, hY, rfl⟩; exact hHmax Y hY.1)
    (by rintro _ ⟨Y, hY, rfl⟩; exact (cap_coords_bounds_rev hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)).1)
    (by rintro _ ⟨Y, hY, rfl⟩; exact (cap_coords_bounds_rev hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)).2)
    (mPlusRev_pos hP j) (hP.hD j) (div_pos (hP.hD (j + 2)) (capZ_pos hP j)) hL0 hc0
    (fun m' hlo hhi => one_add_capDeltaRev_mul_pos hP j hlo hhi) with
    ⟨τ', y0', m', ⟨Y0, hY0, hY0eq⟩, hy0, hyH, hmlo, hmhi, hSuppC, hAlt⟩
  refine ⟨τ', y0', m', ?_, hy0, hyH, hmlo, hmhi, fun Y hY => hSuppC _ ⟨Y, hY, rfl⟩, hAlt⟩
  rw [← hY0eq, fromLocalRev_toLocalRev hP j Y0]; exact hY0

private lemma enclosure_5_11_shoelace {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (i : Fin 5) {τ y0 m τ' y0' m' : ℝ}
    (hden0 : 1 + capDelta V (i + 1) * m ≠ 0)
    (hden2 : 1 + capDeltaRev V (i + 3) * m' ≠ 0) :
    let j1 := i + 1; let j2 := i + 2; let j3 := i + 3
    let r0 := capR0 V j1; let δ := capDelta V j1; let L0 := capL0 K V j1
    let A := (y0 - m * (τ + r0)) / (1 + δ * m); let B := y0 + m * (L0 - τ)
    let r0' := capR0Rev V j3; let δ' := capDeltaRev V j3; let L0' := capL0Rev K V j3
    let A' := (y0' - m' * (τ' + r0')) / (1 + δ' * m'); let B' := y0' + m' * (L0' - τ')
    quadDoubleArea (fromLocal V j1 (-r0 - δ * A, A)) (fromLocal V j1 (L0, B))
      (fromLocalRev V j3 (L0', B')) (fromLocalRev V j3 (-r0' - δ' * A', A')) / 2 =
      A0 V i + capH K V j2 - earLambda V j2 * (capH K V j2) ^ 2 / 2 +
      stripDelta (capU0 K V j1) (capC0 K V j1) r0 δ τ y0 m +
      stripDelta (capU0Rev K V j3) (capC0Rev K V j3) r0' δ' τ' y0' m' := by
  intro j1 j2 j3 r0 δ L0 A B r0' δ' L0' A' B'
  have hj1_succ : j1 + 1 = j2 := cg_fin5_add1_add1 i
  have hj1_pred : j1 - 1 = i := cg_fin5_add1_sub1 i
  have hj3_pred : j3 - 1 = j2 := cg_fin5_add3_sub1 i
  have hj3_add2 : j3 + 2 = i := cg_fin5_add3_add2 i
  have hj3_succ : j3 + 1 = i - 1 := cg_fin5_add3_add1 i
  have hD2 : earD V j2 ≠ 0 := ne_of_gt (hP.hD j2)
  have hD3 : earD V j3 ≠ 0 := ne_of_gt (hP.hD j3)
  let Q0 := fromLocal V j1 (-r0 - δ * A, A)
  let Q1 := fromLocal V j1 (L0, B)
  let Q2 := fromLocalRev V j3 (L0', B')
  let Q3 := fromLocalRev V j3 (-r0' - δ' * A', A')
  let T0 := transQuadVert V i (capH K V j2) 0
  let T1 := transQuadVert V i (capH K V j2) 1
  let T2 := transQuadVert V i (capH K V j2) 2
  let T3 := transQuadVert V i (capH K V j2) 3
  have hT0_loc : T0 = fromLocal V j1 (-r0, 0) := by
    have h1 : T0 = V j1 - (earD V i / Rminus V i) • edgeVec V j1 := rfl
    have h2 : r0 = earD V i / Rminus V i := by unfold r0 capR0 capZ; rw [hj1_pred]
    rw [h1, h2]; unfold fromLocal; rw [zero_div, zero_smul, sub_zero, neg_smul, sub_eq_add_neg]
  have hT1_loc : T1 = fromLocal V j1 (L0, 0) := by
    have h1 : T1 = V j2 + (capH K V j2 / earD V j2) • edgeVec V j1 := rfl
    have hv : V j2 = V j1 + edgeVec V j1 := by unfold edgeVec; rw [hj1_succ]; abel
    rw [h1, hv]; unfold fromLocal L0 capL0; rw [hj1_succ, zero_div, zero_smul, sub_zero]; module
  have hT2_loc : T2 = fromLocalRev V j3 (L0', 0) := by
    have h1 : T2 = V j3 - (capH K V j2 / earD V j3) • edgeVec V j3 := rfl
    have hv : V j3 = V (j3 + 1) - edgeVec V j3 := by unfold edgeVec; abel
    rw [h1, hv]; unfold fromLocalRev L0' capL0Rev; rw [hj3_pred, zero_div, zero_smul, add_zero]; module
  have hT3_loc : T3 = fromLocalRev V j3 (-r0', 0) := by
    have h1 : T3 = V (j3 + 1) + (earD V i / Rplus V i) • edgeVec V j3 := by
      simp only [T3, transQuadVert, baseQuadVert, Matrix.cons_val, hj3_succ]; rfl
    have h2 : r0' = earD V i / Rplus V i := by
      unfold r0' capR0Rev; rw [capZ_eq_Rplus_add2, hj3_add2]
    rw [h1, h2]; unfold fromLocalRev; rw [zero_div, zero_smul, add_zero, neg_smul, sub_neg_eq_add]
  have hu3 : ∀ p : Pt, p.1 + r0 + δ * p.2 = 0 →
      det2 (diagVec V i) (fromLocal V j1 p - V i) = 0 := fun p hp => by
    rw [← hj1_pred, fixed_support_in_local hP j1]; dsimp only [r0, δ] at hp; rw [hp, mul_zero]
  have hu3r : ∀ p : Pt, p.1 + r0' + δ' * p.2 = 0 →
      det2 (diagVec V i) (fromLocalRev V j3 p - V i) = 0 := fun p hp => by
    rw [← hj3_add2, fixed_support_in_localRev hP j3]; dsimp only [r0', δ'] at hp; rw [hp, mul_zero]
  have hT0_u3 : det2 (diagVec V i) (T0 - V i) = 0 := hT0_loc ▸ hu3 (-r0, 0) (by ring)
  have hT3_u3 : det2 (diagVec V i) (T3 - V i) = 0 := hT3_loc ▸ hu3r (-r0', 0) (by ring)
  have hQ0_u3 : det2 (diagVec V i) (Q0 - V i) = 0 := hu3 (-r0 - δ * A, A) (by ring)
  have hQ3_u3 : det2 (diagVec V i) (Q3 - V i) = 0 := hu3r (-r0' - δ' * A', A') (by ring)
  have hu1_eq : ∀ Y : Pt, det2 (edgeVec V j2) (Y - T1) = yHeight V j2 T1 - yHeight V j2 Y := fun Y => by
    unfold yHeight
    rw [show Y - T1 = (Y - V j2) - (T1 - V j2) by abel, det2_sub_right,
      det2_antisymm (edgeVec V j2), det2_antisymm (edgeVec V j2)]; ring
  have hy_T1 : yHeight V j2 T1 = capH K V j2 := by
    rw [hT1_loc, show j2 = j1 + 1 from hj1_succ.symm, yHeight_succ_eq hP j1, toLocal_fromLocal hP j1]
    dsimp only [L0, capL0]; rw [hj1_succ]; field_simp [hD2]; ring
  have hy_T2 : yHeight V j2 T2 = capH K V j2 := by
    rw [hT2_loc, show j2 = j3 - 1 from hj3_pred.symm, yHeight_pred_eq hP j3, toLocalRev_fromLocalRev hP j3]
    dsimp only [L0', capL0Rev]; rw [hj3_pred]; field_simp [hD3]; ring
  have hy_Q1 : yHeight V j2 Q1 = capH K V j2 := by
    dsimp only [Q1]; rw [show j2 = j1 + 1 from hj1_succ.symm, yHeight_succ_eq hP j1, toLocal_fromLocal hP j1]
    dsimp only [L0, capL0]; rw [hj1_succ]; field_simp [hD2]; ring
  have hy_Q2 : yHeight V j2 Q2 = capH K V j2 := by
    dsimp only [Q2]; rw [show j2 = j3 - 1 from hj3_pred.symm, yHeight_pred_eq hP j3, toLocalRev_fromLocalRev hP j3]
    dsimp only [L0', capL0Rev]; rw [hj3_pred]; field_simp [hD3]; ring
  have hQ1_u1 : det2 (edgeVec V j2) (Q1 - T1) = 0 := by rw [hu1_eq, hy_T1, hy_Q1, sub_self]
  have hT1_u1 : det2 (edgeVec V j2) (T1 - T1) = 0 := by rw [hu1_eq, sub_self]
  have hT2_u1 : det2 (edgeVec V j2) (T2 - T1) = 0 := by rw [hu1_eq, hy_T1, hy_T2, sub_self]
  have hQ2_u1 : det2 (edgeVec V j2) (Q2 - T1) = 0 := by rw [hu1_eq, hy_T1, hy_Q2, sub_self]
  have hc_30 := cg_det2_collinear_on_line (hP.diagVec_ne_zero i) hT3_u3 hT0_u3 hQ0_u3
  have hc_3Q0 := cg_det2_collinear_on_line (hP.diagVec_ne_zero i) hQ3_u3 hT3_u3 hQ0_u3
  have hc_12 := cg_det2_collinear_on_line (hP.edgeVec_ne_zero j2) hQ1_u1 hT1_u1 hT2_u1
  have hc_Q12 := cg_det2_collinear_on_line (hP.edgeVec_ne_zero j2) hQ1_u1 hT2_u1 hQ2_u1
  have hsplit : quadDoubleArea Q0 Q1 Q2 Q3 =
      quadDoubleArea T0 T1 T2 T3 + quadDoubleArea T0 Q0 Q1 T1 + quadDoubleArea T2 Q2 Q3 T3 := by
    unfold quadDoubleArea
    have ha1 := det2_antisymm T1 T0; have ha2 := det2_antisymm T3 T2
    linarith
  have hstrip1 : quadDoubleArea T0 Q0 Q1 T1 / 2 =
      stripDelta (capU0 K V j1) (capC0 K V j1) r0 δ τ y0 m := by
    rw [hT0_loc, hT1_loc]; dsimp only [Q0, Q1]
    rw [cg_fromLocal_eq_affine, cg_fromLocal_eq_affine, cg_fromLocal_eq_affine, cg_fromLocal_eq_affine,
      cg_quadDoubleArea_affine_map, cg_fromLocal_det hP j1]
    rw [show (-1 : ℝ) * quadDoubleArea (-r0, 0) (-r0 - δ * A, A) (L0, B) (L0, 0) / 2 =
      -quadDoubleArea (-r0, 0) (-r0 - δ * A, A) (L0, B) (L0, 0) / 2 by ring]
    exact tangent_strip_shoelace hden0
  have hstrip2 : quadDoubleArea T2 Q2 Q3 T3 / 2 =
      stripDelta (capU0Rev K V j3) (capC0Rev K V j3) r0' δ' τ' y0' m' := by
    rw [hT2_loc, hT3_loc]; dsimp only [Q2, Q3]
    rw [cg_fromLocalRev_eq_affine, cg_fromLocalRev_eq_affine, cg_fromLocalRev_eq_affine,
      cg_fromLocalRev_eq_affine, cg_quadDoubleArea_affine_map, cg_fromLocalRev_det hP j3, one_mul]
    rw [show quadDoubleArea (L0', 0) (L0', B') (-r0' - δ' * A', A') (-r0', 0) =
      -quadDoubleArea (-r0', 0) (-r0' - δ' * A', A') (L0', B') (L0', 0) by
        unfold quadDoubleArea det2; ring]
    exact tangent_strip_shoelace hden2
  have hbase := translated_edge_increment hP i (capH K V j2)
  change quadDoubleArea Q0 Q1 Q2 Q3 / 2 = _
  rw [hsplit]; linarith

lemma enclosure_bound_5_11 {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V) (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0)
    (i : Fin 5) {τ y0 m τ' y0' m' : ℝ}
    (hP0_mem : fromLocal V (i + 1) (τ, y0) ∈ closedCap K V (i + 1))
    (hm_lo : -earD V (i + 2) ≤ m) (hm_hi : m ≤ mPlus V (i + 1))
    (hSupp0 : ∀ Y ∈ closedCap K V (i + 1),
      (toLocal V (i + 1) Y).2 ≤ y0 + m * ((toLocal V (i + 1) Y).1 - τ))
    (hP2_mem : fromLocalRev V (i + 3) (τ', y0') ∈ closedCap K V (i + 3))
    (hm'_lo : -earD V (i + 3) ≤ m') (hm'_hi : m' ≤ mPlusRev V (i + 3))
    (hSupp2 : ∀ Y ∈ closedCap K V (i + 3),
      (toLocalRev V (i + 3) Y).2 ≤ y0' + m' * ((toLocalRev V (i + 3) Y).1 - τ')) :
    qVal K ≤ A0 V i + capH K V (i + 2) - earLambda V (i + 2) * (capH K V (i + 2)) ^ 2 / 2 +
      stripDelta (capU0 K V (i + 1)) (capC0 K V (i + 1)) (capR0 V (i + 1))
        (capDelta V (i + 1)) τ y0 m +
      stripDelta (capU0Rev K V (i + 3)) (capC0Rev K V (i + 3)) (capR0Rev V (i + 3))
        (capDeltaRev V (i + 3)) τ' y0' m' := by
  let j1 := i + 1; let j2 := i + 2; let j3 := i + 3
  have hj1_succ : j1 + 1 = j2 := cg_fin5_add1_add1 i
  have hj1_pred : j1 - 1 = i := cg_fin5_add1_sub1 i
  have hj3_pred : j3 - 1 = j2 := cg_fin5_add3_sub1 i
  have hj3_add2 : j3 + 2 = i := cg_fin5_add3_add2 i
  have hD2 := hP.hD j2; have hD3 := hP.hD j3
  have hden0 : 0 < 1 + capDelta V j1 * m :=
    one_add_capDelta_mul_pos hP j1 (by rwa [hj1_succ]) hm_hi
  have hden2 : 0 < 1 + capDeltaRev V j3 * m' :=
    one_add_capDeltaRev_mul_pos hP j3 hm'_lo hm'_hi
  rcases exists_capH_attained hK hVK j2 with ⟨P1, hP1K, hP1H, hP1max⟩
  let u0 : Pt := edgeVec V j1 - (m / earD V j2) • edgeVec V j2
  let u1 : Pt := edgeVec V j2
  let u2 : Pt := edgeVec V j3 - (m' / earD V j3) • edgeVec V j2
  let u3 : Pt := diagVec V i
  let P0 : Pt := fromLocal V j1 (τ, y0)
  let P2 : Pt := fromLocalRev V j3 (τ', y0')
  let P3 : Pt := V i
  let u : Fin 4 → Pt := ![u0, u1, u2, u3]
  let P : Fin 4 → Pt := ![P0, P1, P2, P3]
  have hPK : ∀ k : Fin 4, P k ∈ K := fun k => by
    fin_cases k <;> [exact hP0_mem.1; exact hP1K; exact hP2_mem.1; exact hVK i]
  have hdet_u0 : ∀ Y : Pt,
      det2 u0 (Y - P0) = y0 + m * ((toLocal V j1 Y).1 - τ) - (toLocal V j1 Y).2 := by
    intro Y; set p := toLocal V j1 Y
    have hsub : Y - P0 = (p.1 - τ) • edgeVec V j1 - ((p.2 - y0) / earD V j2) • edgeVec V j2 := by
      rw [← fromLocal_toLocal hP j1 Y]; unfold P0 fromLocal; rw [hj1_succ]; module
    rw [hsub]; dsimp only [u0]
    simp only [det2_sub_left, det2_sub_right, det2_smul_left, det2_smul_right,
      det2_self, mul_zero, sub_zero, zero_sub]
    rw [det2_antisymm (edgeVec V j2) (edgeVec V j1),
      show det2 (edgeVec V j1) (edgeVec V j2) = earD V j2 by
        unfold earD; rw [show j2 - 1 = j1 from cg_fin5_add2_sub1 i]]
    field_simp [ne_of_gt hD2]; ring
  have hdet_u2 : ∀ Y : Pt,
      det2 u2 (Y - P2) = y0' + m' * ((toLocalRev V j3 Y).1 - τ') - (toLocalRev V j3 Y).2 := by
    intro Y; set p := toLocalRev V j3 Y
    have hsub : Y - P2 = -(p.1 - τ') • edgeVec V j3 + ((p.2 - y0') / earD V j3) • edgeVec V j2 := by
      rw [← fromLocalRev_toLocalRev hP j3 Y]; unfold P2 fromLocalRev; rw [hj3_pred]; module
    rw [hsub]; dsimp only [u2]
    simp only [det2_sub_left, det2_add_right, det2_smul_left, det2_smul_right,
      det2_self, mul_zero]
    rw [det2_antisymm (edgeVec V j3) (edgeVec V j2),
      show det2 (edgeVec V j2) (edgeVec V j3) = earD V j3 by unfold earD; rw [hj3_pred]]
    field_simp [ne_of_gt hD3]; ring
  have hdet_u1 : ∀ Y : Pt, det2 u1 (Y - P1) = capH K V j2 - yHeight V j2 Y := fun Y => by
    unfold u1
    rw [show Y - P1 = (Y - V j2) - (P1 - V j2) by abel, det2_sub_right,
      det2_antisymm (edgeVec V j2), det2_antisymm (edgeVec V j2)]
    change -yHeight V j2 Y - -yHeight V j2 P1 = capH K V j2 - yHeight V j2 Y
    rw [hP1H]; ring
  have hSuppAll : ∀ k : Fin 4, ∀ Y ∈ K, 0 ≤ det2 (u k) (Y - P k) := by
    intro k Y hYK; fin_cases k
    · change 0 ≤ det2 u0 (Y - P0); rw [hdet_u0]
      have hC0 : ((0 : ℝ), (0 : ℝ)) ∈ toLocal V j1 '' closedCap K V j1 :=
        ⟨V j1, ⟨hVK j1, by simp [yHeight, det2]⟩, by simp [toLocal, yHeight, det2]⟩
      have hC1 : ((1 : ℝ), (0 : ℝ)) ∈ toLocal V j1 '' closedCap K V j1 := by
        refine ⟨V (j1 + 1), ⟨hVK (j1 + 1), by unfold yHeight edgeVec; rw [det2_self]⟩, ?_⟩
        ext
        · simp only [toLocal]; rw [show V (j1 + 1) - V j1 = edgeVec V j1 from rfl,
            show det2 (edgeVec V j1) (edgeVec V (j1 + 1)) = earD V (j1 + 1) by
              unfold earD; rw [cg_fin5_add1_sub1],
            div_self (ne_of_gt (hP.hD (j1 + 1)))]
        · simp only [toLocal, yHeight]; unfold edgeVec; rw [det2_self]
      have hb := cap_coords_bounds hP j1 (hSupp j1 Y hYK) (hSupp (j1 + 1) Y hYK)
      linarith [support_cap_implies_support_all hC0 hC1 (by rwa [hj1_succ]) hm_hi
        (by rintro _ ⟨Z, hZ, rfl⟩; exact hSupp0 Z hZ) hb.1 hb.2.1 (fun hy => ⟨Y, ⟨hYK, hy⟩, rfl⟩)]
    · change 0 ≤ det2 u1 (Y - P1); rw [hdet_u1]; linarith [hP1max Y hYK]
    · change 0 ≤ det2 u2 (Y - P2); rw [hdet_u2]
      have hC0 : ((0 : ℝ), (0 : ℝ)) ∈ toLocalRev V j3 '' closedCap K V j3 :=
        ⟨V (j3 + 1), ⟨hVK (j3 + 1), by unfold yHeight edgeVec; rw [det2_self]⟩,
          by ext <;> simp [toLocalRev, yHeight, edgeVec, det2]; ring⟩
      have hC1 : ((1 : ℝ), (0 : ℝ)) ∈ toLocalRev V j3 '' closedCap K V j3 := by
        refine ⟨V j3, ⟨hVK j3, by simp [yHeight, det2]⟩, ?_⟩
        ext
        · simp only [toLocalRev]; rw [show V j3 - V (j3 + 1) = -edgeVec V j3 by unfold edgeVec; abel,
            cg_det2_neg_left, det2_antisymm, show det2 (edgeVec V (j3 - 1)) (edgeVec V j3) = earD V j3 from rfl,
            neg_neg, div_self (ne_of_gt hD3)]
        · simp [toLocalRev, yHeight, det2]
      have hb := cap_coords_bounds_rev hP j3 (hSupp j3 Y hYK) (hSupp (j3 + 1) Y hYK)
      linarith [support_cap_implies_support_all hC0 hC1 hm'_lo hm'_hi
        (by rintro _ ⟨Z, hZ, rfl⟩; exact hSupp2 Z hZ) hb.1 hb.2 (fun hy => ⟨Y, ⟨hYK, hy⟩, rfl⟩)]
    · change 0 ≤ det2 u3 (Y - P3); rw [det2_antisymm]; linarith [hSupp i Y hYK]
  have hu_pos : ∀ k : Fin 4, 0 < det2 (u k) (u (k + 1)) := by
    intro k; fin_cases k
    · change 0 < det2 u0 u1; dsimp only [u0, u1]
      rw [det2_sub_left, det2_smul_left, det2_self, mul_zero, sub_zero,
        show det2 (edgeVec V j1) (edgeVec V j2) = earD V j2 by unfold earD; rw [cg_fin5_add2_sub1]]
      exact hD2
    · change 0 < det2 u1 u2; dsimp only [u1, u2]
      rw [det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero,
        show det2 (edgeVec V j2) (edgeVec V j3) = earD V j3 by unfold earD; rw [hj3_pred]]
      exact hD3
    · change 0 < det2 u2 u3
      have hdet : det2 u2 u3 = capZ V j3 * (1 + capDeltaRev V j3 * m') := by
        dsimp only [u2, u3]
        rw [det2_sub_left, det2_smul_left, det2_edgeVec_add3_diagVec_eq_Rplus,
          show Rplus V i = capZ V j3 by rw [capZ_eq_Rplus_add2, hj3_add2],
          show det2 (edgeVec V j2) (diagVec V i) = earD V j2 - earD V j3 by
            have := det2_edgeVec_pred_diagVec_add2 V j3; rwa [hj3_pred, hj3_add2] at this]
        unfold capDeltaRev; rw [hj3_pred]; field_simp [ne_of_gt hD3, ne_of_gt (capZ_pos hP j3)]; ring
      rw [hdet]; exact mul_pos (capZ_pos hP j3) hden2
    · change 0 < det2 u3 u0
      have hdet : det2 u3 u0 = capZ V j1 * (1 + capDelta V j1 * m) := by
        dsimp only [u3, u0]
        rw [det2_sub_right, det2_smul_right, det2_diagVec_edgeVec_succ_eq_Rminus,
          show Rminus V i = capZ V j1 by unfold capZ; rw [hj1_pred],
          show det2 (diagVec V i) (edgeVec V j2) = earD V (j1 + 2) - earD V j2 by
            have := det2_diagVec_edgeVec_add2 V j1; rwa [hj1_pred, hj1_succ] at this]
        unfold capDelta; rw [hj1_succ]; field_simp [ne_of_gt hD2, ne_of_gt (capZ_pos hP j1)]; ring
      rw [hdet]; exact mul_pos (capZ_pos hP j1) hden0
  have hq := (four_tangent_enclosure hPK hSuppAll hu_pos).2.2
  dsimp only at hq
  rw [show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
    show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide] at hq
  let r0 := capR0 V j1; let δ := capDelta V j1; let L0 := capL0 K V j1
  let A := (y0 - m * (τ + r0)) / (1 + δ * m); let B := y0 + m * (L0 - τ)
  let r0' := capR0Rev V j3; let δ' := capDeltaRev V j3; let L0' := capL0Rev K V j3
  let A' := (y0' - m' * (τ' + r0')) / (1 + δ' * m'); let B' := y0' + m' * (L0' - τ')
  let Q0 := fromLocal V j1 (-r0 - δ * A, A); let Q1 := fromLocal V j1 (L0, B)
  let Q2 := fromLocalRev V j3 (L0', B'); let Q3 := fromLocalRev V j3 (-r0' - δ' * A', A')
  have hX0 : cgLineInter (P 0) (u 0) (P 1) (u 1) = Q1 := (cgLineInter_unique (ne_of_gt (hu_pos 0))
    (by change det2 u0 (Q1 - P0) = 0; rw [hdet_u0, toLocal_fromLocal hP j1]; dsimp only [B]; ring)
    (by change det2 u1 (Q1 - P1) = 0; rw [hdet_u1, show j2 = j1 + 1 from hj1_succ.symm,
          yHeight_succ_eq hP j1, toLocal_fromLocal hP j1]; dsimp only [L0, capL0]; rw [hj1_succ]
        field_simp [ne_of_gt hD2]; ring)).symm
  have hX1 : cgLineInter (P 1) (u 1) (P 2) (u 2) = Q2 := (cgLineInter_unique (ne_of_gt (hu_pos 1))
    (by change det2 u1 (Q2 - P1) = 0; rw [hdet_u1, show j2 = j3 - 1 from hj3_pred.symm,
          yHeight_pred_eq hP j3, toLocalRev_fromLocalRev hP j3]; dsimp only [L0', capL0Rev]; rw [hj3_pred]
        field_simp [ne_of_gt hD3]; ring)
    (by change det2 u2 (Q2 - P2) = 0; rw [hdet_u2, toLocalRev_fromLocalRev hP j3]; dsimp only [B']; ring)).symm
  have hX2 : cgLineInter (P 2) (u 2) (P 3) (u 3) = Q3 := (cgLineInter_unique (ne_of_gt (hu_pos 2))
    (by change det2 u2 (Q3 - P2) = 0; rw [hdet_u2, toLocalRev_fromLocalRev hP j3]
        dsimp only [A', δ']; set d := 1 + capDeltaRev V j3 * m'
        have hd : d ≠ 0 := ne_of_gt hden2; field_simp; dsimp only [d]; ring)
    (by change det2 u3 (Q3 - P3) = 0; dsimp only [u3, P3, Q3]
        rw [← hj3_add2, fixed_support_in_localRev hP j3]; dsimp only [r0', δ']; ring)).symm
  have hX3 : cgLineInter (P 3) (u 3) (P 0) (u 0) = Q0 := (cgLineInter_unique (ne_of_gt (hu_pos 3))
    (by change det2 u3 (Q0 - P3) = 0; dsimp only [u3, P3, Q0]
        rw [← hj1_pred, fixed_support_in_local hP j1]; dsimp only [r0, δ]; ring)
    (by change det2 u0 (Q0 - P0) = 0; rw [hdet_u0, toLocal_fromLocal hP j1]
        dsimp only [A, δ]; set d := 1 + capDelta V j1 * m
        have hd : d ≠ 0 := ne_of_gt hden0; field_simp; dsimp only [d]; ring)).symm
  rw [hX0, hX1, hX2, hX3, cg_quadDoubleArea_cyclic Q0 Q1 Q2 Q3] at hq
  have hsh := enclosure_5_11_shoelace (K := K) hP i (τ := τ) (y0 := y0) (τ' := τ') (y0' := y0')
    (ne_of_gt hden0) (ne_of_gt hden2)
  dsimp only at hsh
  exact hq.trans (le_of_eq hsh)

end KuperbergArea
