import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaRealizesMass : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) (e : Fin u.d → ℤ) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool) (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60) ∧ (ev = ∅ → Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) = 0) ∧ (0 < Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) → ev.Nonempty ∧ 0 < 2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), 0 < Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) → ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ ev.Nonempty ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) (e : Fin u.d → ℤ) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool) (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) → ∀ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p), ev ⊆ ev₂ → 0 ≤ 2 * u.P / u.X ^ 60 → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u K _ _ B q e τ M x z b ℓ S ev hev
    have hmass := hev.mass
    refine ⟨hmass, ?_, ?_⟩
    · intro hempty
      rw [hempty] at hmass
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hmass
      have h0 : (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) = 0 :=
        le_antisymm hmass (Nat.cast_nonneg _)
      exact Nat.cast_eq_zero.mp h0
    · intro hcard
      have hcardR : (0 : ℝ) <
          Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) := by
        exact_mod_cast hcard
      constructor
      · by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hmass
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hmass
        linarith
      · by_contra hF
        push_neg at hF
        have hnonpos : (ev.card : ℝ) * (2 * u.P / u.X ^ 60) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hF
        linarith
  · intro u K _ _ B q hprep e he τ M x z b ℓ hcard
    obtain ⟨S, hS⟩ := hprep e he τ M x z b
    obtain ⟨ev, hev⟩ := hS ℓ
    have hmass := hev.mass
    have hcardR : (0 : ℝ) <
        Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) := by
      exact_mod_cast hcard
    refine ⟨S, ev, hev, ?_, hmass⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hmass
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hmass
    linarith
  · intro u K _ _ B q e τ M x z b ℓ S ev hev ev₂ hsub hF
    calc (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ)
        ≤ ev.card * (2 * u.P / u.X ^ 60) := hev.mass
      _ ≤ ev₂.card * (2 * u.P / u.X ^ 60) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card hsub) hF
