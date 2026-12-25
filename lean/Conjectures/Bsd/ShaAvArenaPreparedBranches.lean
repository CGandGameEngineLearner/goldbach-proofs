import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaPreparedBranches : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M, ∀ ℓ : Bool, ∃ ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₀ ev₁ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev₀ (B.target q x b τ false) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S.Realizes ev₁ (B.target q x b τ true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₀.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e₁ e₂ : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e₁ → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e₂ → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), ∃ (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e₁ (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e₂ (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b τ false w m = B.target q x b τ' false w m ∧ B.target q x b τ true w m = B.target q x b τ false w m + (b m : ℕ) • τ ∧ ((b m : ℕ) = 0 → B.target q x b τ true w m = B.target q x b τ false w m)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) {M T : Type} (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (σ : Gal(K/ℚ)), σ ∉ B.active → ∀ (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), S.CanShift w σ tag sh)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q hprep e he τ M x z b
    obtain ⟨S, hS⟩ := hprep e he τ M x z b
    refine ⟨S, fun ℓ => ?_⟩
    obtain ⟨ev, hev⟩ := hS ℓ
    exact ⟨ev, hev, hev.mass⟩
  · intro u K _ _ B q hprep e he τ M x z b
    obtain ⟨S, hS⟩ := hprep e he τ M x z b
    obtain ⟨ev₀, hev₀⟩ := hS false
    obtain ⟨ev₁, hev₁⟩ := hS true
    exact ⟨S, ev₀, ev₁, hev₀, hev₁, hev₀.mass, hev₁.mass⟩
  · intro u K _ _ B q hprep e₁ e₂ he₁ he₂ τ M x z b ℓ
    obtain ⟨S₁, hS₁⟩ := hprep e₁ he₁ τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep e₂ he₂ τ M x z b
    obtain ⟨ev₁, hev₁⟩ := hS₁ ℓ
    obtain ⟨ev₂, hev₂⟩ := hS₂ ℓ
    exact ⟨S₁, S₂, ev₁, ev₂, hev₁, hev₂, hev₁.mass, hev₂.mass⟩
  · intro u K _ _ B q M x b τ τ' w m
    refine ⟨?_, ?_, ?_⟩
    · simp [ArenaV.target]
    · simp [ArenaV.target]
    · intro h
      simp [ArenaV.target, h]
  · intro u K _ _ B M T S w σ hσ tag sh hact
    exact absurd hact hσ
