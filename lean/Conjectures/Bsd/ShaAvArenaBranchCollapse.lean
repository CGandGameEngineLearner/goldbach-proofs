import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaPreparedBranches

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaBranchCollapse : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u), (∀ m, (b m : ℕ) = 0) → B.target q x b τ true = B.target q x b τ' false ∧ B.target q x b τ true = B.target q x b τ false) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u), (∀ m, (b m : ℕ) = 0) → ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S.Realizes ev (B.target q x b τ' false) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60) ∧ (0 < Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) → ev.Nonempty)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e₁ e₂ e₃ : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e₁ → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e₂ → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e₃ → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), ∃ (S₁ S₂ S₃ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ ev₃ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e₁ (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e₂ (x m) (z m) (b m)) ∧ S₃.Realizes ev₃ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e₃ (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₃.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (ℓ ℓ' : Bool), ∃ (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b τ' ℓ') (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60))) := by
  have hcollapse : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets) {M : Type}
      (x : M → pBox u) (b : M → Fin u.r) (τ τ' : pΓ u),
      (∀ m, (b m : ℕ) = 0) →
      B.target q x b τ true = B.target q x b τ' false := by
    intro u K _ _ B q M x b τ τ' hb
    funext w m
    have ht := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b τ τ' w m
    rw [ht.2.2 (hb m), ht.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q M x b τ τ' hb
    exact ⟨hcollapse B q x b τ τ' hb, hcollapse B q x b τ τ hb⟩
  · intro u K _ _ B q hprep e he τ M x z b τ' hb
    obtain ⟨S, hS⟩ := hprep e he τ M x z b
    obtain ⟨ev, hev⟩ := hS true
    refine ⟨S, ev, hev, ?_, hev.mass, ?_⟩
    · have hev' := hev
      rw [hcollapse B q x b τ τ' hb] at hev'
      exact hev'
    · intro hcard
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hmass := hev.mass
      rw [hempty] at hmass
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hmass
      have h0 : (Nat.card
          (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) = 0 :=
        le_antisymm hmass (Nat.cast_nonneg _)
      have : Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) = 0 :=
        Nat.cast_eq_zero.mp h0
      omega
  · intro u K _ _ B q hprep e₁ e₂ e₃ he₁ he₂ he₃ τ M x z b ℓ
    obtain ⟨S₁, hS₁⟩ := hprep e₁ he₁ τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep e₂ he₂ τ M x z b
    obtain ⟨S₃, hS₃⟩ := hprep e₃ he₃ τ M x z b
    obtain ⟨ev₁, hev₁⟩ := hS₁ ℓ
    obtain ⟨ev₂, hev₂⟩ := hS₂ ℓ
    obtain ⟨ev₃, hev₃⟩ := hS₃ ℓ
    exact ⟨S₁, S₂, S₃, ev₁, ev₂, ev₃, hev₁, hev₂, hev₃,
      hev₁.mass, hev₂.mass, hev₃.mass⟩
  · intro u K _ _ B q hprep e he τ M x z b τ' ℓ ℓ'
    obtain ⟨S₁, hS₁⟩ := hprep e he τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep e he τ' M x z b
    obtain ⟨ev₁, hev₁⟩ := hS₁ ℓ
    obtain ⟨ev₂, hev₂⟩ := hS₂ ℓ'
    exact ⟨S₁, S₂, ev₁, ev₂, hev₁, hev₂, hev₁.mass, hev₂.mass⟩
