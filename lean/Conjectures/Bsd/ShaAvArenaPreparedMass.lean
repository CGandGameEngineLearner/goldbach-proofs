import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaPreparedMass : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), ∃ v, B.target q x b τ false w m = Conjectures.Bsd.ShaAvArenaV2.horizV (q v) (x m) ∧ B.target q x b τ true w m = Conjectures.Bsd.ShaAvArenaV2.horizV (q v) (x m) + (b m : ℕ) • τ) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) {M T : Type} (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (σ : Gal(K/ℚ)) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), σ ∉ B.active → S.CanShift w σ tag sh) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ₁ τ₂ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), ∃ v, B.target q x b (τ₁ + τ₂) true w m = Conjectures.Bsd.ShaAvArenaV2.horizV (q v) (x m) + (b m : ℕ) • τ₁ + (b m : ℕ) • τ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q hprep e he τ M x z b ℓ
    obtain ⟨S, hS⟩ := hprep e he τ M x z b
    obtain ⟨ev, hev⟩ := hS ℓ
    exact ⟨S, ev, hev, hev.mass⟩
  · intro u K _ _ B q M x b τ w m
    refine ⟨VPlace.mk w, ?_, ?_⟩ <;> simp [ArenaV.target]
  · intro u K _ _ B M T S w σ tag sh hσ hact
    exact absurd hact hσ
  · intro u K _ _ B q M x b τ₁ τ₂ w m
    refine ⟨VPlace.mk w, ?_⟩
    simp only [ArenaV.target, if_true, smul_add]
    abel
