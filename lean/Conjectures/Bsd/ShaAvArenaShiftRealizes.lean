import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaPreparedBranches
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaShiftRealizes : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (n : ℕ) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b (n • τ) true w m = B.target q x b τ false w m + ((b m : ℕ) * n) • τ ∧ B.target q x b (n • τ) false w m = B.target q x b τ false w m ∧ B.target q x b (τ + τ') true w m = B.target q x b τ false w m + (b m : ℕ) • τ + (b m : ℕ) • τ') ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (w : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (ℓ : Bool), ∃ (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m + w m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60) ∧ ∀ v (m : M), Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m + w m) (b m) = Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m) + w m) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (n : ℕ), ∃ (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b (n • τ) true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) {M T : Type} (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (σ : Gal(K/ℚ)), σ ∉ B.active → (∀ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), S.CanShift w σ tag sh) ∧ (∀ σ' : Gal(K/ℚ), σ' ∉ B.active → ∀ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), S.CanShift w σ' tag sh) ∧ (∀ σ' : Gal(K/ℚ), (∃ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), ¬ S.CanShift w σ' tag sh) → σ' ∈ B.active))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q M x b τ τ' n w m
    have ht := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b (n • τ) τ w m
    have htadd := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b (τ + τ') τ w m
    refine ⟨?_, ht.1, ?_⟩
    · rw [ht.2.1, ht.1, smul_smul]
    · rw [htadd.2.1, htadd.1, smul_add]
      abel
  · intro u K _ _ B q hprep e he τ M x z b w ℓ
    obtain ⟨S₁, hS₁⟩ := hprep e he τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep e he τ M x (fun m => z m + w m) b
    obtain ⟨ev₁, hev₁⟩ := hS₁ ℓ
    obtain ⟨ev₂, hev₂⟩ := hS₂ ℓ
    refine ⟨S₁, S₂, ev₁, ev₂, hev₁, hev₂, hev₁.mass, hev₂.mass, ?_⟩
    intro v m
    exact Conjectures.Bsd.ShaAvArenaTagShift.2.2.1 (q v) e (x m) (z m)
      (w m) (b m)
  · intro u K _ _ B q hprep e he τ M x z b n
    obtain ⟨S₁, hS₁⟩ := hprep e he τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep e he (n • τ) M x z b
    obtain ⟨ev₁, hev₁⟩ := hS₁ true
    obtain ⟨ev₂, hev₂⟩ := hS₂ true
    exact ⟨S₁, S₂, ev₁, ev₂, hev₁, hev₂, hev₁.mass, hev₂.mass⟩
  · intro u K _ _ B M T S σ hσ
    have hcan : ∀ σ' : Gal(K/ℚ), σ' ∉ B.active →
        ∀ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)
          (tag : M → T) (sh : M → pΓ u), S.CanShift w σ' tag sh :=
      fun σ' hσ' w tag sh =>
        Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.2
          B S w σ' hσ' tag sh
    refine ⟨hcan σ hσ, hcan, ?_⟩
    intro σ' ⟨w, tag, sh, hnot⟩
    by_contra hσ'
    exact hnot (hcan σ' hσ' w tag sh)
