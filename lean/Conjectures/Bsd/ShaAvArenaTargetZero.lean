import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaPreparedBranches
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaTargetZero : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b τ true w m - B.target q x b τ false w m = (b m : ℕ) • τ ∧ B.target q x b (-τ) true w m = B.target q x b τ false w m - (b m : ℕ) • τ ∧ B.target q x b (τ + τ') true w m = B.target q x b τ true w m + (b m : ℕ) • τ' ∧ ((b m : ℕ) = 0 → B.target q x b τ true w m = B.target q x b τ' false w m)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b 0 false) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S.Realizes ev (B.target q x b 0 true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), ∃ (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S₂.Realizes ev₂ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) (-e) (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₁.card * (2 * u.P / u.X ^ 60) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev₂.card * (2 * u.P / u.X ^ 60) ∧ ∀ v (m : M), Conjectures.Bsd.ShaAvArenaV2.tagV (q v) (-e) (x m) (z m) (b m) + Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m) = Conjectures.Bsd.ShaAvArenaV2.horizV (q v) (x m) + Conjectures.Bsd.ShaAvArenaV2.horizV (q v) (x m) + ((z m) + (z m))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) {M T : Type} (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (σ : Gal(K/ℚ)), (∀ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), ¬ S.CanShift w σ tag sh → σ ∈ B.active) ∧ (σ ∉ B.active → ∀ (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), S.CanShift w σ tag sh))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q M x b τ τ' w m
    have ht := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b τ τ' w m
    have htneg := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b (-τ) τ w m
    have htadd := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
      B q x b (τ + τ') τ w m
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht.2.1, add_sub_cancel_left]
    · rw [htneg.2.1, htneg.1, smul_neg]
      abel
    · rw [htadd.2.1, htadd.1, ht.2.1, smul_add]
      abel
    · intro hb
      rw [ht.2.2 hb, ht.1]
  · intro u K _ _ B q hprep e he τ M x z b
    obtain ⟨S, hS⟩ := hprep e he 0 M x z b
    obtain ⟨ev, hev⟩ := hS false
    have hfun : B.target q x b 0 true = B.target q x b 0 false := by
      funext w m
      have ht := Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.1
        B q x b (0 : pΓ u) (0 : pΓ u) w m
      rw [ht.2.1]
      simp
    refine ⟨S, ev, hev, ?_, hev.mass⟩
    rw [hfun]
    exact hev
  · intro u K _ _ B q hprep e he τ M x z b ℓ
    have hnege : IsEdgeV (-e) :=
      (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).1
    obtain ⟨S₁, hS₁⟩ := hprep e he τ M x z b
    obtain ⟨S₂, hS₂⟩ := hprep (-e) hnege τ M x z b
    obtain ⟨ev₁, hev₁⟩ := hS₁ ℓ
    obtain ⟨ev₂, hev₂⟩ := hS₂ ℓ
    refine ⟨S₁, S₂, ev₁, ev₂, hev₁, hev₂, hev₁.mass, hev₂.mass, ?_⟩
    intro v m
    exact Conjectures.Bsd.ShaAvArenaTagShift.2.1 (q v) e (x m) (z m) (b m)
  · intro u K _ _ B M T S σ
    constructor
    · intro w tag sh hnot
      by_contra hσ
      exact hnot
        (Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.2
          B S w σ hσ tag sh)
    · intro hσ w tag sh
      exact Conjectures.Bsd.ShaAvArenaPreparedBranches.2.2.2.2
        B S w σ hσ tag sh
