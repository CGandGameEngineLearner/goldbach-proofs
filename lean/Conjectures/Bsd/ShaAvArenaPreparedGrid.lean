import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaShiftRealizes

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaPreparedGrid : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ (n : ℕ) (e : Fin n → Fin u.d → ℤ), (∀ j, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (e j)) → ∀ (τ : Fin n → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (ℓ : Fin n → Bool) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Fin n → M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ (S : Fin n → Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Fin n → Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), ∀ j, (S j).Realizes (ev j) (B.target q x b (τ j) (ℓ j)) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) (e j) (x m) (z j m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ (ev j).card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ (n m : ℕ) (e : Fin n → Fin u.d → ℤ), (∀ j, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (e j)) → ∀ (τ : Fin m → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (ℓ : Bool) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ (S : Fin n → Fin m → Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Fin n → Fin m → Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), ∀ j k, (S j k).Realizes (ev j k) (B.target q x b (τ k) ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) (e j) (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ (ev j k).card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ (n : ℕ) (e : Fin n → Fin u.d → ℤ), (∀ j, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (e j)) → ∀ (τ : Fin n → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (ℓ : Fin n → Bool) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), ∃ (S : Fin n → Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Fin n → Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), (∀ j, (S j).Realizes (ev j) (B.target q x b (τ j) (ℓ j)) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) (e j) (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ (ev j).card * (2 * u.P / u.X ^ 60)) ∧ ∀ j (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (σ : Gal(K/ℚ)), σ ∉ B.active → ∀ {T : Type} (tag : M → T) (sh : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u), (S j).CanShift w σ tag sh)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u K _ _ B q hprep n e he τ ℓ M x z b
    have hex : ∀ j : Fin n, ∃ (S : SwitchV B M)
        (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)),
        S.Realizes ev (B.target q x b (τ j) (ℓ j))
          (fun v m => tagV (q v) (e j) (x m) (z j m) (b m)) ∧
        (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤
          ev.card * (2 * u.P / u.X ^ 60) := by
      intro j
      obtain ⟨S, hS⟩ := hprep (e j) (he j) (τ j) M x (z j) b
      obtain ⟨ev, hev⟩ := hS (ℓ j)
      exact ⟨S, ev, hev, hev.mass⟩
    choose S ev hSev using hex
    exact ⟨S, ev, hSev⟩
  · intro u K _ _ B q hprep n m e he τ ℓ M x z b
    have hex : ∀ (j : Fin n) (k : Fin m), ∃ (S : SwitchV B M)
        (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)),
        S.Realizes ev (B.target q x b (τ k) ℓ)
          (fun v m => tagV (q v) (e j) (x m) (z m) (b m)) ∧
        (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤
          ev.card * (2 * u.P / u.X ^ 60) := by
      intro j k
      obtain ⟨S, hS⟩ := hprep (e j) (he j) (τ k) M x z b
      obtain ⟨ev, hev⟩ := hS ℓ
      exact ⟨S, ev, hev, hev.mass⟩
    choose S ev hSev using hex
    exact ⟨S, ev, hSev⟩
  · intro u K _ _ B q hprep n e he τ ℓ M x z b
    have hex : ∀ j : Fin n, ∃ (S : SwitchV B M)
        (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)),
        S.Realizes ev (B.target q x b (τ j) (ℓ j))
          (fun v m => tagV (q v) (e j) (x m) (z m) (b m)) ∧
        (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤
          ev.card * (2 * u.P / u.X ^ 60) := by
      intro j
      obtain ⟨S, hS⟩ := hprep (e j) (he j) (τ j) M x z b
      obtain ⟨ev, hev⟩ := hS (ℓ j)
      exact ⟨S, ev, hev, hev.mass⟩
    choose S ev hSev using hex
    refine ⟨S, ev, hSev, ?_⟩
    intro j w σ hσ T tag sh
    exact (Conjectures.Bsd.ShaAvArenaShiftRealizes.2.2.2 B (S j) σ hσ).1
      w tag sh
