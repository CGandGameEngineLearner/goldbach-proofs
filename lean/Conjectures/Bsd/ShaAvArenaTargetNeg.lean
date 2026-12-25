import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaShiftRealizes

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaTargetNeg : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ τ' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b τ false w m = B.target q x b τ' false w m ∧ B.target q x b (-τ) true w m = B.target q x b τ false w m - (b m : ℕ) • τ ∧ B.target q x b (τ - τ') true w m = B.target q x b τ false w m + (b m : ℕ) • τ - (b m : ℕ) • τ') ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (k : ℤ) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b (k • τ) true w m = B.target q x b τ false w m + (b m : ℕ) • (k • τ) ∧ B.target q x b (k • τ) false w m = B.target q x b τ false w m ∧ B.target q x b (0 : Conjectures.Bsd.ShaAvArenaV2.pΓ u) true w m = B.target q x b τ false w m) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (n : ℕ) (τs : Fin n → Conjectures.Bsd.ShaAvArenaV2.pΓ u), ∃ (S : Fin n → Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Fin n → Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), ∀ j, (S j).Realizes (ev j) (B.target q x b (τs j) true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ (ev j).card * (2 * u.P / u.X ^ 60))) := by
  have htgt : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M : Type} (x : M → pBox u) (b : M → Fin u.r)
      (τ τ' : pΓ u) (n : ℕ) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)
      (m : M),
      B.target q x b (n • τ) true w m =
        B.target q x b τ false w m + ((b m : ℕ) * n) • τ ∧
      B.target q x b (n • τ) false w m = B.target q x b τ false w m ∧
      B.target q x b (τ + τ') true w m =
        B.target q x b τ false w m + (b m : ℕ) • τ + (b m : ℕ) • τ' := by
    intro u K _ _ B q M x b τ τ' n w m
    exact Conjectures.Bsd.ShaAvArenaShiftRealizes.1 B q x b τ τ' n w m
  have hfalse : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M : Type} (x : M → pBox u) (b : M → Fin u.r)
      (τ τ' : pΓ u)
      (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M),
      B.target q x b τ false w m = B.target q x b τ' false w m := by
    intro u K _ _ B q M x b τ τ' w m
    have h1 := (htgt B q x b τ τ' 0 w m).2.2
    have h2 := (htgt B q x b τ' τ 0 w m).2.2
    rw [add_comm τ' τ] at h2
    rw [h2] at h1
    have h3 : B.target q x b τ false w m + (b m : ℕ) • τ +
        (b m : ℕ) • τ' =
        B.target q x b τ' false w m + (b m : ℕ) • τ' +
        (b m : ℕ) • τ := h1.symm
    have h4 : B.target q x b τ false w m +
          ((b m : ℕ) • τ + (b m : ℕ) • τ') =
        B.target q x b τ' false w m +
          ((b m : ℕ) • τ + (b m : ℕ) • τ') := by
      have e1 : B.target q x b τ false w m +
            ((b m : ℕ) • τ + (b m : ℕ) • τ') =
          B.target q x b τ false w m + (b m : ℕ) • τ +
            (b m : ℕ) • τ' := by abel
      have e2 : B.target q x b τ' false w m +
            ((b m : ℕ) • τ + (b m : ℕ) • τ') =
          B.target q x b τ' false w m + (b m : ℕ) • τ' +
            (b m : ℕ) • τ := by abel
      rw [e1, e2]
      exact h3
    exact add_right_cancel h4
  refine ⟨?_, ?_, ?_⟩
  · intro u K _ _ B q M x b τ τ' w m
    refine ⟨hfalse B q x b τ τ' w m, ?_, ?_⟩
    · have h1 := (htgt B q x b (-τ) 0 0 w m).2.2
      simp only [add_zero, smul_zero, add_zero] at h1
      rw [h1, hfalse B q x b (-τ) τ w m]
      simp [smul_neg, sub_eq_add_neg]
    · have h1 := (htgt B q x b τ (-τ') 0 w m).2.2
      have e1 : τ + (-τ') = τ - τ' := (sub_eq_add_neg τ τ').symm
      rw [e1] at h1
      rw [h1]
      simp [smul_neg, sub_eq_add_neg]
  · intro u K _ _ B q M x b τ k w m
    refine ⟨?_, hfalse B q x b (k • τ) τ w m, ?_⟩
    · have h1 := (htgt B q x b (k • τ) 0 0 w m).2.2
      simp only [add_zero, smul_zero, add_zero] at h1
      rw [h1, hfalse B q x b (k • τ) τ w m]
    · have h1 := (htgt B q x b 0 0 0 w m).2.2
      simp only [add_zero, smul_zero, add_zero] at h1
      rw [h1, hfalse B q x b 0 τ w m]
  · intro u K _ _ B q hprep e he τ M x z b n τs
    have hex : ∀ j : Fin n, ∃ (S : SwitchV B M)
        (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)),
        S.Realizes ev (B.target q x b (τs j) true)
          (fun v m => tagV (q v) e (x m) (z m) (b m)) ∧
        (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤
          ev.card * (2 * u.P / u.X ^ 60) := by
      intro j
      obtain ⟨S, hS⟩ := hprep e he (τs j) M x z b
      obtain ⟨ev, hev⟩ := hS true
      exact ⟨S, ev, hev, hev.mass⟩
    choose S ev hSev using hex
    exact ⟨S, ev, hSev⟩
