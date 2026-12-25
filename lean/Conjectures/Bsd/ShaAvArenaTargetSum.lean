import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaShiftRealizes
import Conjectures.Bsd.ShaAvArenaTargetNeg

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaTargetSum : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M ι : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (s : Finset ι) (τ : ι → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (τ₀ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), (∑ j ∈ s, B.target q x b (τ j) true w m) = s.card • (B.target q x b τ₀ false w m) + ∑ j ∈ s, (b m : ℕ) • τ j ∧ (∑ j ∈ s, B.target q x b (τ j) false w m) = s.card • (B.target q x b τ₀ false w m) ∧ (∑ j ∈ s, B.target q x b (τ j) false w m) = (∑ j ∈ s, B.target q x b (τ j) true w m) - ∑ j ∈ s, (b m : ℕ) • τ j) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M ι : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (s : Finset ι) (τ : ι → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (τ₀ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), (∑ j ∈ s, B.target q x b (-τ j) true w m) = s.card • (B.target q x b τ₀ false w m) - ∑ j ∈ s, (b m : ℕ) • τ j ∧ (∑ j ∈ s, B.target q x b (τ j - τ₀) true w m) = s.card • (B.target q x b τ₀ false w m) + (∑ j ∈ s, (b m : ℕ) • τ j) - s.card • ((b m : ℕ) • τ₀) ∧ (∑ j ∈ s, B.target q x b (τ j) true w m) - (∑ j ∈ s, B.target q x b (-τ j) true w m) = (∑ j ∈ s, (b m : ℕ) • τ j) + ∑ j ∈ s, (b m : ℕ) • τ j) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) {M ι : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (b : M → Fin u.r) (s : Finset ι) (τ : ι → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (τ₀ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M), B.target q x b (∑ j ∈ s, τ j) true w m + s.card • (B.target q x b τ₀ false w m) = (∑ j ∈ s, B.target q x b (τ j) true w m) + (B.target q x b τ₀ false w m) ∧ B.target q x b (∑ j ∈ s, τ j) false w m = (B.target q x b τ₀ false w m) ∧ (s = ∅ → B.target q x b (∑ j ∈ s, τ j) true w m = (B.target q x b τ₀ false w m)))) := by
  classical
  have hfalse : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M : Type} (x : M → pBox u) (b : M → Fin u.r)
      (τ τ' : pΓ u)
      (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M),
      B.target q x b τ false w m = B.target q x b τ' false w m := by
    intro u K _ _ B q M x b τ τ' w m
    exact (Conjectures.Bsd.ShaAvArenaTargetNeg.1 B q x b τ τ' w m).1
  have htrue : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M : Type} (x : M → pBox u) (b : M → Fin u.r)
      (τ τ₀ : pΓ u)
      (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M),
      B.target q x b τ true w m =
        B.target q x b τ₀ false w m + (b m : ℕ) • τ := by
    intro u K _ _ B q M x b τ τ₀ w m
    have h1 := (Conjectures.Bsd.ShaAvArenaShiftRealizes.1 B q x b τ 0 0
      w m).2.2
    simp only [add_zero, smul_zero, add_zero] at h1
    rw [h1, hfalse B q x b τ τ₀ w m]
  have hsumtrue : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M ι : Type} (x : M → pBox u) (b : M → Fin u.r)
      (s : Finset ι) (τ : ι → pΓ u) (τ₀ : pΓ u)
      (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M),
      (∑ j ∈ s, B.target q x b (τ j) true w m) =
        s.card • B.target q x b τ₀ false w m +
          ∑ j ∈ s, (b m : ℕ) • τ j := by
    intro u K _ _ B q M ι x b s τ τ₀ w m
    have hpt : (∑ j ∈ s, B.target q x b (τ j) true w m) =
        ∑ j ∈ s, (B.target q x b τ₀ false w m + (b m : ℕ) • τ j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact htrue B q x b (τ j) τ₀ w m
    rw [hpt, Finset.sum_add_distrib, Finset.sum_const]
  have hsumfalse : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K]
      [IsGalois ℚ K] (B : ArenaV u K) (q : B.Offsets)
      {M ι : Type} (x : M → pBox u) (b : M → Fin u.r)
      (s : Finset ι) (τ : ι → pΓ u) (τ₀ : pΓ u)
      (w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) (m : M),
      (∑ j ∈ s, B.target q x b (τ j) false w m) =
        s.card • B.target q x b τ₀ false w m := by
    intro u K _ _ B q M ι x b s τ τ₀ w m
    have hpt : (∑ j ∈ s, B.target q x b (τ j) false w m) =
        ∑ _j ∈ s, B.target q x b τ₀ false w m := by
      apply Finset.sum_congr rfl
      intro j _
      exact hfalse B q x b (τ j) τ₀ w m
    rw [hpt, Finset.sum_const]
  refine ⟨?_, ?_, ?_⟩
  · intro u K _ _ B q M ι x b s τ τ₀ w m
    have h1 := hsumtrue B q x b s τ τ₀ w m
    have h2 := hsumfalse B q x b s τ τ₀ w m
    refine ⟨h1, h2, ?_⟩
    rw [h2, h1]
    abel
  · intro u K _ _ B q M ι x b s τ τ₀ w m
    have hneg : (∑ j ∈ s, B.target q x b (-τ j) true w m) =
        s.card • B.target q x b τ₀ false w m -
          ∑ j ∈ s, (b m : ℕ) • τ j := by
      have hpt : (∑ j ∈ s, B.target q x b (-τ j) true w m) =
          ∑ j ∈ s, (B.target q x b τ₀ false w m - (b m : ℕ) • τ j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [htrue B q x b (-τ j) τ₀ w m]
        simp [smul_neg, sub_eq_add_neg]
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_const]
    have hdiff : (∑ j ∈ s, B.target q x b (τ j - τ₀) true w m) =
        s.card • B.target q x b τ₀ false w m +
          (∑ j ∈ s, (b m : ℕ) • τ j) -
          s.card • ((b m : ℕ) • τ₀) := by
      have hpt : (∑ j ∈ s, B.target q x b (τ j - τ₀) true w m) =
          ∑ j ∈ s, (B.target q x b τ₀ false w m + (b m : ℕ) • τ j -
            (b m : ℕ) • τ₀) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [htrue B q x b (τ j - τ₀) τ₀ w m, smul_sub]
        abel
      rw [hpt]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const]
    refine ⟨hneg, hdiff, ?_⟩
    rw [hsumtrue B q x b s τ τ₀ w m, hneg]
    abel
  · intro u K _ _ B q M ι x b s τ τ₀ w m
    have hsmulsum : (b m : ℕ) • (∑ j ∈ s, τ j) =
        ∑ j ∈ s, (b m : ℕ) • τ j := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, smul_add, ih]
    refine ⟨?_, hfalse B q x b _ τ₀ w m, ?_⟩
    · rw [htrue B q x b (∑ j ∈ s, τ j) τ₀ w m, hsmulsum,
        hsumtrue B q x b s τ τ₀ w m]
      abel
    · intro hs
      rw [hs]
      simp only [Finset.sum_empty]
      rw [htrue B q x b 0 τ₀ w m]
      simp
