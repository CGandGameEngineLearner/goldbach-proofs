import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaPreparedBranches



set_option maxRecDepth 4096 in
theorem Conjectures.Bsd.ShaAvArenaMassDiv : ((((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) (e : Fin u.d → ℤ) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool) (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) → (0 < (2 * u.P / u.X ^ 60) → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) / (2 * u.P / u.X ^ 60) ≤ ev.card) ∧ (∀ N : ℕ, ev.card ≤ N → 0 ≤ (2 * u.P / u.X ^ 60) → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ N * (2 * u.P / u.X ^ 60)) ∧ ((2 * u.P / u.X ^ 60) ≤ 0 → Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) = 0) ∧ (ev.card = 0 → Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) = 0))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets) (e : Fin u.d → ℤ) (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) {M : Type} (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool) (S₁ S₂ : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₁ ev₂ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S₁.Realizes ev₁ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) → S₂.Realizes ev₂ (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ min (ev₁.card * (2 * u.P / u.X ^ 60)) (ev₂.card * (2 * u.P / u.X ^ 60)) ∧ (0 ≤ (2 * u.P / u.X ^ 60) → (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ (ev₁.card + ev₂.card) * (2 * u.P / u.X ^ 60) ∧ ∃ ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p), ev₁ ⊆ ev ∧ ev₂ ⊆ ev ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r) (ℓ : Bool), 0 < (2 * u.P / u.X ^ 60) → ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev (B.target q x b τ ℓ) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) / (2 * u.P / u.X ^ 60) ≤ ev.card ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.P / u.X ^ 60)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} [NumberField K] [IsGalois ℚ K] (B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K) (q : B.Offsets), B.Prepared q → ∀ e : Fin u.d → ℤ, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ (τ : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (M : Type) (x : M → Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : M → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : M → Fin u.r), 0 < (2 * u.P / u.X ^ 60) → ∃ (S : Conjectures.Bsd.ShaAvArenaV2.SwitchV B M) (ev₀ ev₁ : Finset (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p)), S.Realizes ev₀ (B.target q x b τ false) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ S.Realizes ev₁ (B.target q x b τ true) (fun v m => Conjectures.Bsd.ShaAvArenaV2.tagV (q v) e (x m) (z m) (b m)) ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) / (2 * u.P / u.X ^ 60) ≤ ev₀.card ∧ (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K B.p) : ℝ) / (2 * u.P / u.X ^ 60) ≤ ev₁.card))) := by
  classical
  have lower {x y r : ℝ} (h : x ≤ y * r) (p : 0 < r) : x / r ≤ y := (div_le_iff₀ p).mpr h
  have zero_of {n : ℕ} {r : ℝ} (h : (n:ℝ) ≤ r) (hr : r ≤ 0) : n = 0 := by
    exact_mod_cast le_antisymm (h.trans hr) (by positivity : 0 ≤ (n:ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u K _ _ B q e τ M x z b ℓ S ev h
    refine ⟨fun hp => lower h.mass hp, ?_, ?_, ?_⟩
    · intro N hN hp
      exact h.mass.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hp)
    · exact fun ht => zero_of h.mass (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
    · exact fun ht => zero_of h.mass (by rw [ht]; simp)
  · intro u K _ _ B q e τ M x z b ℓ S T v w h g
    refine ⟨le_min h.mass g.mass, fun hp => ⟨?_, v ∪ w, Finset.subset_union_left,
      Finset.subset_union_right, ?_⟩⟩
    · exact h.mass.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp)
    · have hv : v.card ≤ (v ∪ w).card := Finset.card_le_card Finset.subset_union_left
      exact h.mass.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp)
  · intro u K _ _ B q h e he τ M x z b ℓ hp
    obtain ⟨S,s⟩ := h e he τ M x z b
    obtain ⟨v,hv⟩ := s ℓ
    exact ⟨S,v,hv,lower hv.mass hp,hv.mass⟩
  · intro u K _ _ B q h e he τ M x z b hp
    obtain ⟨S,s⟩ := h e he τ M x z b
    obtain ⟨v,hv⟩ := s false
    obtain ⟨w,hw⟩ := s true
    exact ⟨S,v,w,hv,hw,lower hv.mass hp,lower hw.mass hp⟩
