import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.GeoB

theorem Conjectures.Bsd.ClosureC15ValuativeCurveExtension : (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] (O : ValuationSubring K), (∀ (x y : K) (h : E.On x y), x ∈ O → ∃ P : Conjectures.Bsd.SeedEcTower.Curve.Proj E O, Conjectures.Bsd.SeedEcTower.Curve.Proj.map O.subtype P = Conjectures.Bsd.SeedEcTower.Curve.Proj.affine x y h) ∧ (∀ (x y : K), E.On x y → 1 < O.valuation x → O.valuation y ^ 2 = O.valuation x ^ 3) ∧ (∀ (x y : K) (h : E.On x y), x ∉ O → ∃ P : Conjectures.Bsd.SeedEcTower.Curve.Proj E O, Conjectures.Bsd.SeedEcTower.Curve.Proj.map O.subtype P = Conjectures.Bsd.SeedEcTower.Curve.Proj.affine x y h) ∧ Function.Bijective (fun P : Conjectures.Bsd.SeedEcTower.Curve.Proj E O => Conjectures.Bsd.SeedEcTower.Curve.Proj.map O.subtype P) ∧ (∀ (A : Type) [CommRing A] [Algebra A O] [Algebra A K] (f : O →ₐ[A] K), (∀ x : O, f x = (x : K)) → Function.Bijective (Conjectures.Bsd.SeedEcTower.AG.Space.mapOne (Conjectures.Bsd.SeedEcTower.Curve.X E A) (R := Conjectures.Bsd.SeedEcTower.AG.LR.of A O) (S := Conjectures.Bsd.SeedEcTower.AG.LR.of A K) f))) := by
  classical
  intro E K _ O
  open Conjectures.Bsd.SeedEcTower in
  open Function in
  have affine_mem : ∀ (x y : K) (h : E.On x y), x ∈ O → ∃ P : Curve.Proj E O, Curve.Proj.map O.subtype P = Curve.Proj.affine x y h := by
    intro x y h hx
    have hy : y ∈ O := by
      have hy2 : y ^ 2 ∈ O := h.symm ▸ add_mem
        (add_mem (pow_mem hx _) (mul_mem (intCast_mem O _) hx)) (intCast_mem O _)
      rwa [← O.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le (n := 2) (by decide),
        O.valuation_le_one_iff] at hy2
    have h' : E.On (⟨x, hx⟩ : O) ⟨y, hy⟩ := by
      unfold Curve.On
      apply O.subtype_injective
      rw [map_pow, map_add, map_add, map_pow, map_mul, map_intCast, map_intCast]
      exact h
    refine ⟨Curve.Proj.affine _ _ h', (Curve.Proj.map_eq' O.subtype _ ?_).1⟩
    apply Curve.Raw.ext <;> simp
  have valuation_eq : ∀ (x y : K) (h : E.On x y), 1 < O.valuation x → O.valuation y ^ 2 = O.valuation x ^ 3 := by
    intro x y h hx
    have hlow : O.valuation (E.a * x + E.b) ≤ O.valuation x := by
      refine (O.valuation.map_add ..).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact mul_le_of_le_one_left (zero_le_one.trans hx.le)
          ((O.valuation_le_one_iff _).mpr (intCast_mem O _))
      · exact ((O.valuation_le_one_iff _).mpr (intCast_mem O _)).trans hx.le
    rw [← map_pow, h, add_assoc, ← map_pow]
    apply O.valuation.map_add_eq_of_lt_left
    refine hlow.trans_lt ?_
    rw [map_pow]
    simpa using pow_lt_pow_right₀ hx (show 1 < 3 by decide)
  have lift_scale : ∀ (Q : Curve.Proj E K) (u : K), u ≠ 0 →
      O.valuation (Q.scale u).x = 1 → (Q.scale u).y = (Q.scale u).x →
      O.valuation (Q.scale u).z < 1 →
      ∃ P : Curve.Proj E O, Curve.Proj.map O.subtype P = Q := by
    intro Q u hne hx hy hz
    let X : O := ⟨_, (O.valuation_le_one_iff _).mp hx.le⟩
    let Z : O := ⟨_, (O.valuation_le_one_iff _).mp hz.le⟩
    have hX : IsUnit X := (O.valuation_eq_one_iff _).mpr hx
    have hZ : ¬ IsUnit Z := (O.valuation_eq_one_iff _).not.mpr hz.ne
    have he : X ^ 2 = X ^ 3 + E.a * X * Z ^ 4 + E.b * Z ^ 6 := by
      apply O.subtype_injective
      simp only [map_add, map_mul, map_pow, map_intCast]
      exact (congrArg (· ^ 2) hy.symm).trans (Q.good.eqn_scale u)
    let P : Curve.Proj E O := ⟨⟨X, X, Z⟩, he, .inr ⟨hZ, hX, rfl⟩⟩
    exact ⟨P, (Curve.Proj.map_eq O.subtype P (isUnit_iff_ne_zero.mpr hne) (Curve.Raw.ext rfl hy.symm rfl)).1⟩
  have affine_notMem : ∀ (x y : K) (h : E.On x y), x ∉ O → ∃ P : Curve.Proj E O, Curve.Proj.map O.subtype P = Curve.Proj.affine x y h := by
    intro x y h hx
    rw [← O.valuation_le_one_iff, not_le] at hx
    have he := valuation_eq x y h hx
    have hxy : O.valuation x < O.valuation y := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (n := 2) (by decide)).mp
      rw [he]
      exact pow_lt_pow_right₀ hx (by decide)
    have hxpos := zero_lt_one.trans hx
    have hypos := hxpos.trans hxy
    have hxne := O.valuation.zero_iff.not.mp hxpos.ne'
    have hyne := O.valuation.zero_iff.not.mp hypos.ne'
    apply lift_scale _ (x / y) (div_ne_zero hxne hyne)
    · rw [Curve.Raw.scale_x, Curve.Proj.x_affine, map_mul, map_pow, map_div₀, div_pow, ← mul_div_assoc,
        ← pow_succ', he, div_self (pow_pos hxpos _).ne']
    · rw [Curve.Raw.scale_y, Curve.Raw.scale_x, Curve.Proj.y_affine, Curve.Proj.x_affine, pow_succ' _ 2, ← mul_assoc,
        mul_div_cancel₀ _ hyne]
    · rw [Curve.Raw.scale_z, Curve.Proj.z_affine, one_mul, map_div₀]
      exact (div_lt_one₀ hypos).mpr hxy
  have map_val_bijective : Bijective (Curve.Proj.map (E := E) O.subtype) := by
    refine ⟨Curve.Proj.map_injective O.subtype_injective, ?_⟩
    intro P
    induction P using Curve.Proj.cases with
    | zero => exact ⟨0, Curve.Proj.map_zero _⟩
    | affine x y h =>
      by_cases hx : x ∈ O
      · exact affine_mem x y h hx
      · exact affine_notMem x y h hx
  refine ⟨affine_mem, valuation_eq, affine_notMem, map_val_bijective, ?_⟩
  intro A _ _ _ f hf
  change Bijective (Curve.Proj.map (E := E) f.toRingHom)
  rw [show f.toRingHom = O.subtype from RingHom.ext hf]
  exact map_val_bijective
