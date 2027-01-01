import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerValues

namespace LanglandsBCKit.LocalInterfaces

/-! Lower ramification in a finite Galois tower. The sum of the
displacement lengths over all lifts of a nonidentity automorphism is
the relative ramification index times its displacement length. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel FiberPolynomial IsLocalRing

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
  [FiniteDimensional K E] [IsGalois K E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)]
  [(valuation K).HasExtension (valuation L)]
  [(valuation L).HasExtension (valuation E)]

theorem sumOverLifts {D : (E ≃ₐ[K] E) → ℕ} {d : (L ≃ₐ[K] L) → ℕ}
    (hD : ∀ g, g ≠ 1 → Depth g (D g)) (hd : ∀ g, g ≠ 1 → Depth g (d g))
    (t : L ≃ₐ[K] L) (ht : t ≠ 1) :
    let _ := Fintype.ofFinite (Over (restriction K L E) t)
    (∑ i : Over (restriction K L E) t, D i.val) =
      (maximalIdeal (integers E)).ramificationIdx (integers L) * d t := by
  intro ft
  obtain ⟨z,h,hz⟩ := coordinates (K := K) (E := E)
  obtain ⟨u,hu,he,hm⟩ := maximum (hd t ht) (preserves t)
  have ep := productFormula hz h t u hu hm
  have point (j : Over (restriction K L E) t) :
      valuation E ((z j.val : E) - z 1) = uniformizer E ^ D j.val := by
    have hn : j.val ≠ 1 := fun e =>
      ht (j.property.symm.trans ((congrArg (restriction K L E) e).trans (map_one _)))
    exact (generatorValue h (by rw [hz,mul_one])).mp (hD j.val hn)
  obtain ⟨π,hπ⟩ := ValuativeRel.valuation_surjective (uniformizer L)
  have hv : valuation L (t u - u) = valuation L (π ^ d t) := by rw [map_pow,hπ,he]
  dsimp only at ep
  rw [Finset.prod_congr rfl (fun i _ => point i),Finset.prod_pow_eq_pow_sum,
    (Valuation.HasExtension.val_map_eq_iff (valuation L) (valuation E) _ _).mpr hv,
    map_pow,map_pow,indexValuation hπ, ← pow_mul] at ep
  exact (pow_right_strictAnti₀ (uniformizer_pos (R := E)) uniformizer_lt_one).injective ep

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
