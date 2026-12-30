import Transfer
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {K : Type} [Field K]

theorem extend_order (ord : Kˣ →* Multiplicative ℤ) :
    ∃ u : Additive (AlgebraicClosure K)ˣ →+ ℝ,
      ∀ a : Kˣ, u (Additive.ofMul (Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a)) =
        ((ord a).toAdd : ℝ) := by
  let f := Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom
  let g : Additive Kˣ →+ ℝ :=
    { toFun a := ((ord a.toMul).toAdd : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp }
  have hf : Function.Injective f := Units.map_injective (algebraMap K (AlgebraicClosure K)).injective
  have hi : Function.Injective (MonoidHom.toAdditive f).toIntLinearMap := by
    intro a b h
    exact Additive.toMul.injective (hf h)
  have : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
  obtain ⟨u,hu⟩ := Module.Injective.out _ hi g.toIntLinearMap
  exact ⟨u.toAddMonoidHom,fun a => hu (Additive.ofMul a)⟩

theorem weight_order {r : ℕ} (u : Additive Kˣ →+ ℝ) (t : SplitPoints r K) (a : Weight r) :
    u (Additive.ofMul (wtEval a t)) = ∑ i, (a i : ℝ) * u (Additive.ofMul (t i)) := by
  simp [wtEval, ofMul_prod, ofMul_zpow, zsmul_eq_mul]
