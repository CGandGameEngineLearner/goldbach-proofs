import LargeTail

open Real TernaryGoldbach
namespace GoldbachFinite

/-- A fallback requiring just one finite binary prefix once the released RH
and Dirichlet GRH have been linked. -/
theorem ternary_of_fallback_prefix (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    (bg : BinaryGoldbachUpTo 182881174536914) : Statement := by
  apply statement_of_upTo_of_from _ (large_from_21e23 rh grh)
  apply through_height_of_rh rh (B:=182881174536914) (by norm_num) (by norm_num) (by decide) _ bg
  have hs : Real.sqrt ((21*10^23:ℕ):ℝ) ≤ (182881174536914-2)/126.2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr; norm_num
  linarith only [hs]

#print axioms ternary_of_fallback_prefix
end GoldbachFinite
