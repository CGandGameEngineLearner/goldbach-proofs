import Conjectures.Liuxiv.FunctionFieldPrincipalDegree
import Conjectures.Liuxiv.FunctionFieldPoleGrowth

/-!
# Riemann inequality and stable dimensions

Liu v2, Set-up 2.1(1),(7),(8), pp. 7, 9. These estimates are for the
multiplicative group, with degrees taken over the full constant field.

The pole growth estimate and the exact pole degree have the same slope.
Removing a fixed effective divisor therefore leaves nonzero sections far
enough along the pole ray. This bounds the defect on all divisor classes
without any finiteness assumption on the set of classes.
-/

noncomputable section
namespace Liuxiv.FunctionFieldRiemannInequality

open IntermediateField Module FunctionFieldIdeleDegree
open FunctionFieldRiemannRochBounds FunctionFieldPoleGrowth FunctionFieldPrincipalDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)


/-- Existence of a section other than zero expressed via an effective principal translate. -/
theorem ell_pos_iff (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    0 < ell h D ↔ ∃ x : Fˣ, 0 ≤ D + principalDivisor h x := by
  have := space_finiteDimensional h D
  rw [ell, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨Units.mk0 x hne, (mem_space_unit h D (Units.mk0 x hne)).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, (mem_space_unit h D x).mpr hx, x.ne_zero⟩

/-- One pole ray is cofinal up to principal translation and has uniformly bounded defect. -/
theorem pole_cofinal (t : Fˣ) (ht : Transcendental k t.val) :
    ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ E ∧
      (∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, ∃ (n : ℕ) (x : Fˣ),
        D ≤ E + n • poles h t + principalDivisor h x) ∧
      ∀ n : ℕ, defect h (E + n • poles h t) ≤
        1 + weighted E - weighted (poles h t) := by
  obtain ⟨E, he, hg⟩ := ell_growth h t ht
  have hp : weighted (poles h t) = (finrank k⟮t.val⟯ F : ℤ) := (exact_degrees h t ht).2
  have hpos := poles_degree_pos h t ht
  rw [hp] at hpos
  refine ⟨E, he, ?_, ?_⟩
  · intro D
    -- The larger effective divisor costs at most its degree in dimensions.
    let B := D ⊔ 0
    let n := (weighted B).toNat
    let S := E + n • poles h t
    have hb : 0 ≤ B := le_sup_right
    have hs : n + 1 ≤ ell h S :=
      (Nat.le_mul_of_pos_left (n + 1) (Int.natCast_pos.mp hpos)).trans (hg n)
    have hu := ell_le_of_le h (S - B) S (sub_le_self S hb)
    rw [map_sub] at hu
    have hbn : weighted B ≤ (n : ℤ) := Int.self_le_toNat _
    have hi : 0 < ell h (S - B) := by omega
    obtain ⟨x, hx⟩ := (ell_pos_iff h (S - B)).mp hi
    refine ⟨n, x, le_trans (show D ≤ B from le_sup_left) ?_⟩
    rw [sub_add_eq_add_sub] at hx
    exact sub_nonneg.mp hx
  · intro n
    have hg' := Int.ofNat_le.mpr (hg n)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_comm _ (n : ℤ)] at hg'
    rw [defect, map_add, map_nsmul, nsmul_eq_mul, hp]
    omega

/-- The same upper bound works for signed divisors, with arbitrary support. -/
theorem defect_bdd : BddAbove (Set.range (defect h)) := by
  have ht := parameter_transcendental k F h
  obtain ⟨E, _, hc, hb⟩ := pole_cofinal h (Units.mk0 _ ht.ne_zero) ht
  refine ⟨1 + weighted E - weighted (poles h (Units.mk0 _ ht.ne_zero)), ?_⟩
  rintro _ ⟨D, rfl⟩
  obtain ⟨n, x, hx⟩ := hc D
  have he := defect_mono h D _ hx
  have eq : defect h (E + n • poles h (Units.mk0 _ ht.ne_zero) + principalDivisor h x) =
      defect h (E + n • poles h (Units.mk0 _ ht.ne_zero)) :=
    defect_translate h _ x
  exact he.trans (eq.le.trans (hb n))

/-- The optimal constant in the Riemann inequality for this space of functions. -/
def riemannConstant : ℤ := sSup (Set.range (defect h))

/-- Every divisor has defect bounded by the Riemann constant. -/
theorem defect_le (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    defect h D ≤ riemannConstant h := by
  exact le_csSup (defect_bdd h) (Set.mem_range_self D)

/-- The zero divisor has defect zero. -/
theorem constant_nonneg : 0 ≤ riemannConstant h := by
  simpa only [defect_zero] using defect_le h 0

/-- An effective divisor attains the largest defect. -/
theorem exists_maximizer :
    ∃ A : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ A ∧ defect h A = riemannConstant h := by
  -- For an arbitrary maximizer D, monotonicity gives another one at D ⊔ 0.
  obtain ⟨b, ⟨D, rfl⟩, hb⟩ := Int.exists_greatest_of_bdd
    (P := fun z => z ∈ Set.range (defect h))
    (by obtain ⟨c, hc⟩ := defect_bdd h; exact ⟨c, fun _ hz => hc hz⟩)
    ⟨_, Set.mem_range_self 0⟩
  refine ⟨D ⊔ 0, le_sup_right, le_antisymm (defect_le h _) ?_⟩
  exact (csSup_le (Set.range_nonempty (defect h)) (fun z hz => hb z hz)).trans
    (defect_mono h D (D ⊔ 0) le_sup_left)

/-- Riemann inequality, with no restriction on the sign or degree of the divisor. -/
theorem riemann_inequality (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    1 + weighted D - riemannConstant h ≤ (ell h D : ℤ) := by
  have hu := defect_le h D
  unfold defect at hu
  omega

/-- At degree at least the Riemann constant, every class has an effective representative. -/
theorem effective_translate (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (hd : riemannConstant h ≤ weighted D) :
    ∃ x : Fˣ, 0 ≤ D + principalDivisor h x := by
  apply (ell_pos_iff h D).mp
  have hi := riemann_inequality h D
  omega

/-- The degree of a maximizing divisor plus the Riemann constant is a uniform threshold. -/
theorem stable_dimension (A D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (ha : defect h A = riemannConstant h)
    (hd : weighted A + riemannConstant h ≤ weighted D) :
    (ell h D : ℤ) = 1 + weighted D - riemannConstant h := by
  obtain ⟨x, hx⟩ := effective_translate h (D - A) (by rw [map_sub]; omega)
  rw [sub_add_eq_add_sub] at hx
  have hb := defect_mono h A _ (sub_nonneg.mp hx)
  have he : defect h (D + principalDivisor h x) = defect h D := defect_translate h D x
  rw [he, ha] at hb
  have hu := defect_le h D
  unfold defect at hb hu
  omega

/-- In the stable range the vanishing conditions imposed by E have the full codimension. -/
theorem stable_conditions (A D E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (ha : defect h A = riemannConstant h) (he : 0 ≤ E)
    (hd : weighted A + riemannConstant h + weighted E ≤ weighted D) :
    (ell h D : ℤ) = (ell h (D - E) : ℤ) + weighted E := by
  have ht : weighted A + riemannConstant h ≤ weighted (D - E) := by
    rw [map_sub]
    omega
  have hdim := stable_dimension h A (D - E) ha ht
  have hmono := defect_mono h (D - E) D (sub_le_self D he)
  have hu := defect_le h D
  unfold defect at hmono hu
  rw [map_sub] at hdim hmono
  omega

/-- If the one-place decrease remains in the stable range, arbitrary residues can be prescribed. -/
theorem stable_evaluation (A D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (ha : defect h A = riemannConstant h) (v : GlobalFunctionFieldPlace k F)
    (hd : weighted A + riemannConstant h + v.degree ≤ weighted D) :
    Function.Surjective (evaluation h D v) := by
  apply (ell_sub_single_max_iff h D v).mp
  have he := stable_conditions h A D (Finsupp.single v 1) ha
    (Finsupp.single_nonneg.mpr zero_le_one)
    (by simpa only [weighted_single, mul_one] using hd)
  rw [weighted_single, mul_one] at he
  omega

end Liuxiv.FunctionFieldRiemannInequality
end
