import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.

private abbrev _OaiProj {T : Sort _} (_ : T) := T



-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
section
/-!
# Cartier frames

A `CartierFrame` consists of a p-basis in the coordinate ring and a nonzero
common denominator for its Cartier coefficients. For an increasing pair of
valuations, `CartierFrame.IsAdaptedPair` requires orthogonal expansion in
the upper valuation and equality on the denominator.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A p-basis in the ring, with a nonzero denominator clearing Cartier coefficients. -/
structure CartierFrame (A : Subalgebra k K) where
  coord : Fin (enatTrdeg k K).toNat → K
  denominator : K
  coord_mem : ∀ i, coord i ∈ A
  denominator_mem : denominator ∈ A
  denominator_ne_zero : denominator ≠ 0
  basis : IsPBasis (ringChar k) coord
  isDenominator : CartierFrame.IsDenominator A basis denominator

namespace CartierFrame

variable {A : Subalgebra k K} (F : CartierFrame A)
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Cartier expansion is orthogonal. -/
abbrev Orthogonal (g : LogValuation K Γ) : Prop := g.OrthogonalPMonomials (ringChar k) F.coord

/-- Orthogonality at `g` and agreement of `m` and `g` on the denominator. The condition
`m ≤ g` on `A` is treated separately. -/
structure IsAdaptedPair (m g : LogValuation K Γ) : Prop where
  orthogonal : F.Orthogonal g
  denominator_eq : m F.denominator = g F.denominator

theorem coord_ne_zero [Fact (1 < ringChar k)] (i) : F.coord i ≠ 0 := by
  classical
  intro h
  have hi := F.basis.coeff_self i
  rw [h, F.basis.coeff_zero] at hi
  have hf := congrFun hi (Pi.single i 1)
  rw [Pi.zero_apply, Pi.single_eq_same] at hf
  exact zero_ne_one hf

theorem sq_mul_coeff_mem [Fact (1 < ringChar k)] {f : K} (hf : F.denominator ^ 2 * f ∈ A) (i) :
    F.denominator ^ 2 * F.basis.coeff f i ∈ A :=
  F.isDenominator.sq_mul_coeff_mem F.denominator_mem hf i

theorem mul_mem_of_pow_mem [NeZero (ringChar k)] {f : K} (hf : f ^ ringChar k ∈ A) :
    F.denominator * f ∈ A :=
  F.isDenominator.mul_mem_of_pow_mem hf

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Adaptation
section
/-!
# Spanning sets adapted to Cartier valuations

For an orthogonal frame the Cartier recurrence expresses each filtered piece
of a finite-dimensional Cartier-stable space as the intersection of inverse
images of other pieces. The semilinear finiteness theorem bounds the set of
all such pieces, even as the valuation varies. Taking the union of their bases
gives one finite spanning set adapted to every such valuation.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

-- Adaptation via a general recurrence (g of x is a max of transformed values).
private lemma exists_spanning_set_of_semilinear
    {V : Submodule k K} [Module.Finite k V]
    {σ : k →+* k} (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    {ι : Type*} [Fintype ι] [Nonempty ι] (C : ι → V →ₛₗ[σ] V) :
    ∃ t : Set K, t.Finite ∧ (∀ x ∈ t, x ∈ V ∧ x ≠ 0) ∧
      ∀ f ∈ V, ∀ g : LogValuation K Γ, g.Trivial k →
        ∀ φ : ι → WithBot Γ → WithBot Γ, (∀ i, Monotone (φ i)) →
          (∀ x : V, g x = Finset.univ.sup (fun i ↦ φ i (g (C i x)))) →
          f ∈ Submodule.span k {x ∈ t | g x ≤ g f} := by
  obtain ⟨P, hfin, hpool⟩ := OAI.LinearAlgebra.Semilinear.exists_finite_cover_of_chains hs hf C
  -- Use a union of bases of the subspaces in the pool.
  have (w : Submodule k V) : Module.Free k w := Module.Free.of_divisionRing k w
  let b (w : Submodule k V) := Module.finBasis k w
  let j (w : Submodule k V) := V.subtype.comp w.subtype
  let t := ⋃ w ∈ P, Set.range (fun a ↦ j w (b w a))
  refine ⟨t, hfin.biUnion (fun _ _ ↦ Set.finite_range _), ?_, ?_⟩
  · intro x hx
    obtain ⟨w, -, a, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨(b w a).val.property, fun he ↦ (b w).ne_zero a (Subtype.ext (Subtype.ext he))⟩
  intro f hmem g hg φ hφ hrec
  have hle (x : V) (i : ι) : φ i (g (C i x)) ≤ g x :=
    (Finset.le_sup (f := fun i ↦ φ i (g (C i x))) (Finset.mem_univ i)).trans_eq (hrec x).symm
  have hbot (i) : φ i ⊥ = ⊥ := by
    simpa only [map_zero, Submodule.coe_zero, g.map_zero, le_bot_iff] using hle 0 i
  -- Each lower cut defines a filtered piece.
  let piece (s : {s : Set (WithBot Γ) // IsLowerSet s ∧ ⊥ ∈ s}) : Submodule k V := {
    carrier := {x : V | g x ∈ s.val}
    zero_mem' := by
      change g 0 ∈ s.val
      rw [g.map_zero]
      exact s.property.2
  , add_mem' := fun {x y} hx hy ↦ s.property.1 (g.map_add x y)
      (max_rec (fun _ ↦ hx) (fun _ ↦ hy))
    smul_mem' := fun a x hx ↦ s.property.1 (g.map_smul_le a x) hx }
  have sub : Set.range piece ⊆ P := by
    apply hpool
    · rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ -
      exact (s.property.1.total s'.property.1).imp
        (fun h _ hx ↦ h hx) (fun h _ hx ↦ h hx)
    · -- Pull the cut back along each transformation; these give the successor pieces.
      rintro _ ⟨s, rfl⟩
      let succ (i : ι) := piece ⟨φ i ⁻¹' s.val, s.property.1.preimage (hφ i),
        show φ i ⊥ ∈ s.val from (hbot i).symm ▸ s.property.2⟩
      refine ⟨fun i ↦ ⟨succ i, _, rfl⟩, fun x ↦ ?_⟩
      change g x ∈ s.val ↔ ∀ i, φ i (g (C i x)) ∈ s.val
      refine ⟨fun hx i ↦ s.property.1 (hle x i) hx, fun h ↦ ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty
        (fun i ↦ φ i (g (C i x)))
      rw [hrec, hi]
      exact h i
  -- Use the basis for the piece cut at g(f).
  let w := piece ⟨Set.Iic (g f), isLowerSet_Iic _, Set.mem_Iic.mpr bot_le⟩
  have hw : w ∈ P := sub ⟨_, rfl⟩
  have hspan : ⊤ ≤ (Submodule.span k {x ∈ t | g x ≤ g f}).comap (j w) := by
    rw [← (b w).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change j w (b w a) ∈ Submodule.span k _
    exact Submodule.subset_span ⟨Set.mem_iUnion₂.mpr ⟨w, hw, a, rfl⟩, (b w a).property⟩
  exact hspan (show (⟨⟨f, hmem⟩, le_refl (g f)⟩ : w) ∈ (⊤ : Submodule k w) from trivial)

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable {A : Subalgebra k K}

open Polynomial in
/-- For a frame and a finite-dimensional space stable under its Cartier operators,
one finite set spans every valuation sublevel space, simultaneously for all
valuations trivial on the base field for which the frame is orthogonal. -/
theorem exists_adapted_spanning_set (F : CartierFrame A) (V : Submodule k K) [Module.Finite k V]
    (h : ∀ f ∈ V, ∀ i, F.basis.coeff f i ∈ V) :
    ∃ t : Set K, t.Finite ∧ (∀ x ∈ t, x ∈ V ∧ x ≠ 0) ∧
      ∀ f ∈ V, ∀ g : LogValuation K Γ, g.Trivial k → F.Orthogonal g →
        f ∈ Submodule.span k {x ∈ t | g x ≤ g f} := by
  let p := ringChar k
  let σ : k →+* k := (frobeniusEquiv k p).symm
  have hs : Function.Surjective σ := (frobeniusEquiv k p).symm.surjective
  have hσ (a) : (σ a) ^ p = a := frobeniusEquiv_symm_pow_p k p a
  have hf : {a | σ a = a}.Finite := by
    have nz : (X : Polynomial k) ^ p - X ≠ 0 := by
      intro e
      have he := congrArg natDegree (sub_eq_zero.mp e)
      rw [natDegree_X_pow, natDegree_X] at he
      exact (Fact.out : (ringChar k).Prime).ne_one he
    apply (finite_setOfPred_isRoot nz).subset
    intro a ha
    have e := hσ a
    rw [show σ a = a from ha] at e
    change eval a (X ^ p - X) = 0
    rw [eval_sub, eval_pow, eval_X, e, sub_self]
  -- Cartier operators restrict to a σ-semilinear system on V.
  let C (i : Fin (enatTrdeg k K).toNat → Fin (ringChar k)) : V →ₛₗ[σ] V := {
    toFun := fun x ↦ ⟨F.basis.coeff x i, h _ x.property i⟩
    map_add' := fun x y ↦ Subtype.ext (congrFun (F.basis.coeff_add x y) i)
    map_smul' := fun a x ↦ Subtype.ext (by
      change F.basis.coeff (a • (x : K)) i = σ a • F.basis.coeff x i
      have e := F.basis.coeff_pow_mul (algebraMap k K (σ a)) x
      rw [← map_pow, hσ a] at e
      rw [Algebra.smul_def, Algebra.smul_def]
      exact congrFun e i) }
  obtain ⟨t, ht, htV, had⟩ := exists_spanning_set_of_semilinear Γ hs hf C
  refine ⟨t, ht, htV, fun f hmem g htr hg ↦ ?_⟩
  -- Orthogonality gives precisely a value recurrence of the required form.
  refine had f hmem g htr (fun i s ↦ (ringChar k) • s + g (pMonomial F.coord i))
    (fun _ _ _ hle ↦ add_le_add_left (nsmul_le_nsmul_right hle _) _) ?_
  intro x
  have e := hg.map_pSum_eq (F.basis.coeff x)
  simp only [F.basis.pSum_coeff, g.map_mul, g.map_pow] at e
  exact e

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Adaptation


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Filtration
section
/-!
# Filtrations lowered by Cartier operators

Given a p-basis and denominator `d`, we construct increasing finite-dimensional
subspaces of the fraction field. Level `n` contains every ring element
of degree at most `p^n`. Applying a Cartier operator lowers the level by one,
down to level zero where `d^3` clears all denominators.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

namespace IsDenominator

variable [PerfectField k] [hp : Fact (Nat.Prime (ringChar k))] [CharP K (ringChar k)]
variable {ι : Type*} [Finite ι] {x : ι → K} {hx : IsPBasis (ringChar k) x} {d : K}

/-- A cleared Cartier coefficient has degree at most `n / p + C` for input degree `n`. -/
theorem exists_degree_bound (hc : IsDenominator A hx d) (G : Generators A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃f⦄, f ∈ G.level n → ∀ i, d * hx.coeff f i ∈ G.level (n / ringChar k + C) := by
  refine G.exists_degree_bound_of_frobenius hp.out.pos (surjective_frobenius k (ringChar k))
    (fun i f => d * hx.coeff f i)
    (fun i y z => ?_) (fun i y z => ?_) (fun i y hy => hc hy i)
  · rw [hx.coeff_add, Pi.add_apply, mul_add]
  · rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Cartier operators preserve the square denominator and take degree
`n` to at most `n / p + C`. -/
theorem exists_sq_degree_bound (hc : IsDenominator A hx d) (G : Generators A) (hd : d ∈ A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃f⦄, d ^ 2 * f ∈ G.level n →
      ∀ i, d ^ 2 * hx.coeff f i ∈ G.level (n / ringChar k + C) := by
  by_cases h : d = 0
  · subst d
    refine ⟨0, fun {n f} _ i => ?_⟩
    simp
  have hd' : d ^ 2 ≠ 0 := pow_ne_zero 2 h
  obtain ⟨C, hC⟩ := G.exists_degree_bound_of_frobenius hp.out.pos (surjective_frobenius k (ringChar k))
    (fun i f => d ^ 2 * hx.coeff (f / d ^ 2) i)
    (fun i y z => by rw [add_div, hx.coeff_add, Pi.add_apply, mul_add])
    (fun i y z => by
      rw [mul_div_assoc, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm])
    (fun i y hy => hc.sq_mul_coeff_mem hd (by simpa only [mul_div_cancel₀ _ hd'] using hy) i)
  exact ⟨C, fun {n f} hf i => by simpa only [mul_div_cancel_left₀ _ hd'] using hC hf i⟩

/-- If the denominator is one, each Cartier operator eventually lowers degree. -/
theorem eventually_coeff_mem_level (hc : IsDenominator A hx 1) (G : Generators A) :
    ∃ D : ℕ, ∀ n ≥ D, ∀ ⦃f⦄, f ∈ G.level (n + 1) →
      ∀ i, hx.coeff f i ∈ G.level n := by
  obtain ⟨C, hC⟩ := hc.exists_degree_bound G
  refine ⟨2 * C + 1, fun n hn f hf i => G.level_mono (?_ : (n + 1) / ringChar k + C ≤ n) ?_⟩
  · have : (n + 1) / ringChar k ≤ (n + 1) / 2 := Nat.div_le_div_left hp.out.two_le (by decide)
    omega
  · simpa only [one_mul] using hC hf i

end IsDenominator

variable {ι : Type*} [Finite ι] {x : ι → K}

/-- Finite-dimensional spaces containing the degree filtration at powers of `p`. -/
structure Filtration (hx : IsPBasis (ringChar k) x) (d : K) (G : Generators A) where
  space : ℕ → Submodule k K
  finite (n : ℕ) : Module.Finite k (space n)
  mono : Monotone space
  covers (n : ℕ) : G.level (ringChar k ^ n) ≤ space n
  coeff_mem : ∀ {n : ℕ} {f}, f ∈ space (n + 1) → ∀ i, hx.coeff f i ∈ space n
  cube_mul_mem : ∀ {f}, f ∈ space 0 → d ^ 3 * f ∈ A

instance _oaiInst7 : _OaiProj (@Filtration.finite) := @Filtration.finite

variable [PerfectField k] [hp : Fact (ringChar k).Prime] [CharP K (ringChar k)]

/-- The initial space can include any finite set whose denominators divide `d^2`. -/
theorem IsDenominator.exists_filtration {hx : IsPBasis (ringChar k) x} {d : K}
    (hc : IsDenominator A hx d) (hd : d ∈ A) (hne : d ≠ 0) (G : Generators A)
    {s : Set K} (hs : s.Finite) (hm : ∀ f ∈ s, d ^ 2 * f ∈ A) :
    ∃ S : Filtration hx d G, s ⊆ S.space 0 := by
  obtain ⟨C, hC⟩ := hc.exists_sq_degree_bound G hd
  obtain ⟨D, hD⟩ := G.exists_level (pow_mem hd 2)
  obtain ⟨E, hE⟩ := G.exists_level_subset (hs.image (d ^ 2 * ·))
    (Set.image_subset_iff.mpr fun _ hf => hm _ hf)
  let B := 2 * C + D + E
  let T := LinearMap.mulLeft k (d ^ 2)
  refine ⟨{
    space := fun n => Submodule.comap T (G.level (B + ringChar k ^ n))
    finite := ?_
    mono := ?_
    covers := ?_
    coeff_mem := ?_
    cube_mul_mem := ?_
  }, ?_⟩
  · intro n
    apply Module.Finite.of_injective (T.restrict (q := G.level _) fun _ hf => hf)
    intro f g h
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hne) (congrArg Subtype.val h))
  · intro i j hij
    exact Submodule.comap_mono (G.level_mono (Nat.add_le_add_left
      (Nat.pow_le_pow_right hp.out.pos hij) _))
  · intro n f hf
    exact G.mem_level_mono (by omega) (G.mul_mem_level hD hf)
  · intro n f hf i
    have h : (B + ringChar k ^ (n + 1)) / ringChar k + C ≤ B + ringChar k ^ n := by
      rw [pow_succ, Nat.add_mul_div_right _ _ hp.out.pos]
      have : B / ringChar k ≤ B / 2 := Nat.div_le_div_left hp.out.two_le (by decide)
      omega
    exact G.mem_level_mono h (hC hf i)
  · intro f hf
    rw [Submodule.mem_comap] at hf
    rw [pow_succ', mul_assoc]
    exact mul_mem hd (G.level_le (B + ringChar k ^ 0) hf)
  · intro f hf
    exact G.mem_level_mono (show E ≤ B + ringChar k ^ 0 by omega) (hE (Set.mem_image_of_mem _ hf))

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Filtration


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Expansion
section
/-!
# Monomial expansion

For a frame (`x`, `d`), all elements of A have expansions into monomials in
finitely many variables with denominators powers of d, without top cancellation
for any valuation trivial on the base field and orthogonal on the frame. The monomials have a
special form and the exponents are linearly bounded in the degree of the input.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

-- Monomials `z^q * x^e` with digits less than q. We will take z with denominator d³.
private noncomputable def monomials (F : CartierFrame A) (s : Set K) (q : ℕ) : Set K :=
  Set.image2 (fun z e ↦ z ^ q * pMonomial F.coord e) s
    (Set.univ : Set (Fin (enatTrdeg k K).toNat → Fin q))

variable {F : CartierFrame A} {s : Set K}

private lemma mem_monomials {q : ℕ} {z} (hz : z ∈ s) (e) :
    z ^ q * pMonomial (p := q) F.coord e ∈ monomials F s q :=
  ⟨z, hz, e, Set.mem_univ _, rfl⟩

-- Stitching digits: substitution back into a Cartier expansion.
private lemma mul_mem_monomials {p q : ℕ} {m} (hm : m ∈ monomials F s q) (i) :
    m ^ p * pMonomial (p := p) F.coord i ∈ monomials F s (q * p) := by
  obtain ⟨z, hz, e, -, rfl⟩ := hm
  rw [mul_pow, ← pow_mul, mul_assoc, ← pMonomial_pDigitEquiv]
  exact mem_monomials hz _

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]

private lemma mem_span_of_coeff {q : ℕ} {g : LogValuation K Γ} (hg : F.Orthogonal g) {f : K}
    (h : ∀ i, F.basis.coeff f i ∈
      Submodule.span k {m ∈ monomials F s q | g m ≤ g (F.basis.coeff f i)}) :
    f ∈ Submodule.span k {m ∈ monomials F s (q * (ringChar k)) | g m ≤ g f} := by
  -- It suffices to express each term of the Cartier expansion.
  let V := Submodule.span k {m ∈ monomials F s (q * (ringChar k)) | g m ≤ g f}
  change f ∈ V
  rw [← F.basis.pSum_coeff f, pSum_eq]
  refine V.sum_mem fun i _ ↦ ?_
  refine Submodule.span_induction (p := fun c _ ↦ c ^ (ringChar k) * pMonomial F.coord i ∈ V)
    ?_ ?_ ?_ ?_ (h i)
  · rintro m ⟨hm, hle⟩
    refine Submodule.subset_span ⟨mul_mem_monomials hm i, ?_⟩
    apply le_trans _ (hg.coeff F.basis f i)
    simp only [g.map_mul, g.map_pow]
    exact add_le_add_left (nsmul_le_nsmul_right hle _) _
  · rw [zero_pow (NeZero.ne (ringChar k)), zero_mul]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [add_pow_char, add_mul]
    exact Submodule.add_mem _ ha hb
  · intro a b _ hb
    rw [smul_pow, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hb

variable [PerfectField k]
variable (Γ)

/-- There are fixed finite data such that every element of A admits a monomial
expansion adapted to any valuation trivial on the base field and orthogonal on the
frame. Each term has value at most that of the element.

More precisely, the monomials are of the form
`(y/d³)^q * ∏ i, x i ^ e i` with `y` from a fixed finite set of nonzero ring elements;
the digits `e i` are less than `q`, a multiple of the characteristic
(in fact the proof takes `q` a power, fixed per degree bound).

At each fixed degree bound we provide a finite set of monomials working uniformly:
given the element and valuation we can expand using the subset of the monomials
having sufficiently low value.
-/
theorem exists_monomial_expansion (F : CartierFrame A) (G : Generators A) :
    ∃ s : Set K, s.Finite ∧ (∀ y ∈ s, y ∈ A ∧ y ≠ 0) ∧
    ∀ n : ℕ, ∃ t : Set K, t.Finite ∧
      (∀ m ∈ t, ∃ y ∈ s, ∃ (q : ℕ) (e : Fin (enatTrdeg k K).toNat → ℕ),
        (ringChar k) ∣ q ∧ q ≤ (ringChar k) * (n + 1) ∧ (∀ i, e i < q) ∧
        m = (y / F.denominator ^ 3) ^ q * ∏ i, F.coord i ^ e i) ∧
      ∀ f ∈ G.level n, ∀ g : LogValuation K Γ, g.Trivial k → F.Orthogonal g →
        f ∈ Submodule.span k {m ∈ t | g m ≤ g f} := by
  obtain ⟨S, -⟩ := F.isDenominator.exists_filtration
    F.denominator_mem F.denominator_ne_zero G Set.finite_empty (by simp)
  -- Adapt level zero simultaneously to all orthogonal valuations.
  obtain ⟨s, sfin, sV, had⟩ := F.exists_adapted_spanning_set Γ (S.space 0)
    (fun _ hf ↦ S.coeff_mem (S.mono (Nat.zero_le _) hf))
  -- Expand along the Cartier tree until reaching level zero.
  have reach (g : LogValuation K Γ) (htr : g.Trivial k) (hg : F.Orthogonal g) (l : ℕ) :
      ∀ f ∈ S.space l, f ∈ Submodule.span k {m ∈ monomials F s ((ringChar k) ^ l) | g m ≤ g f} := by
    induction l with
    | zero =>
      intro f hf
      rw [pow_zero]
      refine Submodule.span_mono ?_ (had f hf g htr hg)
      rintro z ⟨hz, hle⟩
      refine ⟨?_, hle⟩
      simpa only [pMonomial_zero, pow_one, mul_one] using mem_monomials (F := F) (q := 1) hz 0
    | succ l ih =>
      intro f hf
      rw [pow_succ]
      exact mem_span_of_coeff hg fun i ↦ ih _ (S.coeff_mem hf i)
  -- Clear the denominators at level zero.
  have hd := pow_ne_zero 3 F.denominator_ne_zero
  refine ⟨(F.denominator ^ 3 * ·) '' s, sfin.image _, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hV, hne⟩ := sV z hz
    exact ⟨S.cube_mul_mem hV, mul_ne_zero hd hne⟩
  intro n
  -- Choose depth by degree.
  let l := Nat.log (ringChar k) (n + 1) + 1
  have lo : n ≤ (ringChar k) ^ l :=
    (Nat.le_succ n).trans (Nat.lt_pow_succ_log_self Fact.out _).le
  have hi : (ringChar k) ^ l ≤ (ringChar k) * (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left (ringChar k) (Nat.pow_log_le_self (ringChar k) (Nat.succ_ne_zero n))
  refine ⟨monomials F s ((ringChar k) ^ l), sfin.image2 _ Set.finite_univ, ?_, ?_⟩
  · rintro _ ⟨z, hz, e, -, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, (ringChar k) ^ l, fun i ↦ (e i).val,
      dvd_pow_self _ (Nat.succ_ne_zero _), hi, fun i ↦ (e i).isLt, ?_⟩
    simp only [mul_div_cancel_left₀ z hd, pMonomial_eq]
  · exact fun f hf g htr hg ↦ reach g htr hg l f (S.covers l (G.level_mono lo hf))

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Expansion


-- >>> OAI.RingTheory.LogValuation.Differential
section
/-!
# Logarithmic valuations of determinants and part derivatives

Entrywise bounds by sums of row and column weights give a determinant bound.
For an orthogonal p-basis, the Euler derivative in any coordinate does not
increase the logarithmic value.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

noncomputable section

namespace OAI.RingTheory.LogValuation

open Finset

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

section
variable {R : Type*} [CommRing R] (v : LogValuation R Γ)

lemma natCast_nonpos (n : ℕ) : v n ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih v.map_one.le

lemma intCast_nonpos (n : ℤ) : v n ≤ 0 := by
  cases n with
  | ofNat n => simpa using natCast_nonpos v n
  | negSucc n =>
    change v (↑(-(↑(n + 1) : ℤ))) ≤ 0
    rw [Int.cast_neg, Int.cast_natCast, v.map_neg]
    exact natCast_nonpos v (n + 1)

/-- Determinant bound for additive row and column weights. -/
lemma det_le {M : Matrix ι ι R} {r c : ι → Γ}
    (h : ∀ i j, v (M i j) ≤ ↑(r i + c j)) :
    v M.det ≤ ↑((∑ i, r i) + (∑ j, c j)) := by
  rw [Matrix.det_apply']
  apply v.map_sum_le
  intro σ _
  rw [v.map_mul, v.map_prod, ← Equiv.sum_comp σ r, ← sum_add_distrib, WithBot.coe_sum]
  exact (add_le_of_nonpos_left (intCast_nonpos v _)).trans (sum_le_sum fun _ _ ↦ h _ _)
end

variable {v : LogValuation K Γ}

omit [DecidableEq ι] in
/-- Multiplying the part derivative by its coordinate does not increase the value. -/
lemma OrthogonalPMonomials.partialDerivative_le (h : v.OrthogonalPMonomials p x)
    (hx : IsPBasis p x) (i) (f) :
    v (hx.partialDerivative i f) + v (x i) ≤ v f := by
  classical
  rw [add_comm, ← v.map_mul]
  conv_lhs => rw [← hx.pSum_coeff f, pSum_eq, map_sum, mul_sum]
  apply v.map_sum_le
  intro e _
  rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero, RingHom.id_apply, mul_left_comm,
    euler_pMonomial _ _ _ (hx.partialDerivative_x i), mul_left_comm, v.map_mul]
  exact (add_le_of_nonpos_left (natCast_nonpos v _)).trans (h.coeff hx f e)

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Differential


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Jacobian
section
/-!
# Cartier coefficients and Jacobian determinants

Bounds on part derivatives give denominators and valuation bounds for
Cartier coefficients. Each derivative lowers the total degree of the
p-monomials in the expansion, so at most `card ι * (p - 1)` derivatives
suffice to recover a coefficient.

The change in logarithmic volume of a p-basis is additive under composition
by the Jacobian chain rule. A bound on the possible increase in volume
controls the loss of orthogonality of its Cartier expansion. In particular,
a p-basis maximizes logarithmic volume exactly when it is orthogonal.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

open Finset Function

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  {k : Type*} [Field k] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x y z : ι → K}

/-! ## Jacobian determinant with arbitrary reference derivations -/

variable {D : ι → AbsoluteDerivation (RingHom.id K)}

/-- The `i`th row consists of derivatives of `x i`. -/
def jacobianDet (D : ι → AbsoluteDerivation (RingHom.id K)) (x : ι → K) : K :=
  (Matrix.of fun i j ↦ D j (x i)).det

lemma jacobianDet_chain (hx : IsPBasis p x) (y) :
    jacobianDet D y = (hx.jacobian y).det * jacobianDet D x := by
  rw [jacobianDet, jacobianDet, ← Matrix.det_mul]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ hx.absoluteDerivation_eq_sum (D j) (y i))

lemma isPBasis_of_jacobianDet_ne_zero (hx : IsPBasis p x) (h : jacobianDet D y ≠ 0) : IsPBasis p y := by
  rw [jacobianDet_chain hx] at h
  exact (hx.isPBasis_iff _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h).1)

lemma jacobianDet_mem (my : ∀ i, y i ∈ A) (mD : ∀ i ⦃f⦄, f ∈ A → D i f ∈ A) :
    jacobianDet D y ∈ A := by
  rw [jacobianDet, Matrix.det_apply']
  exact sum_mem fun _ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun _ _ ↦ mD _ (my _))

lemma jacobianDet_partialDerivative (hx : IsPBasis p x) (y) :
    jacobianDet hx.partialDerivative y = (hx.jacobian y).det := rfl

lemma det_jacobian_ne_zero (hx : IsPBasis p x) (hy : IsPBasis p y) :
    (hx.jacobian y).det ≠ 0 :=
  ((hx.isPBasis_iff _).mp hy).ne_zero

omit [DecidableEq ι] in
private lemma basis_ne_zero (hx : IsPBasis p x) (i : ι) : x i ≠ 0 := by
  intro h
  simpa [h] using hx.partialDerivative_self i

/-! ## Degree induction -/

private def HasDegreeBound (hx : IsPBasis p x) (f : K) (n : ℕ) : Prop :=
  ∀ e, hx.coeff f e ≠ 0 → ∑ i, (e i).val ≤ n

variable {hx : IsPBasis p x} {f : K} {n : ℕ}

omit [DecidableEq ι] [Fact p.Prime] [CharP K p] in
private lemma max_degree_bound (hx : IsPBasis p x) (f : K) :
    HasDegreeBound hx f (Fintype.card ι * (p - 1)) := by
  intro e _
  rw [← card_univ]
  exact sum_le_card_nsmul _ _ (p - 1) (fun i _ ↦ Nat.le_sub_one_of_lt (e i).isLt)

omit [DecidableEq ι] [Fact p.Prime] [CharP K p] in
private lemma degreeBound_pow_mul (hf : HasDegreeBound hx f n) (a : K) :
    HasDegreeBound hx (a ^ p * f) n := by
  intro e he
  rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul] at he
  exact hf e (mul_ne_zero_iff.mp he).2

private lemma degreeBound_partialDerivative (hf : HasDegreeBound hx f (n + 1)) (i : ι) :
    HasDegreeBound hx (hx.partialDerivative i f) n := by
  intro e he
  rw [hx.coeff_partialDerivative] at he
  obtain ⟨hi, he⟩ := mul_ne_zero_iff.mp he
  apply Nat.le_of_lt_succ
  refine lt_of_lt_of_le ?_ (hf _ he)
  have : e i + 1 ≠ 0 := by rintro h; simp [h] at hi
  have hi' : (e i).val < ((e + Pi.single i 1 : ι → Fin p) i).val := by
    rw [Pi.add_apply, Pi.single_eq_same]
    have hn := Fin.val_ne_zero_iff.mpr this
    have hm := Fin.val_sub_one_of_ne_zero this
    rw [add_sub_cancel_right] at hm
    exact hm.trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide))
  refine sum_lt_sum ?_ ⟨i, mem_univ _, hi'⟩
  intro j _
  obtain rfl | h := eq_or_ne j i
  · exact hi'.le
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma coeff_step (hf : HasDegreeBound hx f n) {e : ι → Fin p}
    (he : e ≠ 0) (hc : hx.coeff f e ≠ 0) :
    ∃ m i e', ∃ (u : ℤ),
      n = m + 1 ∧ HasDegreeBound hx (hx.partialDerivative i f) m ∧
      hx.coeff f e = u * hx.coeff (hx.partialDerivative i f) e' ∧
      pMonomial x e = x i * pMonomial x e' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hn : 0 < n := lt_of_lt_of_le
    (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ _, Nat.pos_of_ne_zero
      (Fin.val_ne_zero_iff.mpr hi)⟩) (hf _ hc)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u, hu⟩ := exists_int_mul_fin_eq_one K hi
  refine ⟨m, i, e - Pi.single i 1, u, rfl, degreeBound_partialDerivative hf i, ?_, ?_⟩
  · rw [hx.coeff_partialDerivative, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel, sub_add_cancel,
      ← mul_assoc, hu, one_mul]
  · calc
      _ = ((u : K) * (e i).val) * pMonomial x e := by rw [hu, one_mul]
      _ = x i * pMonomial x (e - Pi.single i 1) := by
        rw [mul_assoc, ← euler_pMonomial _ _ _ (hx.partialDerivative_x i),
          hx.partialDerivative_pMonomial,
          mul_left_comm (x i), ← mul_assoc, hu, one_mul]

omit [CharP K p] in
private lemma coeff_const (hx : IsPBasis p x) (f) :
    hx.coeff f 0 ^ p =
      f - ∑ e ∈ univ.erase 0, hx.coeff f e ^ p * pMonomial x e := by
  have h := hx.pSum_coeff f
  rw [pSum_eq, ← add_sum_erase _ _ (mem_univ 0), pMonomial_zero, mul_one] at h
  exact eq_sub_iff_add_eq.mpr h

/-! ## Algebraic estimate -/

variable {c d : K}

omit [Fact p.Prime] [CharP K p] [DecidableEq ι] in
private lemma pMonomial_mem (mx : ∀ i, x i ∈ A) (e : ι → Fin p) : pMonomial x e ∈ A := by
  rw [pMonomial_eq]
  exact prod_mem fun _ _ ↦ pow_mem (mx _) _

omit [DecidableEq ι] in
/-- The p-th power of a Cartier denominator clears all part derivatives. -/
lemma IsDenominator.pow_mul_partialDerivative_mem (h : IsDenominator A hx d)
    (mx : ∀ i, x i ∈ A) (i) {f : K} (mf : f ∈ A) : d ^ p * hx.partialDerivative i f ∈ A := by
  classical
  rw [← hx.pSum_coeff f, pSum_eq, map_sum, mul_sum]
  apply sum_mem
  intro e _
  rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero, RingHom.id_apply, ← mul_assoc, ← mul_pow,
    hx.partialDerivative_pMonomial]
  exact mul_mem (pow_mem (h mf _) _) (mul_mem (natCast_mem _ _) (pMonomial_mem mx _))

omit [DecidableEq ι] in
private lemma coeff_pow_mem (mx : ∀ i, x i ∈ A) (md : d ∈ A)
    (mp : ∀ i ⦃g⦄, g ∈ A → d ^ p * hx.partialDerivative i g ∈ A)
    (hf : HasDegreeBound hx f n) (mf : f ∈ A) (e : ι → Fin p) :
    (d ^ n * hx.coeff f e) ^ p ∈ A := by
  classical
  induction n using Nat.strong_induction_on generalizing f e with
  | _ n ih =>
    have H (e) (he : e ≠ 0) : (d ^ n * hx.coeff f e) ^ p ∈ A := by
      by_cases hc : hx.coeff f e = 0
      · rw [hc, mul_zero]
        exact pow_mem (zero_mem _) _
      obtain ⟨m, i, e', u, rfl, hm, eq, -⟩ := coeff_step hf he hc
      have h := ih m (Nat.lt_succ_self _) (degreeBound_pow_mul hm d) (mp i mf) e'
      rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul] at h
      rw [eq, mul_left_comm, pow_succ, mul_assoc (d ^ m), mul_pow]
      exact mul_mem (pow_mem (intCast_mem _ _) _) h
    by_cases he : e = 0
    · rw [he, mul_pow, coeff_const, mul_sub, mul_sum]
      refine sub_mem (mul_mem (pow_mem (pow_mem md _) _) mf) (sum_mem ?_)
      intro e he
      rw [← mul_assoc, ← mul_pow]
      exact mul_mem (H _ (mem_erase.mp he).1) (pMonomial_mem mx _)
    · exact H e he

omit [DecidableEq ι] in
lemma isDenominator_of_partialDerivative (mx : ∀ i, x i ∈ A) (md : d ∈ A)
    (mp : ∀ i ⦃f⦄, f ∈ A → d ^ p * hx.partialDerivative i f ∈ A)
    (cond : ∀ ⦃f⦄, f ^ p ∈ A → c * f ∈ A) :
    IsDenominator A hx (c * d ^ (Fintype.card ι * (p - 1))) := by
  intro f mf e
  rw [mul_assoc]
  exact cond (coeff_pow_mem mx md mp (max_degree_bound hx f) mf e)

/-- Clearing via a Jacobian determinant of derivations preserving the subalgebra,
and a conductor for purely inseparable roots in the field. -/
lemma isDenominator_of_jacobianDet (hx : IsPBasis p x) (mx : ∀ i, x i ∈ A)
    (mD : ∀ i ⦃f⦄, f ∈ A → D i f ∈ A)
    (cond : ∀ ⦃f⦄, f ^ p ∈ A → c * f ∈ A) :
    IsDenominator A hx (c * jacobianDet D x ^ (Fintype.card ι * (p - 1))) := by
  have mJ := jacobianDet_mem mx mD
  refine isDenominator_of_partialDerivative mx mJ ?_ cond
  intro i f mf
  have m : ∀ j, update x i f j ∈ A := by
    intro j
    obtain rfl | h := eq_or_ne j i
    · rw [update_self]; exact mf
    · rw [update_of_ne h]; exact mx _
  have h := jacobianDet_mem m mD
  rw [jacobianDet_chain hx, hx.det_jacobian_update, mul_comm] at h
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  have e : jacobianDet D x ^ (p - 1) * jacobianDet D x = jacobianDet D x ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [← e, mul_assoc]
  exact mul_mem (pow_mem mJ _) h

/-- When changing from a p-basis that needs no denominators, a power of the
Jacobian determinant clears. -/
lemma IsDenominator.exists_pow_det_jacobian (h : IsDenominator A hx 1) (mx : ∀ i, x i ∈ A)
    (hy : IsPBasis p y) (my : ∀ i, y i ∈ A) :
    (hx.jacobian y).det ∈ A ∧ ∃ N : ℕ, IsDenominator A hy ((hx.jacobian y).det ^ N) := by
  have mD : ∀ i ⦃f⦄, f ∈ A → hx.partialDerivative i f ∈ A := by
    intro i f mf
    simpa only [one_pow, one_mul] using h.pow_mul_partialDerivative_mem mx i mf
  rw [← jacobianDet_partialDerivative]
  refine ⟨jacobianDet_mem my mD, Fintype.card ι * (p - 1), ?_⟩
  simpa only [one_mul] using isDenominator_of_jacobianDet hy my mD (fun _ ↦ h.mul_mem_of_pow_mem)

/-! ## Logarithmic volume under a change of basis -/

/-- Logarithmic volume of `y` relative to `x`. Use only with p-bases `y`. -/
def logVolumeChange (v : LogValuation K Γ) (hx : IsPBasis p x) (y : ι → K) : Γ :=
  v.value (hx.jacobian y).det + (∑ i, v.value (x i)) - ∑ i, v.value (y i)

lemma logVolumeChange_self (v : LogValuation K Γ) (hx : IsPBasis p x) :
    logVolumeChange v hx x = 0 := by
  rw [logVolumeChange, hx.jacobian_self, Matrix.det_one, v.value_one, zero_add, sub_self]

lemma logVolumeChange_add (v : LogValuation K Γ) (hx : IsPBasis p x) (hy : IsPBasis p y)
    (hz : IsPBasis p z) :
    logVolumeChange v hx y + logVolumeChange v hy z = logVolumeChange v hx z := by
  unfold logVolumeChange
  rw [hy.jacobian_chain hx z, Matrix.det_mul,
    v.value_mul (det_jacobian_ne_zero hy hz) (det_jacobian_ne_zero hx hy)]
  abel

/-- The logarithmic volume cannot increase by more than `b` on changing
from `x` to any other p-basis. -/
def LogVolumeBound (v : LogValuation K Γ) (hx : IsPBasis p x) (b : Γ) : Prop :=
  ∀ ⦃y⦄, IsPBasis p y → logVolumeChange v hx y ≤ b

variable {v : LogValuation K Γ} {hy : IsPBasis p y} {b b' : Γ}

lemma LogVolumeBound.nonneg (h : LogVolumeBound v hx b) : 0 ≤ b := by
  simpa only [logVolumeChange_self] using h hx

lemma LogVolumeBound.mono (h : LogVolumeBound v hx b) (hb : b ≤ b') : LogVolumeBound v hx b' :=
  fun _ hy ↦ (h hy).trans hb

lemma LogVolumeBound.of_basis_change (h : LogVolumeBound v hy b) (hx : IsPBasis p x) :
    LogVolumeBound v hx (logVolumeChange v hx y + b) := by
  intro z hz
  rw [← logVolumeChange_add v hx hy hz]
  exact add_le_add_right (h hz) _

lemma jacobianDet_le {w c : ι → Γ} (wx : ∀ i, v (x i) ≤ ↑(w i))
    (bound : ∀ i f, v (D i f) + ↑(c i) ≤ v f) :
    v (jacobianDet D x) ≤ ↑((∑ i, w i) - ∑ i, c i) := by
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  apply v.det_le
  intro i j
  apply (WithBot.add_le_add_iff_right (z := c j) WithBot.coe_ne_bot).mp
  rw [← WithBot.coe_add, add_assoc, neg_add_cancel, add_zero]
  exact (bound _ _).trans (wx i)

/-- A lower bound on the determinant limits the possible increase in volume. -/
lemma logVolumeBound_of_jacobianDet (hx : IsPBasis p x)
    {w c : ι → Γ} (wx : ∀ i, v (x i) ≤ ↑(w i))
    (bound : ∀ i f, v (D i f) + ↑(c i) ≤ v f)
    (hit : ↑((∑ i, w i) - (∑ i, c i) - b) ≤ v (jacobianDet D x)) :
    LogVolumeBound v hx b := by
  intro y hy
  have hx' : (∑ i, v.value (x i)) ≤ ∑ i, w i := by
    refine sum_le_sum fun i _ ↦ WithBot.coe_le_coe.mp ?_
    rw [← v.eq_value (basis_ne_zero hx i)]
    exact wx _
  have hy' := jacobianDet_le (fun i ↦ v.le_value (y i)) bound
  rw [jacobianDet_chain hx, v.map_mul, v.eq_value (det_jacobian_ne_zero hx hy)] at hy'
  have h := (add_le_add_right hit _).trans hy'
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold logVolumeChange
  grind only

lemma LogVolumeBound.partialDerivative_le (h : LogVolumeBound v hx b) (i) (f) :
    v (hx.partialDerivative i f) + v (x i) ≤ v f + ↑b := by
  by_cases hd : hx.partialDerivative i f = 0
  · simp [hd]
  have hf : f ≠ 0 := by rintro rfl; exact hd (map_zero _)
  rw [v.eq_value hd, v.eq_value (basis_ne_zero hx i), v.eq_value hf,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  have hu := h ((hx.isPBasis_update_iff i f).mpr (isUnit_iff_ne_zero.mpr hd))
  have he : (∑ j ∈ univ.erase i, v.value (update x i f j)) =
      ∑ j ∈ univ.erase i, v.value (x j) := by
    exact sum_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
  rw [logVolumeChange, hx.det_jacobian_update, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i), he, update_self] at hu
  grind only

/-! ## Valuative estimate -/

private lemma term_le_of_degree_bound (h : LogVolumeBound v hx b) (hf : HasDegreeBound hx f n) (e) :
    v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑(n • b) := by
  induction n using Nat.strong_induction_on generalizing f e with
  | _ n ih =>
    have H (e) (he : e ≠ 0) : v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑(n • b) := by
      by_cases hc : hx.coeff f e = 0
      · simp [hc, NeZero.ne]
      obtain ⟨m, i, e', u, rfl, hm, eq, eq'⟩ := coeff_step hf he hc
      -- Estimate the lower-digit term by induction.
      rw [eq, eq', mul_pow, mul_assoc, v.map_mul, v.map_pow]
      apply (add_le_of_nonpos_left (nsmul_nonpos (v.intCast_nonpos _) _)).trans
      rw [mul_comm (x i), ← mul_assoc, v.map_mul]
      apply (add_le_add_left (ih m (Nat.lt_succ_self _) hm e') _).trans
      rw [add_right_comm, succ_nsmul', WithBot.coe_add, ← add_assoc]
      exact add_le_add_left (h.partialDerivative_le i f) _
    by_cases he : e = 0
    · rw [he, pMonomial_zero, mul_one, coeff_const]
      apply v.map_sub_le
      · exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (nsmul_nonneg h.nonneg _))
      · exact v.map_sum_le fun e he ↦ H _ (mem_erase.mp he).1
    · exact H _ he

/-- Bound each Cartier term using the largest possible total degree of a p-monomial. -/
lemma LogVolumeBound.cartierTerm_le (h : LogVolumeBound v hx b) (f) (e) :
    v (hx.coeff f e ^ p * pMonomial x e) ≤
      v f + ↑((Fintype.card ι * (p - 1)) • b) :=
  term_le_of_degree_bound h (max_degree_bound hx f) e

/-- A p-basis maximizes logarithmic volume iff it is orthogonal. -/
lemma logVolumeBound_zero_iff (hx : IsPBasis p x) :
    LogVolumeBound v hx 0 ↔ v.OrthogonalPMonomials p x := by
  constructor
  · intro h
    apply LogValuation.OrthogonalPMonomials.of_coeff hx
    intro f e
    simpa only [smul_zero, WithBot.coe_zero, add_zero] using h.cartierTerm_le f e
  · intro h
    refine logVolumeBound_of_jacobianDet hx (D := hx.partialDerivative)
      (c := fun i ↦ v.value (x i)) (fun i ↦ v.le_value (x i)) ?_ ?_
    · intro i f
      rw [← v.eq_value (basis_ne_zero hx i)]
      exact h.partialDerivative_le hx i f
    · simp [jacobianDet_partialDerivative, hx.jacobian_self]

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Jacobian


-- >>> OAI.RingTheory.LogValuation.GradedPRank
section
/-!
# Graded p-rank and orthogonality

For a p-independent tuple, orthogonality of its p-monomials is equivalent
to p-independence of its principal symbols. The proof projects to each
homogeneous degree and compares initial forms of the terms in a p-expansion.

The p-rank of the fraction field of the associated graded ring is the
supremum of the sizes of such tuples, even if their entries must lie in a
prescribed subring with the given fraction field. It is at most the p-rank
of the original field.
-/

section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

/-! ## Independence of principal symbols -/

section

variable {A Γ : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ι : Type*} [Finite ι]
variable {p : ℕ} [NeZero p]
variable {v : LogValuation A Γ} {x : ι → A}

/-- Projecting a symbol amounts to taking an initial form. -/
private theorem proj_principalSymbol_aux (v : LogValuation A Γ) (d : Γ) (a : A) :
    v.grading.proj d (v.principalSymbol a) = v.initialForm d a := by
  rcases eq_or_ne (v.value a) d with rfl | h
  · rw [(v.hasDegree_principalSymbol a).proj_eq, v.initialForm_value]
  rw [(v.hasDegree_principalSymbol a).proj_eq_zero h]
  exact (v.initialForm_eq_zero.mpr (fun he => h (v.value_eq he))).symm

/-- Initial form of p-monomial term as a symbol p-monomial term. -/
private theorem initialForm_term (v : LogValuation A Γ) (d : Γ) (x : ι → A) (a : A) (e : ι → Fin p) :
    ∃ b : v.AssociatedGraded, b ^ p * pMonomial (fun i => v.principalSymbol (x i)) e =
      v.initialForm d (a ^ p * pMonomial x e) := by
  rcases eq_or_ne (v (a ^ p * pMonomial x e)) (d : WithBot Γ) with h | h
  · exact ⟨v.principalSymbol a, by rw [v.initialForm_eq_principalSymbol h, map_mul, map_pow, map_pMonomial]⟩
  · exact ⟨0, by rw [v.initialForm_eq_zero.mpr h, zero_pow (NeZero.ne p), zero_mul]⟩

/-- Initial form of a p-sum, given a bound on all terms. -/
private theorem initialForm_pSum {d : Γ} (c : (ι → Fin p) → A)
    (hc : ∀ e, v (c e ^ p * pMonomial x e) ≤ d) :
    ∃ b, pSum p (fun i => v.principalSymbol (x i)) b = v.initialForm d (pSum p x c) ∧
      ∀ e, b e ^ p * pMonomial (fun i => v.principalSymbol (x i)) e =
        v.initialForm d (c e ^ p * pMonomial x e) := by
  choose b hb using fun e => v.initialForm_term d x (c e) e
  let := Fintype.ofFinite (ι → Fin p)
  refine ⟨b, ?_, hb⟩
  rw [pSum_eq, pSum_eq, v.initialForm_sum (fun e _ => hc e)]
  exact Finset.sum_congr rfl (fun e _ => hb e)

/-- If the symbols are p-independent, there cannot be cancellation among the leading terms. -/
theorem orthogonalPMonomials_of_principalSymbol
    (h : IsPIndependent p (fun i => v.principalSymbol (x i))) :
    v.OrthogonalPMonomials p x := by
  intro c i
  by_contra! hi
  let := Fintype.ofFinite (ι → Fin p)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ
    (fun e => v (c e ^ p * pMonomial x e)) ⟨i, Finset.mem_univ i⟩
  have hlt := hi.trans_le (he i (Finset.mem_univ _))
  have hd := v.eq_value_of_ne_bot (bot_lt_of_lt hlt).ne'
  obtain ⟨b, hb, hb'⟩ := initialForm_pSum c (fun j => (he j (Finset.mem_univ _)).trans_eq hd)
  have hb0 : b = 0 := h (by rw [hb, pSum_zero, v.initialForm_eq_zero_of_lt (hlt.trans_eq hd)])
  refine v.initialForm_ne_zero.mpr hd ?_
  rw [← hb', hb0, Pi.zero_apply, zero_pow (NeZero.ne p), zero_mul]

variable [IsFrobeniusExponent v.AssociatedGraded p]

theorem OrthogonalPMonomials.spanning_principalSymbol
    (h : v.OrthogonalPMonomials p x) (hx : IsPSpanning p x) :
    IsPSpanning p (fun i => v.principalSymbol (x i)) := by
  intro z
  induction z using v.graded_induction with
  | initialForm d a ha =>
    obtain ⟨c, rfl⟩ := hx a
    obtain ⟨b, hb, _⟩ := initialForm_pSum c (fun e => (h c e).trans ha)
    exact ⟨b, hb⟩
  | add _ _ hz ht =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := ht
    exact ⟨c + b, pSum_add ..⟩

variable [IsFrobeniusExponent A p]

/-- A homogeneous projection of a symbol p-monomial term is the initial form of a
p-monomial term of at most that degree. -/
private theorem proj_term (d : Γ) (b : v.AssociatedGraded) (e : ι → Fin p) :
    ∃ a, v (a ^ p * pMonomial x e) ≤ d ∧
      v.grading.proj d (b ^ p * pMonomial (fun i => v.principalSymbol (x i)) e) =
        v.initialForm d (a ^ p * pMonomial x e) := by
  induction b using v.principalSymbol_induction with
  | principalSymbol a =>
    simp only [← map_pMonomial, ← map_pow, ← map_mul, proj_principalSymbol_aux]
    by_cases ha : v (a ^ p * pMonomial x e) = d
    · exact ⟨a, ha.le, rfl⟩
    · refine ⟨0, ?_⟩
      rw [v.initialForm_eq_zero.mpr ha, zero_pow (NeZero.ne p), zero_mul,
        v.initialForm_zero, v.map_zero]
      exact ⟨bot_le, rfl⟩
  | add _ _ hz ht =>
    obtain ⟨a, ha, ha'⟩ := hz
    obtain ⟨b, hb, hb'⟩ := ht
    refine ⟨a + b, ?_⟩
    simp only [IsFrobeniusExponent.add_pow, add_mul, map_add, ha', hb']
    exact ⟨v.map_add_le ha hb, (v.initialForm_add ha hb).symm⟩

private theorem term_eq_zero (h : v.OrthogonalPMonomials p x)
    (b : (ι → Fin p) → v.AssociatedGraded)
    (hb : pSum p (fun i => v.principalSymbol (x i)) b = 0) (e : ι → Fin p) :
    b e ^ p * pMonomial (fun i => v.principalSymbol (x i)) e = 0 := by
  let := Fintype.ofFinite (ι → Fin p)
  refine v.grading.proj_ext fun d => ?_
  choose c hc hc' using fun j => proj_term (x := x) d (b j) j
  have hle : v (pSum p x c) ≤ d := by
    rw [pSum_eq]
    exact v.map_sum_le (fun j _ => hc j)
  have h0 := congrArg (v.grading.proj d) hb
  rw [map_zero, pSum_eq, map_sum, Finset.sum_congr rfl (fun j _ => hc' j),
    ← v.initialForm_sum (fun j _ => hc j), ← pSum_eq, v.initialForm_eq_zero] at h0
  rw [hc', map_zero]
  exact v.initialForm_eq_zero_of_lt ((h c e).trans_lt (lt_of_le_of_ne hle h0))

theorem OrthogonalPMonomials.independent_principalSymbol_of_ne_bot (h : v.OrthogonalPMonomials p x)
    (hx : ∀ i, v (x i) ≠ ⊥) : IsPIndependent p (fun i => v.principalSymbol (x i)) := by
  rw [isPIndependent_iff]
  intro b hb
  ext e
  change b e = 0
  by_contra he
  have h0 := term_eq_zero h b hb e
  let := Fintype.ofFinite ι
  rw [pMonomial_eq] at h0
  exact mul_ne_zero (pow_ne_zero _ he) (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (v.principalSymbol_eq_zero.not.mpr (hx i))) h0

theorem OrthogonalPMonomials.independent_principalSymbol [v.Faithful] (h : v.OrthogonalPMonomials p x)
    (hx : ∀ i, x i ≠ 0) : IsPIndependent p (fun i => v.principalSymbol (x i)) :=
  h.independent_principalSymbol_of_ne_bot (fun i => v.ne_bot (hx i))

end

/-! ## Comparing p-ranks -/

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ι : Type*} [Finite ι] {p n : ℕ} [Fact p.Prime]

theorem OrthogonalPMonomials.algebraicIndependent
    {R : Type*} [CommRing R] [CharP R p] {v : LogValuation R Γ} [v.Faithful]
    {x : ι → R} (h : v.OrthogonalPMonomials p x)
    (k : Type*) [Field k] [Algebra k R] [v.Trivial k] [CharP k p] [PerfectRing k p]
    (hx : ∀ i, x i ≠ 0) :
    AlgebraicIndependent k (fun i => v.principalSymbol (x i)) :=
  (h.independent_principalSymbol hx).algebraicIndependent k

variable {K : Type*} [Field K] [CharP K p]
variable {v : LogValuation K Γ}

theorem OrthogonalPMonomials.card_le_pRank_graded
    {x : ι → K} (h : v.OrthogonalPMonomials p x) (hx : ∀ i, x i ≠ 0) :
    (Nat.card ι : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded) :=
  ((h.independent_principalSymbol hx).localization (nonZeroDivisors v.AssociatedGraded)
    (FractionRing v.AssociatedGraded)).card_le_pRank

theorem exists_independent_orthogonalPMonomials_mem
    (R : Type*) [CommRing R] [Algebra R K] [IsFractionRing R K]
    (hle : (n : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded)) :
    ∃ x : Fin n → K, IsPIndependent p x ∧ v.OrthogonalPMonomials p x ∧
      ∀ i, x i ∈ Set.range (algebraMap R K) := by
  let f := algebraMap v.AssociatedGraded (FractionRing v.AssociatedGraded)
  let g := f.toMonoidWithZeroHom.comp v.principalSymbol
  let s := Set.range (g ∘ algebraMap R K)
  have hs (z : v.AssociatedGraded) : f z ∈ pField p s := by
    induction z using v.principalSymbol_induction with
    | principalSymbol w =>
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R w
      change g (_ / _) ∈ _
      rw [map_div₀]
      exact (pField p s).div_mem (subset_pField ⟨a, rfl⟩) (subset_pField ⟨b, rfl⟩)
    | add => rw [map_add]; exact (pField p s).add_mem ‹_› ‹_›
  have htop : pField p s = ⊤ := by
    refine top_unique fun w _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective v.AssociatedGraded w
    exact (pField p s).div_mem (hs a) (hs b)
  obtain ⟨y, hy, hm⟩ := exists_isPIndependent_mem hle htop
  choose z hz using hm
  let x := algebraMap R K ∘ z
  have he : y = fun i => f (v.principalSymbol (x i)) := funext fun i => (hz i).symm
  rw [he] at hy
  have ho := v.orthogonalPMonomials_of_principalSymbol (hy.of_map f (IsFractionRing.injective ..))
  refine ⟨x, ho.independent ?_, ho, fun i => ⟨z i, rfl⟩⟩
  intro i h0
  exact hy.ne_zero i (by simp [h0])

theorem exists_independent_orthogonalPMonomials
    (hle : (n : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded)) :
    ∃ x : Fin n → K, IsPIndependent p x ∧ v.OrthogonalPMonomials p x :=
  let ⟨x, hx, ho, _⟩ := exists_independent_orthogonalPMonomials_mem K hle
  ⟨x, hx, ho⟩

variable (v p) in
theorem pRank_graded_le :
    pRank p (FractionRing v.AssociatedGraded) ≤ pRank p K := by
  refine pRank_le_iff.mpr fun n y hy => ?_
  have h := hy.card_le_pRank
  rw [Nat.card_fin] at h
  obtain ⟨x, hx, _⟩ := exists_independent_orthogonalPMonomials h
  simpa using hx.card_le_pRank

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.GradedPRank


-- >>> OAI.RingTheory.LogValuation.OrthogonalNorm
section
/-!
# Orthogonality and norms of p-expansions

For a real logarithmic valuation induced by a dense map to a normed field,
an additive error bound on the valuations of individual p-monomials gives
a multiplicative norm bound of `Real.exp a`, and conversely. At zero error
this identifies orthogonal p-monomials with expansions of norm bound one.
-/

section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {ι : Type*} [Finite ι] {p : ℕ}
variable {E R : Type*} [NormedField E] [CommRing R]

variable [IsUltrametricDist E]

theorem orthogonalPMonomials_logNorm_iff {x : ι → E} :
    (logNorm E).OrthogonalPMonomials p x ↔ PMonomialBound p x 1 := by
  simp only [OrthogonalPMonomials, logNorm_le, expBot_logNorm, PMonomialBound.one_iff]

variable {x : ι → R} {v : LogValuation R ℝ} {a : ℝ}

theorem pMonomialBound_exp_denseRange_iff (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z)
    (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) (Real.exp a) ↔
      ∀ (c : (ι → Fin p) → R) e, v (c e ^ p * pMonomial x e) ≤ v (pSum p x c) + a := by
  have h' (z w : R) : v z ≤ v w + a ↔ ‖f z‖ ≤ Real.exp a * ‖f w‖ := by
    rw [← hf, ← hf, logNorm_le, expBot_add, expBot_logNorm, expBot_coe, mul_comm]
  simp only [h']
  refine ⟨?_, PMonomialBound.of_denseRange f hd⟩
  intro h c e
  rw [map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun i => f (c i)) e

theorem pMonomialBound_exp_iff_coeff (hx : IsPBasis p x)
    (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z) (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) (Real.exp a) ↔
      ∀ z e, v (hx.coeff z e ^ p * pMonomial x e) ≤ v z + a := by
  rw [pMonomialBound_exp_denseRange_iff f hf hd]
  constructor
  · intro h z e
    simpa only [hx.pSum_coeff] using h (hx.coeff z) e
  · intro h c e
    simpa only [hx.coeff_pSum] using h (pSum p x c) e

theorem pMonomialBound_one_denseRange_iff (f : R →+* E) (hf : ∀ z, logNorm E (f z) = v z)
    (hd : DenseRange f) :
    PMonomialBound p (fun i => f (x i)) 1 ↔ v.OrthogonalPMonomials p x := by
  rw [← Real.exp_zero, pMonomialBound_exp_denseRange_iff f hf hd]
  simp only [WithBot.coe_zero, add_zero, LogValuation.OrthogonalPMonomials]

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.OrthogonalNorm


-- >>> OAI.RingTheory.LogValuation.RationalRank
section
/-!
# Value group and rational rank

The value group is the additive group generated by the finite values. Over
a field every element of the group is the value of a single element. Its
rational rank is measured in `ℕ∞`. When the ambient group is a rational
vector space, this rank is the dimension of the rational span. If the
group is finitely generated, we construct an integral basis of values.
-/

section

open Function Set
open scoped nonZeroDivisors

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B K Γ Δ ι : Type*} [CommRing A] [CommRing B] [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable (v : LogValuation A Γ) (w : LogValuation B Γ) (u : LogValuation K Γ) {g : Γ}

/-- Value group, i.e. group generated by the finite values of the valuation. -/
def valueGroup : Submodule ℤ Γ := Submodule.span ℤ (range v.value)

/-- Rational rank, i.e. rank of the value group, in `ℕ∞`. -/
def rationalRank : ℕ∞ := enatRank ℤ v.valueGroup

/-- Rational value space, when the ambient group admits rational multiplication. -/
def rationalSpan [Module ℚ Γ] : Submodule ℚ Γ := Submodule.span ℚ (range v.value)

lemma value_mem_valueGroup (x : A) : v.value x ∈ v.valueGroup :=
  Submodule.subset_span (mem_range_self _)

lemma mem_valueGroup_of_apply_eq {x : A} (hx : v x = ↑g) : g ∈ v.valueGroup :=
  v.value_eq hx ▸ v.value_mem_valueGroup x

lemma valueGroup_le_iff {H : Submodule ℤ Γ} :
    v.valueGroup ≤ H ↔ ∀ x, v.value x ∈ H :=
  Submodule.span_le.trans range_subset_iff

lemma mem_range_value_iff : g ∈ range v.value ↔ ∃ x, v x = ↑g := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : v x = ⊥
    · exact ⟨1, by simp [value, hx]⟩
    · exact ⟨x, v.eq_value_of_ne_bot hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, v.value_eq hx⟩

lemma add_mem_range_value {g h : Γ} (hg : g ∈ range v.value) (hh : h ∈ range v.value) :
    g + h ∈ range v.value := by
  rw [v.mem_range_value_iff] at *
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := hh
  exact ⟨x * y, by rw [v.map_mul, hx, hy, WithBot.coe_add]⟩

lemma mem_valueGroup_iff_exists_sub :
    g ∈ v.valueGroup ↔ ∃ a ∈ range v.value, ∃ b ∈ range v.value, a - b = g := by
  constructor
  · intro hg
    change g ∈ v.valueGroup.toAddSubgroup at hg
    rw [valueGroup, Submodule.span_int_eq_addSubgroupClosure] at hg
    have h0 : 0 ∈ range v.value := ⟨1, v.value_one⟩
    induction hg using AddSubgroup.closure_induction with
    | mem g hg => exact ⟨g, hg, 0, h0, sub_zero _⟩
    | zero => exact ⟨0, h0, 0, h0, sub_zero _⟩
    | add g h _ _ hg hh =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      obtain ⟨c, hc, d, hd, rfl⟩ := hh
      exact ⟨_, v.add_mem_range_value ha hc, _, v.add_mem_range_value hb hd,
        (sub_add_sub_comm _ _ _ _).symm⟩
    | neg g _ hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      exact ⟨b, hb, a, ha, (neg_sub _ _).symm⟩
  · rintro ⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, rfl⟩
    exact v.valueGroup.sub_mem (v.value_mem_valueGroup _) (v.value_mem_valueGroup _)

lemma range_value : range u.value = (u.valueGroup : Set Γ) := by
  refine Subset.antisymm Submodule.subset_span fun g hg => ?_
  obtain ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩ := u.mem_valueGroup_iff_exists_sub.mp hg
  rw [sub_eq_add_neg, ← u.value_inv]
  exact u.add_mem_range_value ha (mem_range_self _)

lemma mem_valueGroup_iff : g ∈ u.valueGroup ↔ ∃ x, u x = ↑g := by
  rw [← u.mem_range_value_iff, u.range_value]
  rfl

lemma exists_apply_eq (g : u.valueGroup) : ∃ x, u x = ↑(g : Γ) :=
  u.mem_valueGroup_iff.mp g.2

lemma enatRank_valueGroup : enatRank ℤ v.valueGroup = v.rationalRank := rfl

lemma valueGroup_le {f : A → B} (h : ∀ x, w (f x) = v x) : v.valueGroup ≤ w.valueGroup :=
  v.valueGroup_le_iff.mpr fun x => by
    simpa only [value, h] using w.value_mem_valueGroup (f x)

lemma rationalRank_mono {f : A → B} (h : ∀ x, w (f x) = v x) : v.rationalRank ≤ w.rationalRank :=
  Submodule.enatRank_mono (v.valueGroup_le w h)

lemma valueGroup_comap_le (f : B →+* A) : (v.comap f).valueGroup ≤ v.valueGroup :=
  (v.comap f).valueGroup_le v (f := f) fun _ => rfl

lemma rationalRank_comap_le (f : B →+* A) : (v.comap f).rationalRank ≤ v.rationalRank :=
  Submodule.enatRank_mono (v.valueGroup_comap_le f)

lemma valueGroup_map (φ : Γ →+o Δ) :
    (v.map φ).valueGroup = v.valueGroup.map φ.toAddMonoidHom.toIntLinearMap := by
  unfold valueGroup
  rw [Submodule.map_span, ← range_comp]
  exact congrArg (fun f => Submodule.span ℤ (range f)) (funext (v.map_value φ))

lemma rationalRank_map_le (φ : Γ →+o Δ) : (v.map φ).rationalRank ≤ v.rationalRank := by
  rw [rationalRank, v.valueGroup_map]
  exact Submodule.enatRank_map_le _ _

lemma rationalRank_zero_iff : v.rationalRank = 0 ↔ v.valueGroup = ⊥ :=
  Submodule.enatRank_eq_zero

lemma trivial_iff_rationalRank_zero : u.Trivial K ↔ u.rationalRank = 0 := by
  rw [u.rationalRank_zero_iff, ← le_bot_iff, u.valueGroup_le_iff]
  constructor
  · intro h x
    exact u.value_algebraMap x
  · intro h
    constructor
    intro x hx
    rw [Algebra.algebraMap_self_apply, u.eq_value hx, show u.value x = 0 from h x]
    rfl

lemma rationalRank_map_eq {φ : Γ →+o Δ} (h : Set.InjOn φ v.valueGroup) :
    (v.map φ).rationalRank = v.rationalRank := by
  apply le_antisymm (v.rationalRank_map_le φ)
  let f : v.valueGroup →ₗ[ℤ] (v.map φ).valueGroup :=
    φ.toAddMonoidHom.toIntLinearMap.restrict fun g hg => by rw [valueGroup_map]; exact ⟨g, hg, rfl⟩
  exact LinearMap.enatRank_le_of_injective f fun x y e =>
    Subtype.ext (h x.property y.property (congrArg Subtype.val e))

lemma exists_linearIndependent_rationalRank :
    ∃ s : Set A, LinearIndependent ℤ (v.value ∘ ((↑) : s → A)) ∧
      ENat.card s = v.rationalRank :=
  exists_linearIndependent_enatRank_span_range _ _

lemma card_le_rationalRank {x : ι → A} (h : LinearIndependent ℤ (v.value ∘ x)) :
    ENat.card ι ≤ v.rationalRank := by
  rw [← LinearIndependent.enatRank_span h]
  exact Submodule.enatRank_mono (Submodule.span_mono (range_comp_subset_range _ _))

lemma natCast_le_rationalRank_iff {n : ℕ} :
    n ≤ v.rationalRank ↔ ∃ x : Fin n → A, LinearIndependent ℤ (v.value ∘ x) := by
  constructor
  · intro h
    obtain ⟨s, hs, hc⟩ := v.exists_linearIndependent_rationalRank
    rw [← hc, ENat.card, Cardinal.natCast_le_toENat] at h
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s) := by
      simpa [← Cardinal.lift_mk_le'] using h
    exact ⟨Subtype.val ∘ e, hs.comp e e.injective⟩
  · rintro ⟨x, hx⟩
    simpa using v.card_le_rationalRank hx

lemma rationalRank_lt_top_of_fg (h : v.valueGroup.FG) : v.rationalRank < ⊤ := by
  have := Module.Finite.iff_fg.mpr h
  exact enatRank_lt_top _ _

lemma exists_basis_valueGroup_of_fg (h : v.valueGroup.FG) :
    ∃ n : ℕ, v.rationalRank = n ∧ Nonempty (Module.Basis (Fin n) ℤ v.valueGroup) := by
  have := Module.Finite.iff_fg.mpr h
  have hn := (ENat.natCast_toNat (v.rationalRank_lt_top_of_fg h).ne).symm
  exact ⟨_, hn, ⟨finBasisOfENatRankEq _ _ hn⟩⟩

lemma exists_basis_valueGroup_apply (h : u.valueGroup.FG) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ u.valueGroup) (x : Fin n → K),
      u.rationalRank = n ∧ ∀ i, u (x i) = ↑(b i : Γ) := by
  obtain ⟨n, hn, ⟨b⟩⟩ := u.exists_basis_valueGroup_of_fg h
  choose x hx using fun i => u.exists_apply_eq (b i)
  exact ⟨n, b, x, hn, hx⟩

variable [Module ℚ Γ] [Module ℚ Δ]

lemma value_mem_rationalSpan (x : A) : v.value x ∈ v.rationalSpan :=
  Submodule.subset_span (mem_range_self _)

lemma rationalSpan_le_iff {H : Submodule ℚ Γ} :
    v.rationalSpan ≤ H ↔ ∀ x, v.value x ∈ H :=
  Submodule.span_le.trans range_subset_iff

lemma valueGroup_subset_rationalSpan : (v.valueGroup : Set Γ) ⊆ v.rationalSpan :=
  show v.valueGroup ≤ v.rationalSpan.restrictScalars ℤ from v.valueGroup_le_iff.mpr (v.value_mem_rationalSpan)

lemma span_valueGroup : Submodule.span ℚ (v.valueGroup : Set Γ) = v.rationalSpan :=
  Submodule.span_span_of_tower _ _ _

lemma enatRank_rationalSpan : enatRank ℚ v.rationalSpan = v.rationalRank :=
  enatRank_localization_span ℚ ℤ⁰ le_rfl _

lemma rationalSpan_mono (h : v.valueGroup ≤ w.valueGroup) : v.rationalSpan ≤ w.rationalSpan := by
  rw [← span_valueGroup, ← span_valueGroup]
  exact Submodule.span_mono h

lemma rationalSpan_le {f : A → B} (h : ∀ x, w (f x) = v x) : v.rationalSpan ≤ w.rationalSpan :=
  v.rationalSpan_mono w (v.valueGroup_le w h)

lemma rationalSpan_comap_le (f : B →+* A) : (v.comap f).rationalSpan ≤ v.rationalSpan :=
  rationalSpan_mono _ _ (v.valueGroup_comap_le f)

lemma rationalSpan_map (φ : Γ →+o Δ) :
    (v.map φ).rationalSpan = v.rationalSpan.map φ.toAddMonoidHom.toRatLinearMap := by
  unfold rationalSpan
  rw [Submodule.map_span, ← range_comp]
  exact congrArg (fun f => Submodule.span ℚ (range f)) (funext (v.map_value φ))

lemma mem_rationalSpan_iff : g ∈ v.rationalSpan ↔ ∃ n : ℕ, 0 < n ∧ n • g ∈ v.valueGroup :=
  mem_span_rat_iff

lemma rationalRank_lt_top_iff : v.rationalRank < ⊤ ↔ Module.Finite ℚ v.rationalSpan := by
  rw [← v.enatRank_rationalSpan, enatRank_lt_top_iff]

lemma exists_linearIndependent_span_rationalSpan {n : ℕ} (h : v.rationalRank = n) :
    ∃ x : Fin n → A, LinearIndependent ℚ (v.value ∘ x) ∧
      Submodule.span ℚ (range (v.value ∘ x)) = v.rationalSpan :=
  exists_linearIndependent_of_enatRank_span (v.enatRank_rationalSpan.trans h)

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.RationalRank


-- >>> OAI.RingTheory.LogValuation.Abhyankar
section
/-!
# Abhyankar valuations

By `LogValuation.enatTrdeg_graded_le`, the associated graded ring has transcendence degree at
most that of the base algebra. `LogValuation.IsAbhyankar` means equality holds. These are
extended natural transcendence degrees (`enatTrdeg`); see `LogValuation.isAbhyankar_iff`
for the finite trdeg criterion. The proof uses lifting of algebraic independence
of symbols (`GradedIndependence`).

We obtain bounds on rational rank (and countability of the value group in the
finite trdeg case), monotonicity in coarsening, and existence of adapted
transcendence bases.
-/

section

open Function Set
open scoped nonZeroDivisors

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ Δ ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable (v : LogValuation A Γ)

lemma countable_valueGroup (h : v.rationalRank < ⊤) : Countable v.valueGroup :=
  countable_of_enatRank_lt_top h

lemma countable_range_value (h : v.rationalRank < ⊤) : (range v.value).Countable :=
  Set.Countable.mono Submodule.subset_span (v.countable_valueGroup h)

lemma span_range_principalSymbol (R : Type*) [Semiring R] [Module R v.AssociatedGraded] :
    Submodule.span R (range v.principalSymbol) = ⊤ := by
  apply top_unique
  intro z h; clear h
  induction z using v.principalSymbol_induction with
  | principalSymbol => exact Submodule.subset_span (mem_range_self _)
  | add _ _ hz ht => exact add_mem hz ht

lemma adjoin_range_principalSymbol (R : Type*) [CommSemiring R] [Algebra R v.AssociatedGraded] :
    Algebra.adjoin R (range v.principalSymbol) = ⊤ := by
  apply top_unique
  intro z h; clear h
  induction z using v.principalSymbol_induction with
  | principalSymbol => exact Algebra.subset_adjoin (mem_range_self _)
  | add _ _ hz ht => exact add_mem hz ht

lemma exists_isTranscendenceBasis_principalSymbol (R : Type*) [CommRing R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded] :
    ∃ s : Set A, IsTranscendenceBasis R (v.principalSymbol ∘ ((↑) : s → A)) :=
  exists_isTranscendenceBasis_subfamily (v.adjoin_range_principalSymbol R)

variable {R : Type*} [CommRing R] [Nontrivial R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded]

lemma natCast_le_enatTrdeg_graded_iff {n : ℕ} :
    n ≤ enatTrdeg R v.AssociatedGraded ↔ ∃ x : Fin n → A, AlgebraicIndependent R (v.principalSymbol ∘ x) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol R
    rw [enatTrdeg_eq_card hs, ENat.card, Cardinal.natCast_le_toENat] at h
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s) := by simpa [← Cardinal.lift_mk_le'] using h
    exact ⟨Subtype.val ∘ e, hs.1.comp e e.injective⟩
  · rintro ⟨x, hx⟩
    simpa using card_le_enatTrdeg hx

lemma enatTrdeg_graded_eq_natCast_iff {n : ℕ} :
    enatTrdeg R v.AssociatedGraded = n ↔ ∃ x : Fin n → A, IsTranscendenceBasis R (v.principalSymbol ∘ x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := v.natCast_le_enatTrdeg_graded_iff.mp h.ge
    exact ⟨x, (isTranscendenceBasis_of_enatTrdeg_le hx) (by simp [h])⟩
  · rintro ⟨x, hx⟩
    simpa using enatTrdeg_eq_card hx

lemma rationalRank_le_enatTrdeg_graded_base (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra R v.AssociatedGraded]
    [v.grading.DegreeZeroScalars R] [FaithfulSMul R v.AssociatedGraded] :
    v.rationalRank ≤ enatTrdeg R v.AssociatedGraded := by
  obtain ⟨s, hs, hc⟩ := v.exists_linearIndependent_rationalRank
  rw [← hc]
  have hai : AlgebraicIndependent R (v.principalSymbol ∘ ((↑) : s → A)) := by
    refine v.grading.algebraicIndependent R (fun i => v.hasDegree_principalSymbol _) ?_ hs
    intro i hi
    apply hs.ne_zero i
    simp [value, v.principalSymbol_eq_zero.mp hi]
  exact card_le_enatTrdeg hai

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k]

/-- Equality in the extended transcendence-degree inequality for the graded ring.
No finiteness assumption is included; robustness properties often require finite trdeg.
For fields, this is equivalent to transcendence degree equaling rational rank plus
residue transcendence degree; see `AbhyankarResidue`. -/
def IsAbhyankar (k : Type*) [Field k] [Algebra k A] [v.Trivial k] : Prop :=
  enatTrdeg k v.AssociatedGraded = enatTrdeg k A

section

variable (k)

lemma enatTrdeg_graded_le : enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k A := by
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol k
  rw [enatTrdeg_eq_card hs]
  exact card_le_enatTrdeg (v.algebraicIndependent_of_principalSymbol hs.1)

lemma rationalRank_le_enatTrdeg_graded : v.rationalRank ≤ enatTrdeg k v.AssociatedGraded :=
  v.rationalRank_le_enatTrdeg_graded_base k

lemma rationalRank_le_enatTrdeg : v.rationalRank ≤ enatTrdeg k A :=
  (v.rationalRank_le_enatTrdeg_graded k).trans (v.enatTrdeg_graded_le k)

lemma enatTrdeg_graded_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥) :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded := by
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol k
  rw [enatTrdeg_eq_card hs]
  exact card_le_enatTrdeg (v.algebraicIndependent_principalSymbol_coarser w h hn hs.1)

lemma enatTrdeg_graded_le_map (φ : Γ →+o Δ) :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k (v.map φ).AssociatedGraded :=
  v.enatTrdeg_graded_coarser k _
    (fun _ _ h => (OrderHomClass.monotone φ).withBot_map h)
    (fun _ => WithBot.map_eq_bot_iff.not.mpr)

lemma enatTrdeg_graded_eq_of_equiv (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    enatTrdeg k v.AssociatedGraded = enatTrdeg k w.AssociatedGraded := by
  have hn (x : A) : v x ≠ ⊥ ↔ w x ≠ ⊥ := by simpa using (h x 0).not
  exact le_antisymm (v.enatTrdeg_graded_coarser k w (fun a b => (h a b).mp) (fun _ => (hn _).mp))
    (w.enatTrdeg_graded_coarser k v (fun a b => (h a b).mpr) (fun _ => (hn _).mpr))

lemma enatTrdeg_graded_map {φ : Γ →+o Δ} (hφ : Set.InjOn φ v.valueGroup) :
    enatTrdeg k (v.map φ).AssociatedGraded = enatTrdeg k v.AssociatedGraded := by
  symm
  apply v.enatTrdeg_graded_eq_of_equiv
  intro a b
  rw [map_apply, map_apply]
  by_cases ha : v a = ⊥
  · simp [ha]
  by_cases hb : v b = ⊥
  · simp [hb, ha]
  rw [v.eq_value_of_ne_bot ha, v.eq_value_of_ne_bot hb, WithBot.map_coe, WithBot.map_coe,
    WithBot.coe_le_coe, WithBot.coe_le_coe]
  refine ⟨fun h => (OrderHomClass.monotone φ) h, fun h => ?_⟩
  by_contra! h'
  exact h'.ne' (hφ (v.value_mem_valueGroup _) (v.value_mem_valueGroup _)
    (le_antisymm h ((OrderHomClass.monotone φ) h'.le)))

end

lemma rationalRank_lt_top (h : enatTrdeg k A < ⊤) : v.rationalRank < ⊤ :=
  lt_of_le_of_lt (v.rationalRank_le_enatTrdeg k) h

lemma isAbhyankar_of_le (h : enatTrdeg k A ≤ enatTrdeg k v.AssociatedGraded) : v.IsAbhyankar k :=
  le_antisymm (v.enatTrdeg_graded_le k) h

lemma isAbhyankar_of_algebraicIndependent {x : ι → A}
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (h : enatTrdeg k A ≤ ENat.card ι) :
    v.IsAbhyankar k :=
  v.isAbhyankar_of_le (h.trans (card_le_enatTrdeg hx))

lemma isAbhyankar_of_isTranscendenceBasis [NoZeroDivisors A] {x : ι → A}
    (hx : IsTranscendenceBasis k x)
    (hx' : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    v.IsAbhyankar k :=
  v.isAbhyankar_of_algebraicIndependent hx' (enatTrdeg_eq_card hx).le

lemma isAbhyankar_iff {n : ℕ} (h : enatTrdeg k A = n) :
    v.IsAbhyankar k ↔ ∃ x : Fin n → A, AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.natCast_le_enatTrdeg_graded_iff, ← h]
  exact ⟨fun hv => Eq.ge hv, v.isAbhyankar_of_le⟩

namespace IsAbhyankar

variable {v}

lemma enatTrdeg_graded (hv : v.IsAbhyankar k) : enatTrdeg k v.AssociatedGraded = enatTrdeg k A := hv

lemma coarser (hv : v.IsAbhyankar k) (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥) :
    w.IsAbhyankar k :=
  w.isAbhyankar_of_le (hv.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_coarser k w h hn))

lemma map (hv : v.IsAbhyankar k) (φ : Γ →+o Δ) :
    (v.map φ).IsAbhyankar k :=
  (v.map φ).isAbhyankar_of_le (hv.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_le_map k φ))

lemma isTranscendenceBasis (hv : v.IsAbhyankar k) [Finite ι] {x : ι → A}
    (hx : IsTranscendenceBasis k (v.principalSymbol ∘ x)) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_enatTrdeg_le (v.algebraicIndependent_of_principalSymbol hx.1)
    (hv.enatTrdeg_graded.ge.trans (enatTrdeg_eq_card hx).le)

lemma exists_basis_fin (hv : v.IsAbhyankar k) {n : ℕ} (h : enatTrdeg k A = n) :
    ∃ x : Fin n → A, IsTranscendenceBasis k x ∧ IsTranscendenceBasis k (v.principalSymbol ∘ x) := by
  obtain ⟨x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (hv.enatTrdeg_graded.trans h)
  exact ⟨x, hv.isTranscendenceBasis hx, hx⟩

lemma exists_basis (hv : v.IsAbhyankar k) (h : enatTrdeg k A < ⊤) :
    ∃ (n : ℕ) (x : Fin n → A),
      IsTranscendenceBasis k x ∧ IsTranscendenceBasis k (v.principalSymbol ∘ x) :=
  ⟨_, hv.exists_basis_fin (ENat.natCast_toNat h.ne).symm⟩

end IsAbhyankar

omit [Algebra k A] [v.Trivial k] in
lemma faithful_of_isAlgebraic (B : Type*) [CommRing B] [Algebra B A] [IsDomain A]
    [Algebra.IsAlgebraic B A]
    (h : ∀ b : B, b ≠ 0 → v (algebraMap B A b) ≠ ⊥) :
    v.Faithful where
  eq_bot_iff' {a} := by
    refine ⟨fun ha => ?_, fun e => e ▸ v.map_zero⟩
    by_contra hn
    obtain ⟨b, hb, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) a).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    exact h b hb (by rw [hy, v.map_mul, ha, WithBot.bot_add])

lemma faithful_of_isTranscendenceBasis [IsDomain A] {x : ι → A}
    (hx : IsTranscendenceBasis k x)
    (hx' : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    v.Faithful := by
  have := hx.isAlgebraic
  apply v.faithful_of_isAlgebraic (Algebra.adjoin k (range x))
  rintro ⟨b, hb⟩ hn
  change v b ≠ ⊥
  have hb0 : b ≠ 0 := fun e => hn (Subtype.ext e)
  clear hn
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr (ne_zero_of_map hb0)
  change v (MvPolynomial.aeval x p) ≠ ⊥
  rw [v.mv_aeval_eq_sup hx', Ne, Finset.sup_eq_bot_iff]
  exact fun h => WithBot.coe_ne_bot (h d hd)

variable {v} in
lemma IsAbhyankar.faithful (hv : v.IsAbhyankar k) [IsDomain A] (h : enatTrdeg k A < ⊤) :
    v.Faithful := by
  obtain ⟨_n, _x, hx, hx'⟩ := hv.exists_basis h
  exact v.faithful_of_isTranscendenceBasis hx hx'.1

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Abhyankar


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.SymbolHeight
section
/-!
# Height by graded independence

For a set of marks and a valuation, consider the transcendence degree contributed
by symbols of marks in the associated graded ring. This height is bounded
by the transcendence degree of the whole extension.

If a motion contracts strictly on the old marks and equality holds at positive
order on a new mark, then the symbol height increases by at least one. The
induced motion on the graded ring fixes the old symbols. A symbol moved by
it is transcendental over the fixed algebra.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open PowerSeries

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : LogValuation K Γ} {σ : FormalMotion A} {c : Γ}

namespace FormalMotion

/-! ## Induced motion on the associated graded -/

private lemma shift_lt {x : WithBot Γ} {d a : Γ} : x < ↑(d - a) ↔ x + ↑a < ↑d := by
  rw [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := a)), ← WithBot.coe_add,
    sub_add_cancel]

namespace Contracts

variable (h : σ.Contracts v c)

include h in
private lemma bound {d : Γ} {x : K} (hx : v x ≤ d) (j : ℕ) :
    v (σ.taylor j x) ≤ ↑(d - j • c) := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := j • c)), ← WithBot.coe_add,
    sub_add_cancel]
  exact (h j x).trans hx

/-- The motion induced on the graded ring by taking initial forms coefficientwise
(with parameter of degree the letter cost). -/
def gradedSeries : v.AssociatedGraded →+* v.AssociatedGraded⟦X⟧ :=
  v.gradedLift (fun d x => PowerSeries.mk fun j => v.initialForm (d - j • c) (σ.taylor j x))
    (by
      intro d x hx
      refine PowerSeries.ext fun j => ?_
      rw [coeff_mk, map_zero]
      exact v.initialForm_eq_zero_of_lt (shift_lt.mpr ((h j x).trans_lt hx)))
    (by
      intro d x y hx hy
      refine PowerSeries.ext fun j => ?_
      rw [map_add, coeff_mk, coeff_mk, coeff_mk, map_add]
      exact v.initialForm_add (h.bound hx j) (h.bound hy j))
    (by
      refine PowerSeries.ext fun j => ?_
      rw [coeff_one, coeff_mk, taylor_one]
      split
      · subst j; simp
      · exact v.initialForm_zero _)
    (by
      intro d e x y hx hy
      refine PowerSeries.ext fun j => ?_
      rw [coeff_mul, coeff_mk, taylor_mul, v.initialForm_sum]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [coeff_mk, coeff_mk, ← Finset.mem_antidiagonal.mp hp, add_nsmul, add_sub_add_comm]
        exact v.initialForm_mul (h.bound hx _) (h.bound hy _)
      · intro p hp
        rw [v.map_mul, ← Finset.mem_antidiagonal.mp hp, add_nsmul, add_sub_add_comm,
          WithBot.coe_add]
        exact add_le_add (h.bound hx _) (h.bound hy _))

lemma coeff_gradedSeries_initialForm {d : Γ} {x : K} (hx : v x ≤ d) (j : ℕ) :
    coeff j (h.gradedSeries (v.initialForm d x)) = v.initialForm (d - j • c) (σ.taylor j x) := by
  rw [gradedSeries, v.gradedLift_initialForm _ _ _ _ _ hx, coeff_mk]

lemma constantCoeff_gradedSeries (z : v.AssociatedGraded) :
    constantCoeff (h.gradedSeries z) = z := by
  induction z using v.graded_induction with
  | initialForm d x hx =>
    rw [← coeff_zero_eq_constantCoeff, h.coeff_gradedSeries_initialForm hx]
    simp
  | add _ _ hz ht => rw [map_add, map_add, hz, ht]

lemma gradedSeries_algebraMap [v.Trivial k] (a : k) :
    h.gradedSeries (algebraMap k v.AssociatedGraded a) = C (algebraMap k v.AssociatedGraded a) := by
  refine PowerSeries.ext fun j => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp [h.constantCoeff_gradedSeries]
  · rw [← v.initialForm_algebraMap, h.coeff_gradedSeries_initialForm (v.trivial_le a),
      coeff_C, taylor_algebraMap,
      ite_eq_right hj, ite_eq_right hj, v.initialForm_zero]

/-- StrictlyContracts contraction on one element says the induced motion fixes its symbol. -/
lemma fixed_principalSymbol (x : K) :
    h.gradedSeries (v.principalSymbol x) = C (v.principalSymbol x) ↔
      (x ≠ 0 → ∀ j, 0 < j → v (σ.taylor j x) + ↑(j • c) < v x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← v.initialForm_value, v.eq_value hx]
  constructor
  · intro hfix _ j hj
    rw [← shift_lt]
    refine lt_of_le_of_ne (h.bound (v.le_value x) j) (v.initialForm_eq_zero.mp ?_)
    rw [← h.coeff_gradedSeries_initialForm (v.le_value x), hfix, coeff_C, ite_eq_right hj.ne']
  · intro hl
    refine PowerSeries.ext fun j => ?_
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [h.constantCoeff_gradedSeries]
    · rw [coeff_C, ite_eq_right hj.ne', h.coeff_gradedSeries_initialForm (v.le_value x)]
      exact v.initialForm_eq_zero_of_lt (shift_lt.mpr (hl hx j hj))

end Contracts
end FormalMotion

/-! ## Algebraic elements cannot move -/

/-- A motion witnessing a jump in transcendence degree. -/
private lemma enatTrdeg_add_one_le_of_motion {R : Type*} [CommRing R] [Algebra k R] [IsDomain R]
    {B D : Subalgebra k R} (hBD : B ≤ D) (f : R →+* R⟦X⟧)
    (hf : ∀ z, constantCoeff (f z) = z)
    (fixed : ∀ z ∈ B, f z = C z)
    (moves : ∃ z ∈ D, f z ≠ C z) :
    enatTrdeg k B + 1 ≤ enatTrdeg k D := by
  let : Algebra B D := (Subalgebra.inclusion hBD).toAlgebra
  have : FaithfulSMul B D :=
    (faithfulSMul_iff_algebraMap_injective B D).mpr (Subalgebra.inclusion_injective hBD)
  have : IsScalarTower k B D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine le_trans (add_le_add le_rfl ?_) (enatTrdeg_add_le k B D)
  rw [Order.one_le_iff_ne_zero]
  intro halg
  obtain ⟨z, hzD, hne⟩ := moves
  have hz : IsAlgebraic B z := by
    let ι : D →ₐ[B] R :=
      { D.val with
        commutes' _ := rfl }
    exact ((enatTrdeg_eq_zero_iff.mp halg).1 ⟨z, hzD⟩).algHom ι
  have hz' : IsAlgebraic B (f z - C z) := by
    let f' : R →ₐ[B] R⟦X⟧ :=
      { f with
        commutes' b := fixed b b.property }
    let c' : R →ₐ[B] R⟦X⟧ :=
      { C with
        commutes' _ := rfl }
    exact (hz.algHom f').sub (hz.algHom c')
  -- A nonzero algebraic series must divide a nonzero element of the base,
  -- impossible here since its constant term vanishes.
  obtain ⟨b, hb, s, he⟩ := hz'.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne))
  apply hb
  refine Subtype.ext ?_
  change C (b : R) = _ at he
  change (b : R) = 0
  simpa only [constantCoeff_C, map_mul, map_sub, hf, sub_self, zero_mul] using
    congrArg constantCoeff he

/-! ## Height -/

section

variable (k v) in
/-- Transcendence degree of the symbols of marks. -/
def symbolHeight (h : v.Trivial k) (M : Set K) : ℕ∞ :=
  enatTrdeg k (Algebra.adjoin k (v.principalSymbol '' M))

variable (k v) in
lemma symbolHeight_le (h : v.Trivial k) (M : Set K) :
    symbolHeight k v h M ≤ enatTrdeg k K :=
  (enatTrdeg_subalgebra_le _).trans (v.enatTrdeg_graded_le k)

lemma symbolHeight_mono (h : v.Trivial k) {M N : Set K} (hs : M ⊆ N) :
    symbolHeight k v h M ≤ symbolHeight k v h N :=
  enatTrdeg_subalgebra_mono (Algebra.adjoin_mono (Set.image_mono hs))

/-- If a motion contracts at cost `c` and at a strictly larger cost on the old marks,
equality at positive order on a new mark increases the symbol height by at least one. -/
lemma symbolHeight_add_one_le {M N : Set K} {C : Γ}
    (h : v.Trivial k) (hs : M ⊆ N) (con : σ.Contracts v c) (lt : c < C)
    (fix : ∀ f ∈ M, ∀ j, v (σ.taylor j f) + ↑(j • C) ≤ v f)
    (moves : ∃ f ∈ N, f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v f ≤ v (σ.taylor j f) + ↑(j • c)) :
    symbolHeight k v h M + 1 ≤ symbolHeight k v h N := by
  unfold symbolHeight
  refine enatTrdeg_add_one_le_of_motion (Algebra.adjoin_mono (Set.image_mono hs))
    con.gradedSeries con.constantCoeff_gradedSeries ?_ ?_
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem _ hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      refine (con.fixed_principalSymbol f).mpr fun h0 j hj => ?_
      by_cases hbot : v (σ.taylor j f) = ⊥
      · rw [hbot, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr (v.ne_bot h0)
      · exact lt_of_lt_of_le (WithBot.add_lt_add_left hbot
          (WithBot.coe_lt_coe.mpr (nsmul_lt_nsmul_right hj.ne' lt))) (fix f hf j)
    | algebraMap a => exact con.gradedSeries_algebraMap a
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  · obtain ⟨f, hf, h0, j, hj, hmove⟩ := moves
    exact ⟨v.principalSymbol f, Algebra.subset_adjoin ⟨f, hf, rfl⟩,
      fun he => hmove.not_gt ((con.fixed_principalSymbol f).mp he h0 j hj)⟩

end
end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.SymbolHeight


-- >>> OAI.RingTheory.LogValuation.RelativeRank
section
/-!
# Rational rank modulo a subgroup

Project the value group to the quotient of the ambient group by a subgroup
`H`. Its rank there is bounded by the transcendence degree of the associated
graded algebra over any ground ring of degree zero for the quotient grading.
When that algebra is algebraic, every value has a positive multiple in `H`.
-/

section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

local instance (priority := high) _oaiInst8 : _OaiProj (@Submodule.Quotient.module) := @Submodule.Quotient.module

variable {A Γ : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) (H : Submodule ℤ Γ)

/-- Rational rank modulo a subgroup. -/
noncomputable def relativeRationalRank : ℕ∞ := enatRank ℤ (v.valueGroup.map H.mkQ)

lemma relativeRationalRank_add_enatRank (h : H ≤ v.valueGroup) :
    v.relativeRationalRank H + enatRank ℤ H = v.rationalRank :=
  Submodule.enatRank_map_mkQ_add_enatRank h

lemma relativeRationalRank_le : v.relativeRationalRank H ≤ v.rationalRank :=
  Submodule.enatRank_map_le v.valueGroup H.mkQ

lemma valueGroup_map_mkQ : v.valueGroup.map H.mkQ =
    Submodule.span ℤ (range (H.mkQ ∘ v.value)) := by
  rw [valueGroup, Submodule.map_span, range_comp]

variable (R : Type*) [CommRing R] [Nontrivial R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded]
  (G : Grading (Γ ⧸ H) v.AssociatedGraded) [G.DegreeZeroScalars R]
  (h : ∀ x, G.HasDegree (H.mkQ (v.value x)) (v.principalSymbol x))
include h

lemma relativeRationalRank_le_enatTrdeg_graded :
    v.relativeRationalRank H ≤ enatTrdeg R v.AssociatedGraded := by
  rw [relativeRationalRank, v.valueGroup_map_mkQ]
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range ℤ (H.mkQ ∘ v.value)
  refine hc.ge.trans ?_
  have hai : AlgebraicIndependent R (v.principalSymbol ∘ ((↑) : s → A)) := by
    refine G.algebraicIndependent R (fun i => h _) ?_ hs
    intro i hi
    apply hs.ne_zero i
    simp [value, v.principalSymbol_eq_zero.mp hi]
  exact card_le_enatTrdeg hai

lemma encard_mkQ_value_le :
    (range (H.mkQ ∘ v.value)).encard ≤ enatRank R v.AssociatedGraded := by
  let s := range (H.mkQ ∘ v.value)
  have he (d : s) : ∃ z, G.HasDegree d.val z ∧ z ≠ 0 := by
    obtain ⟨a, ha⟩ := d.property
    obtain ⟨b, hb⟩ := v.mem_range_value_iff.mp (mem_range_self a)
    rw [← ha, comp_apply, ← v.value_eq hb]
    exact ⟨_, h b, v.principalSymbol_eq_zero.not.mpr (by rw [hb]; exact WithBot.coe_ne_bot)⟩
  choose z hz hn using he
  exact LinearIndependent.card_le_enatRank (G.linearIndependent_of_injective R hz hn Subtype.val_injective)

lemma fg_valueGroup_of_enatRank_lt_top (hfin : enatRank R v.AssociatedGraded < ⊤)
    (hfg : H.FG) (hle : H ≤ v.valueGroup) :
    v.valueGroup.FG := by
  apply Submodule.fg_of_fg_map_of_fg_inf_ker H.mkQ
  · rw [v.valueGroup_map_mkQ]
    exact Submodule.fg_span (encard_lt_top_iff.mp ((v.encard_mkQ_value_le H R G h).trans_lt hfin))
  · rwa [Submodule.ker_mkQ, inf_eq_right.mpr hle]

variable [Algebra.IsAlgebraic R v.AssociatedGraded]
include R

omit [Nontrivial R] in
lemma exists_nsmul_value_mem (x : A) : ∃ n : ℕ, 0 < n ∧ n • v.value x ∈ H := by
  by_cases hx : v x = ⊥
  · exact ⟨1, by simp, by simp [value, hx]⟩
  obtain ⟨n, hn, e⟩ := G.exists_nsmul_eq_zero (h x) (v.principalSymbol_eq_zero.not.mpr hx)
    (Algebra.IsAlgebraic.isAlgebraic (R := R) _)
  rw [← map_nsmul] at e
  exact ⟨n, hn, (Submodule.Quotient.mk_eq_zero _).mp e⟩

omit [Nontrivial R] in
lemma rationalSpan_le_of_graded_isAlgebraic [Module ℚ Γ] :
    v.rationalSpan ≤ Submodule.span ℚ (H : Set Γ) := by
  rw [v.rationalSpan_le_iff]
  intro x
  rw [mem_span_rat_iff, Submodule.span_eq]
  exact v.exists_nsmul_value_mem H R G h x

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.RelativeRank


-- >>> OAI.RingTheory.LogValuation.AbhyankarExtension
section
/-!
# Abhyankar inequalities for extensions and comparisons

If a valuation extends to a larger domain, the increase in graded
transcendence degree is at most the relative transcendence degree.
Localization preserves graded transcendence degree, as do algebraic
extensions of faithfully valued domains.

For comparable valuations, agreement on the values of lifts of a graded
transcendence basis forces either equality or a strict increase in graded
transcendence degree. The lifts can be chosen in any subalgebra with the
given fraction field.
-/

section

open Function Set
open scoped nonZeroDivisors

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A B Γ ι : Type*} [CommRing A] [CommRing B]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) (w : LogValuation B Γ)

private lemma nontrivial_of_logValuation (u : LogValuation A Γ) : Nontrivial A := by
  exact ⟨0, 1, fun e => by simpa using congrArg u e⟩

/-! ## Inequalities for extensions -/

section Extension

variable [Algebra A B] (h : ∀ a, w (algebraMap A B a) = v a)
include h

lemma faithfulSMul_of_faithful [v.Faithful] : FaithfulSMul A B := by
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro a ha
  rw [← v.eq_bot_iff, ← h, ha, w.map_zero]

lemma graded_principalSymbol_smul (a : A) (b : B) :
    letI := v.gradedAlgebra w h
    w.principalSymbol (a • b) = v.principalSymbol a • w.principalSymbol b := by
  let := v.gradedAlgebra w h
  change w.principalSymbol (a • b) = v.principalSymbol a • w.principalSymbol b
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, v.gradedAlgebra_algebraMap_principalSymbol w h]

lemma map_sum_eq_sup_relative {x : ι → B} (s : Finset ι) (c : ι → A) :
    letI := v.gradedAlgebra w h
    LinearIndependent v.AssociatedGraded (w.principalSymbol ∘ x) →
      w (∑ i ∈ s, c i • x i) = s.sup (fun i => w (c i • x i)) := by
  let := v.gradedAlgebra w h
  intro hx
  exact w.map_sum_eq_sup_of_linearIndependent hx fun i _ =>
    ⟨_, v.graded_principalSymbol_smul w h (c i) _⟩

section

variable [v.Faithful]

lemma linearIndependent_of_principalSymbol_relative {x : ι → B} :
    letI := v.gradedAlgebra w h
    LinearIndependent v.AssociatedGraded (w.principalSymbol ∘ x) → LinearIndependent A x := by
  let := v.gradedAlgebra w h
  intro hx
  rw [linearIndependent_iff']
  intro s c hs i hi
  have e := v.map_sum_eq_sup_relative w h s c hx
  rw [hs, w.map_zero] at e
  have hz := bot_unique (Finset.sup_le_iff.mp e.ge i hi)
  rw [Algebra.smul_def, w.map_mul, h, WithBot.add_eq_bot] at hz
  exact v.eq_bot_iff.mp (hz.resolve_right (w.principalSymbol_eq_zero.not.mp (hx.ne_zero i)))

lemma algebraicIndependent_of_principalSymbol_relative {x : ι → B} :
    letI := v.gradedAlgebra w h
    AlgebraicIndependent v.AssociatedGraded (w.principalSymbol ∘ x) → AlgebraicIndependent A x := by
  let := v.gradedAlgebra w h
  intro hx
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct]
  refine v.linearIndependent_of_principalSymbol_relative w h ?_
  have e : w.principalSymbol ∘ monomialProduct x = monomialProduct (w.principalSymbol ∘ x) :=
    funext (map_monomialProduct w.principalSymbol x)
  rw [e]
  exact AlgebraicIndependent.linearIndependent_monomialProduct hx

lemma enatRank_graded_relative_le :
    letI := v.gradedAlgebra w h
    enatRank v.AssociatedGraded w.AssociatedGraded ≤ enatRank A B := by
  let := v.gradedAlgebra w h
  change enatRank v.AssociatedGraded w.AssociatedGraded ≤ _
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range v.AssociatedGraded w.principalSymbol
  rw [w.span_range_principalSymbol, enatRank_top] at hc
  have := nontrivial_of_logValuation v
  exact hc.ge.trans
    (LinearIndependent.card_le_enatRank (v.linearIndependent_of_principalSymbol_relative w h hs))

lemma enatTrdeg_graded_relative_le :
    letI := v.gradedAlgebra w h
    enatTrdeg v.AssociatedGraded w.AssociatedGraded ≤ enatTrdeg A B := by
  let := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  obtain ⟨s, hs⟩ := w.exists_isTranscendenceBasis_principalSymbol v.AssociatedGraded
  have := nontrivial_of_logValuation v
  exact (enatTrdeg_eq_card hs).le.trans
    (card_le_enatTrdeg (v.algebraicIndependent_of_principalSymbol_relative w h hs.1))

lemma isAlgebraic_graded [Algebra.IsAlgebraic A B] :
    letI := v.gradedAlgebra w h
    Algebra.IsAlgebraic v.AssociatedGraded w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  enatTrdeg_eq_zero_iff.mp (bot_unique
    ((v.enatTrdeg_graded_relative_le w h).trans (enatTrdeg_eq_zero A B).le))

end

/-! ### Value groups -/

section Value

lemma regrade_valueGroup_base :
    letI := v.gradedAlgebra w h
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom).DegreeZeroScalars v.AssociatedGraded := by
  let := v.gradedAlgebra w h
  constructor
  intro z
  induction z using v.principalSymbol_induction with
  | principalSymbol x =>
    have e : v.valueGroup.mkQ.toAddMonoidHom (v.value x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (v.value_mem_valueGroup x)
    rw [← e]
    exact (v.gradedAlgebra_respects w h (v.hasDegree_principalSymbol x)).regrade _
  | add _ _ a b => rw [map_add]; exact a.add b

lemma relativeRationalRank_le_relative :
    letI := v.gradedAlgebra w h
    w.relativeRationalRank v.valueGroup ≤ enatTrdeg v.AssociatedGraded w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  w.relativeRationalRank_le_enatTrdeg_graded v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)

lemma relativeRationalRank_add_rationalRank :
    w.relativeRationalRank v.valueGroup + v.rationalRank = w.rationalRank :=
  w.relativeRationalRank_add_enatRank _ (v.valueGroup_le w h)

variable [v.Faithful]

lemma relativeRationalRank_le_enatTrdeg : w.relativeRationalRank v.valueGroup ≤ enatTrdeg A B :=
  (v.relativeRationalRank_le_relative w h).trans (v.enatTrdeg_graded_relative_le w h)

lemma rationalRank_le_add : w.rationalRank ≤ v.rationalRank + enatTrdeg A B := by
  rw [← v.relativeRationalRank_add_rationalRank w h, add_comm]
  exact add_le_add le_rfl (v.relativeRationalRank_le_enatTrdeg w h)

lemma encard_valueGroup_quotient_le :
    (range (v.valueGroup.mkQ ∘ w.value)).encard ≤ enatRank A B :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  (w.encard_mkQ_value_le v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)).trans (v.enatRank_graded_relative_le w h)

lemma fg_valueGroup_extension (hfin : enatRank A B < ⊤) (hv : v.valueGroup.FG) :
    w.valueGroup.FG :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  w.fg_valueGroup_of_enatRank_lt_top v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)
    ((v.enatRank_graded_relative_le w h).trans_lt hfin) hv (v.valueGroup_le w h)

variable [Algebra.IsAlgebraic A B]

lemma rationalRank_eq_of_isAlgebraic : w.rationalRank = v.rationalRank := by
  refine le_antisymm ?_ (v.rationalRank_mono w h)
  simpa only [enatTrdeg_eq_zero A B, add_zero] using v.rationalRank_le_add w h

lemma exists_nsmul_value_mem_valueGroup (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • w.value b ∈ v.valueGroup :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  have := v.isAlgebraic_graded w h
  w.exists_nsmul_value_mem v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _) b

lemma rationalSpan_eq_of_isAlgebraic [Module ℚ Γ] : w.rationalSpan = v.rationalSpan :=
  le_antisymm (w.rationalSpan_le_iff.mpr fun b => v.mem_rationalSpan_iff.mpr
    (v.exists_nsmul_value_mem_valueGroup w h b)) (v.rationalSpan_le w h)

end Value

lemma valueGroup_of_isLocalization (S : Submonoid A) [IsLocalization S B] : w.valueGroup = v.valueGroup := by
  refine le_antisymm (w.valueGroup_le_iff.mpr fun b => ?_) (v.valueGroup_le w h)
  by_cases hb : w b = ⊥
  · simp [value, hb]
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj S b
  have hs : v s ≠ ⊥ := h s ▸ w.ne_bot_of_isUnit (IsLocalization.map_units B s)
  have he : v a = ↑(w.value b + v.value s) := by
    rw [← h, ← ha, w.map_mul, h, w.eq_value_of_ne_bot hb, v.eq_value_of_ne_bot hs,
      WithBot.coe_add]
  exact (v.valueGroup.add_mem_iff_left (v.value_mem_valueGroup s)).mp (v.mem_valueGroup_of_apply_eq he)

/-! ### Consequences for absolute transcendence degree -/

variable (k : Type*) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
  [v.Trivial k] [w.Trivial k]

lemma enatTrdeg_graded_add_eq :
    letI := v.gradedAlgebra w h
    enatTrdeg k v.AssociatedGraded + enatTrdeg v.AssociatedGraded w.AssociatedGraded =
      enatTrdeg k w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.gradedAlgebra_isScalarTower w h k
  enatTrdeg_add_eq k v.AssociatedGraded w.AssociatedGraded

lemma enatTrdeg_graded_mono : enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded := by
  rw [← v.enatTrdeg_graded_add_eq w h]
  exact le_self_add

lemma enatTrdeg_graded_le_add [v.Faithful] :
    enatTrdeg k w.AssociatedGraded ≤ enatTrdeg k v.AssociatedGraded + enatTrdeg A B := by
  rw [← v.enatTrdeg_graded_add_eq w h]
  exact add_le_add le_rfl (v.enatTrdeg_graded_relative_le w h)

lemma enatTrdeg_graded_eq_of_isAlgebraic [v.Faithful] [Algebra.IsAlgebraic A B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded := by
  refine le_antisymm ?_ (v.enatTrdeg_graded_mono w h k)
  simpa only [enatTrdeg_eq_zero A B, add_zero] using v.enatTrdeg_graded_le_add w h k

lemma enatTrdeg_graded_of_isLocalization (S : Submonoid A) [IsLocalization S B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.gradedAlgebra_isScalarTower w h k
  have := v.isLocalization_gradedAlgebra w h S
  have := IsLocalization.isAlgebraic w.AssociatedGraded (S.map v.principalSymbol)
  enatTrdeg_eq_of_isAlgebraic k v.AssociatedGraded w.AssociatedGraded

lemma enatTrdeg_graded_of_isFractionRing [IsFractionRing A B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded :=
  v.enatTrdeg_graded_of_isLocalization w h k A⁰

lemma isAbhyankar_iff_of_isLocalization [IsDomain A]
    (S : Submonoid A) [IsLocalization S B] (hS : S ≤ A⁰) :
    w.IsAbhyankar k ↔ v.IsAbhyankar k := by
  unfold IsAbhyankar
  rw [v.enatTrdeg_graded_of_isLocalization w h k S, enatTrdeg_of_isLocalization k A B S hS]

lemma isAbhyankar_iff_of_isFractionRing [IsDomain A] [IsFractionRing A B] :
    w.IsAbhyankar k ↔ v.IsAbhyankar k :=
  v.isAbhyankar_iff_of_isLocalization w h k A⁰ le_rfl

lemma isAbhyankar_iff_of_isAlgebraic
    [v.Faithful] [NoZeroDivisors B] [Algebra.IsAlgebraic A B] :
    w.IsAbhyankar k ↔ v.IsAbhyankar k := by
  have := v.faithfulSMul_of_faithful w h
  unfold IsAbhyankar
  rw [v.enatTrdeg_graded_eq_of_isAlgebraic w h, enatTrdeg_eq_of_isAlgebraic k A B]

lemma isAbhyankar_of_extension [v.Faithful] (hw : w.IsAbhyankar k)
    (hfin : enatTrdeg A B < ⊤) : v.IsAbhyankar k := by
  have := v.faithfulSMul_of_faithful w h
  have := nontrivial_of_logValuation v
  apply v.isAbhyankar_of_le
  rw [← ENat.add_le_add_iff_right hfin.ne]
  exact (enatTrdeg_add_le k A B).trans (hw.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_le_add w h k))

end Extension

/-! ## Comparison and markings

A bounded homomorphism induces a homomorphism on associated graded rings. If
finitely many symbols retain their values and are algebraically independent
after mapping, and their number reaches the transcendence degree of the source
graded ring, that homomorphism must be injective: thus the valuation pulls back
exactly. Apply especially to comparable valuations, on the ring itself or on
a subalgebra with the same fraction field.
-/

variable {k : Type*} [Field k] [Algebra k A] [Algebra k B]
  [v.Trivial k] [w.Trivial k] {x : ι → A}

section

variable (f : A →ₐ[k] B) (h : ∀ a, w (f a) ≤ v a)
  (he : ∀ i, w (f (x i)) = v (x i))
include h he

lemma gradedAlgHom_comp_principalSymbol :
    v.gradedAlgHom w f h ∘ v.principalSymbol ∘ x = w.principalSymbol ∘ f ∘ x :=
  funext fun i => v.gradedMap_principalSymbol w f.toRingHom h (he i)

lemma linearIndependent_principalSymbol_of_comp (hx : LinearIndependent k (w.principalSymbol ∘ f ∘ x)) :
    LinearIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact .of_comp (v.gradedAlgHom w f h).toLinearMap hx

lemma algebraicIndependent_principalSymbol_of_comp (hx : AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x)) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact hx.of_comp _

lemma comp_eq_of_independent_symbols [Finite ι]
    (hx : AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x))
    (hc : enatTrdeg k v.AssociatedGraded ≤ ENat.card ι) :
    ∀ a, w (f a) = v a := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact (v.gradedMap_injective_iff w f.toRingHom h).mp
    (injective_of_algebraicIndependent _ hx hc)

end

section

variable (f : A →ₐ[k] B) (h : ∀ a, w (f a) = v a)
include h

lemma linearIndependent_principalSymbol_comp :
    LinearIndependent k (w.principalSymbol ∘ f ∘ x) ↔ LinearIndependent k (v.principalSymbol ∘ x) := by
  refine ⟨v.linearIndependent_principalSymbol_of_comp w f (fun _ => (h _).le) (fun _ => h _), ?_⟩
  rw [← v.gradedAlgHom_comp_principalSymbol w f (fun _ => (h _).le) (fun _ => h _)]
  intro hx
  exact hx.map' (v.gradedAlgHom w f (fun _ => (h _).le)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (v.gradedMap_injective w f.toRingHom h))

lemma algebraicIndependent_principalSymbol_comp :
    AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x) ↔ AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  refine ⟨v.algebraicIndependent_principalSymbol_of_comp w f (fun _ => (h _).le) (fun _ => h _), ?_⟩
  rw [← v.gradedAlgHom_comp_principalSymbol w f (fun _ => (h _).le) (fun _ => h _)]
  intro hx
  exact hx.map (v.gradedMap_injective w f.toRingHom h).injOn

lemma enatTrdeg_graded_le_of_comp :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded :=
  enatTrdeg_le_of_injective (v.gradedAlgHom w f (fun _ => (h _).le))
    (v.gradedMap_injective w f.toRingHom h)

end

section

variable (u : LogValuation A Γ) [u.Trivial k] (hle : v ≤ u)
  (he : ∀ i, v (x i) = u (x i))
include hle he

lemma linearIndependent_principalSymbol_mono (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k (u.principalSymbol ∘ x) :=
  u.linearIndependent_principalSymbol_of_comp v (.id k A) hle he hx

lemma algebraicIndependent_principalSymbol_mono (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (u.principalSymbol ∘ x) :=
  u.algebraicIndependent_principalSymbol_of_comp v (.id k A) hle he hx

lemma eq_of_independent_symbols [Finite ι] (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    (hc : enatTrdeg k u.AssociatedGraded ≤ ENat.card ι) :
    v = u :=
  ext (u.comp_eq_of_independent_symbols v (.id k A) hle he hx hc)

lemma enatTrdeg_graded_lt_of_basis [Finite ι] (hx : IsTranscendenceBasis k (v.principalSymbol ∘ x)) (hne : v ≠ u) :
    enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  rw [enatTrdeg_eq_card hx]
  exact lt_of_not_ge fun hc => hne (v.eq_of_independent_symbols u hle he hx.1 hc)

end

/-- Agreement on finitely many values forces a strict increase of graded transcendence
degree for every strictly larger valuation. -/
lemma exists_finite_test_graded_trdeg (hfin : enatTrdeg k v.AssociatedGraded < ⊤) :
    ∃ s : Set A, s.Finite ∧
      ∀ (u : LogValuation A Γ) [u.Trivial k], v ≤ u → EqOn v u s → v ≠ u →
        enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  obtain ⟨x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (ENat.natCast_toNat hfin.ne).symm
  exact ⟨range x, finite_range _, fun u _ hle he =>
    v.enatTrdeg_graded_lt_of_basis u hle (fun i => he (mem_range_self i)) hx⟩

section

variable (S : Subalgebra k A)

lemma algebraicIndependent_principalSymbol_on (u : LogValuation A Γ) [u.Trivial k]
    (hle : ∀ a ∈ S, v a ≤ u a) (hm : ∀ i, x i ∈ S)
    (he : ∀ i, v (x i) = u (x i))
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (u.principalSymbol ∘ x) :=
  let y (i : ι) : S := ⟨x i, hm i⟩
  let u' := u.comap (algebraMap S A)
  (u'.algebraicIndependent_principalSymbol_comp u S.val (fun _ => rfl) (x := y)).mpr
    (u'.algebraicIndependent_principalSymbol_of_comp v S.val (fun a => hle _ a.property) he hx)

variable [IsFractionRing S A]

lemma eq_of_independent_symbols_on (u : LogValuation A Γ) [u.Trivial k] [Finite ι]
    (hle : ∀ a ∈ S, v a ≤ u a) (hm : ∀ i, x i ∈ S)
    (he : ∀ i, v (x i) = u (x i))
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    (hc : enatTrdeg k u.AssociatedGraded ≤ ENat.card ι) :
    v = u :=
  let u' := u.comap (algebraMap S A)
  fraction_ext S (u'.comp_eq_of_independent_symbols v S.val (x := fun i => ⟨x i, hm i⟩)
    (fun a => hle _ a.property) he hx ((u'.enatTrdeg_graded_mono u (fun _ => rfl) k).trans hc))

lemma exists_algebraicIndependent_principalSymbol_subalgebra {n : ℕ}
    (h : n ≤ enatTrdeg k v.AssociatedGraded) :
    ∃ x : Fin n → A, (∀ i, x i ∈ S) ∧ AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  let v' := v.comap (algebraMap S A)
  rw [v'.enatTrdeg_graded_of_isFractionRing v (fun _ => rfl)] at h
  obtain ⟨y, hy⟩ := v'.natCast_le_enatTrdeg_graded_iff.mp h
  exact ⟨_, fun i => (y i).property,
    (v'.algebraicIndependent_principalSymbol_comp v S.val (fun _ => rfl)).mpr hy⟩

/-- The finite test for strict increase of graded transcendence degree also works
when domination is assumed only on a subalgebra with the given fraction field. -/
lemma exists_finite_test_graded_trdeg_on (hfin : enatTrdeg k v.AssociatedGraded < ⊤) :
    ∃ s : Set A, s.Finite ∧ s ⊆ S ∧
      ∀ (u : LogValuation A Γ) [u.Trivial k], (∀ a ∈ S, v a ≤ u a) → EqOn v u s → v ≠ u →
        enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  obtain ⟨x, hm, hx⟩ := v.exists_algebraicIndependent_principalSymbol_subalgebra S
    (ENat.natCast_toNat hfin.ne).le
  refine ⟨_, finite_range x, range_subset_iff.mpr hm,
    fun u _ hle he hn => lt_of_not_ge fun hc => ?_⟩
  exact hn (v.eq_of_independent_symbols_on S u hle hm (fun i => he (mem_range_self i)) hx
    (by simpa [ENat.natCast_toNat hfin.ne]))

omit [v.Trivial k] in
lemma valueGroup_eq_span_subalgebra :
    v.valueGroup = Submodule.span ℤ (v.value '' (S : Set A)) := by
  rw [((v.comap (algebraMap S A)).valueGroup_of_isLocalization v (fun _ => rfl) S⁰)]
  change Submodule.span ℤ (range (v.value ∘ ((↑) : S → A))) = _
  rw [range_comp, Subtype.range_coe]

omit [v.Trivial k] in
lemma rationalSpan_eq_span_subalgebra [Module ℚ Γ] :
    v.rationalSpan = Submodule.span ℚ (v.value '' (S : Set A)) := by
  rw [← span_valueGroup, v.valueGroup_eq_span_subalgebra S]
  exact Submodule.span_span_of_tower _ _ _

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.AbhyankarExtension


-- >>> OAI.RingTheory.LogValuation.FiniteGeneration
section
/-!
# Finite generation at equality

For a valuation on a domain whose field of fractions is a finitely generated
extension of the ground field, equality in the transcendence-degree inequality
implies the same finite-generation property on the graded side.
Consequently, the value group is finitely generated as well.

Indeed, for a transcendence basis that is also one upon taking symbols,
the generic degree of the graded ring over the polynomial ring on these symbols
is bounded by the generic degree of the original ring over the polynomial ring
on these elements. This is another application of lifting linear independence,
now for the monomial families multiplied by other symbols.
-/

section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ k ι : Type*} [CommRing A] [Field k] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) [v.Trivial k] {x : ι → A}

lemma linearIndependent_adjoin_of_principalSymbol (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    {κ : Type*} {y : κ → A}
    (hy : LinearIndependent (Algebra.adjoin k (range (v.principalSymbol ∘ x))) (v.principalSymbol ∘ y)) :
    LinearIndependent (Algebra.adjoin k (range x)) y := by
  rw [AlgebraicIndependent.linearIndependent_adjoin_iff (v.algebraicIndependent_of_principalSymbol hx)]
  apply v.linearIndependent_of_principalSymbol
  simpa only [comp_def, map_mul, map_monomialProduct] using
    (AlgebraicIndependent.linearIndependent_adjoin_iff hx _).mp hy

lemma enatRank_graded_adjoin_le (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    enatRank (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.AssociatedGraded ≤
      enatRank (Algebra.adjoin k (range x)) A := by
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range
    (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.principalSymbol
  rw [v.span_range_principalSymbol, enatRank_top] at hc
  rw [← hc]
  have : Nontrivial A := ⟨0, 1, fun e => by simpa using congrArg v e⟩
  exact LinearIndependent.card_le_enatRank (v.linearIndependent_adjoin_of_principalSymbol hx hs)

lemma fg_valueGroup_of_adjoin [Finite ι]
    (h : enatRank (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.AssociatedGraded < ⊤) :
      v.valueGroup.FG := by
  let H := Submodule.span ℤ (range (v.value ∘ x))
  have hH : H ≤ v.valueGroup := Submodule.span_mono (range_comp_subset_range _ _)
  let G := v.grading.regrade H.mkQ.toAddMonoidHom
  have hdeg (a : A) : G.HasDegree (H.mkQ (v.value a)) (v.principalSymbol a) :=
    (v.hasDegree_principalSymbol a).regrade _
  have : G.DegreeZeroScalars (Algebra.adjoin k (range (v.principalSymbol ∘ x))) := by
    refine G.degreeZeroScalars_adjoin k ?_
    rintro _ ⟨i, rfl⟩
    have e : H.mkQ (v.value (x i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (mem_range_self i))
    rw [← e]
    exact hdeg _
  exact v.fg_valueGroup_of_enatRank_lt_top H _ G hdeg h (Submodule.fg_span (finite_range _)) hH

lemma fg_valueGroup_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    v.valueGroup.FG := by
  have hfin : enatTrdeg k v.AssociatedGraded < ⊤ := by
    rw [← enatTrdeg_fractionRing]
    exact enatTrdeg_lt_top _ _
  obtain ⟨_x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (ENat.natCast_toNat hfin.ne).symm
  exact v.fg_valueGroup_of_adjoin ((essFiniteType_fractionRing_iff_of_isTranscendenceBasis hx).mp h)

variable (k) in
lemma finite_rationalSpan [Algebra.EssFiniteType k A] [Module ℚ Γ] : Module.Finite ℚ v.rationalSpan :=
  v.rationalRank_lt_top_iff.mp (v.rationalRank_lt_top (enatTrdeg_lt_top k A))

namespace IsAbhyankar

variable {v} [IsDomain A] (hv : v.IsAbhyankar k)
include hv

lemma essFiniteType_fractionRing_graded_of_fractionRing (h : Algebra.EssFiniteType k (FractionRing A)) :
    Algebra.EssFiniteType k (FractionRing v.AssociatedGraded) := by
  have hfin : enatTrdeg k A < ⊤ := by
    rw [← enatTrdeg_fractionRing]
    exact enatTrdeg_lt_top _ _
  obtain ⟨_n, _x, hx, hy⟩ := hv.exists_basis hfin
  exact (essFiniteType_fractionRing_iff_of_isTranscendenceBasis hy).mpr
    ((v.enatRank_graded_adjoin_le hy.1).trans_lt
      ((essFiniteType_fractionRing_iff_of_isTranscendenceBasis hx).mp h))

variable [Algebra.EssFiniteType k A]

lemma essFiniteType_fractionRing_graded : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded) :=
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  hv.essFiniteType_fractionRing_graded_of_fractionRing (.comp k A _)

lemma fg_valueGroup : v.valueGroup.FG :=
  v.fg_valueGroup_of_essFiniteType hv.essFiniteType_fractionRing_graded

end IsAbhyankar

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.FiniteGeneration


-- >>> OAI.RingTheory.LogValuation.OrthogonalPBasis
section
/-!
# Orthogonal p-bases at Abhyankar valuations

For a function field over a perfect field, the Abhyankar condition
is equivalent to admitting an orthogonal p-basis:
an orthogonal p-basis gives a transcendence basis of symbols;
conversely, in the Abhyankar case the graded-fractions field has
full p-rank, yielding such a p-basis even in a given model.
-/

section

open OAI.RingTheory.Dimension OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {K Γ k : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Field k] [Algebra k K]
  {v : LogValuation K Γ} [v.Trivial k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

section

variable [Algebra.EssFiniteType k K]

theorem IsAbhyankar.pRank_graded_eq (hv : v.IsAbhyankar k) :
    pRank p (FractionRing v.AssociatedGraded) = pRank p K := by
  have := hv.essFiniteType_fractionRing_graded
  rw [pRank_eq_add_enatTrdeg p k, pRank_eq_add_enatTrdeg p k K, enatTrdeg_fractionRing, hv.enatTrdeg_graded]

variable [PerfectRing k p]

variable {p} (k) in
theorem OrthogonalPMonomials.isAbhyankar {ι : Type*} [Finite ι] {x : ι → K}
    (h : v.OrthogonalPMonomials p x) (hx : IsPBasis p x) : v.IsAbhyankar k := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact v.isAbhyankar_of_isTranscendenceBasis (hx.isTranscendenceBasis k)
    (h.algebraicIndependent k hx.ne_zero)

theorem IsAbhyankar.exists_orthogonal_pBasis_of_essFiniteType (hv : v.IsAbhyankar k)
    (A : Subalgebra k K) [IsFractionRing A K] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis p x ∧ v.OrthogonalPMonomials p x ∧ ∀ i, x i ∈ A := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hn : ((enatTrdeg k K).toNat : ℕ∞) = pRank p K := by
    rw [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne, pRank_eq_enatTrdeg p k]
  obtain ⟨x, hx, ho, hm⟩ := exists_independent_orthogonalPMonomials_mem A
    (hn.trans (hv.pRank_graded_eq p).symm).le
  refine ⟨x, hx.isPBasis (by rw [Nat.card_fin, hn]), ho, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hm i
  exact hz ▸ z.property

end

/-- An Abhyankar valuation admits an orthogonal p-basis with entries in any
finitely generated model of the function field. -/
theorem IsAbhyankar.exists_orthogonal_pBasis [PerfectRing k p] (hv : v.IsAbhyankar k)
    (A : Subalgebra k K) [IsFractionRing A K] [Algebra.FiniteType k A] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis p x ∧ v.OrthogonalPMonomials p x ∧ ∀ i, x i ∈ A := by
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  exact IsAbhyankar.exists_orthogonal_pBasis_of_essFiniteType p hv A

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.OrthogonalPBasis

