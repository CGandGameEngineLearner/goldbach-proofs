import Mathlib

namespace GD

variable {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω]

open Polynomial in
private theorem constFrob [Fintype k] {a : Ω} (ha : a ^ Fintype.card k = a) :
    ∃ c : k, algebraMap k Ω c = a := by
  have hs : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_X Fintype.one_lt_card,
      FiniteField.roots_X_pow_card_sub_X k, ← Finset.card_def, Finset.card_univ]
  apply hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card)
    (i := algebraMap k Ω)
  simp [IsRoot.def, ha]

private theorem fixedLI [Fintype k] (B : IntermediateField k Ω) (σ : Ω ≃ₐ[k] Ω)
    (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (u : I → Ω) (hu : ∀ i, σ (u i) = u i)
    (hl : LinearIndependent k u) : LinearIndependent B u := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro g hg
    by_cases h0 : g i = 0
    · rw [Finset.sum_insert hi, h0, zero_smul, zero_add] at hg
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h0
      · exact ih g hg j hj
    let b : I → B := fun j => (g i)⁻¹ * g j
    have hbi : b i = 1 := inv_mul_cancel₀ h0
    have hsum : ∑ j ∈ insert i s, b j • u j = 0 := by
      simp only [b, mul_smul, ← Finset.smul_sum, hg, smul_zero]
    have hsum' : ∑ j ∈ insert i s, (b j ^ Fintype.card k) • u j = 0 := by
      have he := congrArg σ hsum
      rw [map_sum, map_zero] at he
      refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) he
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hu, map_pow]
      exact congrArg (fun x => x * u j) (hb (b j).val (b j).property).symm
    have hd : ∑ j ∈ s, (b j ^ Fintype.card k - b j) • u j = 0 := by
      have hh : ∑ j ∈ insert i s, (b j ^ Fintype.card k - b j) • u j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hsum, hsum', sub_self]
      simpa [Finset.sum_insert hi, hbi] using hh
    have heq (j) (hj : j ∈ insert i s) : b j ^ Fintype.card k = b j := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hbi,one_pow]
      · exact sub_eq_zero.mp (ih _ hd j hj)
    have hc (j) (hj : j ∈ insert i s) : ∃ a : k, algebraMap k B a = b j :=
      constFrob (heq j hj)
    choose! c hc using hc
    have he : ∑ j ∈ insert i s, c j • u j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl (fun j hj => ?_)) hsum
      rw [← hc j hj, algebraMap_smul]
    have hz := linearIndependent_iff'.mp hl _ _ he i (Finset.mem_insert_self i s)
    have ho := hc i (Finset.mem_insert_self i s)
    rw [hz,map_zero,hbi] at ho
    exact (zero_ne_one ho).elim

open MvPolynomial in
private theorem indMon (x : I → Ω) :
    AlgebraicIndependent k x ↔
      LinearIndependent k (fun d : I →₀ ℕ => d.prod fun i n => x i ^ n) := by
  classical
  rw [algebraicIndependent_iff, linearIndependent_iff']
  constructor
  · intro h s c he i hi
    have hp : (∑ j ∈ s, monomial j (c j) : MvPolynomial I k) = 0 := by
      apply h
      simpa only [map_sum, aeval_monomial, Algebra.smul_def] using he
    have hi' := congrArg (fun p : MvPolynomial I k => p.coeff i) hp
    simpa [coeff_sum, coeff_monomial, hi] using hi'
  · intro h p hp
    have hs : ∑ j ∈ p.support, p.coeff j • (j.prod fun i n => x i ^ n) = 0 := by
      rw [p.as_sum] at hp
      simpa only [map_sum, aeval_monomial, Algebra.smul_def] using hp
    apply MvPolynomial.ext
    intro d
    change p.coeff d = 0
    by_contra hd
    exact hd (h p.support p.coeff hs d (mem_support_iff.mpr hd))

theorem fixedLeg [Fintype k] (B : IntermediateField k Ω) (t z : Ω)
    (ht : Transcendental B t) (ha : IsAlgebraic (Algebra.adjoin B {t}) z)
    (σ : Ω ≃ₐ[k] Ω) (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (hs : σ t = t)
    (hz : σ z = z) : IsAlgebraic (Algebra.adjoin k {t}) z := by
  by_contra h
  let y := fun _ : Unit => t
  let x := fun i : Option Unit => i.elim z y
  have hfix : ∀ i, σ (x i) = x i := by
    rintro (_|u)
    · exact hz
    · exact hs
  have hy : AlgebraicIndependent k y :=
    (algebraicIndependent_singleton_iff ()).mpr (ht.of_tower_top (K := k))
  have hx : AlgebraicIndependent k x := by
    apply (hy.option_iff_transcendental z).mpr
    rw [show Set.range y = {t} from Set.range_const]
    exact h
  have hx' : AlgebraicIndependent B x := by
    refine (indMon _).mpr (fixedLI B σ hb _ (fun d => ?_) ((indMon _).mp hx))
    simp only [Finsupp.prod, map_prod, map_pow, hfix]
  have htr := (AlgebraicIndependent.option_iff (x := y) (a := z) (R := B)).mp hx'
  rw [show Set.range y = {t} from Set.range_const] at htr
  exact htr.2 ha

end GD
