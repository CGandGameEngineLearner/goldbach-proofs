import Lib.ClassField.Global.QuadraticHeckeFamily

/-!
# Hilbert reciprocity for a totally negative first argument

Team C's `New.finprod_hilbertSymbol_eq_one` is the product formula `∏_{v ∤ ∞} (a, b)_v = 1` for a
totally positive `a`.  For a **totally negative** `a` the real places contribute the signs of `b`:

`∏_{v ∤ ∞} (a, b)_v = 1 ↔ 0 < N_{K/ℚ}(b)`   (`New.finprod_hilbertSymbol_eq_one_iff_of_neg`),

from the sign law `New.abelianLift_artinMap_principalIdele_eq_one_iff` of Artin reciprocity: the
character of `K(√a)/K` is nontrivial on every complex conjugation
(`New.quadQZChar_ne_zero_of_isComplexConj`).

Consumer: the quadratic character `χ_V(t) = (-s₂/s₁, t)` of a positive definite binary form
`s₁ x² + s₂ z²` (Yuan–Zhang §6.1; the scalar of `r(m(t))` in the Weil representation) has a
totally negative first argument; this formula is the invariance of the theta series under the
rational diagonal matrices.
-/

namespace New

open NumberField QZ QZChar Cohomology Subgroup WithZero Filter Topology

open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]

/-- An element of `ℚ/ℤ` (written multiplicatively) of square one is `1` or the class of `1/2`. -/
private lemma eq_one_or_half_of_sq {y : Multiplicative QZ} (hy : y ^ 2 = 1) :
    y = 1 ∨ y = Multiplicative.ofAdd (ofZMod 2 1) := by
  have h2 : (2 : ℕ) • y.toAdd = 0 := by
    rw [two_nsmul]
    simpa [sq] using congrArg Multiplicative.toAdd hy
  obtain ⟨x, hx⟩ := exists_ofZMod h2
  fin_cases x
  · left
    exact Multiplicative.toAdd.injective (by
      have h0 : ofZMod 2 (0 : ZMod 2) = y.toAdd := hx
      rw [map_zero] at h0
      exact h0.symm)
  · right
    exact Multiplicative.toAdd.injective hx.symm

/-- The sign `±1` of an element of square one of `ℚ/ℤ` is multiplicative. -/
private lemma sign_mul_of_sq {y₁ y₂ : Multiplicative QZ} (hy₁ : y₁ ^ 2 = 1) (hy₂ : y₂ ^ 2 = 1) :
    (if y₁ * y₂ = 1 then (1 : ℤˣ) else -1) =
      (if y₁ = 1 then (1 : ℤˣ) else -1) * (if y₂ = 1 then (1 : ℤˣ) else -1) := by
  have hne : (Multiplicative.ofAdd (ofZMod 2 1) : Multiplicative QZ) ≠ 1 := fun h0 ↦
    one_ne_zero (ofZMod_injective (n := 2)
      ((congrArg Multiplicative.toAdd h0).trans (map_zero _).symm))
  have hsq : (Multiplicative.ofAdd (ofZMod 2 1) : Multiplicative QZ) *
      Multiplicative.ofAdd (ofZMod 2 1) = 1 := by
    apply Multiplicative.toAdd.injective
    change ofZMod 2 (1 : ZMod 2) + ofZMod 2 (1 : ZMod 2) = 0
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  rcases eq_one_or_half_of_sq hy₁ with rfl | rfl <;>
  rcases eq_one_or_half_of_sq hy₂ with rfl | rfl <;>
  simp [hne, hsq]

/-- If `a : Kˣ` is totally negative, then `quadQZChar a` is nonzero on every complex
conjugation. -/
lemma quadQZChar_ne_zero_of_isComplexConj {a : Kˣ} (ha : IsTotallyPositive (-a.val))
    {c : Gal(Ω/K)} (hc : IsComplexConj c) : (quadQZChar a : Gal(Ω/K) → QZ) c ≠ 0 := by
  obtain ⟨j, hj⟩ := hc
  have hreal : NumberField.ComplexEmbedding.IsReal (j.comp (algebraMap K Ω)) :=
    Cohomology.isReal_comp_algebraMap hj
  let σ : K →+* ℝ :=
    { toFun := fun x ↦ (j (algebraMap K Ω x)).re
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : (j (algebraMap K Ω x)).im = 0 :=
          Complex.conj_eq_iff_im.1
            (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) x)
        have hy : (j (algebraMap K Ω y)).im = 0 :=
          Complex.conj_eq_iff_im.1
            (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) y)
        simp [hx, hy]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have ha_neg : (j (algebraMap K Ω a.val)).re < 0 := by
    have h1 : 0 < σ (-a.val) := ha σ
    have h2 : σ (-a.val) = -(j (algebraMap K Ω a.val)).re := by
      rw [map_neg]
      rfl
    linarith
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) (by norm_num : 0 < 2)
  have hsq : j α ^ 2 = j (algebraMap K Ω a.val) := by
    rw [← map_pow, hα]
  intro h0
  have hfix : c • α = α := by
    by_contra hne
    rw [quadQZChar_apply_of_sq_eq hα] at h0
    simp only [hne, ↓reduceIte] at h0
    exact one_ne_zero (ofZMod_injective (n := 2) (h0.trans (map_zero _).symm))
  have h1 := hj α
  rw [hfix] at h1
  have him : (j α).im = 0 := Complex.conj_eq_iff_im.1 h1.symm
  have h2 : (j α ^ 2).re < 0 := by
    rw [hsq]
    exact ha_neg
  simp only [sq, Complex.mul_re, him, mul_zero, sub_zero] at h2
  nlinarith [mul_self_nonneg (j α).re]

/-- **Hilbert reciprocity for a totally negative first argument**: for `a : Kˣ` totally negative
and `b : Kˣ`, `∏ᶠ v : FinPlace K, (a, b)_v = 1` if and only if the norm of `b` is positive. -/
theorem finprod_hilbertSymbol_eq_one_iff_of_neg {a : Kˣ} (ha : IsTotallyPositive (-a.val))
    (b : Kˣ) :
    ∏ᶠ v : FinPlace K, hilbertSymbol v a (ideleAt v (principalIdele b)) = 1 ↔
      0 < Algebra.norm ℚ b.val := by
  have h_global := abelianLift_artinMap_principalIdele_eq_one_iff (χ := quadQZChar a)
    (fun c hc ↦ quadQZChar_ne_zero_of_isComplexConj ha hc) b
  rw [abelianLift_artinMap_eq_finprod] at h_global
  have h_fin : (Function.mulSupport fun v : FinPlace K ↦
      abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele b)))).Finite :=
    finite_mulSupport_abelianLift_artinAt (quadQZChar a) b
  let f (v : FinPlace K) : Multiplicative QZ :=
    abelianLift (quadQZChar a) (artinAt Gal(Ω/K) v (ideleAt v (principalIdele b)))
  have h_prod_sign : ∀ s : Finset (FinPlace K),
      (∏ v ∈ s, if f v = 1 then (1 : ℤˣ) else -1) = if (∏ v ∈ s, f v) = 1 then 1 else -1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert v s hvs ih =>
      rw [Finset.prod_insert hvs, Finset.prod_insert hvs, ih]
      have hsq_s : (∏ w ∈ s, f w) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun w _ ↦ abelianLift_quadQZChar_sq a _
      exact (sign_mul_of_sq (abelianLift_quadQZChar_sq a _) hsq_s).symm
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h_fin.toFinset) (fun v hv ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1
    apply hv
    rw [hilbertSymbol_eq_one_iff]
    exact h1)]
  change (∏ v ∈ h_fin.toFinset, if f v = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
  rw [h_prod_sign, ← finprod_eq_prod f h_fin, ← h_global]
  constructor
  · intro h
    split_ifs at h with h'
    · exact h'
    · exact absurd h (by decide)
  · intro h
    have h' : (∏ᶠ v, f v) = 1 := h
    simp only [h', ↓reduceIte]

end New
