import Mathlib

namespace Liuxiv.DeterminantJetSpecialization

noncomputable section

open PowerSeries Polynomial Matrix

section JetRing

variable (K : Type*) [Field K]

/-- The truncated power series ring `K⟦X⟧ / (X^(d + 1))`. -/
abbrev Jet (d : ℕ) : Type _ :=
  PowerSeries K ⧸ Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (d + 1)} : Set (PowerSeries K))

/-- Quotient reduction map `K⟦X⟧ →+* Jet K d`. -/
def reduce (d : ℕ) : PowerSeries K →+* Jet K d :=
  Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (d + 1)} : Set (PowerSeries K)))

/-- Evaluation at `0`, induced by `PowerSeries.constantCoeff`. -/
def atZero (d : ℕ) : Jet K d →+* K :=
  Ideal.Quotient.lift
    (Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (d + 1)} : Set (PowerSeries K)))
    (PowerSeries.constantCoeff : PowerSeries K →+* K)
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero d), zero_mul])

@[simp]
lemma atZero_reduce (d : ℕ) (f : PowerSeries K) :
    atZero K d (reduce K d f) = PowerSeries.constantCoeff f :=
  rfl

/-- Canonical ring homomorphism from `K[X] / (X^(d + 1))` to `Jet K d`. -/
private def polynomialJetHom (d : ℕ) :
    (Polynomial K ⧸ Ideal.span ({(Polynomial.X : Polynomial K) ^ (d + 1)} : Set (Polynomial K))) →+*
      Jet K d :=
  Ideal.Quotient.lift
    (Ideal.span ({(Polynomial.X : Polynomial K) ^ (d + 1)} : Set (Polynomial K)))
    ((reduce K d).comp (Polynomial.coeToPowerSeries.ringHom (R := K)))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [RingHom.comp_apply, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_pow, Polynomial.coe_X]
      have hzero : reduce K d ((PowerSeries.X : PowerSeries K) ^ (d + 1)) = 0 := by
        rw [reduce, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      rw [map_mul, hzero, zero_mul])

/-- Ring isomorphism `K[X] / (X^(d + 1)) ≃+* Jet K d` induced by polynomial inclusion. -/
noncomputable def polynomialJetEquiv (d : ℕ) :
    (Polynomial K ⧸ Ideal.span ({(Polynomial.X : Polynomial K) ^ (d + 1)} : Set (Polynomial K))) ≃+*
      Jet K d := by
  refine RingEquiv.ofBijective (polynomialJetHom K d) ⟨?_, ?_⟩
  · -- Injectivity
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    change reduce K d (p : PowerSeries K) = 0 at hx
    rw [reduce, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨g, hg⟩
    rw [Polynomial.X_pow_dvd_iff]
    intro n hn
    have hcoeff := congrArg (PowerSeries.coeff n) hg
    rw [Polynomial.coeff_coe] at hcoeff
    rw [hcoeff, PowerSeries.coeff_X_pow_mul']
    simp [show ¬(d + 1 ≤ n) by omega]
  · -- Surjectivity
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let p : Polynomial K := ∑ n ∈ Finset.range (d + 1), Polynomial.monomial n (PowerSeries.coeff n f)
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    change reduce K d (p : PowerSeries K) = reduce K d f
    rw [← sub_eq_zero, ← map_sub, reduce, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + (d + 1)) ((p : PowerSeries K) - f), ?_⟩
    ext n
    by_cases hdn : d + 1 ≤ n
    · rw [PowerSeries.coeff_X_pow_mul']
      simp [hdn, Nat.sub_add_cancel hdn]
    · rw [PowerSeries.coeff_X_pow_mul']
      simp only [hdn, ↓reduceIte, map_sub, Polynomial.coeff_coe]
      have hp : p.coeff n = PowerSeries.coeff n f := by
        dsimp [p]
        change Polynomial.lcoeff K n
            (∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (PowerSeries.coeff k f)) =
          PowerSeries.coeff n f
        rw [map_sum]
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn
          simp [Polynomial.coeff_monomial, hkn]
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.mem_range]
          omega
      rw [hp, sub_self]

@[simp]
lemma polynomialJetEquiv_mk (d : ℕ) (p : Polynomial K) :
    polynomialJetEquiv K d (Ideal.Quotient.mk _ p) = reduce K d (p : PowerSeries K) :=
  rfl

end JetRing

section KernelAtZero

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary: if `order f = d`, then `f = X ^ d * g` with `constantCoeff g ≠ 0`. -/
private lemma exists_X_pow_mul_unit_of_order_eq {f : PowerSeries K} {d : ℕ}
    (hord : f.order = (d : ℕ∞)) :
    ∃ g : PowerSeries K, f = (PowerSeries.X : PowerSeries K) ^ d * g ∧
      PowerSeries.constantCoeff g ≠ 0 := by
  have hne : f ≠ 0 := by
    intro h0
    subst h0
    simp [PowerSeries.order_zero] at hord
  let g : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (n + d) f
  refine ⟨g, ?_, ?_⟩
  · ext n
    by_cases hdn : d ≤ n
    · rw [PowerSeries.coeff_X_pow_mul']
      simp [hdn, g, Nat.sub_add_cancel hdn]
    · rw [PowerSeries.coeff_X_pow_mul']
      simp only [hdn, ↓reduceIte]
      have hlt : (n : ℕ∞) < f.order := by
        rw [hord]
        exact_mod_cast (show n < d by omega)
      exact PowerSeries.coeff_of_lt_order n hlt
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [g, PowerSeries.coeff_mk, zero_add]
    have hspec := PowerSeries.coeff_order hne
    have htoNat : f.order.toNat = d := by
      rw [hord]
      rfl
    rwa [htoNat] at hspec

/-- If `order (det A) = d` and `Ā *ᵥ u = 0` over `Jet K d`, then `atZero (u i) = 0` for all `i`. -/
theorem kernel_atZero (d : ℕ) (A : Matrix ι ι (PowerSeries K))
    (hord : A.det.order = (d : ℕ∞))
    (u : ι → Jet K d)
    (hu : (A.map (reduce K d)) *ᵥ u = 0) :
    ∀ i : ι, atZero K d (u i) = 0 := by
  -- Lift `u` to `v : ι → PowerSeries K`
  choose v hv using fun i => Ideal.Quotient.mk_surjective (u i)
  have hAv_mem : ∀ i : ι, (A *ᵥ v) i ∈
      Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (d + 1)} : Set (PowerSeries K)) := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce K d ((A *ᵥ v) i) = 0
    have hmap : reduce K d ((A *ᵥ v) i) = ((A.map (reduce K d)) *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hv j]
      rfl
    rw [hmap, hu]
    rfl
  choose w hw using fun i => Ideal.mem_span_singleton.mp (hAv_mem i)
  -- `A *ᵥ v = X^(d + 1) • w`
  have hAv_eq : A *ᵥ v = ((PowerSeries.X : PowerSeries K) ^ (d + 1)) • w :=
    funext hw
  -- Multiply on the left by `A.adjugate`
  have hadj : A.det • v = ((PowerSeries.X : PowerSeries K) ^ (d + 1)) • (A.adjugate *ᵥ w) := by
    calc
      A.det • v = (A.det • (1 : Matrix ι ι (PowerSeries K))) *ᵥ v := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A.adjugate * A) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = A.adjugate *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = A.adjugate *ᵥ (((PowerSeries.X : PowerSeries K) ^ (d + 1)) • w) := by rw [hAv_eq]
      _ = ((PowerSeries.X : PowerSeries K) ^ (d + 1)) • (A.adjugate *ᵥ w) := by
            rw [Matrix.mulVec_smul]
  rcases exists_X_pow_mul_unit_of_order_eq hord with ⟨g, hdet_eq, hg0⟩
  intro i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [hdet_eq, pow_succ, mul_assoc, mul_assoc] at hi
  have hXd_ne : (PowerSeries.X : PowerSeries K) ^ d ≠ 0 :=
    pow_ne_zero d PowerSeries.X_ne_zero
  have hcancel : g * v i = PowerSeries.X * (A.adjugate *ᵥ w) i :=
    mul_left_cancel₀ hXd_ne hi
  have hconst := congrArg (PowerSeries.constantCoeff (R := K)) hcancel
  rw [map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hconst
  have hvi0 : PowerSeries.constantCoeff (v i) = 0 :=
    (mul_eq_zero.mp hconst).resolve_left hg0
  rw [← hv i]
  exact hvi0

end KernelAtZero

section SpecializationSurjection

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Given `H`-linear `T : V → (Fin (d+1) → B)` and `E : V → W` with `E u i = atZero (u i)`,
and a `K`-linear map `test : (Fin (d+1) → B) → V` with `test (T u) = Ā *ᵥ u`,
where `order (det A) = d`, there exists a unique `H`-linear surjection `Q : range T → W`
such that `Q (T.rangeRestrict u) = E u` for all `u`. -/
theorem specialization_surjection
    (d : ℕ)
    (H : Type*) [Ring H]
    (B : Type*) [AddCommGroup B] [Module K B] [Module H B]
    [Module H (ι → Jet K d)] [Module H (ι → K)]
    (A : Matrix ι ι (PowerSeries K))
    (hord : A.det.order = (d : ℕ∞))
    (T : (ι → Jet K d) →ₗ[H] (Fin (d + 1) → B))
    (E : (ι → Jet K d) →ₗ[H] (ι → K))
    (hE : ∀ (u : ι → Jet K d) (i : ι), E u i = atZero K d (u i))
    (test : (Fin (d + 1) → B) →ₗ[K] (ι → Jet K d))
    (htest : ∀ u : ι → Jet K d, test (T u) = (A.map (reduce K d)) *ᵥ u) :
    ∃! Q : (LinearMap.range T) →ₗ[H] (ι → K),
      Function.Surjective Q ∧ ∀ u : ι → Jet K d, Q (T.rangeRestrict u) = E u := by
  -- Step 1: Kernel inclusion `ker T ≤ ker E`
  have hker : LinearMap.ker T ≤ LinearMap.ker E := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have hAu : (A.map (reduce K d)) *ᵥ u = 0 := by
      rw [← htest u, hu, map_zero]
    ext i
    rw [hE u i]
    exact kernel_atZero d A hord u hAu i
  -- Step 2: Surjectivity of `E`
  have hEs : Function.Surjective E := by
    intro w
    refine ⟨fun i => reduce K d (PowerSeries.C (w i)), ?_⟩
    ext i
    rw [hE, atZero_reduce, PowerSeries.constantCoeff_C]
  -- Step 3: Construct `Q : range T →ₗ[H] (ι → K)`
  have hval : ∀ {u₁ u₂ : ι → Jet K d}, T u₁ = T u₂ → E u₁ = E u₂ := by
    intro u₁ u₂ hEq
    have hsub : u₁ - u₂ ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, hEq, sub_self]
    have hEsub : E (u₁ - u₂) = 0 := hker hsub
    rw [map_sub, sub_eq_zero] at hEsub
    exact hEsub
  let Q : (LinearMap.range T) →ₗ[H] (ι → K) :=
    { toFun := fun y => E (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        have h1 : T (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
        have h2 : T (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
        have h12 : T (Classical.choose (y₁ + y₂).2) = (y₁ + y₂).1 :=
          Classical.choose_spec (y₁ + y₂).2
        rw [← map_add]
        apply hval
        rw [map_add, h1, h2, h12]
        rfl
      map_smul' := fun r y => by
        have h1 : T (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        have h2 : T (Classical.choose (r • y).2) = (r • y).1 :=
          Classical.choose_spec (r • y).2
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply hval
        rw [map_smul, h1, h2]
        rfl }
  have hQ_eq : ∀ u : ι → Jet K d, Q (T.rangeRestrict u) = E u := by
    intro u
    apply hval
    exact Classical.choose_spec (T.rangeRestrict u).2
  have hQ_surj : Function.Surjective Q := by
    intro w
    rcases hEs w with ⟨u, hu⟩
    exact ⟨T.rangeRestrict u, by rw [hQ_eq u, hu]⟩
  refine ⟨Q, ⟨hQ_surj, hQ_eq⟩, ?_⟩
  intro Q' ⟨_, hQ'⟩
  ext y
  rcases y.2 with ⟨u, hu⟩
  have hy : y = T.rangeRestrict u := Subtype.ext hu.symm
  rw [hy, hQ' u, hQ_eq u]

end SpecializationSurjection

end

end Liuxiv.DeterminantJetSpecialization
