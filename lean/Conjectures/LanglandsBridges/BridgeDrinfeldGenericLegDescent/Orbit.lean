import Mathlib

namespace GD

theorem sepFixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (x : Ω) (hs : IsSeparable K x)
    (hf : ∀ σ : Gal(Ω/K), σ x = x) : ∃ y : K, algebraMap K Ω y = x := by
  let P := perfectClosure K Ω
  have hP (z : Ω) : IsAlgebraic P z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).tower_top P
  haveI : Algebra.IsAlgebraic P Ω := ⟨hP⟩
  haveI : Normal P Ω := { isAlgebraic := hP, splits' := fun _ => IsAlgClosed.splits _ }
  haveI : IsGalois P Ω := ⟨⟩
  have hx : x ∈ (⊥ : IntermediateField P Ω) :=
    (InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ => hf (σ.restrictScalars K)
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
  have hx' : x ∈ P := hy ▸ y.property
  apply IntermediateField.mem_bot.mp
  rw [← separableClosure_inf_perfectClosure]
  exact ⟨mem_separableClosure_iff.mpr hs, hx'⟩

theorem sepPower {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (z : Ω) :
    ∃ r : ℕ, Function.Injective (fun x : Ω => x ^ r) ∧ IsSeparable K (z ^ r) := by
  let A := separableClosure K Ω
  let q := ringExpChar A
  obtain ⟨m, x, hx⟩ := IsPurelyInseparable.pow_mem A q z
  haveI : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap A Ω).injective q
  refine ⟨q ^ m, iterateFrobenius_inj Ω q m, ?_⟩
  rw [← hx]
  exact mem_separableClosure_iff.mp x.property

theorem sepMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (f : K →+* K) (σ : Ω →+* Ω)
    (he : (algebraMap K Ω).comp f = σ.comp (algebraMap K Ω))
    (x : Ω) (hx : IsSeparable K x) : IsSeparable K (σ x) := by
  apply Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := f) hx)
  apply minpoly.dvd
  rw [← Polynomial.map_aeval_eq_aeval_map he, minpoly.aeval, map_zero]

theorem orbit {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (B : IntermediateField k Ω) (t : Ω)
    (ha : ∀ a : Ω, IsAlgebraic (Algebra.adjoin B {t}) a) (σ : Ω ≃ₐ[k] Ω)
    (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (hs : σ t = t)
    (z : Ω) (S : Finset Ω)
    (hfix : ∀ τ : Ω ≃ₐ[B] Ω, τ t = t → (∀ a ∈ S, τ a = a) →
      ∀ n : ℕ, τ ((σ ^ n) z) = (σ ^ n) z) :
    ∃ (r : ℕ) (M : IntermediateField (IntermediateField.adjoin B {t}) Ω),
      Function.Injective (fun y : Ω => y ^ r) ∧
      FiniteDimensional (IntermediateField.adjoin B {t}) M ∧
      ∀ n : ℕ, (σ ^ n) (z ^ r) ∈ M := by
  let K := IntermediateField.adjoin B ({t} : Set Ω)
  haveI : Algebra.IsAlgebraic K Ω := ⟨fun x =>
    IntermediateField.isAlgebraic_adjoin_iff.mpr (ha x)⟩
  have hK (x : Ω) (hx : x ∈ K) : σ x ∈ K := by
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy, hs]
      exact IntermediateField.subset_adjoin B _ (Set.mem_singleton _)
    | algebraMap b =>
      change σ b.val ∈ K
      rw [hb _ b.property]
      change (algebraMap B Ω b) ^ Fintype.card k ∈ K
      rw [← map_pow]
      exact K.algebraMap_mem _
    | inv x _ ih => rw [map_inv₀]; exact K.inv_mem ih
    | add x y _ _ ih jh => rw [map_add]; exact K.add_mem ih jh
    | mul x y _ _ ih jh => rw [map_mul]; exact K.mul_mem ih jh
  let f : K →+* K := (σ.toAlgHom.toRingHom.comp (algebraMap K Ω)).codRestrict K
    (fun x => hK x.val x.property)
  obtain ⟨r, hr, hsep⟩ := sepPower (K := K) z
  have hs' (n : ℕ) : IsSeparable K ((σ ^ n) (z ^ r)) := by
    induction n with
    | zero => simpa using hsep
    | succ n ih =>
      rw [pow_succ']
      exact sepMap f σ.toAlgHom.toRingHom rfl _ ih
  let M := IntermediateField.adjoin K (S : Set Ω)
  have hM : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : Algebra.IsAlgebraic M Ω := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top M⟩
  refine ⟨r, M, hr, hM, fun n => ?_⟩
  suffices ∃ y : M, algebraMap M Ω y = (σ ^ n) (z ^ r) by
    obtain ⟨y, hy⟩ := this
    exact hy ▸ y.property
  apply sepFixed _ ((hs' n).tower_top M)
  intro τ
  let τ' := (τ.restrictScalars K).restrictScalars B
  have ht : τ' t = t := (τ.restrictScalars K).commutes
    (⟨t, IntermediateField.subset_adjoin B _ (Set.mem_singleton _)⟩ : K)
  have hu (a : Ω) (ha : a ∈ S) : τ' a = a :=
    τ.commutes (⟨a, IntermediateField.subset_adjoin K _ ha⟩ : M)
  rw [map_pow, map_pow, show τ ((σ ^ n) z) = (σ ^ n) z from hfix τ' ht hu n]

end GD
