import Mathlib

theorem Conjectures.LanglandsBridges.EisensteinSimultaneousRegularDenominator : (by
  classical
  exact
    ∀ (R L M X I : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]
      [Field L] [Algebra R L] [IsFractionRing R L] [AddCommGroup M]
      [Module R M] [Module.Finite R M] [Finite I]
      (ev : X → R →ₐ[ℂ] ℂ) (f : I → M →ₗ[R] L) (u : X → I → M → ℂ),
      (∀ x i m, ∃ d a : R, ev x d ≠ 0 ∧
        algebraMap R L a = algebraMap R L d * f i m ∧ ev x a = ev x d * u x i m) →
      ∀ S : Finset X, ∃ (p : R) (Y : I → M →ₗ[R] R),
        p ≠ 0 ∧ (∀ x ∈ S, ev x p ≠ 0) ∧
        (∀ i m, algebraMap R L (Y i m) = algebraMap R L p * f i m) ∧
        (∀ x i m, ev x (Y i m) = ev x p * u x i m)) := by
  classical
  intro R L M X I _ _ _ _ _ _ _ _ _ _ ev f u hev S
  have := Fintype.ofFinite I
  have inj : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  let Q : Submodule R L := LinearMap.range (Algebra.linearMap R L)
  let D : Ideal R := ⨅ i, ⨅ m, Q.comap (LinearMap.toSpanSingleton R L (f i m))
  have hD : ∀ d, d ∈ D ↔ ∀ i m, d • f i m ∈ Q := by
    intro d
    change d ∈ (⨅ i, ⨅ m, Q.comap (LinearMap.toSpanSingleton R L (f i m)) : Submodule R R) ↔ _
    simp only [Submodule.mem_iInf]
    rfl
  have key : ∀ N : Ideal R, N.IsPrime → (∀ i m, ∃ d a : R, d ∉ N ∧ algebraMap R L a = algebraMap R L d * f i m) → ¬ D ≤ N := by
    intro N hN h hle
    choose d a hd ha using h
    let p : R := ∏ i, ∏ m ∈ s, d i m
    have hp : p ∉ N := by
      intro hp
      obtain ⟨i, -, hi⟩ := hN.prod_mem_iff.mp hp
      obtain ⟨m, -, hm⟩ := hN.prod_mem_iff.mp hi
      exact hd i m hm
    apply hp
    apply hle
    rw [hD]
    intro i m
    have h1 : (⊤ : Submodule R M) ≤ Q.comap (p • f i) := by
      rw [← hs, Submodule.span_le]
      intro m hm
      obtain ⟨c, hc⟩ : d i m ∣ p := (Finset.dvd_prod_of_mem (d i) hm).trans (Finset.dvd_prod_of_mem (fun i => ∏ m ∈ s, d i m) (Finset.mem_univ i))
      change p • f i m ∈ Q
      refine ⟨c * a i m, ?_⟩
      rw [Algebra.linearMap_apply, map_mul, ha, hc, Algebra.smul_def, map_mul]; ring
    exact h1 (Submodule.mem_top (x := m))
  let g : Option X → Ideal R := fun o => o.elim ⊥ fun x => RingHom.ker (ev x)
  have hg : ∀ o, (g o).IsPrime := by
    rintro (_ | x)
    · exact Ideal.isPrime_bot
    · exact RingHom.ker_isPrime (ev x)
  have hgD : ∀ o, ¬ D ≤ g o := by
    rintro (_ | x)
    · refine key _ (hg none) fun i m => ?_
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := R) (f i m)
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨b, a, fun h => hb0 h, ?_⟩
      rw [← h, mul_div_cancel₀]
      exact fun h => hb0 (inj (by rw [h, map_zero]))
    · refine key _ (hg (some x)) fun i m => ?_
      obtain ⟨d, a, h1, h2, -⟩ := hev x i m
      exact ⟨d, a, fun h => h1 h, h2⟩
  obtain ⟨p, hpD, hp⟩ : ∃ p ∈ D, ∀ o ∈ Finset.insertNone S, p ∉ g o := by
    by_contra hno
    push Not at hno
    have h1 : (D : Set R) ⊆ ⋃ o ∈ (↑(Finset.insertNone S) : Set (Option X)), (g o : Set R) := by
      intro p hp
      obtain ⟨o, ho, h⟩ := hno p hp
      exact Set.mem_biUnion ho h
    obtain ⟨o, -, h⟩ := (Ideal.subset_union_prime none none fun o _ _ _ => hg o).mp h1
    exact hgD o h
  have hY : ∀ i m, ∃ y : R, algebraMap R L y = algebraMap R L p * f i m := by
    intro i m
    obtain ⟨y, hy⟩ := (hD p).mp hpD i m
    exact ⟨y, by rw [← Algebra.smul_def, ← hy]; rfl⟩
  choose Y hY using hY
  refine ⟨p, fun i => { toFun := Y i, map_add' := fun m m' => inj ?_, map_smul' := fun r m => inj ?_ }, ?_, ?_, hY, ?_⟩
  · rw [map_add, hY, hY, hY, map_add, mul_add]
  · rw [hY, RingHom.id_apply, smul_eq_mul, map_mul, hY, map_smul, Algebra.smul_def]; ring
  · exact fun h => hp none (Finset.mem_insertNone.mpr (by simp)) h
  · exact fun x hx h => hp (some x) (Finset.some_mem_insertNone.mpr hx) h
  · intro x i m
    change ev x (Y i m) = _
    obtain ⟨d, a, h1, h2, h3⟩ := hev x i m
    have h4 : d * Y i m = a * p := inj (by rw [map_mul, map_mul, hY, h2]; ring)
    have h5 := congrArg (ev x) h4
    rw [map_mul, map_mul, h3] at h5
    exact mul_left_cancel₀ h1 (by rw [h5]; ring)
