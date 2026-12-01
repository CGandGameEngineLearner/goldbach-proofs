import New.Reduction.Data.PrincipalRayGenerator

/-!
# A polarized factor for the same rational norm

For a Galois field containing a CM field F, partition the conjugates of a ray
generator into two halves. Each product is defined over F, and conjugation on F
interchanges the two products. The conjugation chosen on the Galois field need
only extend the one on F.
-/

noncomputable section
open scoped Classical
open NumberField Finset

namespace New

/-- The rational norm of any integer of a normal overfield of F has an
integral factorization as an element of F times its complex conjugate. The
same factor keeps every nonzero rational congruence of the given integer. -/
theorem exists_mul_star_eq_galois_norm (F B : Type) [Field F] [NumberField F] [IsCMField F]
    [Field B] [NumberField B] [Algebra F B] [IsGalois ℚ B] (β : 𝓞 B) :
    ∃ α : 𝓞 F, α * star α = (Algebra.norm ℤ β : 𝓞 F) ∧
      ∀ (q : ℕ) [NeZero q], (q : 𝓞 B) ∣ β - 1 → (q : 𝓞 F) ∣ α - 1 := by
  classical
  let ι := algebraMap F B
  let c := ((IsCMField.complexConj F).restrictScalars ℚ).liftNormal B
  have hc (a : F) : c (ι a) = ι (star a) :=
    AlgEquiv.liftNormal_commutes _ _ a
  have hci (a : F) : c.symm (ι a) = ι (star a) := c.symm_apply_eq.mpr (by simp [hc])
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp (IsCMField.complexConj_ne_one F)
  change star a ≠ a at ha
  let : LinearOrder B := linearOrderOfSTO WellOrderingRel
  let left (g : Gal(B/ℚ)) := g.symm (ι a) < g.symm (ι (star a))
  let S := univ.filter left
  let y := ∏ g ∈ S, g (β:B)
  have : IsGalois F B := IsGalois.tower_top_of_isGalois ℚ F B
  have fixed (h : Gal(B/F)) : h y = y := by
    dsimp only [y]
    rw [map_prod]
    refine prod_equiv (Equiv.mulLeft (h.restrictScalars ℚ)) ?_ (fun _ _ ↦ rfl)
    intro g
    simp only [S, mem_filter, mem_univ, true_and]
    change (_ < _) ↔ g.symm (h.symm (ι a)) < g.symm (h.symm (ι (star a)))
    rw [h.symm.commutes, h.symm.commutes]
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr fixed
  have hiz : IsIntegral ℤ z := (isIntegral_algebraMap_iff (B := B)).mp (hz ▸
    (IsIntegral.prod _ fun g _ ↦ β.property.map g.toRingHom.toIntAlgHom))
  have swap : c y = ∏ g ∈ univ.filter (fun g ↦ ¬ left g), g (β:B) := by
    dsimp only [y]
    rw [map_prod]
    refine prod_equiv (Equiv.mulLeft c) ?_ (fun _ _ ↦ rfl)
    intro g
    simp only [S, mem_filter, mem_univ, true_and]
    change (_ < _) ↔ ¬ g.symm (c.symm (ι a)) < g.symm (c.symm (ι (star a)))
    rw [hci, hci, star_star, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (fun h ↦ ha (ι.injective (g.symm.injective h)).symm))
  have hnorm : y * c y = algebraMap ℚ B (Algebra.norm ℚ (β:B)) := by
    rw [swap, Algebra.norm_eq_prod_automorphisms]
    exact prod_filter_mul_prod_filter_not _ _ _
  refine ⟨⟨z,hiz⟩, Subtype.ext (ι.injective ?_), ?_⟩
  · change ι (z * star z) = ι (Algebra.norm ℤ β : F)
    rw [map_mul, ← hc, show ι z = y from hz, map_intCast]
    convert hnorm using 1
    rw [← Algebra.coe_norm_int, map_intCast]
  · intro q _ hβ
    let Y : 𝓞 B := ∏ g ∈ S, RingOfIntegers.mapRingHom g.toRingHom β
    have hY : (Y:B) = y := map_prod (algebraMap (𝓞 B) B) _ _
    let I : Ideal (𝓞 B) := Ideal.span {(q : 𝓞 B)}
    let f := Ideal.Quotient.mk I
    have hf : f q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have he : f Y = 1 := by
      obtain ⟨b,hb⟩ := hβ
      have hb' : β = 1 + q*b := by linear_combination hb
      simp only [Y, map_prod, hb', map_add, map_one, map_mul, map_natCast]
      simp [show (q : (𝓞 B) ⧸ I) = 0 from (map_natCast f q).symm.trans hf]
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
      (show Y-1 ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, he, map_one, sub_self]))
    have ht : algebraMap F B ((z-1)/q) = (b:B) := by
      rw [map_div₀, map_sub, map_one, map_natCast, hz, ← hY]
      apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))).mpr
      simpa [mul_comm] using congrArg (algebraMap (𝓞 B) B) hb
    have hi : IsIntegral ℤ ((z-1)/q) := (isIntegral_algebraMap_iff (B := B)).mp (ht ▸ b.property)
    refine ⟨⟨_,hi⟩, Subtype.ext ?_⟩
    change z - 1 = q*((z-1)/q)
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]

/-- An integral generator congruent to one has signed norm congruent to one
for every rational modulus, including prime powers. -/
theorem level_norm_modEq_one (B : Type) [Field B] [NumberField B] (q : ℕ)
    (β : 𝓞 B) (h : (q : 𝓞 B) ∣ β - 1) : (Algebra.norm ℤ β : ZMod q) = 1 := by
  obtain ⟨b, hb⟩ := h
  have he : β = 1 + q * b := by linear_combination hb
  let f := Int.castRingHom (ZMod q)
  rw [Algebra.norm_eq_matrix_det (RingOfIntegers.basis B)]
  change f _ = 1
  rw [f.map_det, he, map_add, map_mul, map_one, map_natCast]
  rw [map_add, map_one, map_mul, map_natCast]
  rw [← map_natCast (algebraMap (ZMod q) (Matrix _ _ (ZMod q))) q, ZMod.natCast_self]
  simp

/-- A split prime away from the ray modulus both satisfies the exact rational
congruence and is individually a polarized norm in every CM subfield of B. -/
theorem localRay_exists_mul_star_eq_prime (F B : Type) [Field F] [NumberField F] [IsCMField F]
    [Field B] [NumberField B] [Algebra F B] [IsGalois ℚ B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (hs : SplitsCompletely (localRayFixedField B q) p) :
    p ≡ 1 [MOD q] ∧ ∃ α : 𝓞 F, α * star α = (p : 𝓞 F) ∧ (q : 𝓞 F) ∣ α-1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem B p
  have hq := w.isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hpq).cast hw
  obtain ⟨β, _, hray, hnorm⟩ := localRay_exists_prime_generator B q hp hs w hw hq
  obtain ⟨α, hα, hcongr⟩ := exists_mul_star_eq_galois_norm F B β
  let φ : F →+* ℂ := Classical.choice inferInstance
  have hcomplex := congrArg (fun x : 𝓞 F ↦ φ (x:F)) hα
  change φ ((α:F) * star (α:F)) = φ (Algebra.norm ℤ β : F) at hcomplex
  rw [map_mul, map_star_complex, map_intCast, show star (φ (α:F)) = (starRingEnd ℂ) (φ α) from rfl, Complex.mul_conj] at hcomplex
  have hpos : (0:ℝ) ≤ (Algebra.norm ℤ β : ℝ) := by
    rw [← Complex.intCast_re, ← hcomplex]
    exact Complex.normSq_nonneg _
  have nonneg : 0 ≤ Algebra.norm ℤ β := by exact_mod_cast hpos
  have hn : (p : ℤ) = Algebra.norm ℤ β := by rw [← hnorm, Int.natAbs_of_nonneg nonneg]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff p 1 q).mp
    simpa only [← hn, Int.cast_natCast, Nat.cast_one] using level_norm_modEq_one B q β hray
  · exact ⟨α, by simpa only [← hn, Int.cast_natCast] using hα, hcongr q hray⟩

end New
