import New.Congruences.BrumerStark.RayClassDivisors

/-!
# Elements of `H_{Σ′}^×` with prescribed orders at finitely many primes

Node M5 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Theorem 3.5 of Dasgupta–Kakde from
the keystone theorem), for `ERH.DasguptaKakdeOddInput`: the approximation step behind every
comparison of ray class groups and Selmer modules for two smoothing sets `T ⊆ Σ′`
(the sequences (12) and (14) of the source).

* `New.BrumerStark.ordAt_eq_of_mem_pow`: an integer in `w ^ h` and not in `w ^ (h + 1)` has
  order `h` at `w`.
* `New.BrumerStark.exists_integer_ordAt`: for finite disjoint sets `A`, `T'` of primes and
  exponents `e`, an integer `y` with `y ∈ w ^ e w ∖ w ^ (e w + 1)` for `w ∈ A` and `y ≡ 1` modulo
  the primes of `T'` (Chinese remainder theorem).
* `New.BrumerStark.exists_smoothUnit_ordAt`: an element of `H_{T'}^×` with prescribed orders
  `d w ∈ ℤ` at the primes of `A`.
* `New.BrumerStark.exists_pole_at`, `exists_integers_eq_div`: an element of `H` integral at `w`
  is `a / b` with `a, b` integers and `b ∉ w` (the valuation ring at `w` is the localisation).
-/

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

/-- An integer in `w ^ h` and not in `w ^ (h + 1)` has order `h` at `w`. -/
lemma ordAt_eq_of_mem_pow {w : HeightOneSpectrum (𝓞 H)} {β : 𝓞 H} {h : ℕ}
    (hmem : β ∈ w.asIdeal ^ h) (hnot : β ∉ w.asIdeal ^ (h + 1))
    (hβ0 : (algebraMap (𝓞 H) H) β ≠ 0) :
    ordAt H w (Additive.ofMul (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) = h := by
  have hβne : β ≠ 0 := fun h0 ↦ hβ0 (by rw [h0, map_zero])
  have hval : w.intValuation β = WithZero.exp (-(h : ℤ)) := by
    have k1 := (w.intValuation_le_pow_iff_mem β h).2 hmem
    have k2 := mt (w.intValuation_le_pow_iff_mem β (h + 1)).1 hnot
    simp only [HeightOneSpectrum.intValuation_def, hβne, ↓reduceIte] at k1 k2 ⊢
    rw [WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at k1 k2
    have : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β})).factors = h := by
      omega
    rw [this]
  have h1 : ordAt H w (Additive.ofMul (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) =
      -Multiplicative.toAdd (w.valuationOfNeZero (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) := rfl
  have h2 : w.valuationOfNeZero (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0) =
      Multiplicative.ofAdd (-(h : ℤ)) := by
    apply WithZero.coe_injective
    rw [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
      HeightOneSpectrum.valuation_of_algebraMap, hval]
    rfl
  rw [h1, h2, toAdd_ofAdd, neg_neg]

/-- A uniformiser: an element of `w` not in `w ^ 2`. -/
lemma exists_mem_notMem_sq (w : HeightOneSpectrum (𝓞 H)) :
    ∃ π : 𝓞 H, π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 := by
  have := w.isPrime
  have hlt : w.asIdeal ^ 2 < w.asIdeal := by
    have := Ideal.pow_succ_lt_pow w.ne_bot 1
    simpa using this
  obtain ⟨π, hπ, hπ2⟩ := IsConcreteLE.exists_of_lt hlt
  exact ⟨π, hπ, hπ2⟩

/-- Powers of a uniformiser: `π ^ e ∈ w ^ e ∖ w ^ (e + 1)`. -/
lemma pow_notMem_pow_succ {w : HeightOneSpectrum (𝓞 H)} {π : 𝓞 H} (hπ : π ∈ w.asIdeal)
    (hπ2 : π ∉ w.asIdeal ^ 2) (e : ℕ) : π ^ e ∈ w.asIdeal ^ e ∧ π ^ e ∉ w.asIdeal ^ (e + 1) := by
  refine ⟨Ideal.pow_mem_pow hπ e, fun hmem ↦ ?_⟩
  have hπ0 : π ≠ 0 := fun h0 ↦ hπ2 (by rw [h0]; exact Ideal.zero_mem _)
  have h1 : w.intValuation π = WithZero.exp (-(1 : ℤ)) := by
    have k1 := (w.intValuation_le_pow_iff_mem π 1).2 (by simpa using hπ)
    have k2 := mt (w.intValuation_le_pow_iff_mem π 2).1 hπ2
    simp only [HeightOneSpectrum.intValuation_def, hπ0, ↓reduceIte] at k1 k2 ⊢
    rw [WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at k1 k2
    have : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {π})).factors = 1 := by
      omega
    rw [this]
    rfl
  have h2 := (w.intValuation_le_pow_iff_mem (π ^ e) (e + 1)).2 hmem
  rw [map_pow, h1, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at h2
  simp only [nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff] at h2
  have : ((e + 1 : ℕ) : ℤ) ≤ e := h2
  omega

/-- **Chinese remainder theorem with exact orders**: for finite disjoint sets `A`, `T'` of primes
and exponents `e`, a nonzero integer `y` with `y ∈ w ^ e w ∖ w ^ (e w + 1)` for `w ∈ A` and
`y ≡ 1` modulo every prime of `T'`. -/
lemma exists_integer_ordAt {A T' : Set (HeightOneSpectrum (𝓞 H))} (hA : A.Finite)
    (hT' : T'.Finite) (hdisj : Disjoint A T') (e : HeightOneSpectrum (𝓞 H) → ℕ) :
    ∃ y : 𝓞 H, y ≠ 0 ∧ (∀ w ∈ A, y ∈ w.asIdeal ^ e w ∧ y ∉ w.asIdeal ^ (e w + 1)) ∧
      ∀ w ∈ T', y - 1 ∈ w.asIdeal := by
  classical
  choose π hπ hπ2 using fun w : HeightOneSpectrum (𝓞 H) ↦ exists_mem_notMem_sq w
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := hA.toFinset ∪ hT'.toFinset) (fun w : HeightOneSpectrum (𝓞 H) ↦ w.asIdeal)
    (fun w ↦ if w ∈ A then e w + 1 else 1)
    (fun w _ ↦ Ideal.prime_of_isPrime w.ne_bot w.isPrime)
    (fun w _ w' _ hne h ↦ hne (HeightOneSpectrum.ext h))
    (fun w ↦ if (w : HeightOneSpectrum (𝓞 H)) ∈ A then π w ^ e w else 1)
  have hyA : ∀ w ∈ A, y - π w ^ e w ∈ w.asIdeal ^ (e w + 1) := by
    intro w hw
    have := hy w (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw))
    simpa [hw] using this
  have hyT : ∀ w ∈ T', y - 1 ∈ w.asIdeal := by
    intro w hw
    have hwA : w ∉ A := fun h ↦ Set.disjoint_left.1 hdisj h hw
    have := hy w (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    simpa [hwA] using this
  have hA' : ∀ w ∈ A, y ∈ w.asIdeal ^ e w ∧ y ∉ w.asIdeal ^ (e w + 1) := by
    intro w hw
    obtain ⟨h1, h2⟩ := pow_notMem_pow_succ (hπ w) (hπ2 w) (e w)
    have hle : w.asIdeal ^ (e w + 1) ≤ w.asIdeal ^ e w := Ideal.pow_le_pow_right (Nat.le_succ _)
    refine ⟨?_, fun hmem ↦ h2 ?_⟩
    · have : y = (y - π w ^ e w) + π w ^ e w := by ring
      rw [this]
      exact Ideal.add_mem _ (hle (hyA w hw)) h1
    · have : π w ^ e w = y - (y - π w ^ e w) := by ring
      rw [this]
      exact Ideal.sub_mem _ hmem (hyA w hw)
  by_cases hne : (A ∪ T').Nonempty
  · refine ⟨y, ?_, hA', hyT⟩
    rintro rfl
    obtain ⟨w, hw | hw⟩ := hne
    · exact (hA' w hw).2 (Ideal.zero_mem _)
    · have h1 := hyT w hw
      rw [zero_sub, Ideal.neg_mem_iff] at h1
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · exact ⟨1, one_ne_zero, fun w hw ↦ absurd ⟨w, Or.inl hw⟩ hne,
      fun w hw ↦ absurd ⟨w, Or.inr hw⟩ hne⟩

/-- **Approximation in `H_{Σ′}^×`**: for finite disjoint sets `A`, `T'` of primes, an element of
`H_{T'}^×` (congruent to `1` at the primes of `T'`) with prescribed orders `d w ∈ ℤ` at the primes
of `A`. -/
theorem exists_smoothUnit_ordAt {A T' : Set (HeightOneSpectrum (𝓞 H))} (hA : A.Finite)
    (hT' : T'.Finite) (hdisj : Disjoint A T') (d : HeightOneSpectrum (𝓞 H) → ℤ) :
    ∃ α : smoothUnits H T', ∀ w ∈ A, ordAt H w (Additive.ofMul (α : Hˣ)) = d w := by
  obtain ⟨y₁, hy₁0, hy₁A, hy₁T⟩ := exists_integer_ordAt hA hT' hdisj fun w ↦ (d w).toNat
  obtain ⟨y₂, hy₂0, hy₂A, hy₂T⟩ := exists_integer_ordAt hA hT' hdisj fun w ↦ (-d w).toNat
  have h₁ : (algebraMap (𝓞 H) H) y₁ ≠ 0 := by simpa using hy₁0
  have h₂ : (algebraMap (𝓞 H) H) y₂ ≠ 0 := by simpa using hy₂0
  have hmem : Units.mk0 _ h₁ * (Units.mk0 _ h₂)⁻¹ ∈ smoothUnits H T' := by
    intro w hw
    have e : ((Units.mk0 _ h₁ * (Units.mk0 _ h₂)⁻¹ : Hˣ) : H) - 1 =
        (algebraMap (𝓞 H) H) (y₁ - y₂) * ((algebraMap (𝓞 H) H) y₂)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, map_sub]
      field_simp
    have hy₂w : y₂ ∉ w.asIdeal := fun hm ↦ by
      have h1 := Ideal.sub_mem _ hm (hy₂T w hw)
      rw [sub_sub_cancel] at h1
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hv₂ : w.valuation H ((algebraMap (𝓞 H) H) y₂) = 1 :=
      w.valuation_eq_one_iff_notMem.2 hy₂w
    have hsub : y₁ - y₂ ∈ w.asIdeal := by
      have : y₁ - y₂ = (y₁ - 1) - (y₂ - 1) := by ring
      rw [this]
      exact Ideal.sub_mem _ (hy₁T w hw) (hy₂T w hw)
    rw [e, map_mul, map_inv₀, hv₂, inv_one, mul_one]
    exact (w.valuation_lt_one_iff_mem _).2 hsub
  refine ⟨⟨_, hmem⟩, fun w hw ↦ ?_⟩
  have hsplit : (Additive.ofMul (Units.mk0 _ h₁ * (Units.mk0 _ h₂)⁻¹) : Additive Hˣ) =
      Additive.ofMul (Units.mk0 _ h₁) - Additive.ofMul (Units.mk0 _ h₂) := rfl
  change ordAt H w (Additive.ofMul (Units.mk0 _ h₁ * (Units.mk0 _ h₂)⁻¹)) = d w
  rw [hsplit, map_sub, ordAt_eq_of_mem_pow (hy₁A w hw).1 (hy₁A w hw).2 h₁,
    ordAt_eq_of_mem_pow (hy₂A w hw).1 (hy₂A w hw).2 h₂]
  exact Int.toNat_sub_toNat_neg (d w)

/-! ### Elements integral at a prime -/

/-- The valuation of an integer in `w ^ h ∖ w ^ (h + 1)`. -/
lemma intValuation_eq_of_mem_pow {w : HeightOneSpectrum (𝓞 H)} {β : 𝓞 H} {h : ℕ}
    (hmem : β ∈ w.asIdeal ^ h) (hnot : β ∉ w.asIdeal ^ (h + 1)) :
    w.intValuation β = WithZero.exp (-(h : ℤ)) := by
  have hβne : β ≠ 0 := fun h0 ↦ hnot (by rw [h0]; exact Ideal.zero_mem _)
  have k1 := (w.intValuation_le_pow_iff_mem β h).2 hmem
  have k2 := mt (w.intValuation_le_pow_iff_mem β (h + 1)).1 hnot
  simp only [HeightOneSpectrum.intValuation_def, hβne, ↓reduceIte] at k1 k2 ⊢
  rw [WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at k1 k2
  have : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β})).factors = h := by
    omega
  rw [this]

/-- Every nonzero integer lies in `w ^ e ∖ w ^ (e + 1)` for some `e`. -/
lemma exists_mem_pow_notMem_succ (w : HeightOneSpectrum (𝓞 H)) {b : 𝓞 H} (hb : b ≠ 0) :
    ∃ e : ℕ, b ∈ w.asIdeal ^ e ∧ b ∉ w.asIdeal ^ (e + 1) := by
  have hv : w.intValuation b = WithZero.exp
      (-(((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors : ℕ) : ℤ)) := by
    simp only [HeightOneSpectrum.intValuation_def, hb, ↓reduceIte]
  refine ⟨(Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors, ?_, ?_⟩
  · rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, hv]
  · rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, hv, WithZero.exp_le_exp, neg_le_neg_iff,
      Nat.cast_le]
    omega

/-- For every `e` there is an element of `H` of order `-e` at `w` and integral at all other
primes. -/
lemma exists_pole_at (w : HeightOneSpectrum (𝓞 H)) (e : ℕ) :
    ∃ u : H, u ≠ 0 ∧ w.valuation H u = WithZero.exp (e : ℤ) ∧
      ∀ v : HeightOneSpectrum (𝓞 H), v ≠ w → v.valuation H u ≤ 1 := by
  classical
  set h : ℕ := Fintype.card (ClassGroup (𝓞 H)) with hh
  have hpos : 0 < h := Fintype.card_pos
  have hw0 : w.asIdeal ∈ (Ideal (𝓞 H))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 w.ne_bot
  have hpow0 : w.asIdeal ^ h ∈ (Ideal (𝓞 H))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.2 (pow_ne_zero _ w.ne_bot)
  have hprin : (w.asIdeal ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hpow0]
    have : (⟨w.asIdeal ^ h, hpow0⟩ : (Ideal (𝓞 H))⁰) = ⟨w.asIdeal, hw0⟩ ^ h := rfl
    rw [this, map_pow, hh, pow_card_eq_one]
  obtain ⟨β, hβ⟩ := hprin.principal
  have hβ' : w.asIdeal ^ h = Ideal.span {β} := hβ
  have hβmem : β ∈ w.asIdeal ^ h := hβ' ▸ Ideal.mem_span_singleton_self β
  have hβnot : β ∉ w.asIdeal ^ (h + 1) := by
    intro hm
    have h1 : w.asIdeal ^ h ≤ w.asIdeal ^ (h + 1) := by
      rw [hβ']
      exact (Ideal.span_singleton_le_iff_mem _).2 hm
    have := w.isPrime
    exact absurd h1 (not_le_of_gt (Ideal.pow_succ_lt_pow w.ne_bot h))
  have hβne : β ≠ 0 := fun h0 ↦ hβnot (by rw [h0]; exact Ideal.zero_mem _)
  have hβv : ∀ v : HeightOneSpectrum (𝓞 H), v ≠ w → β ∉ v.asIdeal := by
    intro v hne hmem
    have h1 : v.asIdeal ∣ w.asIdeal ^ h := by
      rw [hβ']
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : v.asIdeal ∣ w.asIdeal :=
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_of_dvd_pow h1
    exact hne (HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.1 h2)).symm)
  -- an integer of order `e * (h - 1)` at `w`
  obtain ⟨s, hs0, hsA, -⟩ := exists_integer_ordAt (A := {w}) (T' := ∅) (Set.finite_singleton w)
    Set.finite_empty (Set.disjoint_empty _) fun _ ↦ e * (h - 1)
  obtain ⟨hs1, hs2⟩ := hsA w rfl
  have hβH : (algebraMap (𝓞 H) H) β ≠ 0 := by simpa using hβne
  have hsH : (algebraMap (𝓞 H) H) s ≠ 0 := by simpa using hs0
  refine ⟨(algebraMap (𝓞 H) H) s / (algebraMap (𝓞 H) H) β ^ e,
    div_ne_zero hsH (pow_ne_zero _ hβH), ?_, fun v hv ↦ ?_⟩
  · rw [map_div₀, map_pow, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_of_mem_pow hs1 hs2,
      intValuation_eq_of_mem_pow hβmem hβnot, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
    congr 1
    have h1 : ((e * (h - 1) : ℕ) : ℤ) = (e : ℤ) * ((h : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    rw [h1]
    simp only [nsmul_eq_mul]
    ring
  · rw [map_div₀, map_pow, v.valuation_eq_one_iff_notMem.2 (hβv v hv), one_pow, div_one]
    exact v.valuation_le_one s

/-- **An element of `H` integral at `w` is a quotient of integers with denominator prime to
`w`.** -/
lemma exists_integers_eq_div (w : HeightOneSpectrum (𝓞 H)) {x : H} (hx : w.valuation H x ≤ 1) :
    ∃ a b : 𝓞 H, b ∉ w.asIdeal ∧ x = (algebraMap (𝓞 H) H) a / (algebraMap (𝓞 H) H) b := by
  obtain ⟨a₀, b₀, hb₀, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) x
  have hb₀0 : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have hb₀H : (algebraMap (𝓞 H) H) b₀ ≠ 0 := by simpa using hb₀0
  obtain ⟨e, he1, he2⟩ := exists_mem_pow_notMem_succ w hb₀0
  obtain ⟨u, hu0, huw, huv⟩ := exists_pole_at w e
  have hbw : w.valuation H (u * (algebraMap (𝓞 H) H) b₀) = 1 := by
    rw [map_mul, huw, HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_eq_of_mem_pow he1 he2, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hb_int : ∀ v : HeightOneSpectrum (𝓞 H),
      v.valuation H (u * (algebraMap (𝓞 H) H) b₀) ≤ 1 := by
    intro v
    by_cases hv : v = w
    · rw [hv, hbw]
    · rw [map_mul]
      exact mul_le_one' (huv v hv) (v.valuation_le_one b₀)
  have ha_int : ∀ v : HeightOneSpectrum (𝓞 H),
      v.valuation H (u * (algebraMap (𝓞 H) H) a₀) ≤ 1 := by
    intro v
    by_cases hv : v = w
    · have : u * (algebraMap (𝓞 H) H) a₀ = (u * (algebraMap (𝓞 H) H) b₀) *
          ((algebraMap (𝓞 H) H) a₀ / (algebraMap (𝓞 H) H) b₀) := by
        field_simp
      rw [hv, this, map_mul, hbw, one_mul]
      exact hx
    · rw [map_mul]
      exact mul_le_one' (huv v hv) (v.valuation_le_one a₀)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H _ ha_int
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H _ hb_int
  refine ⟨a, b, ?_, ?_⟩
  · rw [← w.valuation_eq_one_iff_notMem (K := H), hb]
    exact hbw
  · rw [ha, hb]
    field_simp

end New.BrumerStark
