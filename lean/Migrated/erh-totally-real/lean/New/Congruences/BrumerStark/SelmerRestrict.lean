import New.Congruences.BrumerStark.Approximation

/-!
# Enlarging the smoothing set: `Sel_Σ^T(H) → Sel_Σ^{Σ′}(H)` is injective

Node M5 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Theorem 3.5 of Dasgupta–Kakde from
the keystone theorem), for `ERH.DasguptaKakdeOddInput`: the first arrow of the sequence (14) of the
source, `0 → Sel_Σ^T(H)⁻ → Sel_Σ^{Σ′}(H)⁻ → ∏_{w ∈ S′_H} ((𝒪_H/w)^×)^{∨,-} → 0`, proved directly
(before minus parts, without the snake lemma).

For sets of primes `T' ⊆ S'` of the number field `H` (the primes above `T ⊆ Σ′`):

* `New.BrumerStark.Sel.restrict`: the map `Sel_Σ^T(H) → Sel_Σ^{Σ′}(H)` induced by restricting
  functionals from `H_T^×` to `H_{Σ′}^×`;
* `New.BrumerStark.Sel.restrict_injective`: it is injective for a finite `S'` disjoint from `S`.
  (A functional on `H_T^×` that vanishes on `H_{Σ′}^×` is `∑_{w ∈ S' ∖ T'} y_w • ord_w` with
  integers `y_w`: by approximation there are elements of order `1` at one prime of `S' ∖ T'` and
  `0` at the others, and an element of order `0` at all of them has a power in `H_{Σ′}^×`.)
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

/-- An exponent killing the units of the residue field at `w`. -/
lemma exists_residue_exponent (w : HeightOneSpectrum (𝓞 H)) :
    ∃ k : ℕ, 0 < k ∧ ∀ β : 𝓞 H, β ∉ w.asIdeal → β ^ k - 1 ∈ w.asIdeal := by
  classical
  have := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 H ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite (𝓞 H ⧸ w.asIdeal)
  refine ⟨Fintype.card (𝓞 H ⧸ w.asIdeal) - 1, Nat.sub_pos_of_lt Fintype.one_lt_card,
    fun β hβ ↦ ?_⟩
  have hne0 : Ideal.Quotient.mk w.asIdeal β ≠ 0 :=
    fun h0 ↦ hβ (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hne0
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, map_one, sub_self]

/-- A unit at `w` has a power congruent to `1` at `w`. -/
lemma valuation_pow_sub_one_lt (w : HeightOneSpectrum (𝓞 H)) {k : ℕ}
    (hk : ∀ β : 𝓞 H, β ∉ w.asIdeal → β ^ k - 1 ∈ w.asIdeal) {x : H}
    (hx : w.valuation H x = 1) : w.valuation H (x ^ k - 1) < 1 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_integers_eq_div w hx.le
  have hvb : w.valuation H ((algebraMap (𝓞 H) H) b) = 1 := w.valuation_eq_one_iff_notMem.2 hb
  have ha : a ∉ w.asIdeal := by
    rw [← w.valuation_eq_one_iff_notMem (K := H)]
    rw [map_div₀, hvb, div_one] at hx
    exact hx
  have hb0 : (algebraMap (𝓞 H) H) b ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hvb
    exact zero_ne_one hvb
  have e : ((algebraMap (𝓞 H) H) a / (algebraMap (𝓞 H) H) b) ^ k - 1 =
      (algebraMap (𝓞 H) H) (a ^ k - b ^ k) / (algebraMap (𝓞 H) H) b ^ k := by
    rw [eq_div_iff (pow_ne_zero k hb0), map_sub, map_pow, map_pow, div_pow, sub_mul,
      div_mul_cancel₀ _ (pow_ne_zero k hb0), one_mul]
  have hmem : a ^ k - b ^ k ∈ w.asIdeal := by
    have : a ^ k - b ^ k = (a ^ k - 1) - (b ^ k - 1) := by ring
    rw [this]
    exact Ideal.sub_mem _ (hk a ha) (hk b hb)
  rw [e, map_div₀, map_pow, hvb, one_pow, div_one]
  exact (w.valuation_lt_one_iff_mem _).2 hmem

lemma smoothUnits_anti {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S') :
    smoothUnits H S' ≤ smoothUnits H T' := fun _ hx w hw ↦ hx w (h hw)

/-- Restriction of functionals from `H_T^×` to `H_{Σ′}^×`, `T ⊆ Σ′`. -/
noncomputable def resHom {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S') :
    (Additive (smoothUnits H T') →+ ℤ) →+ (Additive (smoothUnits H S') →+ ℤ) :=
  AddMonoidHom.compHom' (MonoidHom.toAdditive (Subgroup.inclusion (smoothUnits_anti h)))

lemma resHom_apply {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (φ : Additive (smoothUnits H T') →+ ℤ) (α : smoothUnits H S') :
    resHom h φ (Additive.ofMul α) =
      φ (Additive.ofMul (Subgroup.inclusion (smoothUnits_anti h) α)) := rfl

lemma resHom_ordSum {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (x : HeightOneSpectrum (𝓞 H) → ℤ) : resHom h (ordSum H T' x) = ordSum H S' x := rfl

/-- On `H_{Σ′}^×` the functional `∑ x_w • ord_w` does not depend on the `x_w`, `w ∈ S'`. -/
lemma ordSum_congr_off {S' : Set (HeightOneSpectrum (𝓞 H))}
    {x x' : HeightOneSpectrum (𝓞 H) → ℤ} (hx : ∀ w, w ∉ S' → x w = x' w) :
    ordSum H S' x = ordSum H S' x' := by
  refine AddMonoidHom.ext fun α ↦ ?_
  change ∑ᶠ w, x w * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ)) =
    ∑ᶠ w, x' w * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ))
  refine finsum_congr fun w ↦ ?_
  by_cases hw : w ∈ S'
  · rw [ordAt_eq_zero_of_mem _ hw, mul_zero, mul_zero]
  · rw [hx w hw]

lemma resHom_mem_divisorFunctionals {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (S : Set (HeightOneSpectrum (𝓞 H))) {φ : Additive (smoothUnits H T') →+ ℤ}
    (hφ : φ ∈ divisorFunctionals H S T') : resHom h φ ∈ divisorFunctionals H S S' := by
  classical
  obtain ⟨x, hx, rfl⟩ := hφ
  refine ⟨fun w ↦ if w ∈ S' then 0 else x w, fun w hw ↦ ?_, ?_⟩
  · by_cases hwS' : w ∈ S'
    · simp [hwS']
    · rcases hw with hw | hw
      · simpa [hwS'] using hx w (Or.inl hw)
      · exact absurd hw hwS'
  · rw [resHom_ordSum]
    exact ordSum_congr_off fun w hw ↦ by simp [hw]

/-- **Enlarging the smoothing set**: the map `Sel_Σ^T(H) → Sel_Σ^{Σ′}(H)`, `T ⊆ Σ′`. -/
noncomputable def Sel.restrict {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (S : Set (HeightOneSpectrum (𝓞 H))) : Sel H S T' →+ Sel H S S' :=
  QuotientAddGroup.map _ _ (resHom h)
    fun _ hφ ↦ AddSubgroup.mem_comap.2 (resHom_mem_divisorFunctionals h S hφ)

lemma Sel.restrict_mk {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (S : Set (HeightOneSpectrum (𝓞 H))) (φ : Additive (smoothUnits H T') →+ ℤ) :
    Sel.restrict h S (Sel.mk H S T' φ) = Sel.mk H S S' (resHom h φ) := rfl

/-- **`Sel_Σ^T(H) → Sel_Σ^{Σ′}(H)` is injective**, for `T ⊆ Σ′` with `Σ′` finite and disjoint from
`Σ` (the first arrow of the sequence (14) of the source). -/
theorem Sel.restrict_injective {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) {S : Set (HeightOneSpectrum (𝓞 H))} (hdisj : Disjoint S S') :
    Function.Injective (Sel.restrict h S) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S T' y
  rw [Sel.restrict_mk] at hy
  obtain ⟨z, hz, hzφ⟩ := (QuotientAddGroup.eq_zero_iff _).1 hy
  set ψ : Additive (smoothUnits H T') →+ ℤ := φ - ordSum H T' z with hψ
  have hψres : resHom h ψ = 0 := by rw [hψ, map_sub, resHom_ordSum, hzφ, sub_self]
  have hT' : T'.Finite := hS'.subset h
  have hA : (S' \ T').Finite := hS'.subset Set.sdiff_subset
  have hAT : Disjoint (S' \ T') T' := Set.disjoint_sdiff_left
  -- elements of order one at one prime of `S' ∖ T'` and zero at the others
  have hex : ∀ w : HeightOneSpectrum (𝓞 H), ∃ α : smoothUnits H T', ∀ w' ∈ S' \ T',
      ordAt H w' (Additive.ofMul (α : Hˣ)) = if w' = w then 1 else 0 :=
    fun w ↦ exists_smoothUnit_ordAt hA hT' hAT fun w' ↦ if w' = w then 1 else 0
  choose a ha using hex
  choose k hk0 hk using fun w : HeightOneSpectrum (𝓞 H) ↦ exists_residue_exponent w
  set K : ℕ := ∏ w ∈ hA.toFinset, k w with hK
  have hKpos : 0 < K := Finset.prod_pos fun w _ ↦ hk0 w
  -- `ψ` vanishes on the elements of order zero at the primes of `S' ∖ T'`
  have hzero : ∀ γ : smoothUnits H T',
      (∀ w ∈ S' \ T', ordAt H w (Additive.ofMul (γ : Hˣ)) = 0) → ψ (Additive.ofMul γ) = 0 := by
    intro γ hγ
    have hmem : ((γ ^ K : smoothUnits H T') : Hˣ) ∈ smoothUnits H S' := by
      intro w hw
      by_cases hwT : w ∈ T'
      · exact (γ ^ K).2 w hwT
      · have hwA : w ∈ S' \ T' := ⟨hw, hwT⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k ((Set.Finite.mem_toFinset hA).2 hwA)
        have hv : w.valuation H (((γ : Hˣ) : H) ^ c) = 1 := by
          rw [map_pow, (ordAt_eq_zero_iff w _).1 (hγ w hwA), one_pow]
        have hlt := valuation_pow_sub_one_lt w (hk w) hv
        have e : ((((γ ^ K : smoothUnits H T') : Hˣ)) : H) = (((γ : Hˣ) : H) ^ c) ^ k w := by
          rw [← pow_mul, mul_comm, ← hc]
          rfl
        rw [e]
        exact hlt
    have h1 := resHom_apply h ψ ⟨_, hmem⟩
    rw [hψres] at h1
    have h2 : Subgroup.inclusion (smoothUnits_anti h) ⟨_, hmem⟩ = γ ^ K := Subtype.ext rfl
    rw [h2] at h1
    have h3 : (Additive.ofMul (γ ^ K) : Additive (smoothUnits H T')) = K • Additive.ofMul γ := rfl
    rw [h3, map_nsmul, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hKpos.ne')
  -- `ψ` is a combination of the orders at the primes of `S' ∖ T'`
  have hψeq : ψ = ordSum H T' fun w ↦ if w ∈ S' \ T' then ψ (Additive.ofMul (a w)) else 0 := by
    refine AddMonoidHom.ext fun α ↦ ?_
    have ho : ∀ (w : HeightOneSpectrum (𝓞 H)) (β : Additive (smoothUnits H T')),
        ordAt H w (Additive.ofMul ((Additive.toMul β : smoothUnits H T') : Hˣ)) =
          ((ordAt H w).comp (MonoidHom.toAdditive (smoothUnits H T').subtype)) β := fun _ _ ↦ rfl
    have hγ : ∀ w ∈ S' \ T', ordAt H w (Additive.ofMul ((Additive.toMul
        (α - ∑ w' ∈ hA.toFinset, ordAt H w' (Additive.ofMul ((Additive.toMul α :
          smoothUnits H T') : Hˣ)) • Additive.ofMul (a w')) : smoothUnits H T') : Hˣ)) = 0 := by
      intro w hw
      rw [ho, map_sub, map_sum]
      have hterm : ∀ w' ∈ hA.toFinset,
          ((ordAt H w).comp (MonoidHom.toAdditive (smoothUnits H T').subtype))
            (ordAt H w' (Additive.ofMul ((Additive.toMul α : smoothUnits H T') : Hˣ)) •
              Additive.ofMul (a w')) =
          if w' = w then ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H T') : Hˣ))
            else 0 := by
        intro w' _
        rw [map_zsmul]
        have h1 : ((ordAt H w).comp (MonoidHom.toAdditive (smoothUnits H T').subtype))
            (Additive.ofMul (a w')) = if w = w' then 1 else 0 := ha w' w hw
        rw [h1]
        by_cases hww : w' = w
        · subst hww
          simp
        · simp [hww, Ne.symm hww]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [(Set.Finite.mem_toFinset hA).2 hw, ↓reduceIte]
      exact sub_self _
    have h0 := hzero _ hγ
    rw [ofMul_toMul, map_sub, map_sum, sub_eq_zero] at h0
    rw [h0]
    change _ = ∑ᶠ w, (if w ∈ S' \ T' then ψ (Additive.ofMul (a w)) else 0) *
      ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H T') : Hˣ))
    rw [finsum_eq_sum_of_support_subset (s := hA.toFinset)]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwA : w ∈ S' \ T' := (Set.Finite.mem_toFinset hA).1 hw
      rw [map_zsmul, smul_eq_mul, mul_comm]
      simp only [hwA, ↓reduceIte]
    · intro w hw
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra hwA
      exact hw (by simp [hwA])
  refine (QuotientAddGroup.eq_zero_iff _).2
    ⟨z + fun w ↦ if w ∈ S' \ T' then ψ (Additive.ofMul (a w)) else 0, fun w hw ↦ ?_, ?_⟩
  · have hz0 : z w = 0 := hz w (hw.imp id fun hwT ↦ h hwT)
    have hwA : w ∉ S' \ T' := by
      rintro ⟨hwS', hwT⟩
      rcases hw with hw | hw
      · exact Set.disjoint_left.1 hdisj hw hwS'
      · exact hwT hw
    change z w + (if w ∈ S' \ T' then ψ (Additive.ofMul (a w)) else 0) = 0
    rw [hz0, zero_add]
    simp only [hwA, ↓reduceIte]
  · rw [map_add, ← hψeq, hψ]
    abel

end New.BrumerStark
