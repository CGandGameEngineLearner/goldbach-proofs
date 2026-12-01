import New.Congruences.BrumerStark.RayClassDivisors

/-!
# The dual of the ray class group inside the Selmer module

Node M6 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Lemma 3.1 of Dasgupta–Kakde), for
`ERH.DasguptaKakdeOddInput`: the left half of Burns' sequence
`0 → Cl^{Σ′}(H)^∨ → Sel_{S_∞}^{Σ′}(H) → Hom(𝒪_{H,Σ′}^×, ℤ) → 0`, in the explicit form of
`ExtDual.lean`.

`D = divisorsOff H S'` is the group of divisors prime to `S'`, `P = principalDivisors H S'` the
subgroup of the divisors of the elements of `H_{Σ′}^×`, so `D / P = Cl^{Σ′}(H)`.

* `New.BrumerStark.evalDiv x`: the functional `d ↦ ∑ x_w d_w` on `D`; `ordSum_eq_evalDiv_comp`:
  `∑ x_w • ord_w = evalDiv x ∘ div`; `exists_evalDiv_eq`: every functional on `D` is an `evalDiv`.
* `New.BrumerStark.mk_comp_divP_eq_zero_iff`: for a functional `φ` on `P`, the class of
  `φ ∘ div` in `Sel_{S_∞}^{Σ′}(H)` is zero exactly when `φ` extends to `D`. With
  `extChar_eq_zero_iff` and `exists_exponent`: the functionals on `P` modulo those extending to
  `D`, i.e. `Hom(Cl^{Σ′}(H), ℤ/n)`, inject into the Selmer module.
* `New.BrumerStark.exists_dual_rayClass_injection`: packaged — for a finite `Σ′` and the exponent
  `n` of `exists_exponent`, every character of `Cl^{Σ′}(H)` with values in `ℤ/n` is an `extChar φ`,
  and `extChar φ = extChar φ'` exactly when `φ ∘ div` and `φ' ∘ div` have the same class in the
  Selmer module.
* `New.BrumerStark.exists_comp_divP_eq`: a functional on `H_{Σ′}^×` is of the form `φ ∘ div`
  exactly when it vanishes on the elements with trivial divisor (the units `𝒪_{H,Σ′}^×`): the
  image of the injection is the kernel of the restriction to the units.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

variable (H) in
/-- The divisor map with values in the divisors prime to `S'`. -/
noncomputable def divD (S' : Set (HeightOneSpectrum (𝓞 H))) :
    Additive (smoothUnits H S') →+ divisorsOff H S' :=
  (divMap H S').codRestrict _ (divMap_mem_divisorsOff S')

variable (H) in
/-- The principal divisors `P_{Σ′}(H)`: the divisors of the elements of `H_{Σ′}^×`. -/
noncomputable def principalDivisors (S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (divisorsOff H S') :=
  (divD H S').range

variable (H) in
/-- The divisor map with values in the principal divisors (surjective). -/
noncomputable def divP (S' : Set (HeightOneSpectrum (𝓞 H))) :
    Additive (smoothUnits H S') →+ principalDivisors H S' :=
  (divD H S').rangeRestrict

lemma divP_surjective (S' : Set (HeightOneSpectrum (𝓞 H))) : Function.Surjective (divP H S') :=
  (divD H S').rangeRestrict_surjective

/-- The functional `d ↦ ∑ x_w d_w` on the divisors prime to `S'`. -/
noncomputable def evalDiv (S' : Set (HeightOneSpectrum (𝓞 H)))
    (x : HeightOneSpectrum (𝓞 H) → ℤ) : divisorsOff H S' →+ ℤ where
  toFun d := (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).sum fun w m ↦ x w * m
  map_zero' := by simp
  map_add' d e := by
    change ((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) + e).sum _ = _
    exact Finsupp.sum_add_index' (fun _ ↦ mul_zero _) fun _ _ _ ↦ mul_add _ _ _

/-- `∑ x_w • ord_w` is the functional `evalDiv x` composed with the divisor map. -/
lemma ordSum_eq_evalDiv_comp (S' : Set (HeightOneSpectrum (𝓞 H)))
    (x : HeightOneSpectrum (𝓞 H) → ℤ) :
    ordSum H S' x = (evalDiv S' x).comp (divD H S') := by
  refine AddMonoidHom.ext fun α ↦ ?_
  change ∑ᶠ w, x w * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ)) =
    (divMap H S' α).sum fun w m ↦ x w * m
  rw [Finsupp.sum]
  refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h0 ↦ hw (by
    change x w * divMap H S' α w = 0
    rw [h0, mul_zero])

omit [NumberField H] in
/-- **Every functional on the divisors prime to `S'` is `d ↦ ∑ x_w d_w`** with `x` vanishing on
`S'` (the divisors are free on the primes outside `S'`). -/
lemma exists_evalDiv_eq (S' : Set (HeightOneSpectrum (𝓞 H))) (ψ : divisorsOff H S' →+ ℤ) :
    ∃ x ∈ vanishingOn H S', evalDiv S' x = ψ := by
  classical
  -- the divisor of one prime, or `0` for a prime of `S'`
  have hmem : ∀ w : HeightOneSpectrum (𝓞 H), w ∉ S' →
      Finsupp.single w (1 : ℤ) ∈ divisorsOff H S' := by
    intro w hw w' hw'
    exact Finsupp.single_eq_of_ne (by
      rintro rfl
      exact hw hw')
  let s : HeightOneSpectrum (𝓞 H) → divisorsOff H S' :=
    fun w ↦ if h : w ∈ S' then 0 else ⟨Finsupp.single w 1, hmem w h⟩
  have hs0 : ∀ w ∈ S', s w = 0 := fun w hw ↦ by simp [s, hw]
  have hs1 : ∀ w, w ∉ S' → ((s w : divisorsOff H S') : HeightOneSpectrum (𝓞 H) →₀ ℤ) =
      Finsupp.single w 1 := fun w hw ↦ by simp [s, hw]
  refine ⟨fun w ↦ ψ (s w), fun w hw ↦ by
    change ψ (s w) = 0
    rw [hs0 w hw, map_zero], AddMonoidHom.ext fun d ↦ ?_⟩
  have hdec : d = ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
      (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • s w := by
    apply Subtype.ext
    have hcoe : ((∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
        (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • s w : divisorsOff H S') :
          HeightOneSpectrum (𝓞 H) →₀ ℤ) =
        ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
          (((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • s w : divisorsOff H S') :
            HeightOneSpectrum (𝓞 H) →₀ ℤ) :=
      map_sum (divisorsOff H S').subtype _ _
    rw [hcoe]
    have h1 : ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
        (((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • s w : divisorsOff H S') :
          HeightOneSpectrum (𝓞 H) →₀ ℤ) =
        ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
          Finsupp.single w ((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwS : w ∉ S' := fun hwS ↦ (Finsupp.mem_support_iff.1 hw) (d.2 w hwS)
      rw [AddSubgroup.coe_zsmul, hs1 w hwS, Finsupp.smul_single_one]
    rw [h1]
    exact (Finsupp.sum_single (d : HeightOneSpectrum (𝓞 H) →₀ ℤ)).symm
  conv_rhs => rw [hdec]
  rw [map_sum]
  change (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).sum (fun w m ↦ ψ (s w) * m) = _
  rw [Finsupp.sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_zsmul, smul_eq_mul, mul_comm]

/-- **The class of `φ ∘ div` in `Sel_{S_∞}^{Σ′}(H)` is zero exactly when the functional `φ` on
the principal divisors extends to all divisors prime to `Σ′`.** -/
theorem mk_comp_divP_eq_zero_iff (S' : Set (HeightOneSpectrum (𝓞 H)))
    (φ : principalDivisors H S' →+ ℤ) :
    Sel.mk H ∅ S' (φ.comp (divP H S')) = 0 ↔
      ∃ ψ : divisorsOff H S' →+ ℤ, ∀ p : principalDivisors H S', ψ p = φ p := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    refine ⟨evalDiv S' x, fun p ↦ ?_⟩
    obtain ⟨α, rfl⟩ := divP_surjective S' p
    have h1 := congrArg (fun f : Additive (smoothUnits H S') →+ ℤ ↦ f α) hx
    rw [ordSum_eq_evalDiv_comp] at h1
    exact h1
  · rintro ⟨ψ, hψ⟩
    obtain ⟨x, hx, rfl⟩ := exists_evalDiv_eq S' ψ
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨x, fun w hw ↦ hx w ?_, ?_⟩
    · rcases hw with hw | hw
      · exact absurd hw (Set.notMem_empty w)
      · exact hw
    · rw [ordSum_eq_evalDiv_comp]
      exact AddMonoidHom.ext fun α ↦ hψ (divP H S' α)

/-- **A functional on `H_{Σ′}^×` factors through the divisor map exactly when it vanishes on the
elements with trivial divisor** (the units `𝒪_{H,Σ′}^×`). -/
theorem exists_comp_divP_eq (S' : Set (HeightOneSpectrum (𝓞 H)))
    (φ₀ : Additive (smoothUnits H S') →+ ℤ) :
    (∃ φ : principalDivisors H S' →+ ℤ, φ₀ = φ.comp (divP H S')) ↔
      ∀ α : Additive (smoothUnits H S'), divMap H S' α = 0 → φ₀ α = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ α hα
    have : divP H S' α = 0 := Subtype.ext (Subtype.ext hα)
    rw [AddMonoidHom.comp_apply, this, map_zero]
  · intro h
    have hker : (divP H S').ker ≤ φ₀.ker := by
      intro α hα
      have h1 : divP H S' α = 0 := hα
      have h2 : divMap H S' α = 0 := congrArg (fun p : principalDivisors H S' ↦
        ((p : divisorsOff H S') : HeightOneSpectrum (𝓞 H) →₀ ℤ)) h1
      exact h α h2
    exact ⟨(divP H S').liftOfSurjective (divP_surjective S') ⟨φ₀, hker⟩,
      ((divP H S').liftOfRightInverse_comp _ (Function.rightInverse_surjInv (divP_surjective S'))
        ⟨φ₀, hker⟩).symm⟩

/-! ### The injection of the dual of the ray class group -/

open scoped Classical in
/-- The divisor of one prime outside `S'` (and `0` for a prime of `S'`). -/
noncomputable def singleDiv (S' : Set (HeightOneSpectrum (𝓞 H))) (w : HeightOneSpectrum (𝓞 H)) :
    divisorsOff H S' :=
  if h : w ∈ S' then 0 else ⟨Finsupp.single w 1, fun w' hw' ↦
    Finsupp.single_eq_of_ne (by
      rintro rfl
      exact h hw')⟩

omit [NumberField H] in
lemma coe_singleDiv {S' : Set (HeightOneSpectrum (𝓞 H))} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w ∉ S') : ((singleDiv S' w : divisorsOff H S') : HeightOneSpectrum (𝓞 H) →₀ ℤ) =
      Finsupp.single w 1 := by
  simp [singleDiv, hw]

omit [NumberField H] in
/-- A divisor prime to `S'` is the combination of the divisors of its primes. -/
lemma eq_sum_smul_singleDiv (S' : Set (HeightOneSpectrum (𝓞 H))) (d : divisorsOff H S') :
    d = ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
      (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • singleDiv S' w := by
  apply Subtype.ext
  have hcoe : ((∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
      (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • singleDiv S' w : divisorsOff H S') :
        HeightOneSpectrum (𝓞 H) →₀ ℤ) =
      ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
        (((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • singleDiv S' w : divisorsOff H S') :
          HeightOneSpectrum (𝓞 H) →₀ ℤ) :=
    map_sum (divisorsOff H S').subtype _ _
  rw [hcoe]
  have h1 : ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
      (((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w • singleDiv S' w : divisorsOff H S') :
        HeightOneSpectrum (𝓞 H) →₀ ℤ) =
      ∑ w ∈ (d : HeightOneSpectrum (𝓞 H) →₀ ℤ).support,
        Finsupp.single w ((d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwS : w ∉ S' := fun hwS ↦ (Finsupp.mem_support_iff.1 hw) (d.2 w hwS)
    rw [AddSubgroup.coe_zsmul, coe_singleDiv hwS, Finsupp.smul_single_one]
  rw [h1]
  exact (Finsupp.sum_single (d : HeightOneSpectrum (𝓞 H) →₀ ℤ)).symm

omit [NumberField H] in
/-- A character of the divisors prime to `S'` with values in `ZMod n` has an integral lift. -/
lemma exists_int_lift (S' : Set (HeightOneSpectrum (𝓞 H))) {n : ℕ} [NeZero n]
    (χ : divisorsOff H S' →+ ZMod n) :
    ∃ ψ : divisorsOff H S' →+ ℤ, ∀ d : divisorsOff H S', ((ψ d : ℤ) : ZMod n) = χ d := by
  refine ⟨evalDiv S' fun w ↦ ((χ (singleDiv S' w)).val : ℤ), fun d ↦ ?_⟩
  conv_rhs => rw [eq_sum_smul_singleDiv S' d]
  rw [map_sum]
  change (((d : HeightOneSpectrum (𝓞 H) →₀ ℤ).sum
    fun w m ↦ ((χ (singleDiv S' w)).val : ℤ) * m : ℤ) : ZMod n) = _
  rw [Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]

/-- **The dual of the ray class group in the Selmer module** (left half of Burns' sequence,
quoted in the proof of Lemma 3.1 of the source). For a finite `S'` there is `n > 0` such that
`n • d` is principal for every divisor `d` prime to `S'`, and for this `n`:
every character `χ` of the divisors with values in `ZMod n` that vanishes on the principal
divisors (a character of `Cl^{Σ′}(H)`) is `extChar φ` for a functional `φ` on the principal
divisors, and two functionals have the same character exactly when `φ ∘ div` and `φ' ∘ div` have
the same class in `Sel_{S_∞}^{Σ′}(H)`. So `χ ↦ [φ ∘ div]` is a well-defined injection of
`Hom(Cl^{Σ′}(H), ℤ/n)` into the Selmer module. -/
theorem exists_dual_rayClass_injection {S' : Set (HeightOneSpectrum (𝓞 H))} (hS' : S'.Finite) :
    ∃ (n : ℕ) (_ : 0 < n) (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S'),
      (∀ χ : divisorsOff H S' →+ ZMod n, (∀ p ∈ principalDivisors H S', χ p = 0) →
        ∃ φ : principalDivisors H S' →+ ℤ, extChar (principalDivisors H S') hn φ = χ) ∧
      ∀ φ φ' : principalDivisors H S' →+ ℤ,
        extChar (principalDivisors H S') hn φ = extChar (principalDivisors H S') hn φ' ↔
          Sel.mk H ∅ S' (φ.comp (divP H S')) = Sel.mk H ∅ S' (φ'.comp (divP H S')) := by
  obtain ⟨n, hn0, hexp⟩ := exists_exponent hS'
  have hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S' := by
    intro d
    obtain ⟨α, hα⟩ := hexp d d.2
    exact ⟨α, Subtype.ext hα⟩
  have : NeZero n := ⟨hn0.ne'⟩
  refine ⟨n, hn0, hn, fun χ hχ ↦ ?_, fun φ φ' ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_int_lift S' χ
    exact exists_extChar_eq_of_lift _ hn hn0 χ hχ ψ hψ
  · rw [← sub_eq_zero, ← extChar_sub, extChar_eq_zero_iff _ hn hn0,
      ← mk_comp_divP_eq_zero_iff, ← sub_eq_zero (a := Sel.mk H ∅ S' (φ.comp (divP H S'))),
      ← map_sub]
    rfl

end New.BrumerStark
