import New.Congruences.BrumerStark.DivisorAction
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Complex.Basic

/-!
# `(1 - c)` kills the unit term of Burns' sequence

Node M6 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Lemma 3.1 of Dasgupta–Kakde), for
`ERH.DasguptaKakdeOddInput`: the arithmetic input of the isomorphism
`Sel_{S_∞}^{Σ′}(H)⁻ ≅ Cl^{Σ′}(H)^{∨,-}` ("since `H` is a CM field, `(𝒪_{H,S_∞,Σ′}^×)⁻` is
trivial").

Let `G` act on the number field `H` and let `c ∈ G` act as complex conjugation in every complex
embedding (`φ (c • x) = conj (φ x)`: `H` is CM or totally real and `c` is its complex
conjugation).

* `New.BrumerStark.isIntegral_of_divMap_eq_zero`: an element of `H_{Σ′}^×` with trivial divisor
  is integral.
* `New.BrumerStark.sub_homAct_conj_eq_comp_divP`: for every functional `φ₀` on `H_{Σ′}^×`, the
  functional `(1 - c) φ₀` factors through the divisor map. (For a unit `u`, `u / c u` has
  absolute value `1` in every embedding, so it is a root of unity by Kronecker's theorem, and a
  functional with values in `ℤ` kills it.) Hence `(1 - c) Sel_{S_∞}^{Σ′}(H)` lies in the image of
  `Hom(Cl^{Σ′}(H), ℤ/n)` (`exists_dual_rayClass_injection`).
* `New.BrumerStark.classDual H S'`: the classes in `Sel_{S_∞}^{Σ′}(H)` of the functionals that
  vanish on the units — the dual of the ray class group as a subgroup of the Selmer module;
  `smul_mem_classDual`: it is stable under `G`; `sub_smul_mem_classDual`:
  `(1 - c) Sel_{S_∞}^{Σ′}(H) ⊆ classDual`. So after inverting `2` the minus parts of
  `Sel_{S_∞}^{Σ′}(H)` and of `Cl^{Σ′}(H)^∨` agree (Lemma 3.1 of the source, display (5)).
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]

/-- An element of `H_{Σ′}^×` with trivial divisor is integral. -/
lemma isIntegral_of_divMap_eq_zero {S' : Set (HeightOneSpectrum (𝓞 H))} (α : smoothUnits H S')
    (hα : divMap H S' (Additive.ofMul α) = 0) : IsIntegral ℤ ((α : Hˣ) : H) := by
  have hv : ∀ w : HeightOneSpectrum (𝓞 H), w.valuation H ((α : Hˣ) : H) = 1 := fun w ↦
    (ordAt_eq_zero_iff w _).1 (by simpa [divMap_apply] using DFunLike.congr_fun hα w)
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H ((α : Hˣ) : H)
    fun w ↦ (hv w).le
  rw [← hr]
  exact RingOfIntegers.isIntegral_coe r

/-- **`(1 - c) φ₀` factors through the divisor map**, for `c` acting as complex conjugation in
every complex embedding of `H`. -/
theorem sub_homAct_conj_eq_comp_divP (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (c : G) (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (φ₀ : Additive (smoothUnits H S') →+ ℤ) :
    ∃ φ : principalDivisors H S' →+ ℤ, φ₀ - homAct S' c φ₀ = φ.comp (divP H S') := by
  rw [exists_comp_divP_eq]
  intro α hα
  set a : smoothUnits H S' := Additive.toMul α with ha
  have hα' : divMap H S' (Additive.ofMul a) = 0 := hα
  set b : smoothUnits H S' := smoothAct S' c⁻¹ a with hb
  have hb' : divMap H S' (Additive.ofMul b) = 0 := by
    rw [hb, divMap_smoothAct, hα', map_zero]
  have hbinv' : divMap H S' (Additive.ofMul b⁻¹) = 0 := by
    have : (Additive.ofMul b⁻¹ : Additive (smoothUnits H S')) = -Additive.ofMul b := rfl
    rw [this, map_neg, hb', neg_zero]
  have ha_int := isIntegral_of_divMap_eq_zero a hα'
  have hbinv_int := isIntegral_of_divMap_eq_zero b⁻¹ hbinv'
  have hcoe : ((((a * b⁻¹ : smoothUnits H S') : Hˣ)) : H) =
      ((a : Hˣ) : H) * (((b⁻¹ : smoothUnits H S') : Hˣ) : H) := rfl
  have hx_int : IsIntegral ℤ ((((a * b⁻¹ : smoothUnits H S') : Hˣ)) : H) := by
    rw [hcoe]
    exact ha_int.mul hbinv_int
  have hnorm : ∀ φ : H →+* ℂ, ‖φ ((((a * b⁻¹ : smoothUnits H S') : Hˣ)) : H)‖ = 1 := by
    intro φ
    have hcinv : ∀ x : H, φ (c⁻¹ • x) = starRingEnd ℂ (φ x) := fun x ↦ by
      have h1 := hc φ (c⁻¹ • x)
      rw [smul_inv_smul] at h1
      rw [h1, Complex.conj_conj]
    have hbcoe : (((b⁻¹ : smoothUnits H S') : Hˣ) : H) = (c⁻¹ • ((a : Hˣ) : H))⁻¹ := by
      change (((b : Hˣ)⁻¹ : Hˣ) : H) = _
      rw [Units.val_inv_eq_inv_val]
      rfl
    have ha0 : φ ((a : Hˣ) : H) ≠ 0 := (map_ne_zero φ).2 (a : Hˣ).ne_zero
    rw [hcoe, hbcoe, map_mul, map_inv₀, hcinv, norm_mul, norm_inv, RCLike.norm_conj,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 ha0)]
  obtain ⟨n, hn0, hn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one H ℂ hx_int hnorm
  have h0 : φ₀ (Additive.ofMul (a * b⁻¹)) = 0 := by
    have h1 : n • (Additive.ofMul (a * b⁻¹) : Additive (smoothUnits H S')) = 0 := by
      change Additive.ofMul ((a * b⁻¹) ^ n) = Additive.ofMul 1
      congr 1
      exact Subtype.ext (Units.ext hn)
    have h2 := congrArg φ₀ h1
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hn0.ne')
  have hsplit : (Additive.ofMul (a * b⁻¹) : Additive (smoothUnits H S')) =
      Additive.ofMul a - Additive.ofMul b := rfl
  rw [hsplit, map_sub] at h0
  rw [AddMonoidHom.sub_apply]
  exact h0

omit [NumberField H] in
instance : StablePrimes G (∅ : Set (HeightOneSpectrum (𝓞 H))) :=
  ⟨fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩

/-- **`(1 - c) Sel_{S_∞}^{Σ′}(H)` consists of classes of functionals on the principal divisors**:
with `exists_dual_rayClass_injection`, it lies in the image of `Hom(Cl^{Σ′}(H), ℤ/n)`. On minus
parts with `2` invertible this is the surjectivity of `Cl^{Σ′}(H)^{∨,-} → Sel_{S_∞}^{Σ′}(H)⁻` in
Lemma 3.1 of the source. -/
theorem exists_sub_smul_eq_mk_comp_divP (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (c : G) (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (y : Sel H ∅ S') :
    ∃ φ : principalDivisors H S' →+ ℤ, y - c • y = Sel.mk H ∅ S' (φ.comp (divP H S')) := by
  obtain ⟨φ₀, rfl⟩ := Sel.mk_surjective ∅ S' y
  obtain ⟨φ, hφ⟩ := sub_homAct_conj_eq_comp_divP S' c hc φ₀
  exact ⟨φ, by rw [smul_mk, ← map_sub, hφ]⟩

/-! ### The dual of the ray class group as a `G`-stable subgroup of the Selmer module -/

variable (H) in
/-- The functionals on `H_{Σ′}^×` that vanish on the elements of trivial divisor (the units). -/
def unitsKilling (S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (Additive (smoothUnits H S') →+ ℤ) where
  carrier := {φ₀ | ∀ α : Additive (smoothUnits H S'), divMap H S' α = 0 → φ₀ α = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun h₁ h₂ α hα ↦ by rw [AddMonoidHom.add_apply, h₁ α hα, h₂ α hα, add_zero]
  neg_mem' := fun h α hα ↦ by rw [AddMonoidHom.neg_apply, h α hα, neg_zero]

variable (H) in
/-- **The dual of the ray class group inside the Selmer module**: the classes of the functionals
that vanish on the units. By `exists_dual_rayClass_injection` and `exists_comp_divP_eq` it is
isomorphic to `Hom(Cl^{Σ′}(H), ℤ/n)`. -/
noncomputable def classDual (S' : Set (HeightOneSpectrum (𝓞 H))) : AddSubgroup (Sel H ∅ S') :=
  (unitsKilling H S').map (Sel.mk H ∅ S')

lemma homAct_mem_unitsKilling (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    {φ₀ : Additive (smoothUnits H S') →+ ℤ} (h : φ₀ ∈ unitsKilling H S') :
    homAct S' g φ₀ ∈ unitsKilling H S' := by
  intro α hα
  have h1 : divMap H S' (Additive.ofMul (smoothAct S' g⁻¹ (Additive.toMul α))) = 0 := by
    have h2 : divMap H S' (Additive.ofMul (Additive.toMul α)) = 0 := hα
    rw [divMap_smoothAct, h2, map_zero]
  exact h _ h1

/-- The dual of the ray class group is stable under `G`. -/
lemma smul_mem_classDual (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    {y : Sel H ∅ S'} (hy : y ∈ classDual H S') : g • y ∈ classDual H S' := by
  obtain ⟨φ₀, hφ₀, rfl⟩ := hy
  exact ⟨homAct S' g φ₀, homAct_mem_unitsKilling S' g hφ₀, (smul_mk ∅ S' g φ₀).symm⟩

/-- **`(1 - c)` maps the Selmer module `Sel_{S_∞}^{Σ′}(H)` into the dual of the ray class group**
(`c` acting as complex conjugation in every complex embedding). -/
theorem sub_smul_mem_classDual (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (y : Sel H ∅ S') :
    y - c • y ∈ classDual H S' := by
  obtain ⟨φ, hφ⟩ := exists_sub_smul_eq_mk_comp_divP S' c hc y
  rw [hφ]
  exact ⟨φ.comp (divP H S'), (exists_comp_divP_eq S' _).1 ⟨φ, rfl⟩, rfl⟩

end New.BrumerStark
