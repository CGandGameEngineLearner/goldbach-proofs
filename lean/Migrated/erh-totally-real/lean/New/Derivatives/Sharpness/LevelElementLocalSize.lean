import New.Derivatives.Vacuum.PhysicalThetaTransport

/-!
# The `p`-adic size of the level element at a level prime

The field `level` of `ERH.ThetaModel` (`New/Derivatives/Vacuum/PhysicalThetaTransport.lean`) is stated
for an integer `β` of `P.F` with `β * star β = p₀ p₁` and `(β) + (star β) = ⊤`, at a prime
`p ∈ {p₀, p₁}`, with the scalar `c_v / ιₚ D_β`, `D_β = ∏ τ, Φ τ β`. The proof of that field through
`New.LevelPrimeJetImage.levelPrime_smallJet_exact_general` takes a **unit** `u_scale = d_β / |C|`,
where `|C| = p ^ a * p' ^ m` and `a` is the number of places `τ` of the CM type at which `τ β` is not
a `p`-adic unit (`level-prime-jet-image-proof.md`, §1: `v(d_β) = g - b`). This file proves these
sizes; they are the arithmetic of `β` at the level primes, on the hypotheses of the field and nothing
else.

* `New.norm_levelElement_eq_one_or`: in a commutative ring mapped to `ℂ_p` with integral image, if
  `β * β' = p₀ p₁` and `(β) + (β') = ⊤`, then at `p ∈ {p₀, p₁}` exactly one of `β`, `β'` is a unit
  and the other has norm `p⁻¹`.
* `ERH.norm_iota_phi_levelElement`: this for `β`, `star β` at a place `τ : P.Φ s`, in the form of the
  field `level`.
* `ERH.levelDefect P s β`: the set of places `τ` with `‖ιₚ (Φ τ β)‖ < 1`;
  `ERH.norm_iota_prod_phi_levelElement`: `‖ιₚ D_β‖ = p⁻¹ ^ #(levelDefect β)`;
  `ERH.card_levelDefect_add_card_levelDefect_star`: `#(levelDefect β) + #(levelDefect (star β))` is
  the number of places of the CM type.
* `ERH.norm_iota_prod_phi_levelElement_div`: `D_β / (p ^ #(levelDefect β) * n)` is a `p`-adic unit
  for every `n` prime to `p` (the unit `d_β / |C|`); `ERH.exists_unit_levelScale`: it is a unit `u`
  of `valRingCp p`, and `c / (p ^ #(levelDefect β) * n) = (c / ιₚ D_β) * u` (the Fourier
  denominator of the indicators is the scalar of the field `level` times a unit);
  `ERH.norm_div_iota_prod_phi_levelElement`: `‖c / ιₚ D_β‖ = ‖c‖ * p ^ #(levelDefect β)`.
-/

open NumberField

namespace New

/-- Let `ψ` map a commutative ring to `ℂ_p` with image in the unit ball, and let `β * β' = p₀ p₁`
with `(β) + (β') = ⊤`, for two distinct primes `p₀`, `p₁`. At `p ∈ {p₀, p₁}` exactly one of `ψ β`,
`ψ β'` is a unit, and the other has norm `p⁻¹`. -/
theorem norm_levelElement_eq_one_or {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (ψ : R →+* ℂ_[p]) (hψ : ∀ x : R, ‖ψ x‖ ≤ 1) {β β' : R} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime)
    (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hmul : β * β' = ((p₀ * p₁ : ℕ) : R))
    (hcop : Ideal.span ({β} : Set R) ⊔ Ideal.span ({β'} : Set R) = ⊤) :
    (‖ψ β‖ = 1 ∧ ‖ψ β'‖ = (p : ℝ)⁻¹) ∨ (‖ψ β‖ = (p : ℝ)⁻¹ ∧ ‖ψ β'‖ = 1) := by
  have hpp : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  -- the product has norm `p⁻¹`
  have hprod : ‖ψ β‖ * ‖ψ β'‖ = (p : ℝ)⁻¹ := by
    rw [← norm_mul, ← map_mul, hmul, map_natCast, Nat.cast_mul, norm_mul]
    rcases hp with h | h
    · have hcop' : p.Coprime p₁ := (Nat.coprime_primes (h ▸ hp₀) hp₁).2 (h ▸ hne)
      rw [← h, norm_p_eq_inv (p := p) (F := ℂ_[p]), hcop'.norm_natCast_eq_one ℂ_[p], mul_one]
    · have hcop' : p.Coprime p₀ := (Nat.coprime_primes (h ▸ hp₁) hp₀).2 (h ▸ hne.symm)
      rw [← h, norm_p_eq_inv (p := p) (F := ℂ_[p]), hcop'.norm_natCast_eq_one ℂ_[p], one_mul]
  -- one of the two is a unit
  obtain ⟨a, b, hab⟩ : ∃ a b : R, a * β + b * β' = 1 := by
    have h1 : (1 : R) ∈ Ideal.span ({β} : Set R) ⊔ Ideal.span ({β'} : Set R) := by
      rw [hcop]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨a, b, hxy⟩
  have hmax : 1 ≤ max ‖ψ β‖ ‖ψ β'‖ := by
    have h1 : ‖ψ (a * β) + ψ (b * β')‖ = 1 := by rw [← map_add, hab, map_one, norm_one]
    have ha : ‖ψ (a * β)‖ ≤ ‖ψ β‖ := by
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ a)
    have hb : ‖ψ (b * β')‖ ≤ ‖ψ β'‖ := by
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ b)
    calc (1 : ℝ) = ‖ψ (a * β) + ψ (b * β')‖ := h1.symm
      _ ≤ max ‖ψ (a * β)‖ ‖ψ (b * β')‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max ‖ψ β‖ ‖ψ β'‖ := max_le_max ha hb
  rcases le_max_iff.1 hmax with h | h
  · have h1 : ‖ψ β‖ = 1 := le_antisymm (hψ β) h
    exact Or.inl ⟨h1, by rw [h1, one_mul] at hprod; exact hprod⟩
  · have h1 : ‖ψ β'‖ = 1 := le_antisymm (hψ β') h
    exact Or.inr ⟨by rw [h1, mul_one] at hprod; exact hprod, h1⟩

end New

namespace ERH

open New

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The map `𝓞 P.F → ℂ_p` through the place `τ` of the CM type of `P.E s`. -/
noncomputable def levelReading (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : 𝓞 P.F →+* ℂ_[p] :=
  (ιₚ.comp (Φ τ)).comp ((algebraMap P.F (P.E s)).comp (algebraMap (𝓞 P.F) P.F))

lemma levelReading_apply (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) (x : 𝓞 P.F) :
    levelReading P s τ x = ιₚ (Φ τ (algebraMap P.F (P.E s) (x : P.F))) := rfl

lemma norm_levelReading_le_one (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) (x : 𝓞 P.F) : ‖levelReading P s τ x‖ ≤ 1 :=
  norm_le_one_of_isIntegral (levelReading P s τ) (RingOfIntegers.isIntegral x)

/-- **The level element at a place of the CM type, at a level prime.** On the hypotheses of the
field `level` of `ERH.ThetaModel`: at `p ∈ {p₀, p₁}` and every place `τ`, exactly one of `Φ τ β`,
`Φ τ (star β)` is a `p`-adic unit and the other has norm `p⁻¹`. -/
theorem norm_iota_phi_levelElement (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (τ : P.Φ s) :
    (‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ = 1 ∧
        ‖ιₚ (Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)))‖ = (p : ℝ)⁻¹) ∨
      (‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ = (p : ℝ)⁻¹ ∧
        ‖ιₚ (Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)))‖ = 1) :=
  norm_levelElement_eq_one_or (levelReading P s τ) (norm_levelReading_le_one P s τ) hp₀ hp₁ hne hp
    hβ hcop

open scoped Classical in
/-- The places `τ` of the CM type of `P.E s` at which `Φ τ β` is not a `p`-adic unit. -/
noncomputable def levelDefect (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (β : 𝓞 P.F) : Finset (P.Φ s) :=
  Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ < 1

open scoped Classical in
lemma mem_levelDefect (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (β : 𝓞 P.F) (τ : P.Φ s) :
    τ ∈ levelDefect P s (p := p) β ↔ ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ < 1 := by
  simp [levelDefect]

/-- **The size of `D_β` at a level prime:** `‖ιₚ (∏ τ, Φ τ β)‖ = p⁻¹ ^ #(levelDefect β)`. -/
theorem norm_iota_prod_phi_levelElement (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    ‖ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ =
      ((p : ℝ)⁻¹) ^ (levelDefect P s (p := p) β).card := by
  classical
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hτ (τ : P.Φ s) : ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ =
      if τ ∈ levelDefect P s (p := p) β then (p : ℝ)⁻¹ else 1 := by
    rcases norm_iota_phi_levelElement P s hp₀ hp₁ hne hp hβ hcop τ with ⟨h, -⟩ | ⟨h, -⟩
    · have hτ' : τ ∉ levelDefect P s (p := p) β := by
        rw [mem_levelDefect, h]; exact lt_irrefl _
      rw [h]; simp [hτ']
    · have hτ' : τ ∈ levelDefect P s (p := p) β := by
        rw [mem_levelDefect, h]; exact hlt
      rw [h]; simp [hτ']
  rw [map_prod, norm_prod, Finset.prod_congr rfl fun τ _ ↦ hτ τ, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

/-- The defects of `β` and of `star β` partition the CM type. -/
theorem card_levelDefect_add_card_levelDefect_star (P : Parameters k) (s : ℕ) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime)
    (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    (levelDefect P s (p := p) β).card + (levelDefect P s (p := p) (star β)).card =
      Fintype.card (P.Φ s) := by
  classical
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hcompl : levelDefect P s (p := p) (star β) = (levelDefect P s (p := p) β)ᶜ := by
    ext τ
    rw [Finset.mem_compl, mem_levelDefect, mem_levelDefect]
    rcases norm_iota_phi_levelElement P s hp₀ hp₁ hne hp hβ hcop τ with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']; simp [hlt]
    · rw [h, h']; simp [hlt]
  rw [hcompl, Finset.card_add_card_compl]

/-- **The unit `d_β / |C|`.** At a level prime, `D_β / (p ^ #(levelDefect β) * n)` is a `p`-adic
unit for every natural number `n` prime to `p`. -/
theorem norm_iota_prod_phi_levelElement_div (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    {n : ℕ} (hn : p.Coprime n) :
    ‖ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) /
        (((p ^ (levelDefect P s (p := p) β).card * n : ℕ) : ℂ_[p]))‖ = 1 := by
  have hpp : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [norm_div, norm_iota_prod_phi_levelElement P s hp₀ hp₁ hne hp hβ hcop, Nat.cast_mul,
    Nat.cast_pow, norm_mul, norm_pow, norm_p_eq_inv (p := p) (F := ℂ_[p]), hn.norm_natCast_eq_one ℂ_[p], mul_one]
  exact div_self (pow_ne_zero _ hpp)

/-- **The unit `d_β / |C|` as a unit of the integers of `ℂ_p`, with the Fourier denominator.** At a
level prime, for every `n` prime to `p` there is a unit `u` of `valRingCp p` with
`u = ιₚ D_β / (p ^ #(levelDefect β) * n)`, and for every `c` the Fourier coefficient
`c / (p ^ #(levelDefect β) * n)` is `(c / ιₚ D_β) * u`: the scalar of the field `level` times a
unit. -/
theorem exists_unit_levelScale (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    {n : ℕ} (hn : p.Coprime n) :
    ∃ u : (valRingCp p)ˣ,
      ((u : valRingCp p) : ℂ_[p]) =
        ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) /
          (((p ^ (levelDefect P s (p := p) β).card * n : ℕ) : ℂ_[p])) ∧
      ∀ c : ℂ_[p], c / (((p ^ (levelDefect P s (p := p) β).card * n : ℕ) : ℂ_[p])) =
        c / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) *
          ((u : valRingCp p) : ℂ_[p]) := by
  have hx := norm_iota_prod_phi_levelElement_div P s hp₀ hp₁ hne hp hβ hcop hn
  set d : ℂ_[p] := ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) with hd
  set N : ℂ_[p] := (((p ^ (levelDefect P s (p := p) β).card * n : ℕ) : ℂ_[p])) with hN
  have hx0 : d / N ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hd0 : d ≠ 0 := fun h ↦ hx0 (by rw [h, zero_div])
  have hN0 : N ≠ 0 := fun h ↦ hx0 (by rw [h, div_zero])
  have hinv : ‖(d / N)⁻¹‖ = 1 := by rw [norm_inv, hx, inv_one]
  refine ⟨⟨⟨d / N, hx.le⟩, ⟨(d / N)⁻¹, hinv.le⟩, Subtype.ext (mul_inv_cancel₀ hx0),
    Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl, fun c ↦ ?_⟩
  change c / N = c / d * (d / N)
  field_simp

/-- The scalar of the field `level`: `‖c / ιₚ D_β‖ = ‖c‖ * p ^ #(levelDefect β)`. -/
theorem norm_div_iota_prod_phi_levelElement (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp : p = p₀ ∨ p = p₁) (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (c : ℂ_[p]) :
    ‖c / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ =
      ‖c‖ * (p : ℝ) ^ (levelDefect P s (p := p) β).card := by
  rw [norm_div, norm_iota_prod_phi_levelElement P s hp₀ hp₁ hne hp hβ hcop, inv_pow, div_inv_eq_mul]

end ERH
