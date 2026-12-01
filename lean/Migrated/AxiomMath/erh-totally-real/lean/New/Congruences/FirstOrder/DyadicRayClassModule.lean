import New.Congruences.FirstOrder.OddClasses

/-!
# The `Σ`–`Σ'` class module at the prime `ℓ` and the localized annihilation statement

Brumer–Stark formalisation group, dyadic track (ORDER-0010-erh-27), first node.

The theorem of Dasgupta–Kakde–Silliman–Wang (arXiv 2310.16399, Theorem 1.2 under its condition
(A)) is used for the cyclotomic layer `H_b = E(μ_{ℓ^b}) / E⁺` with `Σ` = the infinite places and
the places above `ℓ`, `Σ' = {𝔮}`. Its class module is `Cl_Σ^{Σ'}(H_b)`: the ray class group
modulo the primes above `𝔮` of the ring of `ℓ`-integers of `H_b`. In the language of
`OddClasses.lean` its Pontryagin dual is the module of characters of `Gal(Ω / H_b)` vanishing on

  `raySplitInertia ℓ E 𝔮` = inertia at the places not above `𝔮` ∪ decomposition groups above `ℓ`,

a subset of `splitInertia ℓ E` (which also contains the inertia above `𝔮`).

* `RayLocalizedAnnihilationStatement ℓ E b`: the statement of `LocalizedAnnihilationStatement`
  on the dual of the minus part of `Cl_Σ^{Σ'}(H_b)` (the module to which the Ritter–Weiss
  injection `Cl_Σ^{Σ'}(H_b)_- ↪ ∇_Σ^{Σ'}(H_b)_-` applies);
* `localizedAnnihilation_of_rayLocalized`: it implies `LocalizedAnnihilationStatement ℓ E b`
  (forgetting the ray condition at `𝔮`: `Cl_Σ^{Σ'}(H_b) ↠ Cl(𝓞_{H_b}[1/ℓ])`, dually an inclusion
  of character modules).

* `annihilation_of_equivariant_surjection`: the interface for the Ritter–Weiss module on the dual
  side: an additive group `N` with operators, an equivariant surjection of `N` onto the dual of the
  minus part of the class group, and `∑ θ p • act p = 0` on `N`, give the annihilation of the dual
  of the class group.

This is a reduction (staging), not a proof of the annihilation: the statement on the ray module is
what the Fitting ideal theorem for `∇` must deliver. Next consumer: the proof of
`RayLocalizedAnnihilationStatement 2 (P.E s) b` from the Fitting ideal of `∇_Σ^{Σ'}(H_b)_{2,-}`
(nodes M2, M3, S2 of `erh/designs/brumer-stark-dependency-map-erh-11.md`).
-/

open NumberField
open scoped Pointwise

noncomputable section

namespace New.OddPart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- The vanishing set in `Gal(Ω/E)` for the `Σ`–`Σ'` class group, `Σ ⊇` the places above `ℓ`,
`Σ' = {𝔮}`: inertia groups at the finite places not above `𝔮`, and the full decomposition groups
at the places above `ℓ`. -/
def raySplitInertia (ℓ : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (𝔮 : FinPlace (maximalRealSubfield E)) : Set Gal(New.Ω / E) :=
  inertiaAwayFrom E 𝔮 ∪
    ⋃ (A : New.ClosurePlace) (_ : A.valuation (ℓ : New.Ω) < 1),
      (New.decompGroup Gal(New.Ω / E) A : Set Gal(New.Ω / E))

lemma raySplitInertia_subset (ℓ : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    raySplitInertia ℓ E 𝔮 ⊆ splitInertia ℓ E := by
  rintro x (hx | hx)
  · rcases inertiaAwayFrom_van (ℓ := ℓ) 𝔮 x hx with h | ⟨A, hA, hxA⟩
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨A, hA, hxA⟩
  · exact Or.inr hx

/-- Complex conjugation on the places of `Ω` and on the Galois group (a copy of a private lemma of
`OddClasses.lean`). -/
lemma conjPlace_smul' (k : Gal(New.Ω / E)) (B : New.ClosurePlace) :
    New.conjPlace (k • B) = New.conjGal k • New.conjPlace B := by
  ext x
  rw [New.conjPlace, ValuationSubring.mem_comap,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, New.conjPlace,
    ValuationSubring.mem_comap, ← map_inv, New.cmConj_conjGal_smul]

lemma raySplitInertia_star (ℓ : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) (x : Gal(New.Ω / E))
    (hx : x ∈ raySplitInertia ℓ E 𝔮) : New.conjGal x ∈ raySplitInertia ℓ E 𝔮 := by
  rcases hx with h | h_dec
  · exact Or.inl (inertiaAwayFrom_star 𝔮 x h)
  · right
    simp only [Set.mem_iUnion] at h_dec ⊢
    obtain ⟨A, hAℓ, hxA⟩ := h_dec
    refine ⟨New.conjPlace A, ?_, ?_⟩
    · rw [New.conjPlace, New.comap_apply_lt_one_iff, map_natCast]
      exact hAℓ
    · change New.conjGal x • New.conjPlace A = New.conjPlace A
      rw [← conjPlace_smul']
      exact congrArg New.conjPlace hxA

/-- **The annihilation statement on the dual of the minus part of the `Σ`–`Σ'` class group**
`Cl_Σ^{Σ'}(H_b)`, `Σ` = infinite places and places above `ℓ`, `Σ' = {𝔮}`: the statement of
`LocalizedAnnihilationStatement` with the characters allowed to ramify (tamely) at `𝔮`. -/
def RayLocalizedAnnihilationStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E]
    [NumberField E] [IsCMField E] [Algebra E New.Ω] (b : ℕ) : Prop :=
  ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
    (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
  ∀ z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ, (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
      (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) ∧
      ∀ (B : ℕ) (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
          (raySplitInertia_star ℓ 𝔮)) (x : New.OddPart.layerKer ℓ E b),
        ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x = 0

/-- A character vanishing on `splitInertia` vanishes on `raySplitInertia`: the inclusion of the
dual of `Cl(𝓞_{H_b}[1/ℓ])_-` into the dual of `Cl_Σ^{Σ'}(H_b)_-`. -/
def layerCharsMinusOfSplit {ℓ b B : ℕ} [New.ThePrime ℓ] (𝔮 : FinPlace (maximalRealSubfield E))
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (splitInertia_star ℓ E)) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮) :=
  ⟨⟨φ.1.1, φ.1.2.1, φ.1.2.2.1, fun x hx ↦ φ.1.2.2.2 x (raySplitInertia_subset ℓ 𝔮 hx)⟩, by
    have h := LinearMap.mem_ker.1 φ.2
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    funext x u
    exact congrFun (congrFun (congrArg Subtype.val h) x) u⟩

/-- **The statement on the ray module implies the localized annihilation statement.** -/
theorem localizedAnnihilation_of_rayLocalized {ℓ b : ℕ} [New.ThePrime ℓ]
    (h : RayLocalizedAnnihilationStatement ℓ E b) : LocalizedAnnihilationStatement ℓ E b := by
  intro η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz
  obtain ⟨θ, hθ, hann⟩ := h η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz
  refine ⟨θ, hθ, fun B φ x ↦ ?_⟩
  have key := hann B (layerCharsMinusOfSplit 𝔮 φ) x
  have hact : ∀ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      layerClassInvAct (raySplitInertia_star ℓ 𝔮) p (layerCharsMinusOfSplit 𝔮 φ) x =
        layerClassInvAct (splitInertia_star ℓ E) p φ x := fun p ↦ by
    unfold layerClassInvAct
    rfl
  simpa only [hact] using key

/-- **The interface for the Ritter–Weiss module (nodes M2, M3, S2 of the dependency map), on the
dual side.** Let `N` be an additive group with operators `act p` (`p` a class of the layer) and
let `π` be an additive surjection of `N` onto the dual of the minus part of the `Σ`–`Σ'` class
group, compatible with the operators. If `∑_p θ p • act p` kills `N`, it kills the dual of the
class group.

In the application `N` is the dual of `∇_Σ^{Σ'}(H_b)_{ℓ,-}` modulo `ℓ^B`, the surjection is the
dual of the injection `Cl_Σ^{Σ'}(H_b)_- ↪ ∇` (valid under condition (A)), and `∑_p θ p • act p`
kills `N` because `Θ^#` lies in the Fitting ideal of `∇`. -/
theorem annihilation_of_equivariant_surjection {ℓ b B : ℕ} [New.ThePrime ℓ]
    (𝔮 : FinPlace (maximalRealSubfield E)) {N : Type*} [AddCommGroup N]
    (act : (ZMod (ℓ ^ b))ˣ × ℤˣ → N →+ N)
    (π : N →+ New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮))
    (hπ : Function.Surjective π)
    (hact : ∀ (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (n : N) (x : New.OddPart.layerKer ℓ E b),
      layerClassInvAct (raySplitInertia_star ℓ 𝔮) p (π n) x = (π (act p n)).1.1 x)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ) (hθ : ∀ n : N, ∑ p, θ p • act p n = 0)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮)) (x : New.OddPart.layerKer ℓ E b) :
    ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x = 0 := by
  obtain ⟨n, rfl⟩ := hπ φ
  let ev : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮) →+ (Unit → New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) :=
    { toFun := fun ψ ↦ ψ.1.1 x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h1 : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • ev (π (act p n)) =
      ev (π (∑ p, θ p • act p n)) := by
    rw [map_sum, map_sum]
    simp only [map_zsmul]
  have h2 : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p (π n) x =
      ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • ev (π (act p n)) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hact p n x]; rfl
  rw [h2, h1, hθ n, map_zero, map_zero]

end New.OddPart
