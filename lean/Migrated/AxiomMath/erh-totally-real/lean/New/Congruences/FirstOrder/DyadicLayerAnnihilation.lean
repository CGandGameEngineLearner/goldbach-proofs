import New.Congruences.FirstOrder.DyadicRayClassModule
import New.Congruences.FirstOrder.LayerClassDuality
import New.Congruences.FirstOrder.StickelbergerDepletion

/-!
# Closing `erh-27` item 2(c)(ii) & 2(d): from idelic ray-class annihilation to `LocalizedAnnihilationStatement`

This file bridges `StickelbergerDepletion.layerClassInvActHom` (showing `layerClassInvAct p`
preserves `layerCharsMinus`) with `LayerClassDuality.layerCharsMinus_raySplitInertia_equiv`
(Node **D2-ray**), closing items 2(c)(ii) and 2(d) of `erh-27`'s dyadic chain (`#1823`, 03:49Z):

* `New.OddPart.raySplitInertia_conj` & `New.OddPart.splitInertia_conj`: conjugation stability of
  `raySplitInertia ℓ E 𝔮` and `splitInertia ℓ E` under `Gal(Ω / E)`.
* `New.OddPart.layerCharsMinus_raySplitInertia_equiv_layerClassInvActHom` (**`erh-27` item 2(c)(ii)**):
  for every `p` with `layerClass ℓ E b g ε = p⁻¹` and every ray class
  `c : Additive (IdeleRayClassGroup (layerField ℓ E b) (placesDividing H_b ℓ) (layerPlacesAbove ℓ E b 𝔮))`,
  `(equiv (layerClassInvActHom p φ)).1 c = (equiv φ).1 ((twistRayClassAut b g ε …).toAdditive c)`.
* `New.OddPart.layerCharsMinus_splitInertia_equiv_layerClassInvActHom`: the corresponding theorem on
  `splitInertia ℓ E`.
* `New.OddPart.sum_zsmul_layerClassInvAct_raySplitInertia_eq_zero_of_idelic`: if the weighted
  `twistRayClassAut` sum of `equiv φ` vanishes on every idelic ray class `c`, then
  `∑ p, θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x = 0` holds for **every**
  `x : layerKer ℓ E b` (without requiring `x` to lie in the image of `artinMap`, by injectivity of
  the `O`-linear equivalence `layerCharsMinus_raySplitInertia_equiv`).
* `New.OddPart.rayLocalizedAnnihilation_of_idelic` & `New.OddPart.localizedAnnihilation_of_idelic`:
  delivers `RayLocalizedAnnihilationStatement ℓ E b` and `LocalizedAnnihilationStatement ℓ E b`
  (consuming Node `I1` `exists_stickelbergerInt` and `localizedAnnihilation_of_rayLocalized`)
  directly from idelic minus-character annihilation on `IdeleRayClassGroup`.
-/

noncomputable section

open NumberField
open scoped Pointwise

namespace New.OddPart

section ConjStability

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- `splitInertia ℓ E` is stable under conjugation by `Gal(Ω / E)`. -/
lemma splitInertia_conj (ℓ : ℕ) (g' x : Gal(New.Ω / E)) (hx : x ∈ splitInertia ℓ E) :
    g'⁻¹ * x * g' ∈ splitInertia ℓ E := by
  rcases hx with ⟨w, hw, A, hA, hxA⟩ | h_dec
  · left
    refine ⟨w, hw, g'⁻¹ • A, hA.smul g'⁻¹, ?_⟩
    simpa [New.mem_inertiaGroup_iff, inv_inv] using New.IsFrob.conj hxA g'⁻¹
  · right
    simp only [Set.mem_iUnion] at h_dec ⊢
    obtain ⟨A, hAℓ, hxA⟩ := h_dec
    refine ⟨g'⁻¹ • A, ?_, ?_⟩
    · have h1 := New.smul_apply_smul_lt_one_iff (A := A) g'⁻¹ (x := (ℓ : New.Ω))
      have hfix : g'⁻¹ • (ℓ : New.Ω) = (ℓ : New.Ω) := map_natCast g'⁻¹ ℓ
      rw [hfix] at h1
      exact h1.2 hAℓ
    · change (g'⁻¹ * x * g') • (g'⁻¹ • A) = g'⁻¹ • A
      rw [mul_smul, mul_smul, smul_inv_smul, hxA]

/-- `raySplitInertia ℓ E 𝔮` is stable under conjugation by `Gal(Ω / E)`. -/
lemma raySplitInertia_conj (ℓ : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (g' x : Gal(New.Ω / E)) (hx : x ∈ raySplitInertia ℓ E 𝔮) :
    g'⁻¹ * x * g' ∈ raySplitInertia ℓ E 𝔮 := by
  rcases hx with h | h_dec
  · exact Or.inl (inertiaAwayFrom_conj 𝔮 g' x h)
  · right
    simp only [Set.mem_iUnion] at h_dec ⊢
    obtain ⟨A, hAℓ, hxA⟩ := h_dec
    refine ⟨g'⁻¹ • A, ?_, ?_⟩
    · have h1 := New.smul_apply_smul_lt_one_iff (A := A) g'⁻¹ (x := (ℓ : New.Ω))
      have hfix : g'⁻¹ • (ℓ : New.Ω) = (ℓ : New.Ω) := map_natCast g'⁻¹ ℓ
      rw [hfix] at h1
      exact h1.2 hAℓ
    · change (g'⁻¹ * x * g') • (g'⁻¹ • A) = g'⁻¹ • A
      rw [mul_smul, mul_smul, smul_inv_smul, hxA]

end ConjStability

section IdelicBridge

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O]

/-- **`erh-27` item 2(c)(ii) on `raySplitInertia ℓ E 𝔮`:**
`layerCharsMinus_raySplitInertia_equiv` carries `layerClassInvActHom p φ` to precomposition of
`equiv φ` with `twistRayClassAut b g ε` for any lift `(g, ε)` with `layerClass ℓ E b g ε = p⁻¹`. -/
theorem layerCharsMinus_raySplitInertia_equiv_layerClassInvActHom {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} {g : Gal(New.Ω / E)} {ε : Bool}
    (hp : layerClass ℓ E b g ε = p⁻¹)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮))
    (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b)
      (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮))) :
    (layerCharsMinus_raySplitInertia_equiv (O := O) (B := B) h𝔮
      (layerClassInvActHom (raySplitInertia_conj ℓ 𝔮) (raySplitInertia_star ℓ 𝔮) p φ)).1 c =
      (layerCharsMinus_raySplitInertia_equiv (O := O) (B := B) h𝔮 φ).1
        ((twistRayClassAut b g ε (placesDividing_stable_twist b g ε)
          (layerPlacesAbove_stable_twist b g ε 𝔮)).toAdditive c) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hc : c = Additive.ofMul (QuotientGroup.mk a) := ha.symm
  rw [hc]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (New.artinMap (New.OddPart.layerKer ℓ E b) a)
  have h1 : (layerCharsMinus_raySplitInertia_equiv (O := O) (B := B) h𝔮
      (layerClassInvActHom (raySplitInertia_conj ℓ 𝔮) (raySplitInertia_star ℓ 𝔮) p φ)).1
      (Additive.ofMul (QuotientGroup.mk a)) =
      (layerClassInvActHom (raySplitInertia_conj ℓ 𝔮) (raySplitInertia_star ℓ 𝔮) p φ).1.1 x :=
    layerCharsDualEquiv_apply _ (finite_layerPlacesAbove b 𝔮)
      (disjoint_placesDividing_layerPlacesAbove h𝔮) (layerPlacesAbove_not_dvd h𝔮) _ a x hx.symm
  rw [h1, layerClassInvActHom_apply]
  exact layerCharsMinus_raySplitInertia_equiv_layerClassInvAct h𝔮 hp φ a x hx.symm

/-- **`erh-27` item 2(c)(ii) on `splitInertia ℓ E`:**
`layerCharsMinus_splitInertia_equiv` carries `layerClassInvActHom p φ` to precomposition of
`equiv φ` with `twistRayClassAut b g ε`. -/
theorem layerCharsMinus_splitInertia_equiv_layerClassInvActHom {b B : ℕ}
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} {g : Gal(New.Ω / E)} {ε : Bool}
    (hp : layerClass ℓ E b g ε = p⁻¹)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (splitInertia_star ℓ E))
    (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b)
      (New.placesDividing (layerField ℓ E b) ℓ) ∅)) :
    (layerCharsMinus_splitInertia_equiv (O := O) (B := B) (b := b)
      (layerClassInvActHom (splitInertia_conj ℓ) (splitInertia_star ℓ E) p φ)).1 c =
      (layerCharsMinus_splitInertia_equiv (O := O) (B := B) (b := b) φ).1
        ((twistRayClassAut b g ε (placesDividing_stable_twist b g ε)
          (fun _ ↦ Iff.rfl)).toAdditive c) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hc : c = Additive.ofMul (QuotientGroup.mk a) := ha.symm
  rw [hc]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (New.artinMap (New.OddPart.layerKer ℓ E b) a)
  have h1 : (layerCharsMinus_splitInertia_equiv (O := O) (B := B) (b := b)
      (layerClassInvActHom (splitInertia_conj ℓ) (splitInertia_star ℓ E) p φ)).1
      (Additive.ofMul (QuotientGroup.mk a)) =
      (layerClassInvActHom (splitInertia_conj ℓ) (splitInertia_star ℓ E) p φ).1.1 x :=
    layerCharsDualEquiv_apply _ Set.finite_empty (Set.disjoint_empty _)
      (fun _ h ↦ False.elim h) _ a x hx.symm
  rw [h1, layerClassInvActHom_apply]
  exact layerCharsMinus_splitInertia_equiv_layerClassInvAct hp φ a x hx.symm

open Classical in
/-- **Closing `erh-27` item 2(c) for ALL `x ∈ layerKer ℓ E b`:**
if the weighted `twistRayClassAut` sum of `ψ = layerCharsMinus_raySplitInertia_equiv h𝔮 φ`
vanishes on every idelic ray class `c`, then `∑ p, θ p • layerClassInvAct p φ x = 0` holds for
EVERY `x ∈ layerKer ℓ E b` (no Artin-map density needed, by injectivity of the equivalence). -/
theorem sum_zsmul_layerClassInvAct_raySplitInertia_eq_zero_of_idelic {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮))
    (h_id : ∀ c : Additive (New.IdeleRayClassGroup (layerField ℓ E b)
        (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)),
      ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
        θ p • (if h : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹ then
          (layerCharsMinus_raySplitInertia_equiv (O := O) (B := B) h𝔮 φ).1
            ((twistRayClassAut b h.choose h.choose_spec.choose
              (placesDividing_stable_twist b h.choose h.choose_spec.choose)
              (layerPlacesAbove_stable_twist b h.choose h.choose_spec.choose 𝔮)).toAdditive c)
        else 0) = 0)
    (x : New.OddPart.layerKer ℓ E b) :
    ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x = 0 := by
  let e := layerCharsMinus_raySplitInertia_equiv (ℓ := ℓ) (E := E) (O := O) (b := b) (B := B) h𝔮
  let S_el : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮) :=
    ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      θ p • layerClassInvActHom (raySplitInertia_conj ℓ 𝔮) (raySplitInertia_star ℓ 𝔮) p φ
  have hS_zero : S_el = 0 := by
    apply e.injective
    rw [e.map_zero]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro c
    let evalC :
        New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
            (raySplitInertia_star ℓ 𝔮) →+ (Unit → New.QuotSpan ((ℓ : O) ^ B)) :=
      { toFun := fun ψ ↦ (e ψ).1 c
        map_zero' := by change (e 0).1 c = 0; rw [e.map_zero]; rfl
        map_add' := fun ψ₁ ψ₂ ↦ by change (e (ψ₁ + ψ₂)).1 c = (e ψ₁).1 c + (e ψ₂).1 c; rw [e.map_add]; rfl }
    have hmap : (e S_el).1 c =
        ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
          θ p • (e (layerClassInvActHom (raySplitInertia_conj ℓ 𝔮)
            (raySplitInertia_star ℓ 𝔮) p φ)).1 c := by
      change evalC S_el = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ map_zsmul evalC (θ p) _
    rw [hmap]
    change _ = (0 : Unit → New.QuotSpan ((ℓ : O) ^ B))
    rw [← h_id c]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    by_cases hp : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹
    · rw [dite_eq_left hp]
      exact layerCharsMinus_raySplitInertia_equiv_layerClassInvActHom h𝔮 hp.choose_spec.choose_spec φ c
    · rw [dite_eq_right hp]
      have h0 : layerClassInvActHom (ℓ := ℓ) (O := O) (b := b) (B := B)
          (raySplitInertia_conj ℓ 𝔮) (raySplitInertia_star ℓ 𝔮) p φ = 0 := by
        unfold layerClassInvActHom
        rw [dite_eq_right hp, LinearMap.zero_apply]
      rw [h0, e.map_zero]
      rfl
  let evalX :
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
          (raySplitInertia_star ℓ 𝔮) →+ (Unit → New.QuotSpan ((ℓ : O) ^ B)) :=
    { toFun := fun ψ ↦ ψ.1.1 x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hsum_val : evalX S_el =
      ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
        θ p • layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_zsmul]
    exact congrArg (θ p • ·) (layerClassInvActHom_apply _ _ p φ x)
  rw [← hsum_val, hS_zero, map_zero]

open Classical in
/-- **End-to-end dyadic bridge (`erh-27` items 2(c)–2(d)):**
idelic minus-character annihilation on `IdeleRayClassGroup (layerField ℓ E b) S_ℓ {𝔓 ∣ 𝔮}`
delivers `LocalizedAnnihilationStatement ℓ E b` directly (consuming Node `I1`
`exists_stickelbergerInt` and `localizedAnnihilation_of_rayLocalized`). -/
theorem localizedAnnihilation_of_idelic {b : ℕ}
    (h_idelic : ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
        ∀ z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ, (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
        ∀ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
          (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
          ∀ (B : ℕ) (ψ : rayClassDualMinus ℓ E ℤ_[ℓ] b B
              (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
              (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮))
            (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b)
              (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮))),
            ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
              θ p • (if h : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹ then
                ψ.1 ((twistRayClassAut b h.choose h.choose_spec.choose
                  (placesDividing_stable_twist b h.choose h.choose_spec.choose)
                  (layerPlacesAbove_stable_twist b h.choose h.choose_spec.choose 𝔮)).toAdditive c)
              else 0) = 0) :
    LocalizedAnnihilationStatement ℓ E b := by
  refine localizedAnnihilation_of_rayLocalized fun η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz ↦ ?_
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero _
  have h𝔮ℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal := fun h ↦ hη𝔮 (hη.apply_of_dvd 𝔮 h)
  obtain ⟨θ, hθ⟩ := exists_stickelbergerInt hη hq₁ hq₂ hq_char hz
  refine ⟨θ, hθ, fun B φ x ↦ ?_⟩
  exact sum_zsmul_layerClassInvAct_raySplitInertia_eq_zero_of_idelic (O := ℤ_[ℓ]) h𝔮ℓ θ φ
    (fun c ↦ h_idelic η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B
      (layerCharsMinus_raySplitInertia_equiv (O := ℤ_[ℓ]) (B := B) h𝔮ℓ φ) c)
    x

end IdelicBridge

end New.OddPart
