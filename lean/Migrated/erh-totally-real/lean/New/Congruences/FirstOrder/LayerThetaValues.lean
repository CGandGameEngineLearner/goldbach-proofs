import New.Congruences.FirstOrder.RibetLayerGenerator
import New.Congruences.FirstOrder.LayerCharacterValues

/-!
# Character values of the Stickelberger element of the layer

For a datum `D : LayerRibetDatum p E b` of the odd layer `H_b = E(μ_{p^b})` over `F = E⁺`, the
element `D.thetaSharp = ∑_γ D.signed γ · [γ]` of `ℤ_p[Γ]`, `Γ = Gal(H_b/E)` (the image of the
cyclotomic character), has the integer coefficients
`D.coeff (γ, 1) - D.coeff (-γ, -1)`. An odd character of `Gal(H_b/F)` is a pair `(χ, a)` — a
Dirichlet character modulo `p^b` and a sign exponent — with `χ(-1) · (-1)^a = -1`. This file
proves that the value of such a character on `D.thetaSharp` is

`(1 - N𝔮 · χ(N𝔮) · η(𝔮)^a) · L(0)`,

`L` the `L`-series with coefficients `χ(N I) · η(I)^a`, and, when these coefficients are given
by a ray class character `ρ`, expresses it by `New.entireRayHeckeL F ρ 0`.

* `New.entireRayHeckeL_eq_of_isDirichletValue`: the entire completion of a ray class character
  at `k ≠ 1` from a value of its Dirichlet series (`k - 1` times it for a principal character);
* `LayerRibetDatum.coeff_eq_zero_of_not_layerClass`: the coefficients vanish off `Gal(H_b/F)`;
* `LayerRibetDatum.sum_char_mul_coeff`: `∑_t χ(t.1) t.2^a · coeff t = (1 - N𝔮 Ψ(𝔮)) · w`;
* `LayerRibetDatum.sum_char_mul_signed`: the sum over `Γ` of `χ(γ)` times the coefficient of
  `D.thetaSharp` is that sum, for an odd `(χ, a)`;
* `IsRelSymbol.exists_prime_conj`, `LayerRibetDatum.not_isPrincipal_of_odd`: an odd character
  of the layer is not principal (a prime of the class of the complex conjugation, Chebotarev);
* `LayerRibetDatum.entireRayHeckeL_mul_eq_sum_signed`: the character value by the entire Hecke
  `L`-function of a ray class character with these coefficients.

For `ERH.DasguptaKakdeOddInput`: the fields `theta`, `analytic` of `RibetLayerPresentation` for
the actual layer (comparison of `D.thetaSharp`, depleted at every prime over `p`, with the element
depleted at the level only). `LayerRibetDatum.exists_modulus_entireRayHeckeL_mul_eq_sum_signed`
is the statement without hypotheses, on the ray class characters of
`New.OddPart.exists_layer_rayClassCharacter` (`OddClasses.lean`).
-/

open NumberField

namespace New

open scoped Classical in
/-- **The entire completion of a ray class character from a value of its Dirichlet series.** -/
theorem entireRayHeckeL_eq_of_isDirichletValue {K : Type} [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (ρ : DedekindZetaZeroFree.RayClassCharacter K m) {k w : ℂ}
    (hk : k ≠ 1) (hw : IsDirichletValue (fun I ↦ ρ I) k w) :
    entireRayHeckeL K ρ k = (if ρ.IsPrincipal then k - 1 else 1) * w := by
  obtain ⟨L, hL, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt K hm ρ
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  let d : ℂ → ℂ := fun s ↦ if ρ.IsPrincipal then s - 1 else 1
  have hd : ∀ s : ℂ, s ≠ 1 → d s ≠ 0 := by
    intro s hs
    by_cases hp : ρ.IsPrincipal
    · simp only [d, hp, ↓reduceIte]
      exact sub_ne_zero.2 hs
    · simp only [d, hp, ↓reduceIte]
      exact one_ne_zero
  have hd_diff : DifferentiableOn ℂ d {1}ᶜ := by
    by_cases hp : ρ.IsPrincipal
    · simp only [d, hp, ↓reduceIte]
      exact differentiableOn_id.sub (differentiableOn_const 1)
    · simp only [d, hp, ↓reduceIte]
      exact differentiableOn_const 1
  have hw' := hw
  obtain ⟨f, hf, hsum, rfl⟩ := hw
  have hg : IsDirichletValue (fun I ↦ ρ I) k (L k / d k) := by
    refine ⟨fun s ↦ L s / d s, hL.1.differentiableOn.div hd_diff fun s hs ↦ hd s (by simpa using hs),
      fun s hs ↦ ?_, rfl⟩
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
    have h1 : L s = d s * f s := by
      rw [hL.2 s hs, (hsum s hs).tsum_eq]
    have h2 : L s / d s = f s := by
      rw [h1, mul_div_cancel_left₀ _ (hd s hs1)]
    have h3 := hsum s hs
    rw [← h2] at h3
    exact h3
  have h := hg.unique hk hw'
  exact (div_eq_iff (hd k hk)).1 h |>.trans (mul_comm _ _)

end New

namespace New.OddPart

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- **A prime in the class of the complex conjugation** (Chebotarev): inert in `E` and of norm
`≡ -1` modulo `ℓ ^ M`. -/
theorem IsRelSymbol.exists_prime_conj {ℓ : ℕ} [ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (M : ℕ) :
    ∃ v : FinPlace (maximalRealSubfield E), η v.asIdeal = -1 ∧ (v.q : ZMod (ℓ ^ M)) = -1 := by
  have : NeZero (ℓ ^ M) := ⟨pow_ne_zero M (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨v, hv, -, A, hA, σ, hσ, h_fix, h_cyc⟩ :=
    exists_degreeOne_isFrob (E := E) ℓ (New.Selmer.conjPlus E) M hη.finite_apply_eq_zero
  have hη0 : η v.asIdeal ≠ 0 := hv
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hη0 (hη.apply_of_dvd v h)
  have hN : A ((ℓ ^ M : ℕ) : Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hl, one_pow]
  refine ⟨v, hη.apply_eq_neg_one_of_isFrob_of_star v hη0 hA hσ
    fun x ↦ (h_fix x).trans (cmConj_algebraMap x), ?_⟩
  rw [← hσ.cyclotomicCharMod_eq hN, h_cyc,
    New.Selmer.isComplexConj_conjPlus.cyclotomicCharMod_eq_neg_one, Units.val_neg, Units.val_one]

end New.OddPart

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New New.OddPart

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b))

local notation "F" => maximalRealSubfield E
local notation "cyc" => cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b)

/-- The smoothed coefficients vanish at the labels that are not classes of `Gal(H_b/F)`. -/
theorem coeff_eq_zero_of_not_layerClass (t : (ZMod (p ^ b))ˣ × ℤˣ)
    (ht : ¬∃ (x : Gal(Ω/E)) (ε : Bool), layerClass p E b x ε = t) : D.coeff t = 0 :=
  theta_eq_zero_of_not_exists_layerClass D.relative D.norm_frob D.sign_frob D.value_at_zero
    D.smoothing t ht

/-- **The `(χ, a)`-combination of the smoothed coefficients** is
`(1 - N𝔮 · χ(N𝔮) η(𝔮)^a)` times the value at `0` of the `L`-series with coefficients
`χ(N I) · η(I)^a`. -/
theorem sum_char_mul_coeff (χ : DirichletCharacter ℂ (p ^ b)) (a : ℕ)
    {c : Ideal (𝓞 F) → ℂ}
    (hc : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → c I =
      if D.symbol I = 0 then 0 else χ (Ideal.absNorm I : ZMod (p ^ b)) * ((D.symbol I : ℤ) : ℂ) ^ a)
    {w : ℂ} (hw : IsDirichletValue c 0 w) :
    ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, labelChar χ a t * (D.coeff t : ℂ) =
      (1 - (D.q.q : ℂ) * labelChar χ a D.frob) * w := by
  have hW : ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, labelChar χ a t * D.value t = w :=
    sum_char_mul_value_eq D.relative b χ a zero_ne_one D.value_at_zero hc hw
  have hshift : ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, labelChar χ a t * D.value (t * D.frob⁻¹) =
      labelChar χ a D.frob * w := by
    rw [← hW, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight D.frob⁻¹) _ _ fun t ↦ ?_
    change _ = labelChar χ a D.frob * (labelChar χ a (t * D.frob⁻¹) * D.value (t * D.frob⁻¹))
    rw [← mul_assoc, ← map_mul, mul_comm D.frob, inv_mul_cancel_right]
  calc ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, labelChar χ a t * (D.coeff t : ℂ)
      = ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, (labelChar χ a t * D.value t -
          (D.q.q : ℂ) * (labelChar χ a t * D.value (t * D.frob⁻¹))) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [D.smoothing t]; ring
    _ = (1 - (D.q.q : ℂ) * labelChar χ a D.frob) * w := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hW, hshift]
        ring

/-- The label of an element of `Γ = Gal(H_b/E)` (`ε = false`) or of its product with the complex
conjugation (`ε = true`). -/
def label (x : (cyc).range × Bool) : (ZMod (p ^ b))ˣ × ℤˣ :=
  ((x.1 : (ZMod (p ^ b))ˣ) * (bif x.2 then -1 else 1), bif x.2 then -1 else 1)

omit [NumberField E] [IsCMField E] in
lemma label_injective : Function.Injective (label (p := p) (E := E) (b := b)) := by
  rintro ⟨γ, ε⟩ ⟨γ', ε'⟩ h
  have h2 : (bif ε then (-1 : ℤˣ) else 1) = bif ε' then -1 else 1 := congrArg Prod.snd h
  have hε : ε = ε' := by
    cases ε <;> cases ε' <;> first | rfl | exact absurd h2 (by decide)
  subst hε
  have h1 := congrArg Prod.fst h
  exact Prod.ext (Subtype.ext (mul_right_cancel h1)) rfl

/-- **The value of an odd character on the coefficients of `D.thetaSharp`**: for
`χ(-1) · (-1)^a = -1`, the sum over `Γ` of `χ(γ) · (coeff (γ, 1) - coeff (-γ, -1))` is the
`(χ, a)`-combination of all the smoothed coefficients. -/
theorem sum_char_mul_signed [Fintype (cyc).range] (χ : DirichletCharacter ℂ (p ^ b)) (a : ℕ)
    (hodd : χ (-1) * (-1 : ℂ) ^ a = -1) :
    ∑ γ : (cyc).range, χ ((γ.val : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) *
        (((D.coeff (γ.val, 1) - D.coeff (-γ.val, -1) : ℤ)) : ℂ) =
      ∑ t : (ZMod (p ^ b))ˣ × ℤˣ, labelChar χ a t * (D.coeff t : ℂ) := by
  have h0 : ∀ t : (ZMod (p ^ b))ˣ × ℤˣ, t ∉ Set.range (label (p := p) (E := E) (b := b)) →
      labelChar χ a t * (D.coeff t : ℂ) = 0 := by
    intro t ht
    rw [D.coeff_eq_zero_of_not_layerClass t, Int.cast_zero, mul_zero]
    rintro ⟨x, ε, hx⟩
    exact ht ⟨(⟨cyc x, x, rfl⟩, ε), hx⟩
  rw [← Fintype.sum_of_injective label label_injective
    (fun x ↦ labelChar χ a (label x) * (D.coeff (label x) : ℂ)) _ h0 fun _ ↦ rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Fintype.sum_bool]
  have hneg : χ (((-(γ : (ZMod (p ^ b))ˣ) : (ZMod (p ^ b))ˣ)) : ZMod (p ^ b)) * (-1 : ℂ) ^ a =
      -χ ((γ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) := by
    rw [Units.val_neg, ← mul_neg_one, map_mul, mul_assoc, hodd, mul_neg_one]
  simp only [label, labelChar_apply, Bool.cond_true, Bool.cond_false, mul_neg_one, mul_one, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, one_pow, Int.cast_sub]
  rw [← Units.val_neg, hneg]
  ring

/-- **The odd characters of the layer are not principal**: a ray class character with the
coefficients `χ(N I) · η(I)^a`, `χ(-1) · (-1)^a = -1`, takes the value `-1` at a prime of the
class of the complex conjugation (Chebotarev). -/
theorem not_isPrincipal_of_odd (χ : DirichletCharacter ℂ (p ^ b)) (a : ℕ)
    (hodd : χ (-1) * (-1 : ℂ) ^ a = -1) {m : Ideal (𝓞 F)}
    (hsup : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ D.symbol I ≠ 0))
    (ρ : DedekindZetaZeroFree.RayClassCharacter F m)
    (hρ : ∀ I : Ideal (𝓞 F), ρ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
      else χ (Ideal.absNorm I : ZMod (p ^ b)) * ((D.symbol I : ℤ) : ℂ) ^ a) :
    ¬ρ.IsPrincipal := by
  intro hp
  obtain ⟨v, hv1, hv2⟩ := D.relative.exists_prime_conj b
  have hsupv : v.asIdeal ⊔ m = ⊤ := (hsup _ v.ne_bot).2 (by rw [hv1]; decide)
  have h1 := hp v.asIdeal v.ne_bot hsupv
  have hnot : ¬(v.asIdeal = ⊥ ∨ v.asIdeal ⊔ m ≠ ⊤) := by
    rintro (h | h)
    · exact v.ne_bot h
    · exact h hsupv
  have hq : (Ideal.absNorm v.asIdeal : ZMod (p ^ b)) = -1 := hv2
  rw [hρ, ite_eq_right hnot, hv1, hq, Int.cast_neg, Int.cast_one, hodd] at h1
  norm_num at h1

open scoped Classical in
/-- **The value of an odd character on `D.thetaSharp` by the entire Hecke `L`-function.** Let
`ρ` be a ray class character with the coefficients `χ(N I) · η(I)^a` of the odd character
`(χ, a)` of the layer. Then
`L(ρ, 0) · (1 - N𝔮 · χ(N𝔮) η(𝔮)^a) = ∑_γ χ(γ) · (coefficient of γ in D.thetaSharp)`. -/
theorem entireRayHeckeL_mul_eq_sum_signed [Fintype (cyc).range]
    (χ : DirichletCharacter ℂ (p ^ b)) (a : ℕ) (hodd : χ (-1) * (-1 : ℂ) ^ a = -1)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (hsup : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ D.symbol I ≠ 0))
    (ρ : DedekindZetaZeroFree.RayClassCharacter F m)
    (hρ : ∀ I : Ideal (𝓞 F), ρ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
      else χ (Ideal.absNorm I : ZMod (p ^ b)) * ((D.symbol I : ℤ) : ℂ) ^ a) :
    entireRayHeckeL F ρ 0 * (1 - (D.q.q : ℂ) * labelChar χ a D.frob) =
      ∑ γ : (cyc).range, χ ((γ.val : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) *
        (((D.coeff (γ.val, 1) - D.coeff (-γ.val, -1) : ℤ)) : ℂ) := by
  have hc : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ρ I =
      if D.symbol I = 0 then 0
        else χ (Ideal.absNorm I : ZMod (p ^ b)) * ((D.symbol I : ℤ) : ℂ) ^ a := by
    intro I hI
    rw [hρ I]
    by_cases h : D.symbol I = 0
    · have h1 : I = ⊥ ∨ I ⊔ m ≠ ⊤ := Or.inr fun ht ↦ (hsup I hI).1 ht h
      simp only [h1, h, ↓reduceIte]
    · have h1 : ¬(I = ⊥ ∨ I ⊔ m ≠ ⊤) := by
        rintro (h2 | h2)
        · exact hI h2
        · exact h2 ((hsup I hI).2 h)
      simp only [h1, h, ↓reduceIte]
  have hW := isDirichletValue_char_sum D.relative b χ a D.value_at_zero hc
  rw [entireRayHeckeL_eq_of_isDirichletValue hm ρ zero_ne_one hW, D.sum_char_mul_signed χ a hodd,
    D.sum_char_mul_coeff χ a hc hW, ite_eq_right (D.not_isPrincipal_of_odd χ a hodd hsup ρ hρ), one_mul]
  ring

/-- **The values of the odd characters on `D.thetaSharp`.** There is a nonzero modulus `m`,
prime exactly to the ideals on which the symbol does not vanish, such that every odd character
`(χ, a)` of the layer is a ray class character `ρ` modulo `m`, not principal, and
`L(ρ, 0) · (1 - N𝔮 · χ(N𝔮) η(𝔮)^a) = ∑_γ χ(γ) · (coefficient of γ in D.thetaSharp)`. -/
theorem exists_modulus_entireRayHeckeL_mul_eq_sum_signed [Fintype (cyc).range] :
    ∃ m : Ideal (𝓞 F), m ≠ ⊥ ∧
      (∀ I : Ideal (𝓞 F), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ D.symbol I ≠ 0)) ∧
      ∀ (χ : DirichletCharacter ℂ (p ^ b)) (a : ℕ), χ (-1) * (-1 : ℂ) ^ a = -1 →
        ∃ ρ : DedekindZetaZeroFree.RayClassCharacter F m,
          (∀ I : Ideal (𝓞 F), ρ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
            else χ (Ideal.absNorm I : ZMod (p ^ b)) * ((D.symbol I : ℤ) : ℂ) ^ a) ∧
          ¬ρ.IsPrincipal ∧
          entireRayHeckeL F ρ 0 * (1 - (D.q.q : ℂ) * labelChar χ a D.frob) =
            ∑ γ : (cyc).range, χ ((γ.val : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) *
              (((D.coeff (γ.val, 1) - D.coeff (-γ.val, -1) : ℤ)) : ℂ) := by
  obtain ⟨m, hm, hsup, hρ⟩ := exists_layer_rayClassCharacter D.relative b
  refine ⟨m, hm, hsup, fun χ a hodd ↦ ?_⟩
  obtain ⟨ρ, h⟩ := hρ χ a
  exact ⟨ρ, h, D.not_isPrincipal_of_odd χ a hodd hsup ρ h,
    D.entireRayHeckeL_mul_eq_sum_signed χ a hodd hm hsup ρ h⟩

end New.OddPart.SelmerLayer.LayerRibetDatum
