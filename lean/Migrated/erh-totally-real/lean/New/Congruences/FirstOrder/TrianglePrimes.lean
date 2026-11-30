import Lib.Cyclotomic.OddSha
import Lib.GaloisRep.TaylorWiles
import Lib.General.Algebra.SharpMinors
import New.Congruences.FirstOrder.KummerMaps
import New.Derivatives.Field.PrimeDecomposition
import New.Targets

/-!
# Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii

Auxiliary (Taylor–Wiles) places that cut down the even classes of the Tate twists, with Frobenius
data in a prescribed set.

The places are indexed by an exponent e > 0 and a test point, and are chosen one after another. Step
1 finds a new Kummer map (`New.Selmer.IsKummerMap`) and an element that the earlier maps kill and at
which the value of the new map is a given product. Step 2 gets from Chebotarev's theorem a place
whose Frobenius element has twice these values under the maps, and at which even classes take twice
their value at the test point. Step 3 applies the reciprocity law of each Kummer map at its own
place and the later ones.

Throughout, ℓ is a prime, Ω is the algebraic closure of ℚ, and E is a CM field embedded in Ω that
contains a primitive 5040-th root of unity (`New.CMFieldWithRoot5040`); F is its maximal real
subfield, and `New.Selmer.primeBelowPlus` w is the prime of F below a prime w of E.
`New.cyclotomicChar` (written cyc) is the ℓ-adic cyclotomic character; G_ν is the kernel of its
reduction `New.cyclotomicCharMod` modulo ℓ^ν, and `New.conjGal` is the conjugation of Galois
elements by complex conjugation. The letter γ denotes a Galois element that separates the exponents;
in `New.Selmer.exists_isPrimeTriangle` it generates the Galois group modulo the kernel of cyc, and
the triangle is stated for γ⁻¹.

* `New.Selmer.exists_isPrimeTriangle`: for each ν > 0 there are Taylor–Wiles places of level ℓ^ν,
  indexed by one finite ordered set, that satisfy `New.Selmer.IsPrimeTriangle` and have their
  Frobenius data in a prescribed set.

Notions from other files:
* `New.CoeffRing`: The coefficient rings: rings of integers of the finite Galois extensions of ℚ_ℓ
  inside its algebraic closure.
* `New.Selmer.evenClasses`: The even classes: cocycles c in (O/ℓ^ν)(−e), O a coefficient ring,
  unramified off ℓ and a given set of places with their conjugates, with c(`conjGal` g) = c(g), that
  vanish on the elements of trivial cyc in the decomposition groups above ℓ.
* `New.Selmer.IsNuSplitPlace`: A condition on Frobenius data (w, A, σ), which consist of w of prime
  norm, A a place of Ω above w and σ a geometric Frobenius at A: w is not above ℓ, σ fixes μ_{ℓ^ν}.
* `New.Selmer.HasKummerType`: A continuous map to ℤ/ℓ^ν, an odd homomorphism on G_ν, that
  conjugation by a multiplies by cyc(a)^(e + 1); Kummer maps of exponent e have it.
* `New.Selmer.IsKummerMap`: A Kummer map of exponent e for a finite family x of split places, off a
  finite set T of primes of F: the restriction to Gal(Ω/E) of a relation over F. It has the Kummer
  type of exponent e and is unramified off T. For a finite family w of split places above distinct
  primes of F outside T it satisfies a reciprocity law: a linear relation among the values of a
  cocycle over F at the tame generators of w, with the values of the map at the Frobenius elements
  of w as coefficients. The cocycle must satisfy local conditions at the primes above ℓ and below
  the places of x.
* `New.Selmer.IsPrimeTriangle`: Ordered places whose tame generators and Frobenius elements cut down
  the even classes one after another, up to given powers of ℓ.
* `New.mostFrobenii`: The filter of most Frobenii. A set X of data (w, A, σ) belongs to it if each
  nonempty open set of Galois elements has a nonempty open part U such that, for almost all w, X
  contains every datum with σ ∈ U.
* `New.mostFrobeniiAt`: The filter of most Frobenii near g: the same filter, refined by the
  condition that σ lies near g.

## Relation to the literature

Taylor–Wiles primes, equally many at every ℓ-power level, are chosen in triangular form by means of
a count over the real subfield, which gives reciprocity laws for even classes in Tate twists. Each
new Frobenius kills the earlier Kummer maps but not the new one, and their reciprocity laws remove
the even classes. No bound for the even classes is needed; for small ℓ congruences between the
twists cost a power of ℓ for each prime. Tame ramification governed by Frobenius in the Kummer field
of units and the inductive choice of primes at every level are known. Related work: Gras–Munnier,
Extensions cycliques T-totalement ramifiées, 1998; Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions
with prescribed ramification, 2022; Taylor–Wiles, Ring-theoretic properties of certain Hecke
algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last Theorem (2.19), 1995; Dotto–Thorne, Residually
reducible representations of rank 2, 2026.
-/

open New Patching Function Finset Fintype Filter PadicInt WellFoundedLT OddPart

/-- Let `u` be a unit of `ℤ_ℓ` such that every `u ^ a - 1` with `0 < a < t` divides `ℓ ^ h`, and
let `t + 2 ≤ y`. If `n` divides `ℓ ^ (3 * h)`, then `n` times the product of the `u ^ a - u ^ k`
over the `k < t` other than a given `a < t` divides `ℓ ^ (y * h)`. -/
lemma New.Selmer.mul_prod_pow_sub_pow_dvd {ℓ : ℕ} [ThePrime ℓ] {t y h : ℕ} {u : ℤ_[ℓ]ˣ}
    (hy : t + 2 ≤ y) (hu : ∀ a ∈ Set.Ioo 0 t, (u ^ a).val - 1 ∣ ℓ ^ h) (a : Fin t) {n : ℤ_[ℓ]}
    (hn : n ∣ ℓ ^ (3 * h)) :
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣ ℓ ^ (y * h) := by
  have h_lt (b k : Fin t) (hkb : k < b) : (u ^ b.val).val - (u ^ k.val).val ∣ ℓ ^ h := by
    have h_eq : (u ^ b.val).val - (u ^ k.val).val =
        ((u ^ (b.val - k.val)).val - 1) * (u ^ k.val).val := by
      rw [sub_one_mul, ← Units.val_mul, ← pow_add, Nat.sub_add_cancel hkb.le]
    rw [h_eq, Units.mul_right_dvd]
    exact hu _ ⟨Nat.sub_pos_of_lt hkb, by omega⟩
  have h_ne (k : Fin t) (hk : k ∈ ({a}ᶜ : Finset (Fin t))) :
      (u ^ a.val).val - (u ^ k.val).val ∣ ℓ ^ h := by
    rcases (show k ≠ a by simpa using hk).lt_or_gt with hlt | hgt
    · exact h_lt a k hlt
    · simpa using (h_lt k a hgt).neg_left
  calc
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣
      ℓ ^ (3 * h) * ∏ _k ∈ ({a}ᶜ : Finset (Fin t)), (ℓ ^ h : ℤ_[ℓ]) :=
      mul_dvd_mul hn (prod_dvd_prod_of_dvd _ _ h_ne)
    _ = ℓ ^ ((3 + (t - 1)) * h) := by simp [card_compl, pow_add, add_mul, pow_mul']
    _ ∣ ℓ ^ (y * h) := pow_dvd_pow _ (Nat.mul_le_mul_right h (by grind [a.isLt]))

/-- A family of vectors, none of which lies in the span of the earlier ones, is linearly
independent. -/
lemma New.Selmer.linearIndependent_of_notMem_span_Iio {F V J : Type} [DivisionRing F] [AddCommGroup V]
    [Module F V] [LinearOrder J] {v : J → V}
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' Set.Iio j)) : LinearIndependent F v := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ (?_ : LinearIndepOn F v s)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s h_lt ih =>
    rw [coe_insert]
    exact ih.insert fun h ↦ hv j (Submodule.span_mono (Set.image_mono (t := Set.Iio j) h_lt) h)

/-- Let `ν > 0`, and let the maps `ψ i` from a group to `ℤ/ℓ^ν` send products to sums. If their
reductions modulo `ℓ` are linearly independent, then together they take every family of values (by
Nakayama's lemma). -/
lemma New.Selmer.surjective_of_linearIndependent_cast {ℓ ν : ℕ} [Fact ℓ.Prime] (hν : 0 < ν)
    {A ι : Type} [Group A] [Fintype ι] {ψ : ι → A → ZMod (ℓ ^ ν)}
    (h_mul : ∀ (i : ι) (a b : A), ψ i (a * b) = ψ i a + ψ i b)
    (h_indep : LinearIndependent (ZMod ℓ) fun (i : ι) (a : A) ↦ ((ψ i a).cast : ZMod ℓ)) :
    Surjective fun (a : A) (i : ι) ↦ ψ i a := by
  -- The image spans modulo `ℓ`, so by Nakayama's lemma it is everything.
  let red : ZMod (ℓ ^ ν) →+* ZMod ℓ := ZMod.castHom (dvd_pow_self ℓ hν.ne') (ZMod ℓ)
  let Ψ : Additive A →+ ι → ZMod (ℓ ^ ν) :=
    .mk' (fun a i ↦ ψ i a.toMul) fun a b ↦ funext fun i ↦ h_mul i _ _
  let Ψ₁ : Additive A →+ ι → ZMod ℓ := (red.toAddMonoidHom.compLeft ι).comp Ψ
  have h_span : (⊤ : Submodule (ZMod ℓ) (ι → ZMod ℓ)) ≤ Ψ₁.range.toZModSubmodule ℓ := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 h_indep, Submodule.span_le]
    exact fun _ ⟨a, ha⟩ ↦ ⟨.ofMul a, ha⟩
  -- So the image and the multiples of `ℓ` generate everything.
  let N : Submodule (ZMod (ℓ ^ ν)) (ι → ZMod (ℓ ^ ν)) := Ψ.range.toZModSubmodule (ℓ ^ ν)
  let 𝔪 : Ideal (ZMod (ℓ ^ ν)) := .span {(ℓ : ZMod (ℓ ^ ν))}
  have h_sup : ⊤ ≤ N ⊔ 𝔪 • ⊤ := fun v _ ↦ by
    obtain ⟨a, ha⟩ : ∃ a, Ψ₁ a = fun i ↦ red (v i) := h_span Submodule.mem_top
    have h_dvd (i : ι) : (ℓ : ZMod (ℓ ^ ν)) ∣ v i - Ψ a i := by
      simpa using map_dvd (Int.castRingHom (ZMod (ℓ ^ ν)))
        ((ZMod.natCast_eq_natCast_iff (Ψ a i).val (v i).val ℓ).1
          (by simpa [Ψ₁, red] using congrFun ha i)).dvd
    choose t ht using h_dvd
    rw [show v = Ψ a + (ℓ : ZMod (ℓ ^ ν)) • t from funext fun i ↦ by simp [← ht i]]
    exact Submodule.add_mem_sup ⟨a, rfl⟩
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have h_jacobson : 𝔪 ≤ Ring.jacobson (ZMod (ℓ ^ ν)) := by
    rw [← Ideal.jacobson_bot]
    exact (Ideal.span_singleton_le_iff_mem _).2
      (Ideal.radical_le_jacobson ⟨ν, (Nat.cast_pow ℓ ν).symm.trans (ZMod.natCast_self _)⟩)
  intro v
  obtain ⟨a, ha⟩ : v ∈ N := Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    h_jacobson h_sup Submodule.mem_top
  exact ⟨a.toMul, ha⟩

/-- Let `ℓ` be a prime, `Ω` the algebraic closure of `ℚ`, and `E ⊆ Ω` a CM field with a primitive
`5040`-th root of unity and at least four infinite places. Let `ν > 0`, and let `G_ν ≤ Gal(Ω/E)` be
the subgroup that fixes the `ℓ ^ ν`-th roots of unity. Let `x` be a finite family of split places
above distinct primes of the real subfield `F`, and let `v i : G_ν → ℤ/ℓ` be any maps with the same
indices. Then for some finite set `T` of primes of `F` that contains `familyPrimes ℓ x` (the primes
above `ℓ` or below the `x i`), some Kummer map `ψ` of exponent `e` for `x` off `T` has its reduction
`G_ν → ℤ/ℓ` outside the span of the `v i`. -/
lemma New.Selmer.exists_isKummerMap_notMem_span {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) {ν : ℕ} (hν : 0 < ν) (e : ℕ)
    (h_inf_places : 4 ≤ Core.numInfPlaces E)
    {I : Type} [Fintype I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (x i).place)
    (v : I → (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :
    ∃ (T : Finset (FinPlace (NumberField.maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)),
      familyPrimes ℓ x ⊆ T ∧ IsKummerMap e hx T ψ ∧
        reductionModL ψ ∉ Submodule.span (ZMod ℓ) (Set.range v) := by
  obtain ⟨T, hT, h_dim⟩ : ∃ T, familyPrimes ℓ x ⊆ T ∧
      Fintype.card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) :=
    exists_card_lt_finrank_kummerReductions h4 hν e h_inf_places hx primeBelow_inj
  by_contra! h_mem
  -- Otherwise the Kummer reductions would span at most as many dimensions as there are maps `v`.
  have h_le : kummerReductions e hx T ≤ Submodule.span (ZMod ℓ) (Set.range v) :=
    Submodule.span_le.2 <| Set.image_subset_iff.2 fun ψ hψ ↦ h_mem T ψ hT hψ
  have : Module.Finite (ZMod ℓ) (Submodule.span (ZMod ℓ) (Set.range v)) :=
    .span_of_finite _ (Set.finite_range v)
  exact h_dim.not_ge ((Submodule.finrank_mono h_le).trans (finrank_range_le_card v))

/-- Conjugation separates the exponents. Let `cyc` be `cyclotomicCharMod Ω (ℓ ^ ν)`, with `Ω` the
algebraic closure of `ℚ`, and let `G_ν` be its kernel. For a finite set `s` of exponents below `t`
and `g ∈ G_ν` there is `g' ∈ G_ν` at which every map `ψ` of exponent `d` takes the value
`∏_{a ∈ s} (cyc γ ^ d - cyc γ ^ a) · ψ g`. -/
lemma New.Selmer.exists_apply_eq_prod_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν t : ℕ} (γ : Gal(Ω/E)) {g : Gal(Ω/E)}
    (hg : cyclotomicCharMod Ω (ℓ ^ ν) g = 1) (s : Finset (Fin t)) :
    ∃ g' : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) g' = 1 ∧
      ∀ {d : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}, HasKummerType ν d ψ → ψ g' =
        (∏ a ∈ s, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ d -
          (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ a.val)) * ψ g := by
  set c : (ZMod (ℓ ^ ν))ˣ := cyclotomicCharMod Ω (ℓ ^ ν) γ with hc
  induction s using Finset.induction with
  | empty => exact ⟨g, hg, by simp⟩
  | insert a s ha ih =>
    -- Conjugation by `γ` followed by the power `c⁻¹` multiplies a map of exponent `d` by `c ^ d`.
    obtain ⟨b, hb, hbψ⟩ := ih
    refine ⟨(γ * b * γ⁻¹) ^ (c⁻¹).val.val * b ^ (-c.val ^ a.val).val, by simp [hb],
      fun {d ψ} hψ ↦ ?_⟩
    calc ψ ((γ * b * γ⁻¹) ^ (c⁻¹).val.val * b ^ (-c.val ^ a.val).val)
        = (c⁻¹).val * (c.val ^ (d + 1) * ψ b) + -c.val ^ a.val * ψ b := by
          rw [hψ.map_mul (by simp [hb]) (by simp [hb]), hψ.map_pow (by simp [hb]), hψ.map_pow hb,
            hψ.map_conj γ hb, ← hc, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = (c.val ^ d - c.val ^ a.val) * ψ b := by
          linear_combination (c.val ^ d * ψ b) * c.inv_mul
      _ = (∏ a' ∈ insert a s, (c.val ^ d - c.val ^ a'.val)) * ψ g := by
          rw [hbψ hψ, prod_insert ha, mul_assoc]

/-- The separating element for the auxiliary places. Let `ν > 0`, let `ψ i` be maps of exponent
`ty i` and `ψ₀` a map of exponent `e`. Suppose the reductions modulo `ℓ` (`reductionModL`) of the
`ψ i` with `ty i = e` are linearly independent, and the reduction of `ψ₀` is not in their span. Then
some `u` with `cyclotomicCharMod Ω (ℓ ^ ν) u = 1` has `ψ i u = 0` for all `i` and
`ψ₀ u = ∏_{k ≠ e} (cyc γ ^ e - cyc γ ^ k)` over the `k < t`. Here `cyc` is
`cyclotomicCharMod Ω (ℓ ^ ν)` and `Ω` is the algebraic closure of `ℚ`. -/
lemma New.Selmer.exists_separating_element {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν t : ℕ} (hν : 0 < ν) (γ : Gal(Ω/E))
    (e : Fin t) {I : Type} [Fintype I]
    (ty : I → Fin t) {ψ : I → Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hψ : ∀ i : I, HasKummerType ν (ty i) (ψ i))
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))
    {ψ₀ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ₀ : HasKummerType ν e ψ₀)
    (h_notMem : reductionModL ψ₀ ∉
      Submodule.span (ZMod ℓ) (Set.range fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))) :
    ∃ u : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) u = 1 ∧ (∀ i : I, ψ i u = 0) ∧
      ψ₀ u = ∏ k ∈ {e}ᶜ, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ e.val -
        (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ k.val) := by
  -- `ψ₀` and the maps of exponent `e` together are onto; let `g` go to `1` under `ψ₀` and to `0`
  -- under the others.
  let Ψ (o : Option {i : I | ty i = e}) (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker) :
      ZMod (ℓ ^ ν) := o.elim (ψ₀ g) fun i ↦ ψ i g
  have h_onto : Surjective fun g o ↦ Ψ o g := by
    refine surjective_of_linearIndependent_cast hν ?_ ?_
    · rintro (_ | i) a b
      exacts [hψ₀.map_mul a.2 b.2, (hψ i).map_mul a.2 b.2]
    · have h_eq : (fun o g ↦ ((Ψ o g).cast : ZMod ℓ)) =
          fun o ↦ o.casesOn' (reductionModL ψ₀) fun i ↦ reductionModL (ψ i) := by
        funext o
        cases o <;> rfl
      simpa only [h_eq] using h_indep.option h_notMem
  obtain ⟨g, hg⟩ := h_onto fun o ↦ o.elim 1 fun _ ↦ 0
  have hg₀ : ψ₀ g = 1 := congrFun hg none
  have hg_zero (i : I) (hi : ty i = e) : ψ i g = 0 := congrFun hg (some ⟨i, hi⟩)
  -- Remove the other exponents by conjugation.
  obtain ⟨u, hu, huψ⟩ := exists_apply_eq_prod_mul γ g.2 {e}ᶜ
  refine ⟨u, hu, fun i ↦ ?_, ?_⟩
  · rw [huψ (hψ i)]
    by_cases hi : ty i = e
    · exact mul_eq_zero_of_right _ (hg_zero i hi)
    · exact mul_eq_zero_of_left (prod_eq_zero (i := ty i) (by simpa using hi) (sub_self _)) _
  · rw [huψ hψ₀, hg₀, mul_one]

/-- Let `δ, g` have trivial cyclotomic character, let `u` fix `μ_{ℓ^ν}`, and let `f`, with values in
`ℤ/ℓ^ν`, satisfy `f (a * b) = f a + f b` whenever `a` has trivial cyclotomic character and `b` fixes
`μ_{ℓ^ν}`. In its value at `δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))` the first factor
contributes `ℓ ^ ν • f δ = 0`, which leaves a signed sum of the values at
`g, conjGal g, u, conjGal u`. -/
lemma New.Selmer.additive_apply_pow_mul_conj {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν : ℕ} {δ g u : Gal(Ω/E)}
    (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1)
    {f : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hf : ∀ a b : Gal(Ω/E), cyclotomicChar Ω ℓ a = 1 →
      cyclotomicCharMod Ω (ℓ ^ ν) b = 1 → f (a * b) = f a + f b) :
    f (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))) =
      f g + f (conjGal g) + (f u - f (conjGal u)) := by
  have h_div : f u = f (u / conjGal u) + f (conjGal u) := by
    -- `conjGal` preserves the cyclotomic character.
    simpa using hf (u / conjGal u) (conjGal u) (by simp)
      (by simpa [cyclotomicCharMod_prime_pow_eq] using hu)
  have h_pow (n : ℕ) :
      f (δ ^ n * (g * conjGal g * (u / conjGal u))) =
        n • f δ + (f g + f (conjGal g) + f (u / conjGal u)) := by
    induction n with
    | zero => simp [hf, hg, cyclotomicCharMod_prime_pow_eq]
    | succ n ih =>
      rw [pow_succ', mul_assoc, hf δ _ hδ (by simp [cyclotomicCharMod_prime_pow_eq, hδ, hg]), ih,
        succ_nsmul]
      ring
  simp [h_pow, h_div, CharP.cast_eq_zero]

/-- Let `Ω` be the algebraic closure of `ℚ`, let `δ, g : Gal(Ω/E)` have trivial `ℓ`-adic cyclotomic
character `cyc`, and let `u` lie in the group `G_ν` that fixes `μ_{ℓ^ν}`. Near
`δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))`, where `conjGal` is conjugation by complex
conjugation, a map `ψ` of exponent `e` takes the value `2 * ψ u`. -/
lemma New.Selmer.HasKummerType.eventually_eq_two_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hψ : HasKummerType ν e ψ)
    {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1) (hg : cyclotomicChar Ω ℓ g = 1)
    (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))), ψ s = 2 * ψ u := by
  have h_val : ψ (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))) = 2 * ψ u := by
    rw [additive_apply_pow_mul_conj hδ hg hu fun a b ha hb ↦
        hψ.map_mul (by simp [cyclotomicCharMod_prime_pow_eq, ha]) hb,
      hψ.map_conjGal hu, hψ.map_conjGal (a := g) (by simp [cyclotomicCharMod_prime_pow_eq, hg])]
    ring
  rw [← h_val]
  exact hψ.isLocallyConstant.eventually_eq _

/-- Let `Ω` be the algebraic closure of `ℚ`, let `δ, g : Gal(Ω/E)` have trivial cyclotomic character
and let `u` fix `μ_{ℓ^ν}`; let `conjGal` be conjugation by complex conjugation. Near
`δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))` all even classes `c` of exponent `e` unramified off
`ℓ`, for all coefficient rings `O`, take the value `2 • c g`. -/
lemma New.Selmer.evenClasses_eventually_eq_two_nsmul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν : ℕ} (e : ℕ) {δ g u : Gal(Ω/E)}
    (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))),
      ∀ O : CoeffRing ℓ, ∀ c ∈ evenClasses O ∅ ν e, c s = 2 • c g := by
  set σ : Gal(Ω/E) := δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))
  -- There are finitely many cocycles in `ℤ/ℓ^ν(-e)` unramified off `ℓ`; all are constant near `σ`.
  let χ : Gal(Ω/E) →* (ZMod (ℓ ^ ν))ˣ := cyclotomicCharMod Ω (ℓ ^ ν)
  let V : DiscreteModule (ZMod (ℓ ^ ν)) Gal(Ω/E) :=
    .of (charRep (ZMod (ℓ ^ ν)) (χ ^ e)⁻¹)
      ((((Continuous.of_isOpen_ker χ Fact.out).pow e).inv).fst'.smul continuous_snd)
  have h_const : ∀ᶠ s in nhds σ,
      ∀ c ∈ Z1 V.ρ ⊓ .pi (inertiaAbove (placesDividing E ℓ)ᶜ) ⊥, c s = c σ :=
    (selmerZ1.finite_unramified_cocycles V (placesDividing E ℓ).toFinite).eventually_all.mpr
      fun c ⟨⟨hc_cont, _⟩, _⟩ ↦ (continuous_discrete_rng.mp hc_cont (c σ)).mem_nhds rfl
  filter_upwards [h_const] with s hs O c hc
  -- It is enough to test against the additive maps `φ` to `ℤ/ℓ^ν` that make `φ ∘ c` a continuous
  -- cocycle for `V`.
  have ⟨hc_sel, hc_even, _⟩ := hc
  obtain ⟨hc_coc, hc_unr, -, -⟩ := mem_selmerModule_iff.mp hc_sel
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_Z1_of_mem_evenClasses hc fun φ hφ ↦ ?_)
  have h_mem :
      (fun a : Gal(Ω/E) ↦ φ (c a)) ∈ Z1 V.ρ ⊓ .pi (inertiaAbove (placesDividing E ℓ)ᶜ) ⊥ :=
    ⟨hφ, by simp +contextual [hc_unr]⟩
  have h_add (a b : Gal(Ω/E)) (ha : cyclotomicChar Ω ℓ a = 1)
    (_ : cyclotomicCharMod Ω (ℓ ^ ν) b = 1) :
      φ (c (a * b)) = φ (c a) + φ (c b) := by simp [hc_coc, tateTwist, cyclotomicInv, ha]
  have h_val : φ (c s) = φ (c g) + φ (c (conjGal g)) + (φ (c u) - φ (c (conjGal u))) :=
    (hs _ h_mem).trans (additive_apply_pow_mul_conj (f := fun a ↦ φ (c a)) hδ hg hu h_add)
  -- As `c` is even, the values at `g, conjGal g` add up and those at `u, conjGal u` cancel.
  have h_two : φ (c s) = φ (c g) + φ (c g) := by simpa [hc_even] using h_val
  rw [map_sub, h_two, map_nsmul, two_nsmul, sub_self]

/-- Choice along a well-founded order: if, for every `f` whose values before `j` satisfy `P` with
their predecessors, some value satisfies `P j` with the values of `f` before `j`, then some function
satisfies `P` at every index with its values at the earlier ones. -/
lemma New.Selmer.exists_forall_of_wellFoundedLT {J X : Type} [Preorder J] [WellFoundedLT J]
    [Nonempty X] {P : ∀ j : J, (Set.Iio j → X) → X → Prop}
    (h_step : ∀ (f : J → X) (j : J),
      (∀ i : J, i < j → P i (fun k : Set.Iio i ↦ f k) (f i)) →
        ∃ x : X, P j (fun k : Set.Iio j ↦ f k) x) :
    ∃ f : J → X, ∀ j : J, P j (fun i : Set.Iio j ↦ f i) (f j) := by
  let f : J → X := fix fun j g ↦ Classical.epsilon (P j fun i ↦ g i i.prop)
  refine ⟨f, fun j ↦ ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [show f j = Classical.epsilon (P j fun i : Set.Iio j ↦ f i) from fix_eq _ j]
    exact Classical.epsilon_spec (h_step f j ih)

/-- What is chosen at one index of the triangle: a split place of `E`, a map from `Gal(Ω/E)` to
`ℤ/ℓ^ν` (`Ω` is the algebraic closure of `ℚ`), and a finite set of primes of the real subfield that
this place and the later ones have to avoid. -/
structure New.Selmer.TriangleEntry (ℓ : ℕ) (E : Type) [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
    (ν : ℕ) where
  /-- The place with its Frobenius element. -/
  frobeniusDatum : FrobeniusDatum E
  /-- The place is not above `ℓ` and its Frobenius element fixes the `ℓ^ν`-th roots of unity. -/
  isNuSplitPlace : IsNuSplitPlace (ℓ := ℓ) ν frobeniusDatum
  /-- The primes to avoid. -/
  avoidedPrimes : Finset (FinPlace (NumberField.maximalRealSubfield E))
  /-- The map, a Kummer map once the entry follows earlier ones. -/
  kummerCandidate : Gal(Ω/E) → ZMod (ℓ ^ ν)

/-- The entry `q` of exponent `e` may follow the entries `f i` of exponents `ty i`: its map is a
Kummer map for the earlier places of exponent `e` and new modulo `ℓ`, and its place is a new one in
`W`, at whose Frobenius element the earlier maps vanish, twice the value of the new map divides the
loss `n`, and the even classes of exponent `e` unramified off `ℓ` take twice their value at the test
element `g`. -/
structure New.Selmer.TriangleEntry.MayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    {ν t : ℕ} {K : Type} [Finite K] (ty : K → Fin t)
    (f : K → TriangleEntry ℓ E ν) (e : Fin t) (g : Gal(Ω/E)) (n : ℕ) (W : Set (FrobeniusDatum E))
    (q : TriangleEntry ℓ E ν) : Prop where
  /-- The new map is a Kummer map of exponent `e` off `q.avoidedPrimes`: the restriction of a
  relation over the real subfield that is unramified off `q.avoidedPrimes` and whose reciprocity law
  holds at split primes off `q.avoidedPrimes`, for cocycles with local conditions above `ℓ` and
  below the earlier places of exponent `e`. -/
  isKummerMap : IsKummerMap e (fun i : {i : K | ty i = e} ↦ (f i).isNuSplitPlace) q.avoidedPrimes
    q.kummerCandidate
  /-- The primes to avoid include the primes of the real subfield above `ℓ` or below an earlier
  place of exponent `e`. -/
  familyPrimes_subset : familyPrimes ℓ (fun i : {i : K | ty i = e} ↦ (f i).frobeniusDatum) ⊆
    q.avoidedPrimes
  /-- Modulo `ℓ` the new map is independent of the earlier maps of exponent `e`. -/
  notMem_span : reductionModL q.kummerCandidate ∉
    Submodule.span (ZMod ℓ) (Set.range fun i : {i : K | ty i = e} ↦
      reductionModL (f i).kummerCandidate)
  /-- At the new Frobenius element the new map is nearly a unit: twice its value divides `n`. -/
  two_mul_dvd : 2 * q.kummerCandidate q.frobeniusDatum.frob ∣ n
  /-- At the new Frobenius element the earlier maps vanish. -/
  apply_eq_zero (i : K) : (f i).kummerCandidate q.frobeniusDatum.frob = 0
  /-- At the new Frobenius element the even classes of exponent `e` unramified off `ℓ` take twice
  their value at `g`. -/
  even_apply (O : CoeffRing ℓ) : ∀ z ∈ evenClasses O ∅ ν e, z q.frobeniusDatum.frob = 2 • z g
  /-- The new place lies above a new prime of the real subfield. -/
  primeBelowPlus_ne (i : K) : primeBelowPlus (f i).frobeniusDatum.place ≠ primeBelowPlus
    q.frobeniusDatum.place
  /-- It avoids the primes excluded by the earlier maps. -/
  notMem_earlier (i : K) : primeBelowPlus q.frobeniusDatum.place ∉ (f i).avoidedPrimes
  /-- It avoids the primes excluded by the new map. -/
  notMem : primeBelowPlus q.frobeniusDatum.place ∉ q.avoidedPrimes
  /-- The new place, with its Frobenius element, is allowed. -/
  mem : q.frobeniusDatum ∈ W

/-- Almost all places of `E` lie neither above `ℓ` nor above a prime in a given finite set `T` of
primes of the real subfield. -/
lemma New.Selmer.eventually_primeBelowPlus_notMem {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [NumberField E] [NumberField.IsCMField E] {T : Set (FinPlace (NumberField.maximalRealSubfield E))}
    (hT : T.Finite) :
    ∀ᶠ w : FinPlace E in cofinite, ↑ℓ ∉ w.asIdeal ∧ primeBelowPlus w ∉ T := by
  filter_upwards [GaloisRep.eventually_notMem_star_notMem ℓ ∅, tendsto_place_comap_cofinite
    (algebraMap (NumberField.maximalRealSubfield E) E) hT.compl_mem_cofinite]
    with w ⟨_, _, h_off⟩ h_avoid using ⟨h_off, h_avoid⟩

/-- Let `ℓ` be a prime and `E` a CM field with a primitive `5040`-th root of unity and at least four
infinite places. Let `ν > 0`, `t + 2 ≤ y` and `4 ∣ ℓ ^ (3 h)`, let `cyc γ ^ a - 1` divide `ℓ ^ h`
for `0 < a < t`, let `g` have trivial cyclotomic character `cyc`, and, for every `g'` in that kernel, let `W`
contain most Frobenii near `δ ^ ℓ ^ ν * g'` for some `δ` with trivial cyclotomic character. Let
finitely many entries `f i` lie above distinct primes of `F`, let their maps have exponents `ty i`,
and let those of exponent `e` be independent as maps `G_ν → ℤ/ℓ` (`reductionModL`). Then some entry
`q` may follow them (`MayFollow`): its map is a Kummer map of exponent `e` for the earlier places of
exponent `e`, off a set `q.avoidedPrimes` that contains the primes above `ℓ` and below these places,
and is outside the span modulo `ℓ` of the earlier maps of exponent `e`; the prime of `F` below its
place is none of the earlier ones and lies in none of the sets of primes to avoid; its datum lies in
`W`; at its Frobenius element the earlier maps vanish, twice the value of the new map divides the
loss `ℓ ^ (y * h)`, and the even classes of exponent `e` unramified off `ℓ` take twice their value
at `g`. -/
lemma New.Selmer.TriangleEntry.exists_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) {ν t A : ℕ} {γ g : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (e : Fin t)
    (hA : (4 : ℤ_[ℓ]) * ∏ k ∈ {e}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ e.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A)
    (hg : cyclotomicChar Ω ℓ g = 1)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E), cyclotomicChar Ω ℓ g' = 1 →
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {I : Type} [Fintype I] (ty : I → Fin t) {f : I → TriangleEntry ℓ E ν}
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (f i).frobeniusDatum.place)
    (h_type : ∀ i : I, HasKummerType ν (ty i) (f i).kummerCandidate)
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦
      reductionModL (f i).kummerCandidate) :
    ∃ q : TriangleEntry ℓ E ν, MayFollow ty f e g (ℓ ^ A) W q := by
  -- Take a new map `ψ₀`, a point `u` where the earlier maps vanish while `ψ₀ u` is
  -- `∏_{k ≠ e} (cyc γ ^ e - cyc γ ^ k)`, and a Frobenius element near a suitable `σ`.
  obtain ⟨T₀, ψ₀, hT₀, hψ₀, h_notMem⟩ := exists_isKummerMap_notMem_span h4 hν e h_inf_places
    (fun i : {i : I | ty i = e} ↦ (f i).isNuSplitPlace) (primeBelow_inj.comp Subtype.val_injective)
    fun i ↦ reductionModL (f i).kummerCandidate
  obtain ⟨u, hu, hψu, hψ₀u⟩ :=
    exists_separating_element hν γ e ty h_type h_indep hψ₀.hasKummerType h_notMem
  obtain ⟨δ, hδ, hσW⟩ := hW (g * conjGal g * (u / conjGal u)) (by simp [hg])
  set σ : Gal(Ω/E) := δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u)) with hσ
  have hσ_cyc : σ ∈ (cyclotomicCharMod Ω (ℓ ^ ν)).ker := by
    simp [hσ, cyclotomicCharMod_prime_pow_eq, hδ, hg]
  have h_near : ∀ᶠ s in nhds σ, ψ₀ s = 2 * ψ₀ u ∧
    (∀ i, (f i).kummerCandidate s = 2 * (f i).kummerCandidate u) ∧
      (∀ O, ∀ z ∈ evenClasses O ∅ ν e, z s = 2 • z g) ∧ cyclotomicCharMod Ω (ℓ ^ ν) s = 1 :=
    (hψ₀.hasKummerType.eventually_eq_two_mul hδ hg hu).and <|
      (eventually_all.2 fun i ↦ (h_type i).eventually_eq_two_mul hδ hg hu).and <|
      (evenClasses_eventually_eq_two_nsmul e hδ hg hu).and
        (isOpen_ker_cyclotomicCharMod.1.mem_nhds hσ_cyc)
  let T' : Set (FinPlace (NumberField.maximalRealSubfield E)) :=
    T₀ ∪ ⋃ i, insert (primeBelowPlus (f i).frobeniusDatum.place) (f i).avoidedPrimes
  have h_most : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ x.place.asIdeal ∧ primeBelowPlus x.place ∉ T' :=
    eventually_mostFrobenii (eventually_primeBelowPlus_notMem (Set.toFinite T')) fun _ ↦ id
  -- The filter `mostFrobeniiAt E σ` is proper (Chebotarev): some `x₀` has all this.
  obtain ⟨x₀, hW₀, ⟨h_off, hT'⟩, hψ₀x, hψx, h_even, h_cyc⟩ :=
    nonempty_of_mem (inter_mem hσW (inter_mem_inf h_most (preimage_mem_comap h_near)))
  have h_dvd : 2 * ψ₀ x₀.frob ∣ ↑(ℓ ^ A) := by
    rw [hψ₀x, hψ₀u, ← mul_assoc, show (2 * 2 : ZMod (ℓ ^ ν)) = 4 by norm_num]
    -- This is the divisibility `hA` reduced modulo `ℓ ^ ν`.
    simpa [cyclotomicCharMod_prime_pow_eq, map_ofNat] using map_dvd (toZModPow ν) hA
  obtain ⟨h_notMem₀, h_avoid⟩ : primeBelowPlus x₀.place ∉ T₀ ∧ ∀ i : I,
      primeBelowPlus (f i).frobeniusDatum.place ≠ primeBelowPlus x₀.place ∧
        primeBelowPlus x₀.place ∉ (f i).avoidedPrimes := by simpa [T', eq_comm] using hT'
  exact ⟨⟨x₀, ⟨h_off, h_cyc⟩, T₀, ψ₀⟩,
    { isKummerMap := hψ₀, familyPrimes_subset := hT₀, notMem_span := h_notMem
      two_mul_dvd := h_dvd
      apply_eq_zero := fun i ↦ by rw [hψx i, hψu i, mul_zero]
      even_apply := h_even
      primeBelowPlus_ne := fun i ↦ (h_avoid i).1, notMem_earlier := fun i ↦ (h_avoid i).2
      notMem := h_notMem₀, mem := hW₀ }⟩

/-- Some entry exists: at a split place, with the zero map and no primes to avoid. -/
instance New.Selmer.TriangleEntry.nonempty {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ν : ℕ} : Nonempty (TriangleEntry ℓ E ν) := by
  have h_near : ∀ᶠ s : Gal(Ω/E) in nhds 1, cyclotomicCharMod Ω (ℓ ^ ν) s = 1 :=
    isOpen_ker_cyclotomicCharMod.1.mem_nhds (map_one _)
  obtain ⟨x, ⟨h_off, -⟩, h_cyc⟩ := nonempty_of_mem (f := mostFrobeniiAt E 1) (inter_mem_inf
    (eventually_mostFrobenii (eventually_primeBelowPlus_notMem (ℓ := ℓ) Set.finite_empty)
      fun _ ↦ id) (preimage_mem_comap h_near))
  exact ⟨x, ⟨h_off, h_cyc⟩, ∅, 0⟩

/-- Let `ℓ` be a prime, `E` a CM field with a primitive `5040`-th root of unity and at least four
infinite places, inside the algebraic closure `Ω` of `ℚ`, and `cyc` the `ℓ`-adic cyclotomic
character. Along a finite linear order `J`, with exponents `ty j` and test elements `g j` of trivial
`cyc`, entries `f j` can be chosen so that each may follow the earlier ones (`MayFollow`): its map
is a Kummer map of exponent `ty j` for the earlier places of this exponent, off its set of primes to
avoid, and is independent of their maps modulo `ℓ` on the elements fixing `μ_{ℓ^ν}`; the prime of
`F` below its place is new and avoided by none of the maps up to it; its Frobenius datum is in `W`;
at its Frobenius element the earlier maps vanish, twice the value of its map divides the loss
`ℓ ^ (y * h)`, and the even classes of exponent `ty j` unramified off `ℓ` take twice their value at
`g j`. As in `New.Selmer.TriangleEntry.exists_mayFollow`, it is assumed that `ν > 0`, that
`t + 2 ≤ y`, that `cyc γ ^ a - 1` divides `ℓ ^ h` for `0 < a < t`, that `4 ∣ ℓ ^ (3 h)` unless `J`
is empty, and that for every `g'` of trivial `cyc` there is a `δ` of trivial `cyc` such that `W` contains most
Frobenii near `δ ^ ℓ ^ ν * g'` (`mostFrobeniiAt`). -/
lemma New.Selmer.TriangleEntry.exists_forall_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) {ν t A : ℕ} {γ : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E), cyclotomicChar Ω ℓ g' = 1 →
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {J : Type} [Fintype J] [LinearOrder J] (ty : J → Fin t) {g : J → Gal(Ω/E)}
    (hg : ∀ j : J, cyclotomicChar Ω ℓ (g j) = 1)
    (hA : ∀ j : J, (4 : ℤ_[ℓ]) * ∏ k ∈ {ty j}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ (ty j).val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A) :
    ∃ f : J → TriangleEntry ℓ E ν, ∀ j : J, MayFollow (fun i : Set.Iio j ↦ ty i)
      (fun i : Set.Iio j ↦ f i) (ty j) (g j) (ℓ ^ A) W (f j) := by
  refine exists_forall_of_wellFoundedLT (P := fun j f ↦
    MayFollow (fun i : Set.Iio j ↦ ty i) f (ty j) (g j) (ℓ ^ A) W) fun f j h_prev ↦ ?_
  have h_inj : Injective fun i : Set.Iio j ↦ primeBelowPlus (f i).frobeniusDatum.place :=
    .of_lt_imp_ne fun a b hab ↦ (h_prev b b.2).primeBelowPlus_ne ⟨a, hab⟩
  have h_type (i : Set.Iio j) : HasKummerType ν (ty i) (f i).kummerCandidate :=
    (h_prev i i.2).isKummerMap.hasKummerType
  -- By induction the earlier maps of the exponent of `j` are independent modulo `ℓ`.
  have h_indep : LinearIndependent (ZMod ℓ)
      fun i : {i : Set.Iio j | ty i = ty j} ↦ reductionModL (f i.1).kummerCandidate := by
    refine linearIndependent_of_notMem_span_Iio fun i h_mem ↦
      (h_prev i i.1.2).notMem_span (Submodule.span_mono ?_ h_mem)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨⟨k, hk⟩, k.2.trans i.2.symm⟩, rfl⟩
  exact exists_mayFollow h4 hν h_inf_places (ty j) (hA j) (hg j) hW _ h_inj h_type h_indep

/-- If the entries `f j` are indexed by a finite linear order and each may follow the earlier ones
(`MayFollow`), then their places lie above distinct primes of the real subfield. -/
lemma New.Selmer.TriangleEntry.primeBelowPlus_injective_of_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ]
    [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t}
    {g : J → Gal(Ω/E)} {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j)) :
    Injective fun j : J ↦ primeBelowPlus (f j).frobeniusDatum.place :=
  .of_lt_imp_ne fun a b hab ↦ (hf b).primeBelowPlus_ne ⟨a, hab⟩

/-- The places of entries, with their tame generators and Frobenius elements, form a tame generator
family (`New.Selmer.IsTameGeneratorFamily`): they are not above `ℓ`, the Frobenius elements fix
`μ_{ℓ^ν}`, and the tame generators are the chosen ones at places of `Ω` above them. -/
lemma New.Selmer.TriangleEntry.isTameGeneratorFamily {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] {ν : ℕ} {J : Type} (f : J → TriangleEntry ℓ E ν) :
    IsTameGeneratorFamily ν (fun j : J ↦ (f j).frobeniusDatum.place)
      (fun j : J ↦ (f j).frobeniusDatum.isPlaceOver.tameGenerator)
      fun j : J ↦ (f j).frobeniusDatum.frob := fun j ↦
  ⟨(f j).isNuSplitPlace.1, (f j).isNuSplitPlace.2, _, (f j).frobeniusDatum.isPlaceOver, rfl⟩

/-- Let the entries `f j`, of exponents `ty j`, be indexed by a finite linear order `J`, and suppose
that each may follow the earlier ones with test element `g j`, loss `n` and Frobenius data in `W`.
Let `z` be an even class of exponent `ty j`: a cocycle on `Gal(Ω/E)` in `(O/ℓ^ν)(-ty j)`, written as
a function with values in `Unit → O/ℓ^ν`, invariant under complex conjugation and trivial on the
elements of trivial cyclotomic character in the decomposition groups above `ℓ`, here allowed to
ramify at `ℓ`, at the places of the entries and at their conjugates. Let it vanish at the tame
generators of the places before `j` and at the Frobenius elements of those among them of exponent
`ty j`. Then `n` kills the value of `z` at the tame generator of the `j`-th place. -/
lemma New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow {ℓ : ℕ} {E : Type}
    [ThePrime ℓ] [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t} {g : J → Gal(Ω/E)}
    {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j))
    {O : CoeffRing ℓ} {j : J} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (f i).frobeniusDatum.place) ν (ty j))
    (hz_tame : ∀ i : J, i < j → z (f i).frobeniusDatum.isPlaceOver.tameGenerator = 0)
    (hz_frob : ∀ i : J, i < j → ty i = ty j → z (f i).frobeniusDatum.frob = 0) :
    n • z (f j).frobeniusDatum.isPlaceOver.tameGenerator = 0 := by
  -- As `z` kills the earlier tame generators, it is unramified at the earlier places, so the
  -- reciprocity law of the `j`-th Kummer map applies at the places from `j` on.
  have h_range : (Set.range fun i : J ↦ (f i).frobeniusDatum.place) =
      (Set.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ∪ .range fun i : Set.Iio j ↦
        (f i).frobeniusDatum.place := by
    simp [← Set.image_eq_range fun i : J ↦ (f i).frobeniusDatum.place, ← Set.image_union,
      Set.union_comm (.Ici j)]
  have h_subset : placesDividing E ℓ ∪ Set.conjClosure
    (.range fun i : J ↦ (f i).frobeniusDatum.place) ⊆
      placesDividing E ℓ ∪ Set.conjClosure (.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ∪
        Set.conjClosure (.range fun i : Set.Iio j ↦ (f i).frobeniusDatum.place) := by
    simp only [h_range, Set.conjClosure, Set.preimage_union, Set.subset_def, Set.mem_union]
    tauto
  obtain ⟨hz_mem, hz_even⟩ := hz
  have h_tame : ∀ i : Set.Iio j × Bool,
      z (withConjInv (fun i : Set.Iio j ↦ (f i).frobeniusDatum.isPlaceOver.tameGenerator.val) i) =
        0 := by
    simp +contextual [idOrConjInv, cocycle_apply_inv (mem_selmerModule_iff.1 hz_mem).1,
      hz_even.1, hz_tame, -smul_eq_zero]
  have hz_later : z ∈ evenClasses O (.range fun i : Set.Ici j ↦ (f i).frobeniusDatum.place) ν
    (ty j) :=
    ⟨(isTameGeneratorFamily fun i : Set.Iio j ↦ f i).mem_selmerModule_of_tame_eq_zero hz_mem h_tame
      h_subset
      fun _ _ ↦ tateTwist_eq_one_of_cyclotomicChar_eq_one, hz_even⟩
  have h_allowed : ∀ i : Set.Ici j, primeBelowPlus (f i).frobeniusDatum.place ∉
    (f j).avoidedPrimes := fun ⟨i, hji⟩ ↦ by
    obtain rfl | hlt := eq_or_lt_of_le (α := J) hji
    · exact (hf j).notMem
    · exact (hf i).notMem_earlier ⟨j, hlt⟩
  -- The `j`-th map vanishes at the later Frobenius elements.
  have h_zero (i : Set.Ici j) (hi : i ≠ ⊥) : (f j).kummerCandidate (f i).frobeniusDatum.frob = 0 :=
    (hf i).apply_eq_zero ⟨j, hi.bot_lt⟩
  have h_inj : Injective fun i : Set.Ici j ↦ primeBelowPlus (f i).frobeniusDatum.place :=
    (primeBelowPlus_injective_of_mayFollow hf).injOn.injective
  have h_frob : ∀ i : {i : Set.Iio j | ty i = ty j}, z (f i).frobeniusDatum.frob = 0 :=
    fun ⟨⟨i, hi⟩, hty⟩ ↦ hz_frob i hi hty
  -- So the reciprocity law of the `j`-th map applies, with `j` as the least of the later indices.
  exact (hf j).isKummerMap.nsmul_apply_tameGenerator_eq_zero (hf j).familyPrimes_subset
    (w := fun i : Set.Ici j ↦ (f i).frobeniusDatum) (fun i ↦ (f i).isNuSplitPlace) h_inj h_allowed
      (j := ⊥)
    h_zero hz_later h_frob (hf j).two_mul_dvd

/-- If the datum `x` is `ν`-split (`IsNuSplitPlace`: its prime is not above `ℓ` and its Frobenius
element fixes `μ_{ℓ^ν}`), then `ℓ ^ ν` divides `x.place.q - 1`, i.e. the norm `q` of its place is
`1` modulo `ℓ ^ ν`. -/
lemma New.Selmer.IsNuSplitPlace.prime_pow_dvd_q_sub_one {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] {ν : ℕ} {x : FrobeniusDatum E} (hx : IsNuSplitPlace (ℓ := ℓ) ν x) :
    ℓ ^ ν ∣ x.place.q - 1 :=
  have h_modEq : x.place.q ≡ 1 [MOD ℓ ^ ν] := (x.isFrob_inv.mem_ker_cyclotomicCharMod_iff
    (by simp [x.isPlaceOver.valuation_natCast_eq_one_iff, hx.1])).1 (inv_mem hx.2)
  h_modEq.symm.dvd'

/-- Places of prime norm above distinct primes of the real subfield are distinct from each other and
from all their conjugates. -/
lemma New.Selmer.isConjApart_of_injective_primeBelowPlus {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    {J : Type} {x : J → FrobeniusDatum E}
    (hx : Injective fun j : J ↦ primeBelowPlus (x j).place) :
    IsConjApart fun j : J ↦ (x j).place := by
  refine ⟨.of_comp (f := primeBelowPlus) hx, fun i j hij ↦ ?_⟩
  obtain rfl : i = j := hx (by simp only [← hij, primeBelowPlus_star])
  -- A place of prime norm is not its own conjugate when some `y : 𝓞 E` has `y - ȳ` a unit.
  obtain ⟨y, hy⟩ : ∃ y : NumberField.RingOfIntegers E, IsUnit (y - star y) :=
    HasUnitSubStar.exists_isUnit_sub_star
  have : Fact (x i).place.q.Prime := ⟨(x i).prime_q⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • (1 : NumberField.RingOfIntegers E ⧸ (x i).place.asIdeal) =
      Ideal.Quotient.mk (x i).place.asIdeal y :=
    mem_zmultiples_of_prime_card (p := (x i).place.q)
      (by rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]) one_ne_zero
  have h_mem : y - n ∈ (x i).place.asIdeal := Ideal.Quotient.eq.1 (by simp [← hn])
  have h_star_mem : star (y - n) ∈ (x i).place.asIdeal := mem_star_place.1 (by rwa [hij])
  exact (x i).place.asIdeal.notMem_of_isUnit hy
    (by simpa using (x i).place.asIdeal.sub_mem h_mem h_star_mem)

/-- A single set of `d` cyclotomic-kernel tests works at every precision. Its cost
`ℓ ^ d` divides the class number of `E(μ_ℓ)` times the index of local powers. Each positive
exponent uses exactly `d` auxiliary places. The allowed Frobenius condition is needed
only at centers in the full cyclotomic kernel, and the allowed set can be chosen after the precision. -/
lemma New.Selmer.exists_isPrimeTriangle_of_ray_index {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) (t : ℕ) {A : ℕ} {γ : Gal(Ω/E)}
    (hγ_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ)
    (hA_prod : ∀ e : Fin t, ∏ k ∈ {e}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ e.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A)
    (hA_four_prod : ∀ e : {e : Fin t // 0 < e.val}, (4 : ℤ_[ℓ]) * ∏ k ∈ {e.1}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A)
    (hA_sq : ∀ e : {e : Fin t // 0 < e.val},
      (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ A)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) :
    let K := fixedFieldOf ((cyclotomicCharMod Ω ℓ : Gal(Ω/E) →* (ZMod ℓ)ˣ).ker)
    ∃ d : ℕ, ℓ ^ d ∣ NumberField.classNumber K * (idelesPowAt (placesDividing K ℓ) ℓ).index ∧
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty : J →o {e : Fin t // 0 < e.val}),
      Fintype.card J = (t - 1) * d ∧
      (∀ e, Fintype.card {j : J // ty j = e} = d) ∧
      ∀ ν > (0 : ℕ), ∀ W : Set (FrobeniusDatum E),
        (∀ g : Gal(Ω/E), cyclotomicChar Ω ℓ g = 1 → ∃ δ : Gal(Ω/E),
          cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) →
        ∃ Q : TaylorWilesPlaces E J (ℓ ^ ν),
        IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
          (fun j : J ↦ (Q.frobData j).frob) γ⁻¹ t ty A
          ((max t 1 * d + 1) * A) ∧
        ∀ j : J, Q.frobData j ∈ W := by
  intro K
  obtain ⟨testPoints, h_ker, h_dvd, h_detect⟩ :=
    exists_detecting_points_mem_ker_dvd (E := E) ℓ (.inl inferInstance) hγ_gen.inv
  obtain ⟨points_order, points_wf⟩ := exists_wellFoundedLT testPoints
  let J : Type := {e : Fin t // 0 < e.val} ×ₗ testPoints
  let ty : J →o {e : Fin t // 0 < e.val} := ⟨fun j ↦ (ofLex j).1, Prod.Lex.monotone_fst⟩
  have h_exponents (m : ℕ) : card {e : Fin m // 0 < e.val} = m - 1 := by
    cases m with
    | zero => simp
    | succ m =>
      calc _ = (Finset.Ioi (0 : Fin (m + 1))).card :=
             Fintype.card_of_subtype _ fun _ ↦ by simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_zero]
           _ = _ := by simp
  have hJ : card J = (t - 1) * testPoints.card := by rw [card_lex, card_prod, card_coe, h_exponents]
  refine ⟨testPoints.card, h_dvd, J, inferInstance, inferInstance, ty, hJ, ?_, fun ν hν W hW ↦ ?_⟩
  · intro e
    let equiv : {j : J // ty j = e} ≃ testPoints :=
      { toFun := fun j ↦ (ofLex j.val).2
        invFun := fun p ↦ ⟨toLex (e, p), rfl⟩
        left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (by
          change toLex (e, (ofLex j).2) = j
          exact congrArg (fun a ↦ toLex (a, (ofLex j).2)) hj.symm)
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr equiv).trans (Fintype.card_coe _)
  let ty' : J → Fin t := fun j ↦ ty j
  let g' : J → Gal(Ω/E) := fun j ↦ (ofLex j).2
  obtain ⟨f, hf⟩ := TriangleEntry.exists_forall_mayFollow h4 hν h_inf_places hW ty'
    (g := g') (fun j ↦ h_ker _ (coe_mem _)) fun j ↦ hA_four_prod (ty j)
  have h_apart : IsConjApart fun j : J ↦ (f j).frobeniusDatum.place :=
    isConjApart_of_injective_primeBelowPlus (TriangleEntry.primeBelowPlus_injective_of_mayFollow hf)
  refine ⟨⟨fun j ↦ (f j).frobeniusDatum, h_apart, fun j ↦
    (f j).isNuSplitPlace.prime_pow_dvd_q_sub_one⟩,
    { isTameGeneratorFamily := TriangleEntry.isTameGeneratorFamily f
      exists_test_points := ⟨testPoints, h_ker, ?_, fun O e ↦ h_detect, fun e i hi ↦ ?_⟩
      prod_dvd := fun e ↦ by simpa using hA_prod e
      pow_smul_eq_zero := fun O j z hz h_earlier ↦
        TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow hf hz (fun i hi ↦ (h_earlier i hi).1)
          fun i hi h_eq ↦ (h_earlier i hi).2 (Subtype.ext h_eq)
      four_mul_sq_dvd := fun O e ↦ by
        simpa [cyclotomicInv, map_ofNat] using map_dvd (algebraMap _ O) (hA_sq e) },
    fun j ↦ (hf j).mem⟩
  · simp [hJ, show max t 1 = t - 1 + 1 by omega, Nat.add_mul, Nat.add_assoc]
  · exact ⟨toLex (e, ⟨i, hi⟩), rfl, (hf (toLex (e, ⟨i, hi⟩))).even_apply⟩

/-- Half-gap-free prime triangle (`erh-5` `target5-intrinsic-triangle-budget-erh-5.md` §§1–2):
for ANY CM field `E` with `HasUnitSubStar E`, at least four infinite places (and a primitive `4`-th
root of unity if `ℓ = 2`), any prime `ℓ`, and any separation exponent `A : ℕ` clearing
`V_e = ∏_{k ≠ e} (u^e - u^k)` for all `e : Fin t`, `4 V_e` for `0 < e < t`, and `4 (u^e - 1)^2` for
`0 < e < t`, there exists a prime triangle with separation exponent `A` and aggregate bound
`(max t 1 * B + 1) * A`, where `B = ℓ ^ 3 * (n ^ 2 + n * Nat.clog 2 |discr E| + 2 * n + 1)`
(`n = [E : ℚ]`) needs NO comparison against `D.halfGap`. -/
lemma New.Selmer.exists_isPrimeTriangle_of_dvd {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) (t : ℕ) {A : ℕ} {γ : Gal(Ω/E)}
    (hγ_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ)
    (hA_prod : ∀ e : Fin t, ∏ k ∈ {e}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ e.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A)
    (hA_four_prod : ∀ e : {e : Fin t // 0 < e.val}, (4 : ℤ_[ℓ]) * ∏ k ∈ {e.1}ᶜ,
      ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - (cyclotomicChar Ω ℓ γ ^ k.val).val) ∣ ℓ ^ A)
    (hA_sq : ∀ e : {e : Fin t // 0 < e.val},
      (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ A)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) {W : Set (FrobeniusDatum E)}
    (hW : ∀ (ν : ℕ) (g : Gal(Ω/E)), ∃ δ : Gal(Ω/E),
      cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty : J →o {e : Fin t // 0 < e.val}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces E J (ℓ ^ ν),
        IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
          (fun j : J ↦ (Q.frobData j).frob) γ⁻¹ t ty A
          ((max t 1 * (ℓ ^ 3 * (Module.finrank ℚ E ^ 2 +
            Module.finrank ℚ E * Nat.clog 2 (NumberField.discr E).natAbs +
            2 * Module.finrank ℚ E + 1)) + 1) * A) ∧
        ∀ j : J, Q.frobData j ∈ W := by
  obtain ⟨d, hd, J, _, _, ty, -, -, h_tri⟩ := exists_isPrimeTriangle_of_ray_index h4 t hγ_gen
    hA_prod hA_four_prod hA_sq h_inf_places
  have hB := (le_detectingBound_of_pow_dvd_ray_index (E := E) ℓ hd).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))
  refine ⟨J, inferInstance, inferInstance, ty, fun ν hν ↦ ?_⟩
  obtain ⟨Q, hQ, hWQ⟩ := h_tri ν hν W (fun g _ ↦ hW ν g)
  obtain ⟨s, hs_ker, hs_card, hs_det, hs_even⟩ := hQ.exists_test_points
  exact ⟨Q, { hQ with exists_test_points := ⟨s, hs_ker, hs_card.trans
    (Nat.mul_le_mul_right A (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) 1)),
    hs_det, hs_even⟩ }, hWQ⟩

/-- Let `ℓ` be a prime, `cyc` the `ℓ`-adic cyclotomic character, and `E` a CM field with a primitive
`5040`-th root of unity and at least four infinite places, inside the algebraic closure `Ω` of `ℚ`.
Let `[E : ℚ] ≤ y`, `rootDiscr E ≤ y`, `t + 2 ≤ y`, let `γ` generate `Gal(Ω/E)` topologically modulo
the kernel of `cyc`, let `cyc γ ^ a - 1` divide `ℓ ^ h` for `0 < a < t`, let `ℓ ≤ y ^ 2` or
`h = 0`, and suppose that for all `ν` and `g` there is a `δ` of trivial `cyc` such that `W`
contains most Frobenii near `δ ^ ℓ ^ ν * g`. Then there is a finite linear order `J` with a
monotone map `ty` to the `e` with `0 < e < t` such that for each `ν > 0` some Taylor–Wiles places
`Q` of level `ℓ ^ ν` indexed by `J` have their Frobenius data in `W` and satisfy `IsPrimeTriangle`
for `γ⁻¹` with bounds `b = y * h` and `c = y ^ 22 * h`. -/
lemma New.Selmer.exists_isPrimeTriangle {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [HasUnitSubStar E]
    (h4 : ℓ = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4) (t : ℕ) {y h : ℕ} {γ : Gal(Ω/E)}
    (h_deg : Module.finrank ℚ E ≤ y) (h_rd : NumberField.rootDiscr E ≤ y) (hty : t + 2 ≤ y)
    (hγ_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h)
    (hy : ℓ ≤ y ^ 2 ∨ h = 0) (h_inf_places : 4 ≤ Core.numInfPlaces E) {W : Set (FrobeniusDatum E)}
    (hW : ∀ (ν : ℕ) (g : Gal(Ω/E)), ∃ δ : Gal(Ω/E),
      cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty : J →o {e : Fin t // 0 < e.val}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces E J (ℓ ^ ν),
        IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
          (fun j : J ↦ (Q.frobData j).frob) γ⁻¹ t ty (y * h) (y ^ 22 * h) ∧
        ∀ j : J, Q.frobData j ∈ W := by
  have h_four (e : {e : Fin t // 0 < e.val}) :
      (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h) := by
    have he : (cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1 ∣ ℓ ^ h := hγ_dvd _ ⟨e.2, e.1.isLt⟩
    have h_dvd : (2 ^ 2 : ℤ_[ℓ]) ∣ ℓ ^ h :=
      (four_dvd_cyclotomicChar_sub_one h4 (γ ^ e.1.val)).trans (by simpa using he)
    calc (4 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ])
        = 2 ^ 2 * ((cyclotomicChar Ω ℓ γ ^ e.1.val).val - 1) ^ 2 := by norm_num
      _ ∣ ℓ ^ h * (ℓ ^ h) ^ 2 := mul_dvd_mul h_dvd (pow_dvd_pow_of_dvd he 2)
      _ = ℓ ^ (3 * h) := by ring
  obtain ⟨J, hJ_fin, hJ_ord, ty, h_tri⟩ := exists_isPrimeTriangle_of_dvd h4 t (A := y * h) hγ_gen
    (fun e ↦ by simpa using mul_prod_pow_sub_pow_dvd hty hγ_dvd e (one_dvd _))
    (fun e ↦ mul_prod_pow_sub_pow_dvd hty hγ_dvd e.1 (dvd_of_mul_right_dvd (h_four e)))
    (fun e ↦ dvd_of_mul_right_dvd (mul_prod_pow_sub_pow_dvd hty hγ_dvd e.1 (h_four e)))
    h_inf_places hW
  have h_c_le : (max t 1 * (ℓ ^ 3 * (Module.finrank ℚ E ^ 2 +
      Module.finrank ℚ E * Nat.clog 2 (NumberField.discr E).natAbs +
      2 * Module.finrank ℚ E + 1)) + 1) * (y * h) ≤ y ^ 22 * h := by
    obtain hℓy | rfl := hy
    · have hy2 : 2 ≤ y := by nlinarith [(Fact.out : ℓ.Prime).two_le]
      have hB := detectingBound_le_pow_eleven (E := E) Fact.out h_deg h_rd hℓy
      have hmax : max t 1 ≤ y := max_le (by omega) (by omega)
      have h_inner : max t 1 * (ℓ ^ 3 * (Module.finrank ℚ E ^ 2 +
          Module.finrank ℚ E * Nat.clog 2 (NumberField.discr E).natAbs +
          2 * Module.finrank ℚ E + 1)) + 1 ≤ y ^ 21 := by
        calc _ ≤ y * y ^ 11 + 1 := Nat.add_le_add_right (Nat.mul_le_mul hmax hB) 1
          _ = y ^ 12 + 1 := by ring
          _ ≤ y ^ 12 + y ^ 12 := Nat.add_le_add_left (Nat.one_le_pow 12 y (by omega)) _
          _ = 2 * y ^ 12 := by ring
          _ ≤ y ^ 9 * y ^ 12 := Nat.mul_le_mul_right _
              ((by norm_num : 2 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left hy2 9))
          _ = y ^ 21 := by ring
      calc _ ≤ y ^ 21 * (y * h) := Nat.mul_le_mul_right _ h_inner
        _ = y ^ 22 * h := by ring
    · simp
  refine ⟨J, hJ_fin, hJ_ord, ty, fun ν hν ↦ ?_⟩
  obtain ⟨Q, hQ_tri, hQ_W⟩ := h_tri ν hν
  obtain ⟨s, hs_ker, hs_card, hs_det, hs_even⟩ := hQ_tri.exists_test_points
  exact ⟨Q, { hQ_tri with exists_test_points := ⟨s, hs_ker, hs_card.trans h_c_le, hs_det, hs_even⟩ },
    hQ_W⟩

/-- **Target 3 (`ERH.Target3_detectingSet`, `prob:detect`, Roadmap §10.3) proved unconditionally
for every totally real number field `k`** with `C = 8`, using the ray-index
divisibility of the cyclotomic-kernel detector. -/
theorem ERH.target3_detectingSet (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.Target3_detectingSet k :=
  ⟨8, fun P s ℓ _ _ hg₀ ↦ by
    obtain ⟨D, h_ker, h_dvd, h_det⟩ :=
      New.OddPart.exists_detecting_points_mem_ker_dvd (E := P.E s) ℓ (.inl inferInstance) hg₀
    exact ⟨D, h_ker, fun _ hdeg hrd hly ↦
      New.OddPart.le_pow_eight_of_pow_dvd_ray_index hdeg hrd hly h_dvd, h_det⟩⟩

/-- **Target 2 (`prob:odd`, Roadmap §10.2) for `k = ℚ` with explicit exponent `C = 28`**,
directly from `New.Parameters.toCycloFieldRat`, `New.exists_length_shaOdd_le`,
`New.OddPart.finrank_le_and_rootDiscr_le_of_mem_cycloField`, `New.classNumber_le`, and
`New.CoeffRing.eventually_exists_isPrimitiveRoot`. On the intrinsic CM host `F = k(√−δ)`, `P.F`
is abelian over `ℚ` precisely at `k = ℚ` (for `[k : ℚ] > 1`, `δ` has prime norm `P.d` so `k(√−δ)`
is non-abelian over `ℚ`); abelian ERH over general abelian `k` is proved directly without Target 2
by `ERH.main_abelian`. -/
theorem ERH.target2_oddClasses_rat_explicit (P : New.Parameters ℚ) (s t' : ℕ) :
    ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ 28 ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
        ∀ e < t', ∀ ν : ℕ,
          Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
            IsDiscreteValuationRing.addVal O X := by
  set N : ℕ := P.q₁ s * P.d
  set y : ℕ := N + t' + 3
  have hN_pos : 0 < N := mul_pos (NeZero.pos _) P.d_prime.pos
  have hy_ge : 5 ≤ y := by
    have : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
    have : 64 < P.d := P.sixty_four_lt_d
    dsimp only [y, N]
    nlinarith
  have h_sub : ∀ x : P.E s, algebraMap (P.E s) New.Ω x ∈ New.cycloField N := fun x ↦
    (P.toCycloFieldRat s x).2
  obtain ⟨X, hX_ne, hX_le, hX_odd⟩ := New.exists_length_shaOdd_le N t' (P.E s) h_sub
  obtain ⟨h_deg, h_rd⟩ := New.OddPart.finrank_le_and_rootDiscr_le_of_mem_cycloField h_sub
  set dE : ℕ := Module.finrank ℚ (P.E s)
  have h_discr : ((NumberField.discr (P.E s)).natAbs : ℝ) ≤ (N : ℝ) ^ dE := by
    rw [NumberField.rootDiscr_def, Int.cast_abs] at h_rd
    rw [Nat.cast_natAbs, Int.cast_abs, ← Real.rpow_natCast]
    exact (Real.rpow_inv_le_iff_of_pos (by positivity) N.cast_nonneg
      (mod_cast (Module.finrank_pos (R := ℚ) (M := P.E s)))).mp h_rd
  have h_class : (NumberField.classNumber (P.E s) : ℝ) ≤ (2 * (N : ℝ)) ^ (dE * (dE + 1)) := by
    calc (NumberField.classNumber (P.E s) : ℝ)
        ≤ ((2 ^ dE * (NumberField.discr (P.E s)).natAbs) ^ (dE + 1) : ℕ) :=
          mod_cast New.classNumber_le (P.E s)
      _ = ((2 : ℝ) ^ dE * ((NumberField.discr (P.E s)).natAbs : ℝ)) ^ (dE + 1) := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ dE * (N : ℝ) ^ dE) ^ (dE + 1) := by gcongr
      _ = (2 * (N : ℝ)) ^ (dE * (dE + 1)) := by rw [← mul_pow, ← pow_mul]
  have h_log_class : Real.log (NumberField.classNumber (P.E s)) ≤ (y : ℝ) ^ 4 := by
    have h_twoN : (2 * (N : ℝ)) ≤ Real.exp (2 * (N : ℝ)) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    have h_log_twoN : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).2 h_twoN
    have h_log_twoN_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by norm_cast; omega)
    have hdE_le : (dE : ℝ) ≤ y := by exact_mod_cast h_deg.trans (by omega : N ≤ y)
    have hdE1_le : ((dE + 1 : ℕ) : ℝ) ≤ y := by
      exact_mod_cast (Nat.add_le_add_right h_deg 1).trans (by omega : N + 1 ≤ y)
    have h2N_le : 2 * (N : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hN_le : (N : ℝ) ≤ y := by exact_mod_cast (by omega : N ≤ y)
      have hy5 : (5 : ℝ) ≤ y := mod_cast hy_ge
      nlinarith
    calc Real.log (NumberField.classNumber (P.E s))
        ≤ Real.log ((2 * (N : ℝ)) ^ (dE * (dE + 1))) :=
          Real.log_le_log (mod_cast NumberField.classNumber_pos (P.E s)) h_class
      _ = (dE : ℝ) * ((dE + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ (y : ℝ) * (y : ℝ) * (2 * (N : ℝ)) := by gcongr
      _ ≤ (y : ℝ) * (y : ℝ) * (y : ℝ) ^ 2 := by gcongr
      _ = (y : ℝ) ^ 4 := by ring
  have h_logX : Real.log X ≤ (y : ℝ) ^ 28 := by
    have h_log2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hy5 : (5 : ℝ) ≤ y := mod_cast hy_ge
    have hy4 : (y : ℝ) ^ 4 ≤ (y : ℝ) ^ 27 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Real.log X
        ≤ Real.log ((2 ^ (4 * y ^ 27) * NumberField.classNumber (P.E s) : ℕ) : ℝ) :=
          Real.log_le_log (mod_cast Nat.pos_of_ne_zero hX_ne) (mod_cast hX_le)
      _ = 4 * (y : ℝ) ^ 27 * Real.log 2 + Real.log (NumberField.classNumber (P.E s)) := by
          push_cast
          rw [Real.log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero (P.E s)),
            Real.log_pow]
          push_cast
          ring
      _ ≤ 4 * (y : ℝ) ^ 27 * 1 + (y : ℝ) ^ 4 := by gcongr
      _ ≤ 5 * (y : ℝ) ^ 27 := by linarith
      _ ≤ (y : ℝ) * (y : ℝ) ^ 27 := by gcongr
      _ = (y : ℝ) ^ 28 := by ring
  exact ⟨X, hX_ne, h_logX, fun ℓ _ ↦
    (New.CoeffRing.eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ hX_odd ℓ O ⟨hO, inferInstance⟩⟩

/-- **Target 2 (`ERH.Target2_oddClasses`, `prob:odd`, Roadmap §10.2) proved for `k = ℚ`** (with
`C = 28`), directly from `ERH.target2_oddClasses_rat_explicit`. -/
theorem ERH.target2_oddClasses_rat : ERH.Target2_oddClasses ℚ :=
  ⟨28, ERH.target2_oddClasses_rat_explicit⟩

/-- **Obstruction to an abelian-host Stickelberger proof of `ERH.Target2_oddClasses k` when
`[k : ℚ] ≥ 2`:** on the intrinsic CM host `P.F = k(√−δ)`, `P.F` is NEVER Galois over `ℚ` whenever
`2 ≤ Module.finrank ℚ k` (even when `k / ℚ` is abelian, e.g. real quadratic `k = ℚ(√5)`).
Hence `ERH.target2_oddClasses_of_abelian` (which relied on embedding `P.E s` into `New.cycloField N`
for `New.exists_length_shaOdd_le`) cannot hold on the intrinsic CM host for `[k : ℚ] ≥ 2`. -/
theorem ERH.not_isGalois_F_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) : ¬IsGalois ℚ P.F := by
  intro hgal
  -- Step 1: Every `x : P.F` has the form `a + b * P.rF` with `a, b : k`.
  have hdecomp (x : P.F) : ∃ a b : k, x = algebraMap k P.F a + algebraMap k P.F b * P.rF := by
    have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl; exact ⟨0, 1, by simp⟩
    · intro a; exact ⟨a, 0, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ * a₂ - b₁ * b₂ * (P.δ : k), a₁ * b₂ + b₁ * a₂, ?_⟩
      simp only [map_sub, map_add, map_mul]
      linear_combination algebraMap k P.F b₁ * algebraMap k P.F b₂ * P.rF_sq
  -- Step 2: `star` fixes `algebraMap k P.F a`, flips `P.rF`, and commutes with every `σ : P.F ≃ₐ[ℚ] P.F`.
  have hstar_k (a : k) : star (algebraMap k P.F a) = algebraMap k P.F a := by
    obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
    apply φ.injective
    rw [New.map_star_complex]
    exact RingHom.congr_fun
      (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k P.F))) a
  have hstar_comm (σ : P.F ≃ₐ[ℚ] P.F) (x : P.F) : star (σ x) = σ (star x) := by
    obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
    apply φ.injective
    rw [New.map_star_complex, show φ (σ (star x)) = (φ.comp σ.toRingHom) (star x) from rfl,
      New.map_star_complex]
    rfl
  have hmap_k (σ : P.F ≃ₐ[ℚ] P.F) (a : k) : ∃ y : k, σ (algebraMap k P.F a) = algebraMap k P.F y := by
    obtain ⟨c, d, hcd⟩ := hdecomp (σ (algebraMap k P.F a))
    have hfix : star (σ (algebraMap k P.F a)) = σ (algebraMap k P.F a) := by
      rw [hstar_comm, hstar_k]
    rw [hcd, star_add, star_mul, hstar_k, hstar_k, P.star_rF] at hfix
    have hzero : (2 : P.F) * algebraMap k P.F d * P.rF = 0 := by linear_combination -hfix
    have hd0 : algebraMap k P.F d = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right P.rF_ne_zero)).resolve_left two_ne_zero
    exact ⟨c, by rw [hcd, hd0, zero_mul, add_zero]⟩
  have hmap_rF (σ : P.F ≃ₐ[ℚ] P.F) : ∃ b : k, σ P.rF = algebraMap k P.F b * P.rF := by
    obtain ⟨a, b, hab⟩ := hdecomp (σ P.rF)
    have hneg : star (σ P.rF) = -σ P.rF := by rw [hstar_comm, P.star_rF, map_neg]
    rw [hab, star_add, star_mul, hstar_k, hstar_k, P.star_rF] at hneg
    have hzero : (2 : P.F) * algebraMap k P.F a = 0 := by linear_combination hneg
    have ha0 : algebraMap k P.F a = 0 := (mul_eq_zero.1 hzero).resolve_left two_ne_zero
    exact ⟨b, by rw [hab, ha0, zero_add]⟩
  -- Step 3: `k / ℚ` is Galois because every `ℚ`-automorphism of `P.F` preserves the image of `k`.
  have hgal_k : IsGalois ℚ k := by
    let K : IntermediateField ℚ P.F := (IsScalarTower.toAlgHom ℚ k P.F).fieldRange
    have hK_closed (σ : P.F ≃ₐ[ℚ] P.F) {y : P.F} (hy : y ∈ K) : σ y ∈ K := by
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, hb⟩ := hmap_k σ a
      exact ⟨b, hb.symm⟩
    have h_normal_K : Normal ℚ K := by
      refine ⟨fun x ↦ ?_⟩
      have h_split := Normal.splits (F := ℚ) (K := P.F) inferInstance (x : P.F)
      have h_mp : minpoly ℚ x = minpoly ℚ (x : P.F) := IntermediateField.minpoly_eq x
      rw [h_mp]
      have h_split' :
          ((minpoly ℚ (x : P.F)).map (algebraMap ℚ K)).map K.val.toRingHom |>.Splits := by
        rwa [Polynomial.map_map]
      refine h_split'.of_splits_map_of_injective K.val.injective fun r hr ↦ ?_
      have hr' : Polynomial.aeval r (minpoly ℚ (x : P.F)) = 0 := by
        rw [Polynomial.map_map] at hr
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hr
      obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) hr'
      exact ⟨⟨σ x, hK_closed σ x.2⟩, rfl⟩
    have h_gal_K : IsGalois ℚ K := {}
    let eK : K ≃ₐ[ℚ] k := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ k P.F)).symm
    exact IsGalois.of_algEquiv eK
  -- Step 4: There exists `σ_k : k ≃ₐ[ℚ] k` with `σ_k (P.δ) ∉ Ideal.span {P.δ}` (since `P.d ∉ (P.δ)²`).
  have h_exists_move : ∃ σ_k : k ≃ₐ[ℚ] k,
      (⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩ : NumberField.RingOfIntegers k) ∉
        Ideal.span {P.δ} := by
    by_contra! hall
    have hnorm_int : Algebra.norm ℤ P.δ = (P.d : ℤ) := by
      have hpos : 0 < Algebra.norm ℤ P.δ := by
        have h_real (ψ : k →+* ℂ) : ψ (P.δ : k) = ((ψ (P.δ : k)).re : ℂ) := by
          have h1 : starRingEnd ℂ (ψ (P.δ : k)) = ψ (P.δ : k) :=
            RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal ψ) (P.δ : k)
          exact Complex.ext rfl (by
            simp only [Complex.ofReal_im]
            have h2 := congrArg Complex.im h1
            simp only [Complex.conj_im] at h2
            linarith)
        have h_prod : ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) =
            ∏ ψ : k →ₐ[ℚ] ℂ, ((ψ (P.δ : k)).re : ℂ) := by
          rw [show ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) =
              algebraMap ℚ ℂ (Algebra.norm ℚ (P.δ : k)) from rfl,
            Algebra.norm_eq_prod_embeddings ℚ ℂ (P.δ : k)]
          exact Finset.prod_congr rfl fun ψ _ ↦ h_real ψ.toRingHom
        have h_re : (Algebra.norm ℚ (P.δ : k) : ℝ) = ∏ ψ : k →ₐ[ℚ] ℂ, (ψ (P.δ : k)).re := by
          rw [← Complex.ofReal_prod] at h_prod
          have h1 := congrArg Complex.re h_prod
          simpa only [Complex.ofReal_re, Complex.ratCast_re] using h1
        have h_pos_rat : (0 : ℝ) < (Algebra.norm ℚ (P.δ : k) : ℝ) :=
          h_re ▸ Finset.prod_pos fun ψ _ ↦ P.δ_totPos ψ.toRingHom
        have h_int : ((Algebra.norm ℤ P.δ : ℤ) : ℝ) = (Algebra.norm ℚ (P.δ : k) : ℝ) := by
          rw [← Rat.cast_intCast, Algebra.coe_norm_int]
        exact_mod_cast h_int ▸ h_pos_rat
      have habs : (Algebra.norm ℤ P.δ).natAbs = P.d := by
        rw [New.Parameters.d, Ideal.absNorm_span_singleton]
      omega
    have hprod_eq : (∏ σ_k : k ≃ₐ[ℚ] k,
        (⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩ : NumberField.RingOfIntegers k)) =
        (P.d : NumberField.RingOfIntegers k) := by
      apply NumberField.RingOfIntegers.coe_injective
      have h_lhs : algebraMap (NumberField.RingOfIntegers k) k (∏ σ_k : k ≃ₐ[ℚ] k,
          (⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩ : NumberField.RingOfIntegers k)) =
          ∏ σ_k : k ≃ₐ[ℚ] k, σ_k (P.δ : k) :=
        map_prod (algebraMap (NumberField.RingOfIntegers k) k)
          (fun σ_k : k ≃ₐ[ℚ] k ↦
            (⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩ : NumberField.RingOfIntegers k)) Finset.univ
      have h1 : (∏ σ_k : k ≃ₐ[ℚ] k, σ_k (P.δ : k)) = algebraMap ℚ k (Algebra.norm ℚ (P.δ : k)) :=
        (Algebra.norm_eq_prod_automorphisms ℚ (P.δ : k)).symm
      exact h_lhs.trans (by rw [h1, ← Algebra.coe_norm_int, hnorm_int]; simp)
    have hprod_pow : ∀ S : Finset (k ≃ₐ[ℚ] k),
        (∏ σ_k ∈ S, (⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩ : NumberField.RingOfIntegers k)) ∈
          (Ideal.span {P.δ}) ^ S.card := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top]
        trivial
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Ideal.mul_mem_mul (hall a) ih
    have hmem_pow : (P.d : NumberField.RingOfIntegers k) ∈
        (Ideal.span {P.δ}) ^ Fintype.card (k ≃ₐ[ℚ] k) := by
      rw [← hprod_eq]
      exact hprod_pow Finset.univ
    have hle : (Ideal.span {P.δ}) ^ Fintype.card (k ≃ₐ[ℚ] k) ≤ (Ideal.span {P.δ}) ^ 2 :=
      Ideal.pow_le_pow_right (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact hk)
    exact P.isPrime_span_δ.2.2.2.2 (hle hmem_pow)
  -- Step 5: Lift `σ_k` to `σ : P.F ≃ₐ[ℚ] P.F`, obtain `σ_k δ = b² δ`, and contradict `𝔭`-adic parity.
  obtain ⟨σ_k, hσ_notMem⟩ := h_exists_move
  let σ : P.F ≃ₐ[ℚ] P.F := σ_k.liftNormal P.F
  have hσ_k (x : k) : σ (algebraMap k P.F x) = algebraMap k P.F (σ_k x) :=
    σ_k.liftNormal_commutes P.F x
  obtain ⟨b, hb⟩ := hmap_rF σ
  have hsq_F : algebraMap k P.F (σ_k (P.δ : k)) = algebraMap k P.F (b ^ 2 * (P.δ : k)) := by
    have h1 := congrArg (fun z : P.F ↦ z ^ 2) hb
    rw [← map_pow, P.rF_sq, map_neg, hσ_k, mul_pow, P.rF_sq] at h1
    rw [map_mul, map_pow]
    linear_combination -h1
  have hsq_k : σ_k (P.δ : k) = b ^ 2 * (P.δ : k) := (algebraMap k P.F).injective hsq_F
  obtain ⟨u, v, hv_mem, huv⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers k) b
  have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv_mem
  let δ' : NumberField.RingOfIntegers k := ⟨σ_k (P.δ : k), P.δ.2.map σ_k.toAlgHom⟩
  have hδ'_ne : δ' ≠ 0 := fun h0 ↦ by
    have h1 : σ_k (P.δ : k) = 0 := congrArg Subtype.val h0
    have h2 : (P.δ : k) = 0 := σ_k.injective (by simpa using h1)
    have hpos := P.δ_totPos P.baseEmb
    simp [h2] at hpos
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hb0 : b = 0 := by rw [← huv, h0, map_zero, zero_div]
    rw [hb0, zero_pow two_ne_zero, zero_mul] at hsq_k
    exact hδ'_ne (Subtype.ext hsq_k)
  have heq_O : v ^ 2 * δ' = u ^ 2 * P.δ := by
    apply Subtype.ext
    have hvk : (v : k) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.2 hv_ne
    have h1 : (δ' : k) = ((u : k) / (v : k)) ^ 2 * (P.δ : k) := by
      rw [show (u : k) / (v : k) = b from huv]; exact hsq_k
    change (v : k) ^ 2 * (δ' : k) = (u : k) ^ 2 * (P.δ : k)
    rw [h1, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hvk)]
  let 𝔭 : Ideal (NumberField.RingOfIntegers k) := Ideal.span {P.δ}
  have h𝔭_prime : Prime 𝔭 := Ideal.prime_of_isPrime P.isPrime_span_δ.2.1 P.isPrime_span_δ.1
  have hspan_eq : Ideal.span {v} ^ 2 * Ideal.span {δ'} = Ideal.span {u} ^ 2 * 𝔭 := by
    simp only [𝔭, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, heq_O]
  have hv_span_ne : Ideal.span {v} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hv_ne
  have hu_span_ne : Ideal.span {u} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hu_ne
  have hδ'_span_ne : Ideal.span {δ'} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hδ'_ne
  have hcnt_eq := congrArg (fun I : Ideal (NumberField.RingOfIntegers k) ↦
    Multiset.count 𝔭 (UniqueFactorizationMonoid.normalizedFactors I)) hspan_eq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hv_span_ne) hδ'_span_ne,
    UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hu_span_ne) P.isPrime_span_δ.2.1,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible h𝔭_prime.irreducible,
    normalize_eq] at hcnt_eq
  have hδ'_zero : Multiset.count 𝔭 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ'})) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hdvd : 𝔭 ∣ Ideal.span {δ'} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    exact hσ_notMem ((Ideal.span_singleton_le_iff_mem 𝔭).1 (Ideal.le_of_dvd hdvd))
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self, hδ'_zero,
    add_zero] at hcnt_eq
  omega

/-- **Corollary (`ERH.not_mem_cycloField_of_two_le_finrank`):** on the intrinsic CM host
`P.F = k(√−δ)`, for every totally real `k` with `2 ≤ [k : ℚ]`, every `P : New.Parameters k`, and
every `s, N` (`N ≠ 0`), `P.E s` does NOT embed in `New.cycloField N`. -/
theorem ERH.not_mem_cycloField_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) (s N : ℕ) [NeZero N] :
    ¬∀ x : P.E s, algebraMap (P.E s) New.Ω x ∈ New.cycloField N := by
  intro hsub
  let φF : P.F →+* New.Ω := (algebraMap (P.E s) New.Ω).comp (algebraMap P.F (P.E s))
  have hab : New.abelianSubfield P.F = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    rw [New.mem_abelianSubfield_iff φF]
    exact ⟨N, inferInstance, hsub (algebraMap P.F (P.E s) x)⟩
  exact ERH.not_isGalois_F_of_two_le_finrank hk P (New.isGalois_of_abelianSubfield_eq_top hab)

/-- When `2 ≤ [k : ℚ]`, the rational prime `P.d = Nm((P.δ))` admits a second prime ideal
`𝔭₂ ≠ Ideal.span {P.δ}` of `𝓞 k` lying above `P.d`. -/
private lemma exists_second_finPlace_over_d_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) :
    ∃ 𝔭₂ : New.FinPlace k, 𝔭₂.asIdeal ≠ Ideal.span {P.δ} ∧
      (P.d : NumberField.RingOfIntegers k) ∈ 𝔭₂.asIdeal := by
  let 𝔭₁ : Ideal (NumberField.RingOfIntegers k) := Ideal.span {P.δ}
  have hd_mem : (P.d : NumberField.RingOfIntegers k) ∈ 𝔭₁ := by
    have hnorm : 𝔭₁.absNorm = P.d := rfl
    rw [← hnorm]
    exact Ideal.absNorm_mem 𝔭₁
  have hI_dvd : 𝔭₁ ∣ Ideal.span {(P.d : NumberField.RingOfIntegers k)} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem 𝔭₁).2 hd_mem)
  obtain ⟨J, hJ_eq⟩ := hI_dvd
  have hI_norm : (Ideal.span {(P.d : NumberField.RingOfIntegers k)}).absNorm =
      P.d ^ Module.finrank ℚ k := by
    rw [Ideal.absNorm_span_singleton,
      show (P.d : NumberField.RingOfIntegers k) = algebraMap ℤ _ (P.d : ℤ) by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have hJ_norm : P.d * J.absNorm = P.d ^ Module.finrank ℚ k := by
    have h := congrArg Ideal.absNorm hJ_eq
    rw [map_mul, hI_norm] at h
    exact h.symm
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    rw [htop, Ideal.absNorm_top, mul_one] at hJ_norm
    have h1 : P.d ^ 1 < P.d ^ Module.finrank ℚ k :=
      Nat.pow_lt_pow_right P.d_prime.one_lt (by omega)
    rw [pow_one] at h1
    omega
  obtain ⟨𝔭₂, h𝔭₂_max, hJ_le⟩ := Ideal.exists_le_maximal J hJ_ne_top
  have h𝔭₂_ne_bot : 𝔭₂ ≠ ⊥ := by
    intro hbot
    have hJ_bot : J = ⊥ := le_bot_iff.1 (hJ_le.trans hbot.le)
    rw [hJ_bot, Ideal.absNorm_bot, mul_zero] at hJ_norm
    exact pow_ne_zero _ P.d_prime.ne_zero hJ_norm.symm
  have h𝔭₂_ne : 𝔭₂ ≠ 𝔭₁ := by
    intro heq
    have hdvd : 𝔭₁ ^ 2 ∣ Ideal.span {(P.d : NumberField.RingOfIntegers k)} := by
      rw [hJ_eq, sq]
      exact mul_dvd_mul_left 𝔭₁ (Ideal.dvd_iff_le.2 (heq ▸ hJ_le))
    exact P.isPrime_span_δ.2.2.2.2
      ((Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hdvd))
  have hd_mem₂ : (P.d : NumberField.RingOfIntegers k) ∈ 𝔭₂ := by
    have hle : Ideal.span {(P.d : NumberField.RingOfIntegers k)} ≤ 𝔭₂ := by
      rw [hJ_eq]
      exact Ideal.mul_le_right.trans hJ_le
    exact (Ideal.span_singleton_le_iff_mem 𝔭₂).1 hle
  exact ⟨⟨𝔭₂, h𝔭₂_max.isPrime, h𝔭₂_ne_bot⟩, h𝔭₂_ne, hd_mem₂⟩

/-- **Strong obstruction to abelian/cyclotomic odd-class discharges on the intrinsic CM host
(`lead-c` 22:24 UTC):** for every totally real `k` with `2 ≤ [k : ℚ]` (abelian or non-abelian),
every `P : New.Parameters k`, and every stage `s : ℕ`, the tower field `P.E s` is NEVER Galois
over `ℚ`: at the rational prime `P.d`, every prime of `P.E s` above `(P.δ)` divides
`differentIdeal ℤ (𝓞 (P.E s))`, whereas every prime above a second prime `𝔭₂ ≠ (P.δ)` of `k`
over `P.d` does not. -/
theorem ERH.not_isGalois_E_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) (s : ℕ) :
    ¬IsGalois ℚ (P.E s) := by
  open scoped nonZeroDivisors Pointwise in
  intro hgal
  set E := P.E s
  let : Algebra k New.Ω := ((algebraMap E New.Ω).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E New.Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ k New.Ω := .of_algebraMap_eq fun x ↦ by
    change algebraMap ℚ New.Ω x = algebraMap E New.Ω (algebraMap k E (algebraMap ℚ k x))
    rw [← IsScalarTower.algebraMap_apply ℚ k E, ← IsScalarTower.algebraMap_apply ℚ E New.Ω]
  -- Step 1: Pick two primes `𝔭₁ = (P.δ)` and `𝔭₂ ≠ (P.δ)` of `k` above `P.d`, and lift to `E`.
  let 𝔭₁ : New.FinPlace k := ⟨Ideal.span {P.δ}, P.isPrime_span_δ.1, P.isPrime_span_δ.2.1⟩
  obtain ⟨𝔭₂, h𝔭₂_ne, hd_mem₂⟩ := exists_second_finPlace_over_d_of_two_le_finrank hk P
  have hd_mem₁ : (P.d : NumberField.RingOfIntegers k) ∈ 𝔭₁.asIdeal := by
    have hnorm : 𝔭₁.asIdeal.absNorm = P.d := rfl
    rw [← hnorm]
    exact Ideal.absNorm_mem 𝔭₁.asIdeal
  obtain ⟨w₁, hw₁, hw₁_below⟩ := 𝔭₁.isPlaceOver_placeOver.exists_above (L := E)
  obtain ⟨w₂, hw₂, hw₂_below⟩ := 𝔭₂.isPlaceOver_placeOver.exists_above (L := E)
  -- Step 2: `differentIdeal ℤ (𝓞 E) ≤ w₁.asIdeal` (via `P.rEInt s ∈ w₁.asIdeal`).
  have hrE_mem₁ : P.rEInt s ∈ w₁.asIdeal := by
    have hsq : P.rEInt s ^ 2 ∈ w₁.asIdeal := by
      rw [P.rEInt_sq, Ideal.neg_mem_iff]
      change algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers E) P.δ ∈ w₁.asIdeal
      have hmem : P.δ ∈ (w₁.below k).asIdeal := by
        rw [hw₁_below]
        exact Ideal.subset_span (Set.mem_singleton P.δ)
      exact hmem
    exact w₁.isPrime.mem_of_pow_mem 2 hsq
  have hdiff_le₁ : differentIdeal ℤ (NumberField.RingOfIntegers E) ≤ w₁.asIdeal := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers E),
      differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (NumberField.RingOfIntegers k)
        (NumberField.RingOfIntegers P.F),
      Ideal.map_mul, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers E),
      P.map_differentIdeal_F_eq_span_rEInt]
    exact Ideal.mul_le_right.trans
      (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem w₁.asIdeal).2 hrE_mem₁))
  -- Step 3: `¬(differentIdeal ℤ (𝓞 E) ≤ w₂.asIdeal)` via `|discr k| * P.deltaE s`.
  have hdiff_not_le₂ : ¬(differentIdeal ℤ (NumberField.RingOfIntegers E) ≤ w₂.asIdeal) := by
    intro hle
    have hmem : ((NumberField.discr k).natAbs : NumberField.RingOfIntegers E) * P.deltaE s ∈
        w₂.asIdeal := hle P.natAbs_discr_mul_deltaE_mem_differentIdeal
    have hd_mem_w₂ : (P.d : NumberField.RingOfIntegers E) ∈ w₂.asIdeal := by
      have h : algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers E)
          (P.d : NumberField.RingOfIntegers k) ∈ w₂.asIdeal := by
        change (P.d : NumberField.RingOfIntegers k) ∈ (w₂.below k).asIdeal
        rwa [hw₂_below]
      simpa using h
    have hnot_nat (m : ℕ) (hm : ¬P.d ∣ m) : (m : NumberField.RingOfIntegers E) ∉ w₂.asIdeal := by
      intro hm_mem
      have hcop : IsCoprime (P.d : ℤ) (m : ℤ) := by
        exact_mod_cast P.d_prime.coprime_iff_not_dvd.2 hm
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : NumberField.RingOfIntegers E) ∈ w₂.asIdeal := by
        have hcast : (a : NumberField.RingOfIntegers E) * (P.d : NumberField.RingOfIntegers E) +
            (b : NumberField.RingOfIntegers E) * (m : NumberField.RingOfIntegers E) = 1 := by
          exact_mod_cast hab
        rw [← hcast]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd_mem_w₂) (Ideal.mul_mem_left _ _ hm_mem)
      exact w₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hdiscr_not : ((NumberField.discr k).natAbs : NumberField.RingOfIntegers E) ∉ w₂.asIdeal :=
      hnot_nat _ (fun h ↦ P.d_not_dvd_discr (Int.natCast_dvd.2 h))
    have hdeltaE_mem : P.deltaE s ∈ w₂.asIdeal :=
      (w₂.isPrime.mem_or_mem hmem).resolve_left hdiscr_not
    rw [P.deltaE_def] at hdeltaE_mem
    have hphase_not : P.differentGenPhase s ∉ w₂.asIdeal := by
      intro hp
      have h1 : (1 : NumberField.RingOfIntegers E) ∈ w₂.asIdeal := by
        rw [← P.star_differentGenPhase_mul_self (s := s)]
        exact Ideal.mul_mem_left _ _ hp
      exact w₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hprod_mem : P.relDifferentGen s * P.rEInt s ∈ w₂.asIdeal :=
      (w₂.isPrime.mem_or_mem hdeltaE_mem).resolve_left hphase_not
    have hrel_not : P.relDifferentGen s ∉ w₂.asIdeal := by
      intro hr
      obtain ⟨c, hc⟩ := P.relDifferentGen_dvd_q₁ (s := s)
      have hq₁_mem : (P.q₁ s : NumberField.RingOfIntegers E) ∈ w₂.asIdeal := by
        rw [hc]; exact Ideal.mul_mem_right _ _ hr
      exact hnot_nat (P.q₁ s) (P.d_prime.coprime_iff_not_dvd.1 (P.coprime_q₁_d s).symm) hq₁_mem
    have hrE_mem₂ : P.rEInt s ∈ w₂.asIdeal :=
      (w₂.isPrime.mem_or_mem hprod_mem).resolve_left hrel_not
    have hδ_mem₂ : P.δ ∈ 𝔭₂.asIdeal := by
      have hsq : P.rEInt s ^ 2 ∈ w₂.asIdeal := by
        rw [sq]; exact Ideal.mul_mem_left _ _ hrE_mem₂
      rw [P.rEInt_sq, Ideal.neg_mem_iff] at hsq
      change P.δ ∈ (w₂.below k).asIdeal at hsq
      rwa [hw₂_below] at hsq
    have hle : Ideal.span {P.δ} ≤ 𝔭₂.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hδ_mem₂
    have hmax : (Ideal.span {P.δ}).IsMaximal :=
      P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
    exact h𝔭₂_ne (hmax.eq_of_le 𝔭₂.isPrime.ne_top hle).symm
  -- Step 4: Both `𝔭₁.placeOver` and `𝔭₂.placeOver` lie over the same rational place `v_d` of `ℚ`.
  have hbelow_eq : 𝔭₁.below ℚ = 𝔭₂.below ℚ := by
    by_contra hne
    have hmem_rat (𝔭 : New.FinPlace k) (hd : (P.d : NumberField.RingOfIntegers k) ∈ 𝔭.asIdeal) :
        (P.d : NumberField.RingOfIntegers ℚ) ∈ (𝔭.below ℚ).asIdeal := by
      change algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers k)
        (P.d : NumberField.RingOfIntegers ℚ) ∈ 𝔭.asIdeal
      simpa using hd
    have hq_eq (v : New.FinPlace ℚ) (hv : (P.d : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
        v.q = P.d := by
      have hdvd : v.q ∣ P.d := by
        have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hv)
        rw [Ideal.absNorm_span_singleton,
          show (P.d : NumberField.RingOfIntegers ℚ) = algebraMap ℤ _ (P.d : ℤ) by simp,
          Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self,
          pow_one, Int.natAbs_natCast] at h1
        exact h1
      exact (P.d_prime.eq_one_or_self_of_dvd v.q hdvd).resolve_left v.one_lt_q.ne'
    have h1_dvd : (𝔭₁.below ℚ).asIdeal ∣ Ideal.span {(P.d : NumberField.RingOfIntegers ℚ)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem_rat 𝔭₁ hd_mem₁))
    have h2_dvd : (𝔭₂.below ℚ).asIdeal ∣ Ideal.span {(P.d : NumberField.RingOfIntegers ℚ)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem_rat 𝔭₂ hd_mem₂))
    have hcop : IsCoprime (𝔭₁.below ℚ).asIdeal (𝔭₂.below ℚ).asIdeal :=
      Ideal.isCoprime_iff_sup_eq.2 (((𝔭₁.below ℚ).isPrime.isMaximal (𝔭₁.below ℚ).ne_bot).coprime_of_ne
        ((𝔭₂.below ℚ).isPrime.isMaximal (𝔭₂.below ℚ).ne_bot) (mt IsDedekindDomain.HeightOneSpectrum.ext hne))
    have hmul_dvd : (𝔭₁.below ℚ).asIdeal * (𝔭₂.below ℚ).asIdeal ∣
        Ideal.span {(P.d : NumberField.RingOfIntegers ℚ)} :=
      hcop.mul_dvd h1_dvd h2_dvd
    have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hmul_dvd)
    rw [map_mul] at hnorm_dvd
    change (𝔭₁.below ℚ).q * (𝔭₂.below ℚ).q ∣
        Ideal.absNorm (Ideal.span {(P.d : NumberField.RingOfIntegers ℚ)}) at hnorm_dvd
    rw [hq_eq (𝔭₁.below ℚ) (hmem_rat 𝔭₁ hd_mem₁),
      hq_eq (𝔭₂.below ℚ) (hmem_rat 𝔭₂ hd_mem₂), Ideal.absNorm_span_singleton,
      show (P.d : NumberField.RingOfIntegers ℚ) = algebraMap ℤ _ (P.d : ℤ) by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self,
      pow_one, Int.natAbs_natCast] at hnorm_dvd
    have hle := Nat.le_of_dvd P.d_prime.pos hnorm_dvd
    have hlt := P.d_prime.one_lt
    nlinarith
  have hA_below (𝔭 : New.FinPlace k) : New.IsPlaceOver (New.placeOver 𝔭) (𝔭.below ℚ) := fun x ↦ by
    have h := 𝔭.isPlaceOver_placeOver (NumberField.RingOfIntegers.mapRingHom (algebraMap ℚ k) x)
    have hcoe : ((NumberField.RingOfIntegers.mapRingHom (algebraMap ℚ k) x :
        NumberField.RingOfIntegers k) : k) = algebraMap ℚ k (x : ℚ) := rfl
    rw [hcoe, ← IsScalarTower.algebraMap_apply ℚ k New.Ω] at h
    exact h
  have hA₁ : New.IsPlaceOver (New.placeOver 𝔭₁) (𝔭₁.below ℚ) := hA_below 𝔭₁
  have hA₂ : New.IsPlaceOver (New.placeOver 𝔭₂) (𝔭₁.below ℚ) := by
    rw [hbelow_eq]
    exact hA_below 𝔭₂
  obtain ⟨g, hg⟩ := hA₁.exists_smul (Γ := Gal(New.Ω / ℚ)) hA₂
  -- Step 5: Restrict `g : Gal(Ω / ℚ)` to `σ : E ≃ₐ[ℚ] E` using `IsGalois ℚ E`.
  let σ : E ≃ₐ[ℚ] E := g.restrictNormal E
  let σInt : NumberField.RingOfIntegers E ≃+* NumberField.RingOfIntegers E :=
    NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  -- Step 6: `w₁.asIdeal = w₂.asIdeal.comap σInt` and `σInt` preserves `differentIdeal ℤ (𝓞 E)`.
  have hcomap : w₁.asIdeal = w₂.asIdeal.comap σInt.toRingHom := by
    ext a
    rw [Ideal.mem_comap]
    change a ∈ w₁.asIdeal ↔ σInt a ∈ w₂.asIdeal
    rw [← hw₁ a, ← hw₂ (σInt a), ← hg]
    have hval : (g • New.placeOver 𝔭₁).valuation (algebraMap E New.Ω (σInt a : E)) < 1 ↔
        (New.placeOver 𝔭₁).valuation (algebraMap E New.Ω (a : E)) < 1 := by
      have h_eq : algebraMap E New.Ω (σInt a : E) = g • algebraMap E New.Ω (a : E) := by
        change algebraMap E New.Ω (g.restrictNormal E (a : E)) = g (algebraMap E New.Ω (a : E))
        exact g.restrictNormal_commutes E (a : E)
      rw [h_eq]
      exact New.smul_apply_smul_lt_one_iff g
    exact hval.symm
  have hdiff_pres (τ : E ≃ₐ[ℚ] E) (a : NumberField.RingOfIntegers E)
      (ha : a ∈ differentIdeal ℤ (NumberField.RingOfIntegers E)) :
      NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv a ∈
        differentIdeal ℤ (NumberField.RingOfIntegers E) := by
    let τInt := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
    have h_coe : (differentIdeal ℤ (NumberField.RingOfIntegers E) :
        FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ E (NumberField.RingOfIntegers E)
    have h_mem_inv : (algebraMap (NumberField.RingOfIntegers E) E a : E) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E))⁻¹ := by
      rw [← h_coe, FractionalIdeal.mem_coeIdeal]
      exact ⟨a, ha, rfl⟩
    have h_mem_coe : (algebraMap (NumberField.RingOfIntegers E) E (τInt a) : E) ∈
        (differentIdeal ℤ (NumberField.RingOfIntegers E) :
          FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) := by
      rw [h_coe, FractionalIdeal.mem_inv_iff (by simp)]
      intro y hy
      have hy' : τ.symm y ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) := by
        rw [FractionalIdeal.mem_dual one_ne_zero] at hy ⊢
        intro b hb
        rw [FractionalIdeal.mem_one_iff] at hb
        obtain ⟨b₀, rfl⟩ := hb
        have h_tr : Algebra.trace ℚ E (τ.symm y * algebraMap (NumberField.RingOfIntegers E) E b₀) =
            Algebra.trace ℚ E (y * algebraMap (NumberField.RingOfIntegers E) E (τInt b₀)) := by
          have h_conj : τ.toLinearEquiv.conj
              (Algebra.lmul ℚ E (τ.symm y * algebraMap (NumberField.RingOfIntegers E) E b₀)) =
              Algebra.lmul ℚ E (y * algebraMap (NumberField.RingOfIntegers E) E (τInt b₀)) := by
            ext z
            change τ ((τ.symm y * algebraMap (NumberField.RingOfIntegers E) E b₀) * τ.symm z) =
              (y * algebraMap (NumberField.RingOfIntegers E) E (τInt b₀)) * z
            simp [map_mul, τInt]
          calc Algebra.trace ℚ E (τ.symm y * algebraMap (NumberField.RingOfIntegers E) E b₀)
              = LinearMap.trace ℚ E (τ.toLinearEquiv.conj
                  (Algebra.lmul ℚ E (τ.symm y * algebraMap (NumberField.RingOfIntegers E) E b₀))) := by
                rw [LinearMap.trace_conj']; rfl
            _ = Algebra.trace ℚ E (y * algebraMap (NumberField.RingOfIntegers E) E (τInt b₀)) := by
                rw [h_conj]; rfl
        rw [Algebra.traceForm_apply, h_tr, ← Algebra.traceForm_apply]
        exact hy _ ((FractionalIdeal.mem_one_iff _).2 ⟨τInt b₀, rfl⟩)
      have h_prod : algebraMap (NumberField.RingOfIntegers E) E a * τ.symm y ∈
          (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) :=
        (FractionalIdeal.mem_inv_iff (by simp)).1 h_mem_inv _ hy'
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 h_prod
      refine (FractionalIdeal.mem_one_iff _).2 ⟨τInt c, ?_⟩
      have h_eq : algebraMap (NumberField.RingOfIntegers E) E (τInt a) * y =
          τ (algebraMap (NumberField.RingOfIntegers E) E a * τ.symm y) := by
        rw [map_mul, τ.apply_symm_apply]; rfl
      rw [h_eq, ← hc]; rfl
    obtain ⟨c, hc, hce⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_coe
    exact (IsFractionRing.injective (NumberField.RingOfIntegers E) E hce) ▸ hc
  refine hdiff_not_le₂ fun a ha ↦ ?_
  have ha' : σInt.symm a ∈ differentIdeal ℤ (NumberField.RingOfIntegers E) :=
    hdiff_pres σ.symm a ha
  have hw₁' : σInt.symm a ∈ w₁.asIdeal := hdiff_le₁ ha'
  rw [hcomap, Ideal.mem_comap] at hw₁'
  simpa using hw₁'

/-- **Maximal real subfield obstruction:** for every totally real `k` with `2 ≤ [k : ℚ]`, every
`P : New.Parameters k`, and every stage `s : ℕ`, EVEN the maximal real subfield `(P.E s)⁺` is
NEVER Galois over `ℚ` (since `i ∈ P.E s` gives `P.E s = (P.E s)⁺(i)`, so `IsGalois ℚ (P.E s)⁺`
would force `IsGalois ℚ (P.E s)`). -/
theorem ERH.not_isGalois_maximalRealSubfield_E_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) (s : ℕ) :
    ¬IsGalois ℚ (NumberField.maximalRealSubfield (P.E s)) := by
  intro hgal_plus
  set E := P.E s
  set Eplus := NumberField.maximalRealSubfield E
  refine ERH.not_isGalois_E_of_two_le_finrank hk P s ?_
  obtain ⟨i₀, hi₀_sq, hi₀_star⟩ := New.HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  let i : E := (i₀ : E)
  have hi_sq : i * i = -1 := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers E) E) hi₀_sq
    simpa [i] using h
  have hi_ne : i ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hi_sq
    exact one_ne_zero (neg_eq_zero.1 hi_sq.symm)
  have hi_star : star i = -i := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers E) E) hi₀_star
    simpa [i, ← New.coe_star_ringOfIntegers] using h
  have hdecomp (x : E) : ∃ a b : Eplus,
      x = algebraMap Eplus E a + algebraMap Eplus E b * i := by
    have ha_star : star ((x + star x) / 2) = (x + star x) / 2 := by
      simp only [star_div₀, star_add, star_star, star_ofNat]; ring
    have hb_star : star ((x - star x) / (2 * i)) = (x - star x) / (2 * i) := by
      simp only [star_div₀, star_sub, star_star, star_mul', star_ofNat, hi_star]
      field_simp [hi_ne]
      ring
    refine ⟨⟨(x + star x) / 2, New.mem_maximalRealSubfield_iff_star_eq.2 ha_star⟩,
      ⟨(x - star x) / (2 * i), New.mem_maximalRealSubfield_iff_star_eq.2 hb_star⟩, ?_⟩
    change x = (x + star x) / 2 + (x - star x) / (2 * i) * i
    field_simp [hi_ne]
    ring
  -- Show `K_E := range (algebraMap E New.Ω)` is stabilized by `Gal(New.Ω / ℚ)`.
  let K_E : IntermediateField ℚ New.Ω := (IsScalarTower.toAlgHom ℚ E New.Ω).fieldRange
  have hK_E_closed (g : Gal(New.Ω / ℚ)) {y : New.Ω} (hy : y ∈ K_E) : g y ∈ K_E := by
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have h_plus (c : Eplus) :
        g (algebraMap E New.Ω (algebraMap Eplus E c)) ∈ K_E := by
      have hc : g (algebraMap Eplus New.Ω c) = algebraMap Eplus New.Ω (g.restrictNormal Eplus c) :=
        (g.restrictNormal_commutes Eplus c).symm
      refine ⟨algebraMap Eplus E (g.restrictNormal Eplus c), ?_⟩
      change algebraMap E New.Ω (algebraMap Eplus E (g.restrictNormal Eplus c)) =
        g (algebraMap E New.Ω (algebraMap Eplus E c))
      rw [← IsScalarTower.algebraMap_apply Eplus E New.Ω,
        ← IsScalarTower.algebraMap_apply Eplus E New.Ω, hc]
    have hi_closed : g (algebraMap E New.Ω i) ∈ K_E := by
      have hsq : g (algebraMap E New.Ω i) * g (algebraMap E New.Ω i) =
          algebraMap E New.Ω i * algebraMap E New.Ω i := by
        rw [← map_mul, ← map_mul, hi_sq, map_neg, map_one, map_neg, map_one]
      have hfac : (g (algebraMap E New.Ω i) - algebraMap E New.Ω i) *
          (g (algebraMap E New.Ω i) + algebraMap E New.Ω i) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hfac with h1 | h2
      · rw [sub_eq_zero.1 h1]; exact ⟨i, rfl⟩
      · rw [eq_neg_of_add_eq_zero_left h2]; exact ⟨-i, by simp⟩
    change g (algebraMap E New.Ω (algebraMap Eplus E a + algebraMap Eplus E b * i)) ∈ K_E
    rw [map_add, map_mul, map_add, map_mul]
    exact K_E.add_mem (h_plus a) (K_E.mul_mem (h_plus b) hi_closed)
  have hnorm_KE : Normal ℚ K_E := by
    refine ⟨fun x ↦ ?_⟩
    have h_split := Normal.splits (F := ℚ) (K := New.Ω) inferInstance (x : New.Ω)
    rw [IntermediateField.minpoly_eq x]
    have h_split' :
        ((minpoly ℚ (x : New.Ω)).map (algebraMap ℚ K_E)).map K_E.val.toRingHom |>.Splits := by
      rwa [Polynomial.map_map]
    refine h_split'.of_splits_map_of_injective K_E.val.injective fun r hr ↦ ?_
    have hr' : Polynomial.aeval r (minpoly ℚ (x : New.Ω)) = 0 := by
      rw [Polynomial.map_map] at hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact Polynomial.isRoot_of_mem_roots hr
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) hr'
    exact ⟨⟨g x, hK_E_closed g x.2⟩, rfl⟩
  have hgal_KE : IsGalois ℚ K_E := {}
  let eE : K_E ≃ₐ[ℚ] E := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ E New.Ω)).symm
  exact IsGalois.of_algEquiv eE

/-- **Exact failing statement for abelian-`k` cyclotomic / Ferrero–Washington odd-class discharges
(`lead-c` 22:24 UTC):** when `2 ≤ [k : ℚ]` (even when `k / ℚ` is abelian!), neither `P.E s` nor
its maximal real subfield `(P.E s)⁺` embeds into ANY finite abelian Galois extension `L / ℚ`.
Consequently, NEITHER Kolyvagin's cyclotomic Gauss-sum system (`Lib/Cyclotomic/OddSha.lean`) NOR
Ferrero–Washington (`μ = 0` for abelian extensions of `ℚ`) can apply to `P.E s` or `(P.E s)⁺` on
the intrinsic host `P.F = k(√−δ)`; an odd-class discharge for abelian `k` with `[k : ℚ] ≥ 2`
requires the general-totally-real DKSW/DK/DR route (`OddClasses.lean`) or the block route
(`BlockOddClasses.lean`), while unconditional ERH for abelian `k` itself holds via `ERH.main_abelian`. -/
theorem ERH.not_embeds_abelian_maximalRealSubfield_E_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) (s : ℕ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)] :
    IsEmpty (NumberField.maximalRealSubfield (P.E s) →ₐ[ℚ] L) := by
  refine ⟨fun f ↦ ERH.not_isGalois_maximalRealSubfield_E_of_two_le_finrank hk P s ?_⟩
  let K : IntermediateField ℚ L := f.fieldRange
  have hK_closed (σ : L ≃ₐ[ℚ] L) {y : L} (hy : y ∈ K) : σ y ∈ K := by
    rw [← IsGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hcomm : τ (σ y) = σ (τ y) := by
      have hmul : τ * σ = σ * τ := IsMulCommutative.is_comm.comm τ σ
      exact AlgEquiv.congr_fun hmul y
    have hfix : τ y = y := hτ ⟨y, hy⟩
    rw [hcomm, hfix]
  have hnorm_K : Normal ℚ K := by
    refine ⟨fun x ↦ ?_⟩
    have h_split := Normal.splits (F := ℚ) (K := L) inferInstance (x : L)
    rw [IntermediateField.minpoly_eq x]
    have h_split' :
        ((minpoly ℚ (x : L)).map (algebraMap ℚ K)).map K.val.toRingHom |>.Splits := by
      rwa [Polynomial.map_map]
    refine h_split'.of_splits_map_of_injective K.val.injective fun r hr ↦ ?_
    have hr' : Polynomial.aeval r (minpoly ℚ (x : L)) = 0 := by
      rw [Polynomial.map_map] at hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact Polynomial.isRoot_of_mem_roots hr
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) hr'
    exact ⟨⟨σ x, hK_closed σ x.2⟩, rfl⟩
  have hgal_K : IsGalois ℚ K := {}
  let eK : K ≃ₐ[ℚ] NumberField.maximalRealSubfield (P.E s) := (AlgEquiv.ofInjectiveField f).symm
  exact IsGalois.of_algEquiv eK

/-- Corollary: when `2 ≤ [k : ℚ]`, `P.E s` does not embed into ANY finite abelian Galois extension
`L / ℚ` (strengthening `ERH.not_mem_cycloField_of_two_le_finrank`). -/
theorem ERH.not_embeds_abelian_E_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k) (s : ℕ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)] :
    IsEmpty (P.E s →ₐ[ℚ] L) :=
  ⟨fun f ↦ (ERH.not_embeds_abelian_maximalRealSubfield_E_of_two_le_finrank hk P s L).false
    (f.comp (IsScalarTower.toAlgHom ℚ (NumberField.maximalRealSubfield (P.E s)) (P.E s)))⟩

/-- **Non-factorization of `P.quadChar` through rational Dirichlet characters (`lead-c` 22:24 UTC):**
when `2 ≤ [k : ℚ]` (even for abelian `k / ℚ`!), `P.quadChar` vanishes at the single degree-one
prime `Ideal.span {P.δ}` above `P.d` and is nonzero at a second prime `𝔭₂ ≠ Ideal.span {P.δ}`
above `P.d`; hence `P.quadChar` cannot agree on primes with `χ ∘ Ideal.absNorm` for ANY Dirichlet
character `χ : DirichletCharacter ℂ m` (`m ≥ 1`). -/
theorem ERH.not_quadChar_eq_dirichlet_norm_of_two_le_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k) (P : New.Parameters k)
    (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∃ v : New.FinPlace k, P.quadChar v.asIdeal ≠ χ v.q := by
  let 𝔭₁ : New.FinPlace k := ⟨Ideal.span {P.δ}, P.isPrime_span_δ.1, P.isPrime_span_δ.2.1⟩
  obtain ⟨𝔭₂, h𝔭₂_ne, hd_mem₂⟩ := exists_second_finPlace_over_d_of_two_le_finrank hk P
  have hq₁ : 𝔭₁.q = P.d := rfl
  have h1 : P.quadChar 𝔭₁.asIdeal = 0 := (P.quadChar_prime_eq_zero_iff 𝔭₁).2 rfl
  have h2 : P.quadChar 𝔭₂.asIdeal ≠ 0 := mt (P.quadChar_prime_eq_zero_iff 𝔭₂).1 h𝔭₂_ne
  by_cases hχ : χ (P.d : ZMod m) = 0
  · refine ⟨𝔭₂, fun heq ↦ h2 (heq.trans ?_)⟩
    have hdvd : 𝔭₂.q ∣ P.d ^ Module.finrank ℚ k := by
      have hle : Ideal.span {(P.d : NumberField.RingOfIntegers k)} ≤ 𝔭₂.asIdeal :=
        (Ideal.span_singleton_le_iff_mem _).2 hd_mem₂
      have h := Ideal.absNorm_dvd_absNorm_of_le hle
      rw [Ideal.absNorm_span_singleton,
        show (P.d : NumberField.RingOfIntegers k) = algebraMap ℤ _ (P.d : ℤ) by simp,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow,
        Int.natAbs_natCast] at h
      exact h
    obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow P.d_prime).1 hdvd
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hf
      exact 𝔭₂.one_lt_q.ne' hf
    rw [hf, Nat.cast_pow, map_pow, hχ, zero_pow hf_ne]
  · exact ⟨𝔭₁, by rw [h1, hq₁]; exact Ne.symm hχ⟩

/-- **Dyadic detecting-point length bound over arbitrary ramified `2`-adic rings (`erh-24` Lemma 9,
algebraic core).** Let `E` be any CM field embedded in `Ω`, `O` any `2`-adic integer ring
(`PadicIntegerRing O 2`, of arbitrary ramification index), `e ν m g₂ : ℕ`, and `p : ι → Gal(Ω/E)` a
family of at most `g₂` elements detecting locally constant homomorphisms `Gal(Ω/E) → ZMod 2`
unramified outside `2`. If `m` annihilates `shaOdd 2 E O e ν`, then `p` detects `shaOdd 2 E O e ν`
and `length O (shaOdd 2 E O e ν) ≤ addVal O (m ^ g₂ : ℕ)`.

Why this holds regardless of ramification index: every `2`-adic unit `u ∈ ℤ_[2]ˣ` satisfies
`2 ∣ u - 1`, so the Tate twist `tateTwist 2 E O e` acts trivially on the `2`-torsion `(O/2^ν)[2]`;
taking `w = 2^k • z` with `k` maximal such that `w ≠ 0` gives a nonzero untwisted homomorphism into
the `𝔽₂`-vector space `(O/2^ν)[2]`, unramified outside `2`, which is detected by `p`. -/
theorem New.OddPart.length_shaOdd_two_le_of_detecting_mod_two {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] [New.PadicIntegerRing O 2]
    {e ν m g₂ : ℕ} (h_kill : ∀ z ∈ New.Selmer.shaOdd 2 E O e ν, m • z = 0)
    {ι : Type} [Fintype ι] (p : ι → Gal(New.Ω/E)) (h_card : Fintype.card ι ≤ g₂)
    (h_detect : ∀ φ : Gal(New.Ω/E) → ZMod 2,
      (∀ g g' : Gal(New.Ω/E), φ (g * g') = φ g + φ g') →
      IsLocallyConstant φ →
      (∀ g ∈ New.inertiaAbove (New.placesDividing E 2)ᶜ, φ g = 0) →
      (∀ i : ι, φ (p i) = 0) → φ = 0) :
    Module.length O (New.Selmer.shaOdd 2 E O e ν) ≤
      IsDiscreteValuationRing.addVal O (m ^ g₂ : ℕ) := by
  have : New.ThePrime 2 := ⟨⟩
  refine New.OddPart.length_shaOdd_le_addVal_pow h_kill p h_card fun z hz h_van ↦ ?_
  by_contra hz_ne
  classical
  have h_pow_zero : (2 ^ ν) • z = 0 :=
    funext₂ fun g i ↦ New.Selmer.nsmul_quot_eq_zero dvd_rfl (z g i)
  let S : Finset ℕ := (Finset.range (ν + 1)).filter fun j ↦ (2 ^ j) • z ≠ 0
  have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ ν), by simpa⟩
  let k : ℕ := S.max' ⟨0, h0S⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hk_ne : (2 ^ k) • z ≠ 0 := (Finset.mem_filter.1 hk_mem).2
  have hk_lt : k < ν := by
    have hk_le : k ≤ ν := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk_mem).1)
    refine lt_of_le_of_ne hk_le fun h_eq ↦ ?_
    rw [h_eq] at hk_ne
    exact hk_ne h_pow_zero
  let w : Gal(New.Ω/E) → Unit → New.QuotSpan ((2 : O) ^ ν) := (2 ^ k) • z
  have hw_mem : w ∈ New.Selmer.shaOdd 2 E O e ν := nsmul_mem hz (2 ^ k)
  have hw_two : 2 • w = 0 := by
    by_contra h2_ne
    have h_succ_mem : k + 1 ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_lt_succ hk_lt), ?_⟩
      rwa [pow_succ', mul_smul]
    exact Nat.not_succ_le_self k (Finset.le_max' S (k + 1) h_succ_mem)
  have hw_van : ∀ i : ι, w (p i) = 0 := fun i ↦ by simp [w, h_van i]
  obtain ⟨-, -, hw_sel⟩ := New.Selmer.mem_shaOdd.1 hw_mem
  have hw_lc : IsLocallyConstant w := hw_sel.2
  open scoped Matrix.Module in
  have hw_coc (g g' : Gal(New.Ω/E)) :
      w (g * g') = w g + New.Selmer.tateTwist 2 E O e g • w g' := by
    have h_ob : w ∈ New.obeying (New.cocycleRelations (New.Selmer.tateTwist 2 E O e))
        (New.QuotSpan ((2 : O) ^ ν)) :=
      New.mem_obeying.2 fun f hf ↦ New.mem_obeying.1 hw_sel.1 f
        (Set.mem_union_left _ (Set.mem_union_left _ hf))
    exact New.mem_obeying_cocycleRelations.1 h_ob g g'
  have hw_unr (g : Gal(New.Ω/E)) (hg : g ∈ New.inertiaAbove (New.placesDividing E 2)ᶜ) :
      w g = 0 := by
    simpa using New.mem_obeying.1 hw_sel.1 (Finsupp.single g 1)
      (Set.mem_union_left _ (Set.mem_union_right _ ⟨g, hg, rfl⟩))
  -- Every `2`-adic unit `u` satisfies `2 ∣ u - 1` in `ℤ_[2]`, so `tateTwist` acts trivially on `w`.
  open scoped Matrix.Module in
  have h_twist_triv (g g' : Gal(New.Ω/E)) :
      (New.Selmer.tateTwist 2 E O e g • w g') () = w g' () := by
    have h2w : (2 : O) • w g' () = 0 := by
      change ((2 : ℕ) : O) • w g' () = 0
      rw [Nat.cast_smul_eq_nsmul]
      exact congrFun (congrFun hw_two g') ()
    let u : ℤ_[2] := (((New.cyclotomicChar New.Ω 2 g)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
    have hu_mod : PadicInt.toZModPow 1 u = 1 := by
      have h_unit : IsUnit (PadicInt.toZModPow 1 u) :=
        (Units.isUnit _).map (PadicInt.toZModPow 1)
      obtain ⟨w_u, hw_u⟩ := h_unit
      rw [← hw_u]
      rcases w_u with ⟨v, v', hv1, -⟩
      change v = 1
      fin_cases v
      · have h0 : (0 : ZMod (2 ^ 1)) * v' = 1 := hv1
        rw [zero_mul] at h0
        exact absurd h0 zero_ne_one
      · rfl
    have h2_dvd_u : (2 : ℤ_[2]) ∣ u - 1 := by
      have h_ker : u - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 1) := by
        rw [RingHom.mem_ker, map_sub, hu_mod, map_one, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at h_ker
      exact h_ker
    have h2_dvd_pow : (2 : ℤ_[2]) ∣ u ^ e - 1 := by
      simpa using h2_dvd_u.trans (sub_dvd_pow_sub_pow u 1 e)
    obtain ⟨c, hc⟩ := h2_dvd_pow
    have h_alg : New.Selmer.cyclotomicInv 2 E O g ^ e - 1 = (2 : O) * algebraMap ℤ_[2] O c := by
      have h_eq : New.Selmer.cyclotomicInv 2 E O g = algebraMap ℤ_[2] O u := rfl
      rw [h_eq, ← map_pow, ← map_one (algebraMap ℤ_[2] O), ← map_sub, hc, map_mul, map_ofNat]
    have h_sub_zero : (New.Selmer.cyclotomicInv 2 E O g ^ e - 1) • w g' () = 0 := by
      rw [h_alg, mul_comm, mul_smul, h2w, smul_zero]
    have h_entry : (New.Selmer.tateTwist 2 E O e g • w g') () =
        New.Selmer.cyclotomicInv 2 E O g ^ e • w g' () := by
      simp [Matrix.Module.smul_apply, New.Selmer.tateTwist_apply]
    rw [h_entry]
    exact sub_eq_zero.1 (by rwa [sub_smul, one_smul] at h_sub_zero)
  -- The `2`-torsion of `O / 2^ν` is a `ZMod 2`-vector space.
  let V : AddSubgroup (New.QuotSpan ((2 : O) ^ ν)) :=
    { carrier := {x | 2 • x = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change 2 • (a + b) = 0
        rw [smul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change 2 • (-a) = 0
        rw [smul_neg, ha, neg_zero] }
  have hV_two (v : V) : 2 • v = 0 := Subtype.ext v.2
  have hZ2 (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
  let _ : Module (ZMod 2) V :=
    { smul := fun c v ↦ c.val • v
      one_smul := fun v ↦ by show (1 : ZMod 2).val • v = v; rw [ZMod.val_one, one_smul]
      mul_smul := fun a b v ↦ by
        show (a * b).val • v = a.val • (b.val • v)
        rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;> simp [ZMod.val_one]
      smul_zero := fun a ↦ smul_zero a.val
      smul_add := fun a x y ↦ smul_add a.val x y
      add_smul := fun a b v ↦ by
        show (a + b).val • v = a.val • v + b.val • v
        rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
        · simp
        · simp
        · simp
        · rw [show (1 + 1 : ZMod 2).val = 0 from rfl, zero_smul, ZMod.val_one, one_smul,
            ← two_nsmul]
          exact (hV_two v).symm
      zero_smul := fun v ↦ zero_smul ℕ v }
  have hw_mem_V (g : Gal(New.Ω/E)) : w g () ∈ V := congrFun (congrFun hw_two g) ()
  have ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(New.Ω/E), (⟨w g₀ (), hw_mem_V g₀⟩ : V) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hk_ne (funext₂ fun g u ↦ by
      cases u
      exact congrArg Subtype.val (h_all g))
  let b := Module.Free.chooseBasis (ZMod 2) V
  have h_repr_ne : b.repr ⟨w g₀ (), hw_mem_V g₀⟩ ≠ 0 :=
    fun h0 ↦ hg₀ (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨j, hj⟩ : ∃ j, b.repr ⟨w g₀ (), hw_mem_V g₀⟩ j ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact h_repr_ne (Finsupp.ext h_all)
  let f : V →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply j).comp b.repr.toLinearMap
  let φ : Gal(New.Ω/E) → ZMod 2 := fun g ↦ f ⟨w g (), hw_mem_V g⟩
  have hφ_mul (g g' : Gal(New.Ω/E)) : φ (g * g') = φ g + φ g' := by
    have h_add : (⟨w (g * g') (), hw_mem_V (g * g')⟩ : V) =
        ⟨w g (), hw_mem_V g⟩ + ⟨w g' (), hw_mem_V g'⟩ := by
      ext
      have h_at := congrFun (hw_coc g g') ()
      simpa [h_twist_triv g g'] using h_at
    change f ⟨w (g * g') (), hw_mem_V (g * g')⟩ = f ⟨w g (), hw_mem_V g⟩ + f ⟨w g' (), hw_mem_V g'⟩
    rw [h_add, map_add]
  have hφ_lc : IsLocallyConstant φ := by
    let ψ : (Unit → New.QuotSpan ((2 : O) ^ ν)) → ZMod 2 :=
      fun v ↦ if h : 2 • v () = 0 then f ⟨v (), h⟩ else 0
    have h_eq : φ = ψ ∘ w := by
      funext g
      dsimp only [Function.comp_apply, ψ]
      split_ifs with h
      · rfl
      · exact absurd (hw_mem_V g) h
    rw [h_eq]
    exact IsLocallyConstant.comp hw_lc ψ
  have hφ_unr : ∀ g ∈ New.inertiaAbove (New.placesDividing E 2)ᶜ, φ g = 0 := fun g hg ↦ by
    change f ⟨w g (), hw_mem_V g⟩ = 0
    have h0 : (⟨w g (), hw_mem_V g⟩ : V) = 0 := Subtype.ext (congrFun (hw_unr g hg) ())
    rw [h0, map_zero]
  have hφ_van : ∀ i : ι, φ (p i) = 0 := fun i ↦ by
    change f ⟨w (p i) (), hw_mem_V (p i)⟩ = 0
    have h0 : (⟨w (p i) (), hw_mem_V (p i)⟩ : V) = 0 := Subtype.ext (congrFun (hw_van i) ())
    rw [h0, map_zero]
  have hφ_zero : φ = 0 := h_detect φ hφ_mul hφ_lc hφ_unr hφ_van
  exact hj (congrFun hφ_zero g₀)

/-- **Polynomial-in-degree-and-log-discriminant odd-class bounds imply `ERH.Target2_oddClasses k`**
for every totally real number field `k`. Bridges Team E's `OddClassContractFinal` (`521 · s^7`) and
`erh-24`'s `69 · s^6` directly into `ERH.Target2_oddClasses k` via
`New.Parameters.diffBound_mem_differentIdeal` and `New.Parameters.numInfPlaces_E`. -/
theorem ERH.target2_oddClasses_of_polyBound (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {A B : ℕ}
    (h_poly : ∀ (P : New.Parameters k) (s t' : ℕ),
      ∃ X : ℕ, X ≠ 0 ∧
        Real.log X ≤ (A : ℝ) *
          ((Module.finrank ℚ (P.E s) : ℝ) + t' +
            Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B ∧
        ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
          ∀ e < t', ∀ ν : ℕ,
            Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
              IsDiscreteValuationRing.addVal O X) :
    ERH.Target2_oddClasses k := by
  let nk : ℕ := Module.finrank ℚ k
  let dk : ℕ := (NumberField.discr k).natAbs
  let K : ℕ := 2 * nk * (dk + 1) + 2 * nk + 3
  refine ⟨A + K * B + 2 * B + 1, fun P s t' ↦ ?_⟩
  obtain ⟨X, hX_ne, hX_log, hX_odd⟩ := h_poly P s t'
  refine ⟨X, hX_ne, ?_, hX_odd⟩
  set y : ℕ := P.q₁ s * P.d + t' + 3
  have hy_ge2 : 2 ≤ y := by omega
  have h_deg : Module.finrank ℚ (P.E s) ≤ 2 * nk * P.q₁ s := by
    have h_inf := P.numInfPlaces_E s
    have h_fr : Module.finrank ℚ (P.E s) = 2 * New.Core.numInfPlaces (P.E s) :=
      New.finrank_eq_two_mul_card_infinitePlace (P.E s)
    have h_ab : Module.finrank (New.abelianSubfield k) k ≤ nk := by
      have h_mul := Module.finrank_mul_finrank ℚ (New.abelianSubfield k) k
      have h_pos : 0 < Module.finrank ℚ (New.abelianSubfield k) := Module.finrank_pos
      nlinarith
    have h_tot : P.q₀.totient ≤ P.q₀ := Nat.totient_le P.q₀
    rw [h_fr, h_inf]
    calc 2 * (Module.finrank (New.abelianSubfield k) k * (New.towerDeg s * P.q₀.totient))
        ≤ 2 * (nk * (New.towerDeg s * P.q₀)) := by gcongr
      _ = 2 * nk * P.q₁ s := by rw [New.Parameters.q₁]; ring
  have h_discr_dvd : (NumberField.discr (P.E s)).natAbs ∣
      (P.diffBound s) ^ Module.finrank ℚ (P.E s) := by
    rw [← NumberField.absNorm_differentIdeal (P.E s) (NumberField.RingOfIntegers (P.E s)),
      ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (P.diffBound_mem_differentIdeal (s := s))))
  have h_discr_le : ((NumberField.discr (P.E s)).natAbs : ℝ) ≤
      (P.diffBound s : ℝ) ^ Module.finrank ℚ (P.E s) := by
    have h_pos : 0 < (P.diffBound s) ^ Module.finrank ℚ (P.E s) :=
      pow_pos (NeZero.pos _) _
    exact_mod_cast Nat.le_of_dvd h_pos h_discr_dvd
  have h_log_discr : Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) ≤
      (2 * nk * (dk + 1) : ℝ) * (y : ℝ) ^ 2 := by
    have h_diff_pos : (0 : ℝ) < P.diffBound s := mod_cast NeZero.pos (P.diffBound s)
    have h_log_diff : Real.log (P.diffBound s : ℝ) ≤ (P.diffBound s : ℝ) :=
      (Real.log_le_iff_le_exp h_diff_pos).2 ((Real.add_one_le_exp _).trans' (by linarith))
    have h_diff_le : (P.diffBound s : ℝ) ≤ (dk : ℝ) * (y : ℝ) := by
      have h_qd : P.q₁ s * P.d ≤ y := by omega
      have h_eq : (P.diffBound s : ℝ) = (dk : ℝ) * (P.q₁ s * P.d : ℕ) := by
        simp [New.Parameters.diffBound, dk]
      rw [h_eq]
      gcongr
    have h_deg_le : (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) := by
      have hq₁_le : P.q₁ s ≤ y := by
        have hd1 : 1 ≤ P.d := P.d_prime.one_lt.le
        have h1 : P.q₁ s ≤ P.q₁ s * P.d := Nat.le_mul_of_pos_right _ hd1
        omega
      exact_mod_cast h_deg.trans (Nat.mul_le_mul_left (2 * nk) hq₁_le)
    have h_discr_pos : (0 : ℝ) < (NumberField.discr (P.E s)).natAbs :=
      mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))
    have h_log_diff_nonneg : 0 ≤ Real.log (P.diffBound s : ℝ) :=
      Real.log_nonneg (mod_cast NeZero.one_le)
    calc Real.log ((NumberField.discr (P.E s)).natAbs : ℕ)
        ≤ Real.log ((P.diffBound s : ℝ) ^ Module.finrank ℚ (P.E s)) :=
          Real.log_le_log h_discr_pos h_discr_le
      _ = (Module.finrank ℚ (P.E s) : ℝ) * Real.log (P.diffBound s : ℝ) := Real.log_pow _ _
      _ ≤ ((2 * nk : ℝ) * (y : ℝ)) * ((dk : ℝ) * (y : ℝ)) := by
          gcongr
          exact h_log_diff.trans h_diff_le
      _ ≤ (2 * nk * (dk + 1) : ℝ) * (y : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by positivity
          nlinarith
  have h_base : (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 ≤ (K : ℝ) * (y : ℝ) ^ 2 := by
    have h_deg_le : (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by
      have hq₁_le : P.q₁ s ≤ y := by
        have h1 : P.q₁ s ≤ P.q₁ s * P.d := Nat.le_mul_of_pos_right _ P.d_prime.pos
        omega
      have hy_sq : (y : ℝ) ≤ (y : ℝ) ^ 2 := by
        have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
        nlinarith
      calc (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) := by
            exact_mod_cast h_deg.trans (Nat.mul_le_mul_left (2 * nk) hq₁_le)
        _ ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by gcongr
    have ht_le : (t' : ℝ) + 2 ≤ 3 * (y : ℝ) ^ 2 := by
      have ht_y : (t' : ℝ) ≤ y := by exact_mod_cast (by omega : t' ≤ y)
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
      nlinarith
    have hK_eq : (K : ℝ) = 2 * nk * (dk + 1) + 2 * nk + 3 := by
      dsimp only [K]; push_cast; ring
    rw [hK_eq]
    linarith
  have h_nat_pow (n : ℕ) : (n : ℝ) ≤ (y : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n ≤ (y : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (mod_cast hy_ge2) n
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := mod_cast Nat.lt_two_pow_self.le
    exact hn.trans h2
  have h_discr_nonneg : 0 ≤ Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) :=
    Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s)))
  have h_sum_nonneg : 0 ≤ (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 := by positivity
  calc Real.log X
      ≤ (A : ℝ) * ((Module.finrank ℚ (P.E s) : ℝ) + t' +
          Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B := hX_log
    _ ≤ (A : ℝ) * ((K : ℝ) * (y : ℝ) ^ 2) ^ B := by gcongr
    _ = (A : ℝ) * (K : ℝ) ^ B * (y : ℝ) ^ (2 * B) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ (y : ℝ) ^ A * ((y : ℝ) ^ K) ^ B * (y : ℝ) ^ (2 * B) := by
        gcongr
        · exact h_nat_pow A
        · exact h_nat_pow K
    _ = (y : ℝ) ^ (A + K * B + 2 * B) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ (y : ℝ) ^ (A + K * B + 2 * B + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) (Nat.le_succ _)

/-- **Unconditional mod-2 detecting set for any totally complex number field `E` (zero `E(i)`
extension).** Using class field theory directly on `E` (`New.OddPart.exists_detecting_points_hom`
at `m = 2`) with `New.classNumber_le` and `New.index_idelesPowAt_ne_zero_and_le`, there is a finite
family `p : ι → Gal(Ω/E)` of size at most `6 * ([E:ℚ] + log |disc E| + 2) ^ 2` that detects every
locally constant homomorphism `Gal(Ω/E) → ZMod 2` unramified outside `2`. -/
theorem New.OddPart.exists_detecting_points_mod_two (E : Type) [Field E] [NumberField E]
    [NumberField.IsTotallyComplex E] [Algebra E New.Ω] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Gal(New.Ω / E)),
      (Fintype.card ι : ℝ) ≤ 6 *
        ((Module.finrank ℚ E : ℝ) + Real.log ((NumberField.discr E).natAbs : ℕ) + 2) ^ 2 ∧
      ∀ φ : Gal(New.Ω / E) → ZMod 2,
        (∀ g g' : Gal(New.Ω / E), φ (g * g') = φ g + φ g') →
        IsLocallyConstant φ →
        (∀ g ∈ New.inertiaAbove (New.placesDividing E 2)ᶜ, φ g = 0) →
        (∀ i : ι, φ (p i) = 0) → φ = 0 := by
  have : New.ThePrime 2 := ⟨⟩
  obtain ⟨h_fin, h_idx_le⟩ := New.index_idelesPowAt_ne_zero_and_le 2 (New.placesDividing E 2)
  obtain ⟨ι, _, p, n, hn2, h_dvd, h_det⟩ :=
    New.OddPart.exists_detecting_points_hom (K := E) (Γ := Gal(New.Ω / E))
      (New.placesDividing E 2) 2 (.inl inferInstance) h_fin
  refine ⟨ι, inferInstance, p, ?_, fun φ h_mul h_lc h_unr h_van ↦ ?_⟩
  · set dE : ℕ := Module.finrank ℚ E
    set S : ℝ := (dE : ℝ) + Real.log ((NumberField.discr E).natAbs : ℕ) + 2
    have hD_ge1 : (1 : ℝ) ≤ (NumberField.discr E).natAbs :=
      mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
    have h_logD_nn : 0 ≤ Real.log ((NumberField.discr E).natAbs : ℕ) := Real.log_nonneg hD_ge1
    have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) dE]
    have h_prod_le : 2 ^ Fintype.card ι ≤
        (2 ^ dE * (NumberField.discr E).natAbs) ^ (dE + 1) * 2 ^ (3 * dE) := by
      have h_ncard : (New.placesDividing E 2).ncard ≤ dE :=
        New.ncard_placesDividing_le_finrank E 2
      have h_idx_3 : (New.idelesPowAt (New.placesDividing E 2) 2).index ≤ 2 ^ (3 * dE) :=
        h_idx_le.trans (Nat.pow_le_pow_right two_pos (by omega))
      calc 2 ^ Fintype.card ι ≤ ∏ i : ι, n i :=
            Finset.pow_card_le_prod Finset.univ n 2 fun i _ ↦ hn2 i
        _ ≤ NumberField.classNumber E * (New.idelesPowAt (New.placesDividing E 2) 2).index :=
            Nat.le_of_dvd (mul_pos (NumberField.classNumber_pos E) (Nat.pos_of_ne_zero h_fin)) h_dvd
        _ ≤ (2 ^ dE * (NumberField.discr E).natAbs) ^ (dE + 1) * 2 ^ (3 * dE) :=
            Nat.mul_le_mul (New.classNumber_le E) h_idx_3
    have h_log_le : (Fintype.card ι : ℝ) * Real.log 2 ≤
        ((dE + 1 : ℕ) : ℝ) * ((dE : ℝ) * Real.log 2 +
          Real.log ((NumberField.discr E).natAbs : ℕ)) + (3 * dE : ℝ) * Real.log 2 := by
      have h_real : ((2 : ℝ) ^ Fintype.card ι) ≤
          ((2 : ℝ) ^ dE * ((NumberField.discr E).natAbs : ℝ)) ^ (dE + 1) * (2 : ℝ) ^ (3 * dE) := by
        exact_mod_cast h_prod_le
      have h_l := Real.log_le_log (by positivity) h_real
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow] at h_l
      push_cast at h_l ⊢
      linarith
    have h_log2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_log2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_rhs : ((dE + 1 : ℕ) : ℝ) * ((dE : ℝ) * Real.log 2 +
          Real.log ((NumberField.discr E).natAbs : ℕ)) + (3 * dE : ℝ) * Real.log 2 ≤ 3 * S ^ 2 := by
      have hdE1 : ((dE + 1 : ℕ) : ℝ) ≤ S := by dsimp only [S]; push_cast; linarith
      have h_in : (dE : ℝ) * Real.log 2 + Real.log ((NumberField.discr E).natAbs : ℕ) ≤ S := by
        have : (dE : ℝ) * Real.log 2 ≤ dE := by nlinarith [Nat.cast_nonneg (α := ℝ) dE]
        dsimp only [S]; linarith
      have h_in_nn : 0 ≤ (dE : ℝ) * Real.log 2 + Real.log ((NumberField.discr E).natAbs : ℕ) := by
        positivity
      have h3d : (3 * dE : ℝ) * Real.log 2 ≤ 2 * S ^ 2 := by
        have hdS : (dE : ℝ) ≤ S := by dsimp only [S]; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) dE]
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · refine (h_det (x := φ) ⟨h_lc, h_mul, fun g ↦ ?_, fun v hv g hg ↦ ?_⟩).2 h_van
    · have hZ2 (a : ZMod 2) : 2 • a = 0 := by fin_cases a <;> decide
      exact hZ2 (φ g)
    · exact h_unr g ⟨v, hv, New.placeOver v, v.isPlaceOver_placeOver, hg⟩

/-- **From the cyclotomic kernel to the whole cocycle (Step 1 of `target2-complete-erh-27.md`).**
Let `E` be any CM field embedded in `Ω`, `ℓ` any prime, `O` any `ℓ`-adic integer ring, and `e ≠ 0`.
If an integer `m` kills the values of an odd cocycle `z ∈ shaOdd ℓ E O e ν` on the kernel of the
`ℓ`-adic cyclotomic character (`cyclotomicChar Ω ℓ x = 1`), then `(2 * m) • z = 0` on all of
`Gal(Ω/E)`. (Because `g` and `conjGal g` have the same cyclotomic image, `g⁻¹ * conjGal g` lies in
the kernel, so `a := m • z` satisfies both `a (conjGal g) = a g` and `a (conjGal g) = -a g`.) -/
theorem New.OddPart.two_mul_nsmul_eq_zero_of_forall_cyclotomicChar_eq_one {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω]
    {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] {e ν m : ℕ} (he : e ≠ 0)
    {z : Gal(New.Ω / E) → Unit → New.QuotSpan ((ℓ : O) ^ ν)}
    (hz : z ∈ New.Selmer.shaOdd ℓ E O e ν)
    (h_ker : ∀ x : Gal(New.Ω / E), New.cyclotomicChar New.Ω ℓ x = 1 → m • z x = 0) :
    (2 * m) • z = 0 := by
  let a : Gal(New.Ω / E) → Unit → New.QuotSpan ((ℓ : O) ^ ν) := m • z
  have ha_mem : a ∈ New.Selmer.shaOdd ℓ E O e ν := nsmul_mem hz m
  obtain ⟨-, ha_odd, ha_sel⟩ := New.Selmer.mem_shaOdd.1 ha_mem
  open scoped Matrix.Module in
  have ha_coc (g g' : Gal(New.Ω / E)) :
      a (g * g') = a g + New.Selmer.tateTwist ℓ E O e g • a g' := by
    have h_ob : a ∈ New.obeying (New.cocycleRelations (New.Selmer.tateTwist ℓ E O e))
        (New.QuotSpan ((ℓ : O) ^ ν)) :=
      New.mem_obeying.2 fun f hf ↦ New.mem_obeying.1 ha_sel.1 f
        (Set.mem_union_left _ (Set.mem_union_left _ hf))
    exact New.mem_obeying_cocycleRelations.1 h_ob g g'
  have ha_ker (x : Gal(New.Ω / E)) (hx : New.cyclotomicChar New.Ω ℓ x = 1) : a x = 0 := h_ker x hx
  have h_cyc_conj (g : Gal(New.Ω / E)) :
      New.cyclotomicChar New.Ω ℓ (New.conjGal g) = New.cyclotomicChar New.Ω ℓ g := by
    change New.cyclotomicChar New.Ω ℓ (New.cmConj * (g.restrictScalars ℚ) * New.cmConj) =
      New.cyclotomicChar New.Ω ℓ (g.restrictScalars ℚ)
    rw [map_mul, map_mul, mul_comm (New.cyclotomicChar New.Ω ℓ New.cmConj), mul_assoc,
      ← map_mul, New.isComplexConj_cmConj.mul_self, map_one, mul_one]
  rw [mul_smul]
  funext g
  have h_in_ker : New.cyclotomicChar New.Ω ℓ (g⁻¹ * New.conjGal g) = 1 := by
    rw [map_mul, map_inv, h_cyc_conj, inv_mul_cancel]
  have h_eq : a (New.conjGal g) = a g := by
    have h_mul := ha_coc g (g⁻¹ * New.conjGal g)
    rw [mul_inv_cancel_left, ha_ker _ h_in_ker, smul_zero, add_zero] at h_mul
    exact h_mul
  have h_neg : a (New.conjGal g) = -a g := ha_odd he g
  change 2 • a g = 0
  calc 2 • a g = a g + a g := two_nsmul (a g)
    _ = a (New.conjGal g) + a g := by rw [h_eq]
    _ = -a g + a g := by rw [h_neg]
    _ = 0 := neg_add_cancel (a g)

/-- The Galois group `Gal(Ω / E(μ_{ℓ^b}))` of the `b`-th cyclotomic layer over `E`: elements of
`Gal(Ω/E)` whose `ℓ`-adic cyclotomic character is `≡ 1 (mod ℓ^b)`. -/
noncomputable def New.OddPart.layerKer (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E]
    [Algebra E New.Ω] (b : ℕ) : Subgroup Gal(New.Ω / E) :=
  (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).ker

/-- The `O`-module of twisted odd characters on the finite cyclotomic layer `H_b = E(μ_{ℓ^b})`:
locally constant homomorphisms `φ : layerKer ℓ E b → (O / ℓ^ν)` that are additive, twisted-
equivariant under `Gal(Ω/E)` (`φ (g x g⁻¹) = cyc(g)⁻ᵉ • φ x`), odd (`φ (conjGal x) = -φ x`),
unramified outside `ℓ`, and vanish on all decomposition groups above `ℓ` inside the layer.
(By class field theory for `H_b`, this is `Hom_{Gal(H_b/E⁺)}(Cl(𝓞_{H_b}[1/ℓ]), (O/ℓ^ν)(κ⁻ᵉ ε^{e+1}))`,
the exact finite-layer module to which Brumer–Stark `(BS₂)` and Strong Brumer–Stark `(SBS_odd)`
apply.) -/
def New.OddPart.layerTwistedHoms (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E New.Ω] (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ]
    (e ν b : ℕ) :
    Submodule O (New.OddPart.layerKer ℓ E b → Unit → New.QuotSpan ((ℓ : O) ^ ν)) where
  carrier := {φ | IsLocallyConstant φ ∧
    (∀ x y, φ (x * y) = φ x + φ y) ∧
    (∀ (g : Gal(New.Ω / E)) (x y : New.OddPart.layerKer ℓ E b),
      (y : Gal(New.Ω / E)) = g * x * g⁻¹ → φ y = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • φ x) ∧
    (∀ x y : New.OddPart.layerKer ℓ E b,
      (y : Gal(New.Ω / E)) = New.conjGal (x : Gal(New.Ω / E)) → φ y = -φ x) ∧
    (∀ x : New.OddPart.layerKer ℓ E b,
      (x : Gal(New.Ω / E)) ∈ New.inertiaAbove (New.placesDividing E ℓ)ᶜ → φ x = 0) ∧
    ∀ (A : New.ClosurePlace), A.valuation ℓ < 1 → ∀ x : New.OddPart.layerKer ℓ E b,
      (x : Gal(New.Ω / E)) ∈ New.decompGroup Gal(New.Ω / E) A → φ x = 0}
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hψ
    refine ⟨h1.add k1, fun x y ↦ ?_, fun g x y h ↦ ?_, fun x y h ↦ ?_, fun x hx ↦ ?_,
      fun A hA x hx ↦ ?_⟩
    · simp only [Pi.add_apply, h2 x y, k2 x y]; abel
    · simp only [Pi.add_apply, h3 g x y h, k3 g x y h, smul_add]
    · simp only [Pi.add_apply, h4 x y h, k4 x y h, neg_add]
    · simp only [Pi.add_apply, h5 x hx, k5 x hx, add_zero]
    · simp only [Pi.add_apply, h6 A hA x hx, k6 A hA x hx, add_zero]
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp, by simp, by simp, by simp⟩
  smul_mem' c φ hφ := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
    refine ⟨h1.comp fun b ↦ c • b, fun x y ↦ ?_, fun g x y h ↦ ?_, fun x y h ↦ ?_, fun x hx ↦ ?_,
      fun A hA x hx ↦ ?_⟩
    · simp only [Pi.smul_apply, h2 x y, smul_add]
    · funext u
      change c • φ y u = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • (c • φ x u)
      rw [h3 g x y h, Pi.smul_apply, smul_comm]
    · simp only [Pi.smul_apply, h4 x y h, smul_neg]
    · simp only [Pi.smul_apply, h5 x hx, smul_zero]
    · simp only [Pi.smul_apply, h6 A hA x hx, smul_zero]

/-- **Finite-layer descent for an odd cocycle (Step 2 of `target2-complete-erh-27.md`, zero
`Lib.Tate` dependencies).** Let `E` be any CM field, `ℓ` any prime, `O` any `ℓ`-adic integer ring,
`e ≠ 0`, and `z ∈ shaOdd ℓ E O e ν`. By compactness of `Gal(Ω/E)` and finiteness of
`placesDividing E ℓ`, there exists `b₀ ≥ ν` such that for every layer `b ≥ b₀`, the restriction of
`z` to `layerKer ℓ E b = Gal(Ω / E(μ_{ℓ^b}))` belongs to `layerTwistedHoms ℓ E O e ν b`. -/
theorem New.OddPart.exists_layer_restrict_mem_layerTwistedHoms {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω]
    {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] {e ν : ℕ} (he : e ≠ 0)
    {z : Gal(New.Ω / E) → Unit → New.QuotSpan ((ℓ : O) ^ ν)}
    (hz : z ∈ New.Selmer.shaOdd ℓ E O e ν) :
    ∃ b₀ : ℕ, ν ≤ b₀ ∧ ∀ b ≥ b₀,
      (fun x : New.OddPart.layerKer ℓ E b ↦ z x) ∈ New.OddPart.layerTwistedHoms ℓ E O e ν b := by
  classical
  have hℓ_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  obtain ⟨hz_loc, hz_odd, hz_sel⟩ := New.Selmer.mem_shaOdd.1 hz
  open scoped Matrix.Module in
  have hz_coc (g g' : Gal(New.Ω / E)) :
      z (g * g') = z g + New.Selmer.tateTwist ℓ E O e g • z g' := by
    have h_ob : z ∈ New.obeying (New.cocycleRelations (New.Selmer.tateTwist ℓ E O e))
        (New.QuotSpan ((ℓ : O) ^ ν)) :=
      New.mem_obeying.2 fun f hf ↦ New.mem_obeying.1 hz_sel.1 f
        (Set.mem_union_left _ (Set.mem_union_left _ hf))
    exact New.mem_obeying_cocycleRelations.1 h_ob g g'
  open scoped Matrix.Module in
  have h_twist_smul (g : Gal(New.Ω / E)) (v : Unit → New.QuotSpan ((ℓ : O) ^ ν)) :
      New.Selmer.tateTwist ℓ E O e g • v = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • v := by
    funext u; cases u; simp [Matrix.Module.smul_apply, New.Selmer.tateTwist_apply]
  have hz_one : z 1 = 0 := by
    have h := hz_coc 1 1
    rw [mul_one, h_twist_smul, map_one, one_pow, one_smul] at h
    exact left_eq_add.1 h
  -- Membership in `layerKer ℓ E b` means `ℓ ^ b ∣ cyc(x) - 1` in `ℤ_[ℓ]`.
  have h_mem_layer_iff (b : ℕ) (x : Gal(New.Ω / E)) :
      x ∈ New.OddPart.layerKer ℓ E b ↔
        (ℓ : ℤ_[ℓ]) ^ b ∣ ((New.cyclotomicChar New.Ω ℓ x : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ_prime.ne_zero⟩
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x = 1 ↔ _
    have h_mod : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x =
        Units.map (PadicInt.toZModPow (p := ℓ) b).toMonoidHom (New.cyclotomicChar New.Ω ℓ x) := by
      rw [New.cyclotomicCharMod_prime_pow_eq]
      rfl
    rw [h_mod, Units.ext_iff, Units.val_one, Units.coe_map]
    change PadicInt.toZModPow b ((New.cyclotomicChar New.Ω ℓ x : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 ↔ _
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := ℓ) b), ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have h_layer_anti {b b' : ℕ} (hbb' : b ≤ b') {x : Gal(New.Ω / E)}
      (hx : x ∈ New.OddPart.layerKer ℓ E b') : x ∈ New.OddPart.layerKer ℓ E b :=
    (h_mem_layer_iff b x).2 ((pow_dvd_pow (ℓ : ℤ_[ℓ]) hbb').trans ((h_mem_layer_iff b' x).1 hx))
  have h_layer_closed (b : ℕ) : IsClosed (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)) := by
    have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ_prime.ne_zero⟩
    have h_open : IsOpen (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)) :=
      (New.isOpen_ker_cyclotomicCharMod : Fact (IsOpen (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)))).1
    exact Subgroup.isClosed_of_isOpen (New.OddPart.layerKer ℓ E b) h_open
  have h_layer_conj (b : ℕ) (g : Gal(New.Ω / E)) {x : Gal(New.Ω / E)}
      (hx : x ∈ New.OddPart.layerKer ℓ E b) : g * x * g⁻¹ ∈ New.OddPart.layerKer ℓ E b := by
    rw [h_mem_layer_iff] at hx ⊢
    have h_eq : New.cyclotomicChar New.Ω ℓ (g * x * g⁻¹) = New.cyclotomicChar New.Ω ℓ x := by
      rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    rwa [h_eq]
  -- On `layerKer ℓ E b` for `b ≥ ν`, `cyclotomicInv ^ e` acts trivially on `O / ℓ^ν`.
  have h_layer_triv {b : ℕ} (hνb : ν ≤ b) {x : Gal(New.Ω / E)}
      (hx : x ∈ New.OddPart.layerKer ℓ E b) (v : Unit → New.QuotSpan ((ℓ : O) ^ ν)) :
      (New.Selmer.cyclotomicInv ℓ E O x ^ e) • v = v := by
    set u : ℤ_[ℓ]ˣ := New.cyclotomicChar New.Ω ℓ x
    have h_dvd_u : (ℓ : ℤ_[ℓ]) ^ ν ∣ (u : ℤ_[ℓ]) - 1 :=
      (pow_dvd_pow (ℓ : ℤ_[ℓ]) hνb).trans ((h_mem_layer_iff b x).1 hx)
    have h_dvd_inv : (ℓ : ℤ_[ℓ]) ^ ν ∣ ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
      obtain ⟨c, hc⟩ := h_dvd_u
      refine ⟨-((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * c, ?_⟩
      have h_mul : ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (u : ℤ_[ℓ]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
          = -((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((u : ℤ_[ℓ]) - 1) := by linear_combination h_mul
        _ = (ℓ : ℤ_[ℓ]) ^ ν * (-((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * c) := by rw [hc]; ring
    obtain ⟨c, hc⟩ : (ℓ : ℤ_[ℓ]) ^ ν ∣ ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ e - 1 := by
      simpa using h_dvd_inv.trans (sub_dvd_pow_sub_pow ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) 1 e)
    have h_eq : New.Selmer.cyclotomicInv ℓ E O x ^ e =
        1 + (ℓ : O) ^ ν * algebraMap ℤ_[ℓ] O c := by
      have h_coe : New.Selmer.cyclotomicInv ℓ E O x = algebraMap ℤ_[ℓ] O ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) :=
        rfl
      rw [h_coe, ← map_pow, eq_add_of_sub_eq' hc, map_add, map_one, map_mul, map_pow, map_natCast]
    rw [h_eq, add_smul, one_smul, add_eq_left]
    funext i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v i)
    change ((ℓ : O) ^ ν * algebraMap ℤ_[ℓ] O c) • v i = 0
    rw [← hr, ← Ideal.Quotient.mk_eq_mk, Algebra.smul_def]
    change Ideal.Quotient.mk _ (((ℓ : O) ^ ν * algebraMap ℤ_[ℓ] O c) * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h_layer_conj_z {b : ℕ} (hνb : ν ≤ b) (g : Gal(New.Ω / E)) {x : Gal(New.Ω / E)}
      (hx : x ∈ New.OddPart.layerKer ℓ E b) :
      z (g * x * g⁻¹) = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z x := by
    rw [hz_coc (g * x) g⁻¹, hz_coc g x, h_twist_smul, h_twist_smul, map_mul, mul_pow, mul_smul,
      h_layer_triv hνb hx]
    have h_inv : z g + (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z g⁻¹ = 0 := by
      have h := hz_coc g g⁻¹
      rw [mul_inv_cancel, hz_one, h_twist_smul] at h
      exact h.symm
    calc z g + (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z x +
          (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z g⁻¹
        = (z g + (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z g⁻¹) +
            (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z x := by abel
      _ = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z x := by rw [h_inv, zero_add]
  -- Compactness at one place `A` above `ℓ`: `z` vanishes on `decompGroup A ∩ layerKer ℓ E b`.
  have h_one_place (A : New.ClosurePlace) (hA : A.valuation ℓ < 1) :
      ∃ b : ℕ, ∀ x ∈ New.decompGroup Gal(New.Ω / E) A, x ∈ New.OddPart.layerKer ℓ E b → z x = 0 := by
    let t : ℕ → Set Gal(New.Ω / E) := fun b ↦
      ((New.decompGroup Gal(New.Ω / E) A : Set Gal(New.Ω / E)) ∩
        (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E))) ∩ (z ⁻¹' {0})ᶜ
    have h_closed : ∀ b, IsClosed (t b) := fun b ↦
      ((New.isClosed_decompGroup (Γ := Gal(New.Ω / E)) (A := A)).inter (h_layer_closed b)).inter
        (hz_sel.2.isOpen_fiber 0).isClosed_compl
    have h_anti : Antitone t := fun b b' hbb' x hx ↦ ⟨⟨hx.1.1, h_layer_anti hbb' hx.1.2⟩, hx.2⟩
    have h_empty : Disjoint (Set.univ : Set Gal(New.Ω / E)) (⋂ b, t b) := by
      rw [Set.disjoint_left]
      intro x _ hx
      rw [Set.mem_iInter] at hx
      have h_cyc : New.cyclotomicChar New.Ω ℓ x = 1 := by
        have h0 : ((New.cyclotomicChar New.Ω ℓ x : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 = 0 := by
          refine PadicInt.ext_of_toZModPow.1 fun b ↦ ?_
          rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          exact (h_mem_layer_iff b x).1 (hx b).1.2
        exact Units.ext (sub_eq_zero.1 h0)
      refine (hx 0).2 (hz_loc x ⟨A, hA, ?_⟩)
      simp only [he, ↓reduceIte]
      exact ⟨(hx 0).1.1, h_cyc⟩
    obtain ⟨b, hb⟩ := isCompact_univ.elim_directed_family_closed t h_closed h_empty h_anti.directed_ge
    refine ⟨b, fun x hxD hxb ↦ ?_⟩
    by_contra h_ne
    exact Set.disjoint_left.1 hb (Set.mem_univ x) ⟨⟨hxD, hxb⟩, h_ne⟩
  -- Uniformize over the finitely many places `v ∈ placesDividing E ℓ` via Galois conjugation.
  let S_places : Finset (New.FinPlace E) := (New.placesDividing E ℓ).toFinite.toFinset
  have h_over (v : New.FinPlace E) (hv : v ∈ S_places) :
      ∃ b : ℕ, ∀ (A : New.ClosurePlace), New.IsPlaceOver A v →
        ∀ x ∈ New.decompGroup Gal(New.Ω / E) A, x ∈ New.OddPart.layerKer ℓ E (max ν b) → z x = 0 := by
    have hv_div : v ∈ New.placesDividing E ℓ := (New.placesDividing E ℓ).toFinite.mem_toFinset.1 hv
    have hA₀ : (New.placeOver v).valuation ℓ < 1 :=
      v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 hv_div
    obtain ⟨b, hb⟩ := h_one_place (New.placeOver v) hA₀
    refine ⟨b, fun A hA x hxD hxb ↦ ?_⟩
    obtain ⟨g, hg⟩ := hA.exists_smul Gal(New.Ω / E) v.isPlaceOver_placeOver
    have h_conj_D : g * x * g⁻¹ ∈ New.decompGroup Gal(New.Ω / E) (New.placeOver v) := by
      rw [← hg]
      exact New.conj_mem_decompGroup_smul hxD
    have h_zero : z (g * x * g⁻¹) = 0 :=
      hb _ h_conj_D (h_layer_anti (le_max_right ν b) (h_layer_conj (max ν b) g hxb))
    have h_x : x = g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ := by group
    rw [h_x, h_layer_conj_z (le_max_left ν b) g⁻¹ (h_layer_conj (max ν b) g hxb), h_zero, smul_zero]
  choose bv hbv using h_over
  let b₀ : ℕ := max ν (S_places.attach.sup fun v ↦ bv v.1 v.2)
  refine ⟨b₀, le_max_left _ _, fun b hb ↦ ?_⟩
  have hνb : ν ≤ b := (le_max_left _ _).trans hb
  refine ⟨hz_sel.2.comp_continuous continuous_subtype_val, fun x y ↦ ?_, fun g x y hy ↦ ?_,
    fun x y hy ↦ ?_, fun x hx ↦ ?_, fun A hA x hxD ↦ ?_⟩
  · change z ((x : Gal(New.Ω / E)) * y) = z x + z y
    rw [hz_coc, h_twist_smul, h_layer_triv hνb x.2]
  · change z (y : Gal(New.Ω / E)) = (New.Selmer.cyclotomicInv ℓ E O g ^ e) • z x
    rw [hy]
    exact h_layer_conj_z hνb g x.2
  · change z (y : Gal(New.Ω / E)) = -z x
    rw [hy]
    exact hz_odd he x
  · simpa using New.mem_obeying.1 hz_sel.1 (Finsupp.single (x : Gal(New.Ω / E)) 1)
      (Set.mem_union_left _ (Set.mem_union_right _ ⟨x, hx, rfl⟩))
  · obtain ⟨v, hv⟩ := New.exists_isPlaceOver_of_val_ne_one E (A := A)
      (by exact_mod_cast hℓ_prime.ne_zero) hA.ne
    have hv_mem : v ∈ S_places :=
      (New.placesDividing E ℓ).toFinite.mem_toFinset.2 (hv.valuation_natCast_lt_one_iff.1 hA)
    have h_le : max ν (bv v hv_mem) ≤ b :=
      max_le hνb ((Finset.le_sup (f := fun w : S_places ↦ bv w.1 w.2) (Finset.mem_attach _ ⟨v, hv_mem⟩)).trans
        ((le_max_right _ _).trans hb))
    exact hbv v hv_mem A hv x hxD (h_layer_anti h_le x.2)

/-- **At any odd prime `ℓ` and `e ≠ 0`, `shaOdd ℓ E O e ν` embeds into `layerTwistedHoms ℓ E O e ν b`
for all sufficiently large layers `b ≥ b₀`** (Steps 1–2 of `target2-complete-erh-27.md`, zero
`Lib.Tate` dependencies). -/
theorem New.OddPart.exists_length_shaOdd_le_length_layerTwistedHoms {ℓ : ℕ} [New.ThePrime ℓ]
    (hℓ : ℓ ≠ 2) {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω]
    {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] {e ν : ℕ} (he : e ≠ 0) :
    ∃ b₀ : ℕ, ν ≤ b₀ ∧ ∀ b ≥ b₀,
      Module.length O (New.Selmer.shaOdd ℓ E O e ν) ≤
        Module.length O (New.OddPart.layerTwistedHoms ℓ E O e ν b) := by
  classical
  -- `shaOdd ℓ E O e ν` is finite (detected by the finite set `s` of `exists_detecting_points_cocycles`).
  have h_fin_sha : Finite (New.Selmer.shaOdd ℓ E O e ν) := by
    obtain ⟨s, -, h_det⟩ := New.OddPart.exists_detecting_points_cocycles (E := E) ℓ (.inl inferInstance)
    have h_inj : Function.Injective
        (fun z : New.Selmer.shaOdd ℓ E O e ν ↦ fun g : s ↦ z.1 g.1) := by
      intro z₁ z₂ h_eq
      apply Subtype.ext
      have h_sub : z₁.1 - z₂.1 ∈ New.Selmer.shaOdd ℓ E O e ν := sub_mem z₁.2 z₂.2
      have h_zero : z₁.1 - z₂.1 = 0 :=
        h_det _ (New.Selmer.mem_shaOdd.1 h_sub).2.2 fun g hg ↦ by
          have h := congrFun h_eq ⟨g, hg⟩
          simp [h]
      exact sub_eq_zero.1 h_zero
    have : Finite (New.QuotSpan ((ℓ : O) ^ ν)) :=
      Ring.HasFiniteQuotients.finiteQuotient (by simp [NeZero.ne (ℓ : O)])
    exact Finite.of_injective _ h_inj
  let _ : Fintype (New.Selmer.shaOdd ℓ E O e ν) := Fintype.ofFinite _
  choose bz hbz_ge hbz using fun z : New.Selmer.shaOdd ℓ E O e ν ↦
    New.OddPart.exists_layer_restrict_mem_layerTwistedHoms he z.2
  let b₀ : ℕ := max ν (Finset.univ.sup bz)
  refine ⟨b₀, le_max_left _ _, fun b hb ↦ ?_⟩
  have h_mem (z : New.Selmer.shaOdd ℓ E O e ν) :
      (fun x : New.OddPart.layerKer ℓ E b ↦ z.1 x) ∈
        New.OddPart.layerTwistedHoms ℓ E O e ν b :=
    hbz z b ((Finset.le_sup (f := bz) (Finset.mem_univ z)).trans ((le_max_right _ _).trans hb))
  let f : New.Selmer.shaOdd ℓ E O e ν →ₗ[O] New.OddPart.layerTwistedHoms ℓ E O e ν b :=
    { toFun := fun z ↦ ⟨fun x ↦ z.1 x, h_mem z⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h_ker : ∀ x : Gal(New.Ω / E), New.cyclotomicChar New.Ω ℓ x = 1 → 1 • z.1 x = 0 := by
      intro x hx
      rw [one_smul]
      have hx_layer : x ∈ New.OddPart.layerKer ℓ E b := by
        have hℓ_prime : ℓ.Prime := Fact.out
        have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ_prime.ne_zero⟩
        have h_mod : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x =
            Units.map (PadicInt.toZModPow (p := ℓ) b).toMonoidHom (New.cyclotomicChar New.Ω ℓ x) := by
          rw [New.cyclotomicCharMod_prime_pow_eq]
          rfl
        change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x = 1
        rw [h_mod, hx, map_one]
      exact congrFun (congrArg Subtype.val hz) ⟨x, hx_layer⟩
    have h2z : (2 * 1) • z.1 = 0 :=
      New.OddPart.two_mul_nsmul_eq_zero_of_forall_cyclotomicChar_eq_one he z.2 h_ker
    have h_not_dvd : ¬(ℓ ∣ 2) := fun h_dvd ↦ by
      have h_le := Nat.le_of_dvd (by norm_num) h_dvd
      have h_ge := (Fact.out : ℓ.Prime).two_le
      omega
    have h2_unit : IsUnit (2 : O) := by
      have h_ne0 : ((2 : ℕ) : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have h_uℓ : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
        IsUnit.of_map PadicInt.toZMod _ (by rw [map_natCast]; exact IsUnit.mk0 _ h_ne0)
      have h_map := h_uℓ.map (algebraMap ℤ_[ℓ] O)
      simpa only [map_natCast, Nat.cast_ofNat, map_ofNat] using h_map
    apply Subtype.ext
    funext g u
    have h2_at : (2 : O) • z.1 g u = 0 := by
      change ((2 : ℕ) : O) • z.1 g u = 0
      rw [Nat.cast_smul_eq_nsmul]
      simpa using congrFun (congrFun h2z g) u
    obtain ⟨inv2, hinv2⟩ := h2_unit.exists_left_inv
    calc z.1 g u = (inv2 * (2 : O)) • z.1 g u := by rw [hinv2, one_smul]
      _ = inv2 • ((2 : O) • z.1 g u) := mul_smul inv2 2 (z.1 g u)
      _ = 0 := by rw [h2_at, smul_zero]
  exact Module.length_le_of_injective f hf_inj

/-- **Target 2 reduction to finite cyclotomic layers `layerTwistedHoms` (Steps 1, 2, 7, 9 + `erh-24`
Lemma 9 + Theorem 10, zero cocycles, zero `E(i)`, zero `Lib.Tate`).** For any totally real number
field `k`, suppose that for every `P : New.Parameters k`, `s`, `t'` and each `0 < e < t'`, there is
`Y e ≠ 0` with `log (Y e) ≤ A₁ · ([E:ℚ] + t' + log |disc E| + 2)^B₁` such that:
1. at `ℓ = 2`, on arbitrarily large layers `b ≥ b₀`, `Y e` kills `layerTwistedHoms 2 (P.E s) O e ν b`
   (from integral Brumer–Stark `(BS₂)` + Deligne–Ribet `(DR)`);
2. at every odd prime `ℓ`, on arbitrarily large layers `b ≥ b₀`,
   `length O (layerTwistedHoms ℓ (P.E s) O e ν b) ≤ addVal O (Y e)` (from Strong Brumer–Stark
   `(SBS_odd)` + Deligne–Ribet `(DR)`).
Then `ERH.Target2_oddClasses k` holds, using the sharper dyadic-max witness
`X = h_E · (∏_{0 < e < t'} Y e) · 2 ^ (g₂ · max_{0 < e < t'} (1 + v₂(Y e)))`. -/
theorem ERH.target2_oddClasses_of_two_and_odd_bounds (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {A₁ B₁ : ℕ}
    (h_arith : ∀ (P : New.Parameters k) (s t' : ℕ),
      ∃ Y : ℕ → ℕ,
        (∀ e ∈ Finset.Ioo 0 t', Y e ≠ 0) ∧
        (∀ e ∈ Finset.Ioo 0 t', Real.log (Y e) ≤ (A₁ : ℝ) *
          ((Module.finrank ℚ (P.E s) : ℝ) + t' +
            Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B₁) ∧
        (∀ [New.ThePrime 2], ∀ e ∈ Finset.Ioo 0 t', ∀ᶠ O : New.CoeffRing 2 in Filter.atTop,
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            ∀ φ ∈ New.OddPart.layerTwistedHoms 2 (P.E s) O e ν b, Y e • φ = 0) ∧
        (∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ e ∈ Finset.Ioo 0 t',
          ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop, ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            Module.length O (New.OddPart.layerTwistedHoms ℓ (P.E s) O e ν b) ≤
              IsDiscreteValuationRing.addVal O (Y e))) :
    ERH.Target2_oddClasses k := by
  classical
  refine ERH.target2_oddClasses_of_polyBound k (A := 2 + A₁ + 6 * (1 + 2 * A₁))
    (B := max 2 (max (B₁ + 1) (2 + B₁))) fun P s t' ↦ ?_
  obtain ⟨ι, _, p, h_card_le, h_detect⟩ := New.OddPart.exists_detecting_points_mod_two (P.E s)
  obtain ⟨Y, hY_ne, hY_log, h_two, h_odd⟩ := h_arith P s t'
  let g₂ : ℕ := Fintype.card ι
  let M₂ : ℕ := (Finset.Ioo 0 t').sup fun e ↦ 1 + padicValNat 2 (Y e)
  let P_odd : ℕ := ∏ e ∈ Finset.Ioo 0 t', Y e
  let X : ℕ := NumberField.classNumber (P.E s) * P_odd * 2 ^ (g₂ * M₂)
  have hP_odd_ne : P_odd ≠ 0 := Finset.prod_ne_zero_iff.2 hY_ne
  have hX_ne : X ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NumberField.classNumber_ne_zero (P.E s)) hP_odd_ne)
      (pow_ne_zero _ two_ne_zero)
  refine ⟨X, hX_ne, ?_, ?_⟩
  · -- Size bound: `log X ≤ (2 + A₁ + A₀ * (1 + 2 * A₁)) * S ^ max 2 (max (B₁ + 1) (B₀ + B₁))`.
    set S : ℝ := (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2
    have hD_ge1 : (1 : ℝ) ≤ (NumberField.discr (P.E s)).natAbs :=
      mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))
    have h_logD_nonneg : 0 ≤ Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) :=
      Real.log_nonneg hD_ge1
    have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ (P.E s)), Nat.cast_nonneg (α := ℝ) t']
    have hS_ge1 : 1 ≤ S := by linarith
    have h_log_hE : Real.log (NumberField.classNumber (P.E s)) ≤ 2 * S ^ 2 := by
      set dE : ℕ := Module.finrank ℚ (P.E s)
      have h_cl : (NumberField.classNumber (P.E s) : ℝ) ≤
          ((2 : ℝ) ^ dE * ((NumberField.discr (P.E s)).natAbs : ℝ)) ^ (dE + 1) := by
        simpa using (mod_cast New.classNumber_le (P.E s) : (NumberField.classNumber (P.E s) : ℝ) ≤
          (((2 ^ dE * (NumberField.discr (P.E s)).natAbs) ^ (dE + 1) : ℕ) : ℝ))
      have h_log2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      calc Real.log (NumberField.classNumber (P.E s))
          ≤ Real.log (((2 : ℝ) ^ dE * ((NumberField.discr (P.E s)).natAbs : ℝ)) ^ (dE + 1)) :=
            Real.log_le_log (mod_cast NumberField.classNumber_pos (P.E s)) h_cl
        _ = ((dE + 1 : ℕ) : ℝ) * (dE * Real.log 2 +
              Real.log ((NumberField.discr (P.E s)).natAbs : ℕ)) := by
            rw [Real.log_pow, Real.log_mul (by positivity) (by linarith), Real.log_pow]
        _ ≤ S * S := by
            have hdE1 : ((dE + 1 : ℕ) : ℝ) ≤ S := by
              dsimp only [S, dE]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t']
            have h_inner : (dE : ℝ) * Real.log 2 +
                Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) ≤ S := by
              have h1 : (dE : ℝ) * Real.log 2 ≤ dE := by nlinarith [Nat.cast_nonneg (α := ℝ) dE]
              dsimp only [S, dE]; linarith [Nat.cast_nonneg (α := ℝ) t']
            have h_inner_nn : 0 ≤ (dE : ℝ) * Real.log 2 +
                Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) := by
              have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              positivity
            nlinarith
        _ ≤ 2 * S ^ 2 := by nlinarith
    have h_log_Podd : Real.log P_odd ≤ (A₁ : ℝ) * S ^ (B₁ + 1) := by
      have h_sum : Real.log (P_odd : ℝ) = ∑ e ∈ Finset.Ioo 0 t', Real.log (Y e : ℝ) := by
        dsimp only [P_odd]
        rw [Nat.cast_prod, Real.log_prod (fun e he ↦ mod_cast hY_ne e he)]
      rw [h_sum]
      calc ∑ e ∈ Finset.Ioo 0 t', Real.log (Y e : ℝ)
          ≤ ∑ _e ∈ Finset.Ioo 0 t', (A₁ : ℝ) * S ^ B₁ := Finset.sum_le_sum hY_log
        _ = ((Finset.Ioo 0 t').card : ℝ) * ((A₁ : ℝ) * S ^ B₁) := by simp
        _ ≤ S * ((A₁ : ℝ) * S ^ B₁) := by
            gcongr
            have h_card_t : (Finset.Ioo 0 t').card ≤ t' := by
              rw [Nat.card_Ioo]; omega
            have htS : (t' : ℝ) ≤ S := by
              dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ (P.E s))]
            exact (Nat.cast_le.2 h_card_t).trans htS
        _ = (A₁ : ℝ) * S ^ (B₁ + 1) := by rw [pow_succ]; ring
    have h_M₂_le : (M₂ : ℝ) * Real.log 2 ≤ (1 + 2 * (A₁ : ℝ)) * S ^ B₁ := by
      have h_log2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h_each (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
          ((1 + padicValNat 2 (Y e) : ℕ) : ℝ) * Real.log 2 ≤ (1 + 2 * (A₁ : ℝ)) * S ^ B₁ := by
        have h_val : (padicValNat 2 (Y e) : ℝ) * Real.log 2 ≤ Real.log (Y e) := by
          have h_dvd : 2 ^ padicValNat 2 (Y e) ∣ Y e := by
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd 2 (Y e)
          have h_le : ((2 ^ padicValNat 2 (Y e) : ℕ) : ℝ) ≤ (Y e : ℝ) :=
            mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hY_ne e he)) h_dvd
          have h_log := Real.log_le_log (by positivity) h_le
          simpa [Real.log_pow] using h_log
        have h_S_pow : 1 ≤ S ^ B₁ := one_le_pow₀ hS_ge1
        push_cast
        have h_Ye := hY_log e he
        nlinarith
      by_cases h_empty : (Finset.Ioo 0 t').Nonempty
      · obtain ⟨e₀, he₀, h_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioo 0 t') h_empty
          (fun e ↦ 1 + padicValNat 2 (Y e))
        rw [show M₂ = 1 + padicValNat 2 (Y e₀) from h_eq]
        exact h_each e₀ he₀
      · have hM0 : M₂ = 0 := by
          simp [M₂, Finset.not_nonempty_iff_eq_empty.1 h_empty]
        rw [hM0]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have h_g2_le : (g₂ : ℝ) ≤ (6 : ℝ) * S ^ 2 := by
      refine h_card_le.trans ?_
      have h_le : (Module.finrank ℚ (P.E s) : ℝ) +
          Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
      gcongr
    set Bmax : ℕ := max 2 (max (B₁ + 1) (2 + B₁))
    have h_p1 : S ^ 2 ≤ S ^ Bmax := pow_le_pow_right₀ hS_ge1 (le_max_left _ _)
    have h_p2 : S ^ (B₁ + 1) ≤ S ^ Bmax :=
      pow_le_pow_right₀ hS_ge1 ((le_max_left _ _).trans (le_max_right _ _))
    have h_p3 : S ^ (2 + B₁) ≤ S ^ Bmax :=
      pow_le_pow_right₀ hS_ge1 ((le_max_right _ _).trans (le_max_right _ _))
    have h_log_X : Real.log (X : ℝ) = Real.log (NumberField.classNumber (P.E s)) +
        Real.log P_odd + (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2) := by
      have h_cl_pos : (0 : ℝ) < NumberField.classNumber (P.E s) :=
        mod_cast NumberField.classNumber_pos (P.E s)
      have h_podd_pos : (0 : ℝ) < P_odd := mod_cast Nat.pos_of_ne_zero hP_odd_ne
      dsimp only [X]
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul h_cl_pos.ne' h_podd_pos.ne',
        Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc]
      norm_cast
    rw [h_log_X]
    have h_dyad : (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2) ≤
        (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by
      calc (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2)
          ≤ ((6 : ℝ) * S ^ 2) * ((1 + 2 * (A₁ : ℝ)) * S ^ B₁) := by
            have h_nn : 0 ≤ (M₂ : ℝ) * Real.log 2 :=
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
            exact mul_le_mul h_g2_le h_M₂_le h_nn (by positivity)
        _ = (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by rw [pow_add]; ring
    calc Real.log (NumberField.classNumber (P.E s)) + Real.log P_odd +
            (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2)
        ≤ 2 * S ^ 2 + (A₁ : ℝ) * S ^ (B₁ + 1) +
            (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by linarith
      _ ≤ 2 * S ^ Bmax + (A₁ : ℝ) * S ^ Bmax +
            (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ Bmax := by gcongr
      _ = ((2 + A₁ + 6 * (1 + 2 * A₁) : ℕ) : ℝ) * S ^ Bmax := by push_cast; ring
  · -- Length bound at every prime `ℓ`.
    intro ℓ _
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have h_all : ∀ᶠ O : New.CoeffRing 2 in Filter.atTop, ∀ e ∈ Finset.Ioo 0 t',
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            ∀ φ ∈ New.OddPart.layerTwistedHoms 2 (P.E s) O e ν b, Y e • φ = 0 :=
        (Finset.Ioo 0 t').eventually_all.2 h_two
      refine h_all.mono fun O hO e het ν ↦ ?_
      obtain rfl | he0 := eq_or_ne e 0
      · exact (New.length_shaOdd_zero_le_addVal_classNumber (P.E s) 2 O ν).trans
          (IsDiscreteValuationRing.addVal_le_iff_dvd.2
            (Nat.cast_dvd_cast (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      · have he_mem : e ∈ Finset.Ioo 0 t' := Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero he0, het⟩
        have h_kill : ∀ z ∈ New.Selmer.shaOdd 2 (P.E s) O e ν, (2 * Y e) • z = 0 := fun z hz ↦ by
          obtain ⟨b₀, -, hb₀⟩ := New.OddPart.exists_layer_restrict_mem_layerTwistedHoms he0 hz
          obtain ⟨b, hbb₀, hb_kill⟩ := hO e he_mem ν b₀
          refine New.OddPart.two_mul_nsmul_eq_zero_of_forall_cyclotomicChar_eq_one he0 hz
            fun x hx ↦ ?_
          have hx_layer : x ∈ New.OddPart.layerKer 2 (P.E s) b := by
            have : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
            have h_mod : New.cyclotomicCharMod (Γ := Gal(New.Ω / P.E s)) New.Ω (2 ^ b) x =
                Units.map (PadicInt.toZModPow (p := 2) b).toMonoidHom (New.cyclotomicChar New.Ω 2 x) := by
              rw [New.cyclotomicCharMod_prime_pow_eq]
              rfl
            change New.cyclotomicCharMod (Γ := Gal(New.Ω / P.E s)) New.Ω (2 ^ b) x = 1
            rw [h_mod, hx, map_one]
          exact congrFun (hb_kill _ (hb₀ b hbb₀)) ⟨x, hx_layer⟩
        have h_len := New.OddPart.length_shaOdd_two_le_of_detecting_mod_two
          h_kill p le_rfl h_detect
        -- Compare `addVal O ((2 * Y e) ^ g₂)` with `addVal O (X)` using `O` is a `2`-adic DVR:
        -- `2 * Y e = 2 ^ v₂(2 * Y e) * u` with `u` odd, hence a unit in `ℤ_[2]` and in `O`.
        have h_val_2Y : (2 * Y e).factorization 2 ≤ M₂ := by
          have h_fac2 : (2 * Y e).factorization 2 = 1 + (Y e).factorization 2 := by
            rw [Nat.factorization_mul two_ne_zero (hY_ne e he_mem), Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_two]
          rw [h_fac2, Nat.factorization_def (Y e) Nat.prime_two, ← Nat.padicValNat_def]
          exact Finset.le_sup (f := fun e' ↦ 1 + padicValNat 2 (Y e')) he_mem
        have h_ord_unit : IsUnit ((ordCompl[2] (2 * Y e) : ℕ) : ↑O) := by
          have h_not_dvd : ¬(2 ∣ ordCompl[2] (2 * Y e)) :=
            Nat.not_dvd_ordCompl Nat.prime_two (mul_ne_zero two_ne_zero (hY_ne e he_mem))
          have h_mod2 : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 1 := by
            have h_ne0 : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) ≠ 0 := by
              rwa [Ne, ZMod.natCast_eq_zero_iff]
            have h_or : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 0 ∨
                ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 1 := by
              generalize ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = x
              fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
            exact h_or.resolve_left h_ne0
          have h_u2 : IsUnit ((ordCompl[2] (2 * Y e) : ℕ) : ℤ_[2]) :=
            IsUnit.of_map PadicInt.toZMod _ (by simp [h_mod2])
          simpa using h_u2.map (algebraMap ℤ_[2] ↑O)
        have h_dvd_X : (((2 * Y e) ^ g₂ : ℕ) : ↑O) ∣ (X : ↑O) := by
          have h_nat : 2 * Y e = 2 ^ (2 * Y e).factorization 2 * ordCompl[2] (2 * Y e) :=
            (Nat.ordProj_mul_ordCompl_eq_self (2 * Y e) 2).symm
          have h_pow_eq : (((2 * Y e) ^ g₂ : ℕ) : ↑O) =
              ((2 ^ (g₂ * (2 * Y e).factorization 2) : ℕ) : ↑O) *
                ((ordCompl[2] (2 * Y e) : ℕ) : ↑O) ^ g₂ := by
            conv_lhs => rw [h_nat]
            rw [Nat.cast_pow, Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul,
              mul_comm ((2 * Y e).factorization 2) g₂, Nat.cast_pow]
          obtain ⟨u_inv, hu_inv⟩ := (h_ord_unit.pow g₂).exists_right_inv
          obtain ⟨q, hq⟩ : ((2 ^ (g₂ * (2 * Y e).factorization 2) : ℕ) : ↑O) ∣ (X : ↑O) :=
            Nat.cast_dvd_cast ((Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left g₂ h_val_2Y)).trans
              (dvd_mul_left _ _))
          exact ⟨u_inv * q, by
            rw [h_pow_eq, mul_assoc, ← mul_assoc _ u_inv, hu_inv, one_mul, hq]⟩
        exact h_len.trans (IsDiscreteValuationRing.addVal_le_iff_dvd.2 h_dvd_X)
    · have h_all : ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop, ∀ e ∈ Finset.Ioo 0 t',
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            Module.length O (New.OddPart.layerTwistedHoms ℓ (P.E s) O e ν b) ≤
              IsDiscreteValuationRing.addVal O (Y e) :=
        (Finset.Ioo 0 t').eventually_all.2 (fun e he ↦ h_odd ℓ hℓ2 e he)
      refine h_all.mono fun O hO e het ν ↦ ?_
      obtain rfl | he0 := eq_or_ne e 0
      · exact (New.length_shaOdd_zero_le_addVal_classNumber (P.E s) ℓ O ν).trans
          (IsDiscreteValuationRing.addVal_le_iff_dvd.2
            (Nat.cast_dvd_cast (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      · have he_mem : e ∈ Finset.Ioo 0 t' := Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero he0, het⟩
        obtain ⟨b₀, -, hb₀⟩ :=
          New.OddPart.exists_length_shaOdd_le_length_layerTwistedHoms (ℓ := ℓ) (E := P.E s)
            (O := O) (ν := ν) hℓ2 he0
        obtain ⟨b, hbb₀, hb_le⟩ := hO e he_mem ν b₀
        exact ((hb₀ b hbb₀).trans hb_le).trans (IsDiscreteValuationRing.addVal_le_iff_dvd.2
          (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem Y he_mem).trans
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))))

/-! ## M2 Step 8: Fitting-ideal eigenspace bound on finite-layer characters (zero `Lib.Tate`) -/

section M2LayerFitting

open Module Submodule LinearMap IsDiscreteValuationRing Polynomial

private lemma length_ker_eq_length_quotient_range {O N : Type*} [CommRing O] [AddCommGroup N]
    [Module O N] (y : N →ₗ[O] N) (hfin : length O N ≠ ⊤) :
    length O (ker y) = length O (N ⧸ range y) := by
  have h1 : length O N = length O (ker y) + length O (range y) := by
    have h_ex := Module.length_eq_add_of_exact (ker y).subtype y.rangeRestrict
      (Submodule.injective_subtype _) y.surjective_rangeRestrict
      (LinearMap.exact_iff.2 (by ext x; simp))
    simpa [add_comm] using h_ex
  have h2 : length O N = length O (range y) + length O (N ⧸ range y) :=
    Module.length_eq_add_of_exact (range y).subtype (range y).mkQ
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_iff.2 (by simp))
  have h_fin_r : length O (range y) ≠ ⊤ := ne_top_of_le_ne_top hfin (length_mono (le_top : range y ≤ ⊤) |>.trans_eq length_top)
  rw [add_comm] at h1
  exact WithTop.add_left_cancel h_fin_r (h1.symm.trans h2)

private def twistedForms {O R ι : Type} [CommRing O] [CommRing R] [Fintype ι]
    (p : O) (ρ : R →+* New.QuotSpan p) (N : Submodule R (ι → R)) :
    Submodule O (ι → New.QuotSpan p) where
  carrier := {f | ∀ v ∈ N, ∑ i, ρ (v i) * f i = 0}
  add_mem' {f g} hf hg v hv := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf v hv, hg v hv, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c f hf v hv := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hf v hv, smul_zero]

private lemma dvd_of_mk_eq_of_not_dvd {O : Type} [CommRing O] [New.DVR O] {p x c : O}
    (h : Ideal.Quotient.mk (Ideal.span {p}) x = Ideal.Quotient.mk (Ideal.span {p}) c)
    (hc : ¬p ∣ c) : x ∣ c := by
  obtain ⟨t, ht⟩ : p ∣ x - c := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  rcases (le_total (addVal O x) (addVal O p)).imp addVal_le_iff_dvd.1 addVal_le_iff_dvd.1
    with hxp | hpx
  · have h_sub : x ∣ x - p * t := dvd_sub dvd_rfl (hxp.mul_right t)
    rwa [← ht, sub_sub_cancel] at h_sub
  · have h_sub : p ∣ x - (x - c) := dvd_sub hpx (Dvd.intro t ht.symm)
    rw [sub_sub_cancel] at h_sub
    exact absurd h_sub hc

private lemma exists_lift_det_dvd {O R ι : Type} [CommRing O] [New.DVR O] [CommRing R]
    [Fintype ι] [DecidableEq ι] {p : O} {ρ : R →+* New.QuotSpan p} {N : Submodule R (ι → R)}
    {θ : R} (hθ : θ ∈ New.Selmer.fittingIdeal N) :
    ∀ c : O, ρ θ = Ideal.Quotient.mk (Ideal.span {p}) c → ¬p ∣ c →
      ∃ B : Matrix ι ι R, (∀ i, B i ∈ N) ∧ ∃ M : Matrix ι ι O,
        (∀ i j, Ideal.Quotient.mk (Ideal.span {p}) (M i j) = ρ (B i j)) ∧ M.det ∣ c := by
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    intro c hc hpc
    choose M hM using fun i j ↦ Ideal.Quotient.mk_surjective (I := Ideal.span {p}) (ρ (B i j))
    refine ⟨B, hB, Matrix.of M, fun i j ↦ by simp [hM], ?_⟩
    have h_map : (Ideal.Quotient.mk (Ideal.span {p})).mapMatrix (Matrix.of M) = ρ.mapMatrix B := by
      ext i j; simp [hM]
    have h_det : Ideal.Quotient.mk (Ideal.span {p}) (Matrix.of M).det =
        Ideal.Quotient.mk (Ideal.span {p}) c := by
      rw [RingHom.map_det, h_map, ← RingHom.map_det, hc]
    exact dvd_of_mk_eq_of_not_dvd h_det hpc
  | zero =>
    intro c hc hpc
    exact absurd (Ideal.mem_span_singleton.1
      (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← hc, map_zero]))) hpc
  | add x y _ _ ihx ihy =>
    intro c hc hpc
    obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {p}) (ρ x)
    obtain ⟨cy, hcy⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {p}) (ρ y)
    have h_sum : cx + cy ∣ c :=
      dvd_of_mk_eq_of_not_dvd (by rw [map_add, hcx, hcy, ← map_add, hc]) hpc
    rcases (le_total (addVal O cx) (addVal O cy)).imp addVal_le_iff_dvd.1 addVal_le_iff_dvd.1
      with hxy | hyx
    · have h_dvd : cx ∣ c := (dvd_add dvd_rfl hxy).trans h_sum
      obtain ⟨B, hB, M, hM, hdet⟩ := ihx cx hcx.symm fun h ↦ hpc (h.trans h_dvd)
      exact ⟨B, hB, M, hM, hdet.trans h_dvd⟩
    · have h_dvd : cy ∣ c := (dvd_add hyx dvd_rfl).trans h_sum
      obtain ⟨B, hB, M, hM, hdet⟩ := ihy cy hcy.symm fun h ↦ hpc (h.trans h_dvd)
      exact ⟨B, hB, M, hM, hdet.trans h_dvd⟩
  | smul a x _ ih =>
    intro c hc hpc
    obtain ⟨ca, hca⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {p}) (ρ a)
    obtain ⟨cx, hcx⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {p}) (ρ x)
    have h_mul : ca * cx ∣ c :=
      dvd_of_mk_eq_of_not_dvd (by rw [map_mul, hca, hcx, ← map_mul, ← smul_eq_mul, hc]) hpc
    have h_dvd : cx ∣ c := (dvd_mul_left cx ca).trans h_mul
    obtain ⟨B, hB, M, hM, hdet⟩ := ih cx hcx.symm fun h ↦ hpc (h.trans h_dvd)
    exact ⟨B, hB, M, hM, hdet.trans h_dvd⟩

private lemma length_twistedForms_le {O R ι : Type} [CommRing O] [New.DVR O] [CommRing R]
    [Fintype ι] [DecidableEq ι] {p c : O} {ρ : R →+* New.QuotSpan p} {N : Submodule R (ι → R)}
    {θ : R} (hθ : θ ∈ New.Selmer.fittingIdeal N)
    (hρ : ρ θ = Ideal.Quotient.mk (Ideal.span {p}) c) (hc : ¬p ∣ c) :
    length O (twistedForms p ρ N) ≤ addVal O c := by
  open scoped Matrix.Module in
  obtain ⟨B, hB, M, hM, h_dvd⟩ := exists_lift_det_dvd hθ c hρ hc
  open scoped Matrix.Module in
  have h_le : twistedForms p ρ N ≤ ker (M • 1 : End O (ι → New.QuotSpan p)) := fun f hf ↦ by
    refine LinearMap.mem_ker.2 (funext fun i ↦ ?_)
    have h := hf (B i) (hB i)
    simpa [Algebra.smul_def, hM] using h
  exact (New.length_mono h_le).trans
    ((New.length_ker_le_addVal_det M p).trans (addVal_le_iff_dvd.2 h_dvd))

/-- The `O[X]`-relations of a finite generating family `φ : ι → N` under an endomorphism `G : N →ₗ[O] N`
(with `X` acting as `G`). -/
def New.OddPart.relationsOf {O N ι : Type} [CommRing O] [AddCommGroup N] [Module O N] [Fintype ι]
    (G : N →ₗ[O] N) (φ : ι → N) : Submodule O[X] (ι → O[X]) where
  carrier := {v | ∑ i, aeval G (v i) (φ i) = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, LinearMap.add_apply,
      Finset.sum_add_distrib] at hv hw ⊢
    rw [hv, hw, add_zero]
  zero_mem' := by simp
  smul_mem' r v hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_apply, ← map_sum] at hv ⊢
    rw [hv, map_zero]

private lemma aeval_sub_eval_smul_mem_range {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
    (G : N →ₗ[O] N) (a : O) (P : O[X]) (x : N) :
    aeval G P x - P.eval a • x ∈ range (G - algebraMap O (Module.End O N) a) := by
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := P)
  have h : aeval G (P - C (P.eval a)) = (G - algebraMap O (Module.End O N) a) * aeval G Q := by
    rw [hQ, map_mul, map_sub, aeval_X, aeval_C]
  have h_apply := LinearMap.congr_fun h x
  rw [map_sub, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply] at h_apply
  rw [h_apply]
  exact LinearMap.mem_range_self _ _

private lemma length_ker_sub_le_addVal_eval_of_pow_eq_one {O N ι : Type} [CommRing O] [New.DVR O]
    [Ring.HasFiniteQuotients O] [AddCommGroup N] [Module O N] [Fintype ι] [DecidableEq ι]
    (G : N →ₗ[O] N) (a : O) (φ : ι → N)
    (h_gen : ∀ x : N, ∃ v : ι → O[X], x = ∑ i, aeval G (v i) (φ i))
    {m : ℕ} (hm : 0 < m) (hG : G ^ m = 1) (ha : a ^ m ≠ 1) {q : O} (hq : q ≠ 0)
    (h_killq : ∀ x : N, q • x = 0) {θ : O[X]}
    (hθ : θ ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf G φ))
    (h_ndvd : ¬(a ^ m - 1) ∣ θ.eval a) :
    length O (ker (G - algebraMap O (Module.End O N) a)) ≤ addVal O (θ.eval a) := by
  have : NeZero q := ⟨hq⟩
  have h_span : span O (Set.range fun k : ι × Fin m ↦ (G ^ (k.2 : ℕ)) (φ k.1)) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨v, rfl⟩ := h_gen x
    refine sum_mem fun i _ ↦ ?_
    rw [aeval_eq_sum_range, LinearMap.sum_apply]
    refine sum_mem fun k _ ↦ ?_
    rw [LinearMap.smul_apply, pow_eq_pow_mod k hG]
    exact smul_mem _ _ (subset_span ⟨(i, ⟨k % m, Nat.mod_lt _ hm⟩), rfl⟩)
  have h_finite : Finite N := by
    let y : ι × Fin m → N := fun k ↦ (G ^ (k.2 : ℕ)) (φ k.1)
    let f : (ι × Fin m → New.QuotSpan q) → N := fun c ↦ ∑ k, Quotient.out (c k) • y k
    refine Finite.of_surjective f fun x ↦ ?_
    have hx : x ∈ span O (Set.range y) := by rw [h_span]; exact mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hx
    refine ⟨fun k ↦ Ideal.Quotient.mk _ (c k), Finset.sum_congr rfl fun k _ ↦ ?_⟩
    obtain ⟨t, ht⟩ : q ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {q}) (c k)) - c k :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _))
    rw [← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul, h_killq, smul_zero]
  have : Module.Finite O N := Module.Finite.of_finite
  set p : O := a ^ m - 1
  have hp : p ≠ 0 := sub_ne_zero.2 ha
  set y : N →ₗ[O] N := G - algebraMap O (Module.End O N) a
  have h_kill : ∀ x : N, p • x ∈ range y := fun x ↦ by
    have h := aeval_sub_eval_smul_mem_range G a (X ^ m) x
    rw [aeval_X_pow, hG, eval_pow, eval_X, one_apply_eq_self] at h
    have h_eq : p • x = -(x - a ^ m • x) := by rw [sub_smul, one_smul, neg_sub]
    rw [h_eq]
    exact neg_mem h
  let ρ : O[X] →+* New.QuotSpan p := (Ideal.Quotient.mk (Ideal.span {p})).comp (evalRingHom a)
  have h_mk (v : ι → O[X]) : (range y).mkQ (∑ i, aeval G (v i) (φ i)) =
      (range y).mkQ (∑ i, (v i).eval a • φ i) := by
    rw [← sub_eq_zero, ← map_sub, ← Finset.sum_sub_distrib, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact sum_mem fun i _ ↦ aeval_sub_eval_smul_mem_range G a (v i) (φ i)
  have h_quot_kill : ∀ r : N ⧸ range y, p • r = 0 := fun r ↦ by
    induction r using Submodule.Quotient.induction_on with
    | _ x => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact h_kill x
  let ev : ((N ⧸ range y) →ₗ[O] New.QuotSpan p) →ₗ[O] ι → New.QuotSpan p :=
    LinearMap.pi fun i ↦ LinearMap.applyₗ ((range y).mkQ (φ i))
  have h_sum (f : (N ⧸ range y) →ₗ[O] New.QuotSpan p) (v : ι → O[X]) :
      ∑ i, ρ (v i) * ev f i = f ((range y).mkQ (∑ i, aeval G (v i) (φ i))) := by
    rw [h_mk, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Algebra.smul_def]
    rfl
  have h_mem (f : (N ⧸ range y) →ₗ[O] New.QuotSpan p) :
      ev f ∈ twistedForms p ρ (New.OddPart.relationsOf G φ) := fun v hv ↦ by
    have hv' : ∑ i, aeval G (v i) (φ i) = 0 := hv
    rw [h_sum, hv', map_zero, map_zero]
  have h_inj : Function.Injective (ev.codRestrict (twistedForms p ρ (New.OddPart.relationsOf G φ)) h_mem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf' : ev f = 0 := congrArg Subtype.val hf
    refine LinearMap.ext fun r ↦ ?_
    induction r using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨v, rfl⟩ := h_gen x
      have h := h_sum f v
      rw [hf'] at h
      have h0 : ∑ i, ρ (v i) * (0 : ι → New.QuotSpan p) i = 0 := by simp
      rw [LinearMap.zero_apply]
      exact h.symm.trans h0
  calc length O (ker y)
      = length O (N ⧸ range y) := length_ker_eq_length_quotient_range y Module.length_ne_top
    _ = length O ((N ⧸ range y) →ₗ[O] New.QuotSpan p) :=
        (New.Selmer.length_linearMap_quotSpan hp h_quot_kill).symm
    _ ≤ length O (twistedForms p ρ (New.OddPart.relationsOf G φ)) :=
        Module.length_le_of_injective _ h_inj
    _ ≤ addVal O (θ.eval a) := length_twistedForms_le hθ rfl h_ndvd

/-- Locally constant additive characters of the layer `layerKer ℓ E b` with values in `O / ℓ^B`
vanishing on a subset `I ⊆ Gal(Ω/E)` (dual of the smoothed class group of `E(μ_{ℓ^b})`). -/
def New.OddPart.layerChars (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E]
    [Algebra E New.Ω] (O : Type) [CommRing O] (b B : ℕ) (I : Set Gal(New.Ω / E)) :
    Submodule O (New.OddPart.layerKer ℓ E b → Unit → New.QuotSpan ((ℓ : O) ^ B)) where
  carrier := {φ | IsLocallyConstant φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧
    ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I → φ x = 0}
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨h1, h2, h3⟩ := hφ
    obtain ⟨k1, k2, k3⟩ := hψ
    refine ⟨h1.add k1, fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Pi.add_apply, h2 x y, k2 x y]; abel
    · simp only [Pi.add_apply, h3 x hx, k3 x hx, add_zero]
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp⟩
  smul_mem' c φ hφ := by
    obtain ⟨h1, h2, h3⟩ := hφ
    refine ⟨h1.comp fun m ↦ c • m, fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Pi.smul_apply, h2 x y, smul_add]
    · simp only [Pi.smul_apply, h3 x hx, smul_zero]

private noncomputable def layerConj (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E]
    [Algebra E New.Ω] (b : ℕ) (g : Gal(New.Ω / E)) (x : New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerKer ℓ E b :=
  ⟨g⁻¹ * (x : Gal(New.Ω / E)) * g, by
    have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g⁻¹ * x.1 * g) = 1
    have hx : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x.1 = 1 := x.2
    simp [map_mul, map_inv, hx]⟩

private noncomputable def layerStar (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E New.Ω] (b : ℕ) (x : New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerKer ℓ E b :=
  ⟨New.conjGal (x : Gal(New.Ω / E)), by
    have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (New.conjGal x.1) = 1
    have hx : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x.1 = 1 := x.2
    rw [New.cyclotomicCharMod_prime_pow_eq] at hx ⊢
    simpa using hx⟩

/-- Action of `g ∈ Gal(Ω/E)` on `layerChars` by conjugation `φ ↦ (x ↦ φ (g⁻¹ x g))`. -/
noncomputable def New.OddPart.layerCharsConj {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ} {I : Set Gal(New.Ω / E)}
    (g : Gal(New.Ω / E)) (hI : ∀ x ∈ I, g⁻¹ * x * g ∈ I) :
    New.OddPart.layerChars ℓ E O b B I →ₗ[O] New.OddPart.layerChars ℓ E O b B I where
  toFun φ := ⟨fun x ↦ φ.1 (layerConj ℓ E b g x), by
    obtain ⟨h1, h2, h3⟩ := φ.2
    refine ⟨h1.comp_continuous (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _), fun x y ↦ ?_,
      fun x hx ↦ h3 _ (hI _ hx)⟩
    rw [← h2]
    refine congrArg φ.1 (Subtype.ext ?_)
    change g⁻¹ * ((x : Gal(New.Ω / E)) * (y : Gal(New.Ω / E))) * g =
      g⁻¹ * (x : Gal(New.Ω / E)) * g * (g⁻¹ * (y : Gal(New.Ω / E)) * g)
    group⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Action of complex conjugation `c` on `layerChars` by `φ ↦ (x ↦ φ (conjGal x))`. -/
noncomputable def New.OddPart.layerCharsStar {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
    {I : Set Gal(New.Ω / E)} (hI : ∀ x ∈ I, New.conjGal x ∈ I) :
    New.OddPart.layerChars ℓ E O b B I →ₗ[O] New.OddPart.layerChars ℓ E O b B I where
  toFun φ := ⟨fun x ↦ φ.1 (layerStar ℓ E b x), by
    obtain ⟨h1, h2, h3⟩ := φ.2
    refine ⟨h1.comp_continuous (Continuous.subtype_mk
      (New.continuous_conjGal.comp continuous_subtype_val) _), fun x y ↦ ?_,
      fun x hx ↦ h3 _ (hI _ hx)⟩
    rw [← h2]
    exact congrArg φ.1 (Subtype.ext (map_mul New.conjGal _ _))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The minus-part submodule of `layerChars` where complex conjugation acts by `-1`. -/
noncomputable def New.OddPart.layerCharsMinus {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
    {I : Set Gal(New.Ω / E)} (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    Submodule O (New.OddPart.layerChars ℓ E O b B I) :=
  LinearMap.ker (New.OddPart.layerCharsStar (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star + LinearMap.id)

private lemma layerChars_apply_conj {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ} {I : Set Gal(New.Ω / E)}
    (φ : New.OddPart.layerChars ℓ E O b B I) (k w : New.OddPart.layerKer ℓ E b) :
    φ.1 (k⁻¹ * w * k) = φ.1 w := by
  obtain ⟨-, h2, -⟩ := φ.2
  have h1 : φ.1 1 = 0 := by have h := h2 1 1; rw [mul_one] at h; simpa using h
  have h_inv : φ.1 k⁻¹ = -φ.1 k := by
    have h := h2 k⁻¹ k; rw [inv_mul_cancel, h1] at h; exact eq_neg_of_add_eq_zero_left h.symm
  rw [h2, h2, h_inv]; abel

private lemma layerCharsStar_comp_conj {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
    {I : Set Gal(New.Ω / E)} (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E))
    (hg : ∀ x ∈ I, g⁻¹ * x * g ∈ I) :
    New.OddPart.layerCharsStar (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star ∘ₗ
        New.OddPart.layerCharsConj g hg =
      New.OddPart.layerCharsConj g hg ∘ₗ New.OddPart.layerCharsStar hI_star := by
  refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun x ↦ ?_)
  change φ.1 (layerConj ℓ E b g (layerStar ℓ E b x)) = φ.1 (layerStar ℓ E b (layerConj ℓ E b g x))
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hk_char : New.cyclotomicChar New.Ω ℓ (g⁻¹ * New.conjGal g) = 1 := by simp
  have hk : g⁻¹ * New.conjGal g ∈ New.OddPart.layerKer ℓ E b := by
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) _ = 1
    rw [New.cyclotomicCharMod_prime_pow_eq]; simp [hk_char]
  have h : layerStar ℓ E b (layerConj ℓ E b g x) =
      (⟨_, hk⟩ : New.OddPart.layerKer ℓ E b)⁻¹ *
        layerConj ℓ E b g (layerStar ℓ E b x) * ⟨_, hk⟩ := by
    refine Subtype.ext ?_
    change New.conjGal (g⁻¹ * (x : Gal(New.Ω / E)) * g) =
      (g⁻¹ * New.conjGal g)⁻¹ * (g⁻¹ * New.conjGal (x : Gal(New.Ω / E)) * g) * (g⁻¹ * New.conjGal g)
    simp only [map_mul, map_inv]; group
  rw [h, layerChars_apply_conj]

/-- Conjugation by `g ∈ Gal(Ω/E)` restricted to the minus-part `layerCharsMinus`. -/
noncomputable def New.OddPart.layerMinusConj {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
    {I : Set Gal(New.Ω / E)} (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E)) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star →ₗ[O]
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star :=
  (New.OddPart.layerCharsConj g (hI g)).restrict fun φ hφ ↦ by
    rw [New.OddPart.layerCharsMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hφ ⊢
    have h := LinearMap.congr_fun (layerCharsStar_comp_conj hI_star g (hI g)) φ
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    rw [h, ← map_add, hφ, map_zero]

/-- **M2 Step 8 (Fitting-ideal eigenspace bound on finite-layer twisted characters, zero `Lib.Tate`).**
Let `I ⊆ Gal(Ω/E)` be conjugation- and `conjGal`-stable and contained in the union of inertia groups
away from `ℓ` and decomposition groups above `ℓ`. Let `g ^ m ∈ layerKer ℓ E b` with `0 < m` and
`a = cyclotomicInv ℓ E O g⁻¹ ^ e` satisfying `a ^ m ≠ 1`. If `φ` generates `layerCharsMinus` over
`O[X]` (`X` acting as `layerMinusConj g`), and `θ` lies in the zeroth Fitting ideal of its
relations with `a ^ m - 1 ∤ θ(a)`, then for `ν ≤ B`,
`length O (layerTwistedHoms ℓ E O e ν b) ≤ addVal O (θ.eval a)`. -/
theorem New.OddPart.length_layerTwistedHoms_le_addVal_eval {ℓ : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O]
    [New.PadicIntegerRing O ℓ] {e ν b B : ℕ} {I : Set Gal(New.Ω / E)} (hνB : ν ≤ B)
    (hI_van : ∀ x ∈ I, x ∈ New.inertiaAbove (New.placesDividing E ℓ)ᶜ ∨
      ∃ A : New.ClosurePlace, A.valuation (ℓ : New.Ω) < 1 ∧ x ∈ New.decompGroup Gal(New.Ω / E) A)
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (g : Gal(New.Ω / E)) {m : ℕ} (hm : 0 < m) (hgm : g ^ m ∈ New.OddPart.layerKer ℓ E b)
    (ha : (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e) ^ m ≠ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star)
    (h_gen : ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star,
      ∃ v : ι → O[X], x = ∑ i,
        aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g)
          (v i) (φ i))
    {θ : O[X]} (hθ : θ ∈ New.Selmer.fittingIdeal
      (New.OddPart.relationsOf
        (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g) φ))
    (h_ndvd : ¬((New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e) ^ m - 1) ∣
      θ.eval (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e)) :
    length O (New.OddPart.layerTwistedHoms ℓ E O e ν b) ≤
      addVal O (θ.eval (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e)) := by
  have hℓ : (ℓ : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  -- Step 1: `layerMinusConj g ^ m = 1` because `g ^ m ∈ layerKer ℓ E b`.
  have hG_pow : New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g ^ m = 1 := by
    have h_conj_pow : ∀ k : ℕ, New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) g (hI g) ^ k =
        New.OddPart.layerCharsConj (g ^ k) (hI (g ^ k)) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        refine LinearMap.ext fun ψ ↦ Subtype.ext (funext fun x ↦ ?_)
        change ψ.1 x = ψ.1 (layerConj ℓ E b (g ^ 0) x)
        refine congrArg ψ.1 (Subtype.ext ?_)
        change (x : Gal(New.Ω / E)) = (g ^ 0)⁻¹ * (x : Gal(New.Ω / E)) * g ^ 0
        simp
      | succ k ih =>
        rw [pow_succ, ih, Module.End.mul_eq_comp]
        refine LinearMap.ext fun ψ ↦ Subtype.ext (funext fun x ↦ congrArg ψ.1 (Subtype.ext ?_))
        change g⁻¹ * ((g ^ k)⁻¹ * (x : Gal(New.Ω / E)) * g ^ k) * g =
          (g ^ (k + 1))⁻¹ * (x : Gal(New.Ω / E)) * g ^ (k + 1)
        rw [pow_succ']; group
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h1 : ((New.OddPart.layerMinusConj hI hI_star g ^ m) x :
        New.OddPart.layerChars ℓ E O b B I) =
        (New.OddPart.layerCharsConj g (hI g) ^ m) x := by
      rw [New.OddPart.layerMinusConj, Module.End.pow_restrict]; rfl
    rw [h1, h_conj_pow m]
    refine Subtype.ext (funext fun y ↦ ?_)
    change x.1.1 (layerConj ℓ E b (g ^ m) y) = x.1.1 y
    have hy : layerConj ℓ E b (g ^ m) y =
        (⟨g ^ m, hgm⟩ : New.OddPart.layerKer ℓ E b)⁻¹ * y * ⟨g ^ m, hgm⟩ := Subtype.ext rfl
    rw [hy, layerChars_apply_conj]
  -- Step 2: Apply the pure DVR Fitting-ideal eigenspace bound to `layerCharsMinus`.
  have h_kill : ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star,
      ((ℓ : O) ^ B) • x = 0 := fun x ↦
    Subtype.ext (Subtype.ext (funext fun y ↦ funext fun u ↦
      New.smul_quot_eq_zero_of_dvd dvd_rfl (x.1.1 y u)))
  have h_eig := length_ker_sub_le_addVal_eval_of_pow_eq_one
    (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g)
    (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e) φ h_gen hm hG_pow ha (pow_ne_zero B hℓ)
    h_kill hθ h_ndvd
  -- Step 3: Embed `layerTwistedHoms ℓ E O e ν b` into `ker (layerMinusConj g - a)` via `O/ℓ^ν ↪ O/ℓ^B`.
  have h_span_le : Ideal.span {(ℓ : O) ^ ν} ≤
      Submodule.comap (LinearMap.lsmul O O ((ℓ : O) ^ (B - ν))) (Ideal.span {(ℓ : O) ^ B}) :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 (by
      change (ℓ : O) ^ B ∣ (ℓ : O) ^ (B - ν) * (ℓ : O) ^ ν
      rw [← pow_add, Nat.sub_add_cancel hνB]))
  let incl : New.QuotSpan ((ℓ : O) ^ ν) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B) :=
    Submodule.mapQ _ _ (LinearMap.lsmul O O ((ℓ : O) ^ (B - ν))) h_span_le
  have h_incl_inj : Function.Injective incl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | _ t =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
      change (ℓ : O) ^ B ∣ (ℓ : O) ^ (B - ν) * t at hx
      rw [← Nat.sub_add_cancel hνB, pow_add, Nat.add_sub_cancel,
        mul_dvd_mul_iff_left (pow_ne_zero _ hℓ)] at hx
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 hx)
  let lift : New.OddPart.layerTwistedHoms ℓ E O e ν b →ₗ[O]
      New.OddPart.layerChars ℓ E O b B I :=
    { toFun := fun χ ↦ ⟨fun x u ↦ incl (χ.1 x u), by
        obtain ⟨h1, h2, -, -, h5, h6⟩ := χ.2
        refine ⟨h1.comp fun m u ↦ incl (m u), fun x y ↦ ?_, fun x hx ↦ ?_⟩
        · funext u; simp only [h2 x y, Pi.add_apply, map_add]
        · funext u
          rcases hI_van _ hx with hx' | ⟨A, hA, hxA⟩
          · simp only [h5 x hx', Pi.zero_apply, map_zero]
          · simp only [h6 A hA x hxA, Pi.zero_apply, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add incl _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_smul incl _ _) }
  have h_lift_mem : ∀ χ, lift χ ∈ New.OddPart.layerCharsMinus hI_star := fun χ ↦ by
    obtain ⟨-, -, -, h4, -, -⟩ := χ.2
    rw [New.OddPart.layerCharsMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    refine Subtype.ext (funext fun x ↦ funext fun u ↦ ?_)
    change incl (χ.1 (layerStar ℓ E b x) u) + incl (χ.1 x u) = 0
    rw [h4 x (layerStar ℓ E b x) rfl, Pi.neg_apply, map_neg, neg_add_cancel]
  let emb : New.OddPart.layerTwistedHoms ℓ E O e ν b →ₗ[O]
      ker (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g -
        algebraMap O (Module.End O _) (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e)) :=
    (lift.codRestrict _ h_lift_mem).codRestrict _ fun χ ↦ by
      obtain ⟨-, -, h3, -, -, -⟩ := χ.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
      refine Subtype.ext (Subtype.ext (funext fun x ↦ funext fun u ↦ ?_))
      change incl (χ.1 (layerConj ℓ E b g x) u) =
        (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e) • incl (χ.1 x u)
      rw [h3 g⁻¹ x (layerConj ℓ E b g x) (by simp [layerConj]), Pi.smul_apply, map_smul]
  have h_emb_inj : Function.Injective emb := fun χ ψ h ↦ by
    refine Subtype.ext (funext fun x ↦ funext fun u ↦ h_incl_inj ?_)
    exact congrFun (congrFun (congrArg (fun z ↦ z.1.1.1) h) x) u
  exact (Module.length_le_of_injective emb h_emb_inj).trans h_eig

-- Note: `HasLayerFittingBound` and `ERH.target2_oddClasses_of_layer_fitting` were removed as
-- superseded by `New.OddPart.length_layerTwistedHoms_le_addVal_eval` +
-- `ERH.target2_oddClasses_of_two_and_odd_bounds` (called directly by `OddClasses.lean`).

end M2LayerFitting
