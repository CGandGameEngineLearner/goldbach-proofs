import New.Congruences.FirstOrder.OddClasses

/-!
# The relative symbol of a CM field that is unramified over its real subfield

Let `E` be a CM field whose integers contain an element `y` with `y - ȳ` a unit
(`New.HasUnitSubStar E`; the fields `P.E s` of the tower contain the `5040`-th roots of unity and
satisfy it). Then no finite place of `E` is ramified over `F = E⁺`, and the quadratic symbol `η` of
`E/F` with the primes over `ℓ` removed (`New.OddPart.IsRelSymbol ℓ E η`) vanishes exactly at the
ideals that are not prime to `ℓ`.

* `New.OddPart.q_ne_below_of_star_eq`: a place fixed by the conjugation has a residue field
  strictly larger than that of the place below it;
* `IsRelSymbol.apply_ne_zero_of_notMem`, `IsRelSymbol.apply_eq_zero_iff_mem`: `η v = 0` exactly
  for the primes `v` over `ℓ`;
* `IsRelSymbol.apply_ne_zero_of_forall_notMem`: `η I ≠ 0` for `I` prime to `ℓ`;
* `IsRelSymbol.le_of_natCast_mem_of_sup_iff`, `IsRelSymbol.natCast_mem_of_le_of_sup_iff`: a modulus
  `m` with `I + m = 1 ↔ η I ≠ 0` is divisible exactly by the primes over `ℓ`;
* `IsRelSymbol.apply_span_eq_one_of_pos`: the full symbol is `1` on the principal ideals with a
  totally positive generator (its conductor is the product of the real places).

For `ERH.DasguptaKakdeOddInput`: the level of the ray class characters of the layer
`E(μ_{ℓ^b})/F` is supported over `ℓ`, so that the Stickelberger element of the layer is depleted
at the primes over `ℓ` only (fields `theta`, `analytic` of `RibetLayerPresentation`; Dasgupta–Kakde,
*Ann. of Math.* 197 (2023), §8.3).
-/

open NumberField

namespace New.OddPart

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "F" => maximalRealSubfield E

/-- **No finite place is ramified** in `E/E⁺` when some integer `y` of `E` has `y - ȳ` a unit: a
place `w` fixed by the conjugation has a residue field strictly larger than the place below. -/
theorem q_ne_below_of_star_eq [HasUnitSubStar E] {w : FinPlace E} (hw : star w = w) :
    w.q ≠ (w.below F).q := by
  intro hq
  obtain ⟨u, hu⟩ := HasUnitSubStar.exists_isUnit_sub_star (E := E)
  have hle : (w.below F).asIdeal ≤ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) := le_rfl
  let f : 𝓞 F ⧸ (w.below F).asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 E)) hle
  have hinj : Function.Injective f := Ideal.quotientMap_injective' le_rfl
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = Nat.card (𝓞 F ⧸ (w.below F).asIdeal) := by
    have h1 : w.q = Nat.card (𝓞 E ⧸ w.asIdeal) := by
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h2 : (w.below F).q = Nat.card (𝓞 F ⧸ (w.below F).asIdeal) := by
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [← h1, ← h2, hq]
  have hfin : Finite (𝓞 E ⧸ w.asIdeal) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact (zero_lt_one.trans w.one_lt_q).ne')
  have hsurj : Function.Surjective f :=
    (Function.Injective.bijective_of_nat_card_le hinj hcard.le).2
  obtain ⟨y', hy'⟩ := hsurj (Ideal.Quotient.mk _ u)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have h_mem : u - algebraMap (𝓞 F) (𝓞 E) y ∈ w.asIdeal := Ideal.Quotient.eq.1 hy'.symm
  have h_star_mem : star (u - algebraMap (𝓞 F) (𝓞 E) y) ∈ w.asIdeal :=
    mem_star_place.1 (by rwa [hw])
  have hy_star : star (algebraMap (𝓞 F) (𝓞 E) y) = algebraMap (𝓞 F) (𝓞 E) y :=
    Subtype.ext (mem_maximalRealSubfield_iff_star_eq.1 (y : F).property)
  have h_diff : u - star u ∈ w.asIdeal := by
    have h := w.asIdeal.sub_mem h_mem h_star_mem
    rw [star_sub, hy_star] at h
    simpa using h
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h_diff hu)

/-- The relative symbol does not vanish at a prime that does not divide `ℓ`. -/
theorem IsRelSymbol.apply_ne_zero_of_notMem [HasUnitSubStar E] {ℓ : ℕ}
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η) (v : FinPlace F)
    (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : η v.asIdeal ≠ 0 := by
  obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap F E) v
  by_cases h_split : star w ≠ w
  · rw [hη.apply_of_split w hv h_split]
    exact one_ne_zero
  · rw [not_not] at h_split
    rw [hη.apply_of_inert w hv h_split (q_ne_below_of_star_eq h_split)]
    decide

/-- **The relative symbol vanishes exactly at the primes over `ℓ`.** -/
theorem IsRelSymbol.apply_eq_zero_iff_mem [HasUnitSubStar E] {ℓ : ℕ}
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η) (v : FinPlace F) :
    η v.asIdeal = 0 ↔ (ℓ : 𝓞 F) ∈ v.asIdeal :=
  ⟨fun h ↦ by_contra fun hv ↦ hη.apply_ne_zero_of_notMem v hv h, hη.apply_of_dvd v⟩

/-- The relative symbol does not vanish on the ideals with no prime factor over `ℓ`. -/
theorem IsRelSymbol.apply_ne_zero_of_forall_notMem [HasUnitSubStar E] {ℓ : ℕ}
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (h_no : ∀ v : FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal → ¬v.asIdeal ∣ I) : η I ≠ 0 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ J hJ =>
    obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ
    rw [map_one]
    exact one_ne_zero
  | h₃ J P hJ hP ih =>
    let v : FinPlace F := ⟨P, (Ideal.prime_iff_isPrime hP.ne_zero).1 hP, hP.ne_zero⟩
    have hv_l : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ h_no v h (dvd_mul_right P J)
    rw [map_mul]
    exact mul_ne_zero (hη.apply_ne_zero_of_notMem v hv_l)
      (ih hJ fun u hu hd ↦ h_no u hu (hd.mul_left P))

/-- A modulus `m` such that `η I ≠ 0` exactly for the ideals prime to `m` is contained in every
prime over `ℓ`. -/
theorem IsRelSymbol.le_of_natCast_mem_of_sup_iff {ℓ : ℕ}
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η) {m : Ideal (𝓞 F)}
    (hsup : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ η I ≠ 0)) (v : FinPlace F)
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) : m ≤ v.asIdeal := by
  by_contra hle
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have h1 : v.asIdeal ⊔ m = ⊤ := by
    by_contra hne
    have h2 : v.asIdeal = v.asIdeal ⊔ m := hmax.eq_of_le hne le_sup_left
    exact hle (le_sup_right.trans h2.ge)
  exact (hsup _ v.ne_bot).1 h1 (hη.apply_of_dvd v hv)

/-- A modulus `m` such that `η I ≠ 0` exactly for the ideals prime to `m` is divisible only by
primes over `ℓ`. -/
theorem IsRelSymbol.natCast_mem_of_le_of_sup_iff [HasUnitSubStar E] {ℓ : ℕ}
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η) {m : Ideal (𝓞 F)}
    (hsup : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ η I ≠ 0)) (v : FinPlace F)
    (hv : m ≤ v.asIdeal) : (ℓ : 𝓞 F) ∈ v.asIdeal := by
  refine (hη.apply_eq_zero_iff_mem v).1 (by_contra fun h ↦ ?_)
  have h1 : v.asIdeal ⊔ m = ⊤ := (hsup _ v.ne_bot).2 h
  rw [sup_eq_left.2 hv] at h1
  exact v.isPrime.ne_top h1

/-- **The full quadratic symbol of an unramified `E/E⁺` is trivial on the principal ideals with
a totally positive generator.** -/
theorem IsRelSymbol.apply_span_eq_one_of_pos [HasUnitSubStar E] [Algebra E Ω]
    {ε : Ideal (𝓞 F) →* ℤ} (hε : IsRelSymbol 1 E ε) (α : 𝓞 F) (hα : α ≠ 0)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ (α : F)) : ε (Ideal.span {α}) = 1 := by
  obtain ⟨m, hm, hm_zero, hm_span⟩ := exists_relSymbol_modulus hε
  have hm_top : m = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hmM⟩ := Ideal.exists_le_maximal m hne
    have hMbot : M ≠ ⊥ := fun h ↦ hm (le_bot_iff.1 (h ▸ hmM))
    let v : FinPlace F := ⟨M, hM.isPrime, hMbot⟩
    have h0 : ε v.asIdeal = 0 := (hm_zero _ hMbot).2 (by
      rw [sup_eq_left.2 hmM]
      exact hM.ne_top)
    exact hε.apply_ne_zero_of_notMem v (natCast_one_notMem _) h0
  exact hm_span α hα (by rw [hm_top]; exact Submodule.mem_top) hpos

end New.OddPart
