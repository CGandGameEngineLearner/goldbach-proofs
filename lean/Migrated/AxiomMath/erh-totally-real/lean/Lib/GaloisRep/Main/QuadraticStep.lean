import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.ClassField.Grunwald
import Lib.GaloisRep.Main.QuarticCharacter

/-!
# Split places over ℚ(√−d) and quadratic steps with prescribed splitting

Let `K = ℚ(√-d)` (`New.QuadField` d, d ≡ 3 mod 4). For a CM field `E` containing `K`, we study the
places of `E` above split places of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`). For
stably unramified `E`, above each such place of `K` one can be chosen so that neither it nor its
conjugate equals one of two given places. We also construct a quadratic step `E'` over any stably
unramified CM field `E` (`New.HasPrimitiveRoot5040`: `E` contains a primitive 5040th root of unity).
The field `E'` contains `ℚ(√-D)` and has prescribed behaviour at the places over a given integer
`n`.

## Main definitions and results

* `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below`: such a place differs from its complex
  conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`: if E satisfies
  `New.HasPrimitiveRoot5040`, each such place of K has a place of E above it such that neither it
  nor its conjugate equals one of two given places.
* `New.GaloisRep.exists_isQuadraticStep`, `New.GaloisRep.exists_isStep_hasQuadSubfield`: the step
  `E' = stepField χ`, for a character `χ` of `Gal(Ω/E)`, with the idele character of `χ`
  (`New.GaloisRep.IsQuadraticStep`).

Notions from other files:
* `New.GaloisRep.IsSplitPrimeToDisc`: The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b,
  b ∈ ℤ, that is coprime to its conjugate x̄.
* `New.IsStep`: A step `E'/E`: `E` is stably unramified, and `E'` is a CM field Galois over `E` of
  prime degree.
* `New.QZChar`: Continuous characters of a group with values in `New.QZ` = ℚ/ℤ; `QZ.mk r` is the
  class of `r : ℚ`, so `QZ.mk 2⁻¹` is `1 / 2`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

namespace New.GaloisRep

/-!
## Places above split primes of ℚ(√−d)

`star w` is the complex conjugate of a place `w`, `New.FinPlace.q w` its norm and
`New.FinPlace.below w` the place below it; `w.IsSplit` says that `star w ≠ w`.
-/

section SplitPlaceCount

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]
  {w : FinPlace E}

/-- A place `w` of `E` above a split place of `ℚ(√−d)` prime to `d`
(`New.GaloisRep.IsSplitPrimeToDisc`) is split: it differs from its complex conjugate. -/
lemma IsSplitPrimeToDisc.isSplit_of_below (hw : IsSplitPrimeToDisc (w.below (QuadField d))) :
    w.IsSplit := by
  grind [below_star, isSplit_and_prime_q]

/-- For a finite set S of finite places of the CM field E and a nonzero natural number ℓ, almost all
finite places w satisfy three conditions. Neither w nor its complex conjugate lies in S, and ℓ does
not lie in the prime ideal of w. -/
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem,
    (finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem] with w h h_star h_ℓ
  exact ⟨h, by simpa using h_star, h_ℓ⟩

/-- Let E be stably unramified (`New.StablyUnramified`) and contain K = ℚ(√−d), let u be a split
place of K prime to d (`New.GaloisRep.IsSplitPrimeToDisc`), and let a, b be places of E. Then some
place v of E lies above u such that neither v nor its conjugate equals a or b. -/
lemma IsSplitPrimeToDisc.exists_place_above_ne [StablyUnramified E]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  -- A place `x` above the prime `u.q` whose conjugates avoid `a` and `b` lies above `u` or above
  -- `star u`; in the second case take `star x`.
  obtain ⟨-, hp, h_over⟩ := hu.isSplit_and_prime_q
  obtain ⟨x, hx, hxa, hxa', hxb, hxb'⟩ := StablyUnramified.exists_place_ne u.q hp a b
  have hx_below : (u.q : 𝓞 (QuadField d)) ∈ (x.below (QuadField d)).asIdeal := by
    have h_mem : algebraMap (𝓞 (QuadField d)) (𝓞 E) (u.q : 𝓞 (QuadField d)) ∈ x.asIdeal := by
      simpa using hx
    exact h_mem
  rcases (h_over (x.below _)).mpr hx_below with h | h
  · exact ⟨x, h, hxa, hxa', hxb, hxb'⟩
  · refine ⟨star x, by rw [below_star, h, star_star], hxa', by rwa [star_star], hxb',
      by rwa [star_star]⟩

end SplitPlaceCount

/-!
## Existence of a quadratic step

`New.QZChar.stepField χ` is the field cut out by the character `symmetrise χ : g ↦ χ g + χ gᶜ`,
where `gᶜ` is the conjugate of `g` by complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ
into which `E` is embedded (`EmbeddedNumberField E`).
-/

section QuadraticStep

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Nat ZMod decompGroup QZChar
  Cohomology QuadField algebraMap

/-- For `R ≠ 0` divisible by `4` and `n ≠ 0` there is `D ≡ -1 (mod R)` that is a norm `α * star α`
from `𝓞 E` and such that `-D` is a uniformiser at some place `P` prime to `n`. -/
lemma exists_norm_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) := by
  obtain ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  -- With `b` the odd part of `R`, the norm `C` of `1 + 2 * b * ω` is odd and `1` mod `b`, so it is
  -- prime to `R`; moreover it is `3` mod `4`.
  obtain ⟨j, b, hb_odd, hRb⟩ := exists_eq_two_pow_mul_odd hR
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC4 : C % 4 = 3 := by grind
  have hC : C.Coprime R := by cases j <;> simp [hRb, C, coprime_mul_iff_right, parity_simps]
  -- Dirichlet: a large prime `q` with `C * q ≡ -1 (mod R)`. Then `q ≡ 1 (mod 4)`, so `q` is a sum
  -- of two squares, the norm of some `s + t * i`.
  have : NeZero R := ⟨hR⟩
  obtain ⟨q, hq_large, hq, hq_mod⟩ : ∃ q > C * n * absNorm (differentIdeal ℤ (𝓞 E)),
      q.Prime ∧ (q : ZMod R) = (-unitOfCoprime C hC)⁻¹ :=
    forall_exists_prime_gt_and_eq_mod (-unitOfCoprime C hC)⁻¹.isUnit _
  have hD : R ∣ C * q + 1 :=
    (natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have : Fact q.Prime := ⟨hq⟩
  -- `4` divides `C * q + 1` and `C ≡ 3 (mod 4)`, so `q ≡ 1 (mod 4)`.
  have hq_mod_four : q % 4 ≠ 3 := by grind [h4.trans hD, Nat.mul_mod C q 4]
  obtain ⟨s, t, hst⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q := Prime.sq_add_sq hq_mod_four
  -- A place `P` over `q`; being large, `q` divides none of `C`, `n` and the norm of the different.
  obtain ⟨P, hP⟩ := FinPlace.exists_natCast_mem E q
  obtain ⟨⟨hCP, hnP⟩, h_different⟩ :
      (↑C ∉ P.asIdeal ∧ ↑n ∉ P.asIdeal) ∧ ↑(absNorm (differentIdeal ℤ (𝓞 E))) ∉ P.asIdeal := by
    simpa [hq.dvd_mul, ← P.natCast_mem_iff_dvd hP, hn, C, NeZero.ne] using
      fun h ↦ eq_zero_of_dvd_of_lt h hq_large
  refine ⟨C * q, (1 + 2 * b * ω) * (s + t * i), P, hD, ?_, hnP, ?_⟩
  · -- The norm is multiplicative: `1 + 2 * b * ω` has norm `C` and `s + t * i` has norm `q`.
    have h_star : star ((1 + 2 * (b : 𝓞 E) * ω) * (s + t * i)) =
        (1 + 2 * (b : 𝓞 E) * star ω) * (s - t * i) := by simp [hi_star, sub_eq_add_neg]
    rw [h_star]
    push_cast [C, ← hst]
    linear_combination ((s : 𝓞 E) ^ 2 - (t : 𝓞 E) ^ 2 * i * i) *
        (2 * (b : 𝓞 E) * hω_trace + 4 * (b : 𝓞 E) ^ 2 * hω_norm) -
      (1 + 2 * (b : 𝓞 E) + 8 * (b : 𝓞 E) ^ 2) * (t : 𝓞 E) ^ 2 * hi_sq
  · -- `q` is unramified at `P`, since otherwise `P` would divide the different.
    have h_unram : ↑q ∉ P.asIdeal ^ 2 :=
      fun hq2 ↦ h_different (le_of_dvd (dvd_differentIdeal_of_mem_sq hq2) (absNorm_mem _))
    have hq_val : P.intValuation q = WithZero.exp (-1) := by
      simp [hP, h_unram, intValuation_eq_exp_neg_multiplicity,
        multiplicity_eq_of_dvd_of_not_dvd (k := 1), NeZero.ne]
    refine (valuation_of_algebraMap ..).trans ?_
    simp [hCP, hq_val]

/-- If `c ^ 2` lies in `E`, then every `g ∈ Gal(Ω/E)` sends `c` to `c` or to `-c`. -/
lemma apply_sqrt_eq_or_eq_neg {E : Type*} [Field E] [Algebra E Ω] (g : Gal(Ω/E)) {c : Ω}
    {x : E} (hc : c ^ 2 = algebraMap E Ω x) :
    g c = c ∨ g c = -c :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by simp [← map_pow, hc])

open scoped Classical in
/-- The quadratic character of `E(b)`, where `b ≠ 0` and `b ^ 2 ∈ E`: its value at `g` is `0` if
`g b = b` and `1 / 2` otherwise. -/
lemma exists_qzChar_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E] {b : Ω} {x : E}
    (hb : b ^ 2 = algebraMap E Ω x) (hb0 : b ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      2 • χ = 0 ∧ ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹ := by
  have h_half_add : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 := by
    simpa [two_smul] using (addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)).left
  -- `g ↦ g b` takes only the values `b` and `-b`, and `g b = -b` multiplies like a sign.
  have h_cocycle (g h : Gal(Ω/E)) :
      (if (g * h) b = b then 0 else QZ.mk 2⁻¹) =
        (if g b = b then 0 else QZ.mk 2⁻¹) + if h b = b then 0 else QZ.mk 2⁻¹ := by
    cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg h hb <;>
      simp [*, neg_eq_self]
  let χ : QZChar Gal(Ω/E) :=
    ⟨fun g ↦ if g b = b then 0 else .mk 2⁻¹,
      ((isLocallyConstant_smul b).comp fun c ↦ if c = b then 0 else QZ.mk 2⁻¹).continuous,
      fun g h ↦ by simpa using h_cocycle g h⟩
  refine ⟨χ, ?_, fun g ↦ rfl⟩
  ext
  simp [χ, ite_add_ite, h_half_add, two_smul]

/-- Local test: let `A` be a place of `Ω` over the place `w` of `E`. If `c ^ 2 = x` and
`1 - x * u ^ 2` lies in a power of `w` that does not contain `4`, then the decomposition group at
`A` fixes `c`. -/
lemma apply_sqrt_eq_self_of_mem_pow {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace}
    {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ} (hk : 4 ∉ w.asIdeal ^ k) {g : Gal(Ω/E)}
    (hg : g ∈ decompGroup Gal(Ω/E) A) {c : Ω} {x u : 𝓞 E} (hc : c ^ 2 = algebraMap E Ω x)
    (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) :
    g c = c := by
  refine (apply_sqrt_eq_or_eq_neg g hc).resolve_right fun h_neg ↦ ?_
  -- Otherwise `g` exchanges `a = 1 + c * u` and `a' = 1 - c * u`, so these have the same valuation.
  let a : Ω := 1 + c * algebraMap E Ω u
  let a' : Ω := 1 - c * algebraMap E Ω u
  have h_swap : g • a = a' := by simp [a, a', h_neg, sub_eq_add_neg]
  have h_val : A.valuation a' = A.valuation a := by rw [← h_swap]; exact val_smul hg a
  have h_two : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le h_val.le le_rfl
  -- Since `(a' + a) ^ 2 = 4` and `a * a' = 1 - x * u ^ 2`, this forces `4 ∈ w ^ k`.
  have h_sum : algebraMap E Ω (4 : 𝓞 E) = (a' + a) * (a' + a) := by norm_num [a, a', map_ofNat]
  have h_prod : algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E) = a * a' := by
    simp [a, a', ← hc]
    ring
  have h_four : A.valuation (algebraMap E Ω (4 : 𝓞 E)) ≤
      A.valuation (algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E)) := by
    simpa only [h_sum, h_prod, _root_.map_mul, h_val] using mul_le_mul' h_two h_two
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := E)] at hk hu
  exact hk (((hA.isEquiv ..).mp h_four).trans hu)

/-- Gluing at the places over `n`: let `α * star α = D` with `D ≡ -1 (mod w ^ k)` for all `w ∣ n`.
Then there is a nonzero real `t` such that at every `w ∣ n` either `α * t` is the inverse of a
square modulo `w ^ k`, or `star w = w` and `w` is prime to `2 * α * t`. -/
lemma exists_real_twist {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    {n k D : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {α : 𝓞 E} (hα : α * star α = D)
    (hD : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E,
      t ≠ 0 ∧ star t = t ∧
      ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
        (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
        star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by
  obtain ⟨i, hi, -⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  -- Order the places to pick one of each pair `w ≠ star w`, and choose `s ≡ α` at the larger one
  -- and `s ≡ 1` at the other places over `n`, modulo `w ^ k`.
  obtain ⟨_, -⟩ := exists_wellFoundedLT (FinPlace E)
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, h_mod⟩ : ∃ s : 𝓞 E, ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      s - (if star w < w then α else 1) ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := (finite_natCast_mem n).toFinset) asIdeal
      (fun _ ↦ k) (by simp [prime]) (by grind [asIdeal_inj]) fun w ↦ if star w.val < w then α else 1
  have h_pow_le (w : FinPlace E) : w.asIdeal ^ k ≤ w.asIdeal := pow_le_self hk
  have h_mod_star (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) :
      star s - (if w < star w then star α else 1) ∈ w.asIdeal ^ k := by
    simpa [starRingEnd_apply, apply_ite star] using le_comap_pow _ k (h_mod (star w) (by simpa))
  by_cases hs0 : s = 0
  · -- This happens only if no place divides `n`, for `s ≡ 1` at one of `w`, `star w`.
    refine ⟨1, one_ne_zero, star_one _, fun w hw ↦ absurd ?_ (one_notMem w.asIdeal)⟩
    grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w (h_mod w hw), h_pow_le w (h_mod_star w hw),
      star_zero]
  refine ⟨s * star s, by simpa, by simp [mul_comm], fun w hw ↦ ?_⟩
  specialize hD w hw
  specialize h_mod w hw
  specialize h_mod_star w hw
  rcases lt_trichotomy w (star w) with hlt | heq | hgt
  · -- `s ≡ 1` and `star s ≡ star α`, so `α * t ≡ D ≡ -1 = i ^ 2`.
    refine .inl ⟨i, ?_⟩
    grind [=_ Quotient.eq_zero_iff_mem, congrArg (Ideal.Quotient.mk (w.asIdeal ^ k)) hi]
  · refine .inr ⟨heq.symm, fun h ↦ one_notMem w.asIdeal ?_, fun h_two ↦ ?_⟩
    · -- `s ≡ star s ≡ 1`, so `α * t * star α ≡ D ≡ -1` is not in `w`.
      grind [=_ Quotient.eq_zero_iff_mem, h_pow_le w hD, h_pow_le w h_mod, h_pow_le w h_mod_star]
    · exact HasPrimitiveRoot5040.isSplit_of_two_mem h_two heq.symm
  · -- `s ≡ α` and `star s ≡ 1`, so `α * t * star α ^ 2 ≡ D ^ 2 ≡ 1`.
    exact .inl ⟨star α, by grind [=_ Quotient.eq_zero_iff_mem]⟩

/-- For `R ≠ 0` divisible by `4` and `n ≠ 0`, in a stably unramified CM field there is
`D ≡ -1 (mod R)` that is a sum `a₀ ^ 2 + b₁ ^ 2` of two squares of real integers, such that `-D` is
a uniformiser at some place `P` prime to `n`, and `a₀ ≡ 0`, `b₁ ≡ 1` at the places above `2`.
Here `D = C q` with `C = (1 + b) ^ 2 + 7 b ^ 2` (`b` the odd part of `R`) and `q ≡ 1 (mod 4)` a
prime, a sum of two squares of rational integers. -/
lemma exists_sq_add_sq_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [StablyUnramified E] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (a₀ b₁ : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ star a₀ = a₀ ∧ star b₁ = b₁ ∧ a₀ ^ 2 + b₁ ^ 2 = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) ∧
      ∀ w : FinPlace E, (2 : 𝓞 E) ∈ w.asIdeal → a₀ ∈ w.asIdeal ∧ b₁ - 1 ∈ w.asIdeal := by
  obtain ⟨ρ, hρ_star, hρ_sq⟩ := StablyUnramified.exists_real_sq_eq_seven (E := E)
  -- With `b` the odd part of `R`, `C = (1 + b) ^ 2 + 7 b ^ 2` is odd and `1` mod `b`, so it is
  -- prime to `R`; moreover it is `3` mod `4`.
  obtain ⟨j, b, hb_odd, hRb⟩ := exists_eq_two_pow_mul_odd hR
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC4 : C % 4 = 3 := by grind
  have hC : C.Coprime R := by cases j <;> simp [hRb, C, coprime_mul_iff_right, parity_simps]
  -- Dirichlet: a large prime `q` with `C * q ≡ -1 (mod R)`. Then `q ≡ 1 (mod 4)`, so `q` is a sum
  -- of two squares.
  have : NeZero R := ⟨hR⟩
  obtain ⟨q, hq_large, hq, hq_mod⟩ : ∃ q > C * n * absNorm (differentIdeal ℤ (𝓞 E)),
      q.Prime ∧ (q : ZMod R) = (-unitOfCoprime C hC)⁻¹ :=
    forall_exists_prime_gt_and_eq_mod (-unitOfCoprime C hC)⁻¹.isUnit _
  have hD : R ∣ C * q + 1 :=
    (natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have : Fact q.Prime := ⟨hq⟩
  have hq_one : q % 4 = 1 := by
    have h_mul := Nat.mul_mod C q 4
    rw [hC4] at h_mul
    have h_dvd : 4 ∣ C * q + 1 := h4.trans hD
    omega
  have hq_odd : Odd q := Nat.odd_iff.2 (by omega)
  obtain ⟨s₀, t₀, hst₀⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q := Prime.sq_add_sq (by omega)
  -- one of the two is even; call it `t`
  obtain ⟨s, t, hst, ht_even, hs_odd⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q ∧ Even t ∧ Odd s := by
    rcases Nat.even_or_odd t₀ with h | h
    · refine ⟨s₀, t₀, hst₀, h, ?_⟩
      by_contra hs
      rw [Nat.not_odd_iff_even] at hs
      exact (Nat.not_even_iff_odd.2 hq_odd) (hst₀ ▸ by simp [hs, h, parity_simps])
    · refine ⟨t₀, s₀, by rw [add_comm]; exact hst₀, ?_, h⟩
      by_contra hs
      rw [Nat.not_even_iff_odd] at hs
      exact (Nat.not_even_iff_odd.2 hq_odd) (hst₀ ▸ hs.pow.add_odd h.pow)
  -- A place `P` over `q`; being large, `q` divides none of `C`, `n` and the norm of the different.
  obtain ⟨P, hP⟩ := FinPlace.exists_natCast_mem E q
  obtain ⟨⟨hCP, hnP⟩, h_different⟩ :
      (↑C ∉ P.asIdeal ∧ ↑n ∉ P.asIdeal) ∧ ↑(absNorm (differentIdeal ℤ (𝓞 E))) ∉ P.asIdeal := by
    simpa [hq.dvd_mul, ← P.natCast_mem_iff_dvd hP, hn, C, NeZero.ne] using
      fun h ↦ eq_zero_of_dvd_of_lt h hq_large
  refine ⟨C * q, ((1 + b : ℕ) : 𝓞 E) * s - ρ * b * t, ((1 + b : ℕ) : 𝓞 E) * t + ρ * b * s, P, hD,
    by simp [hρ_star], by simp [hρ_star], ?_, hnP, ?_, fun w hw ↦ ?_⟩
  · push_cast [C, ← hst]
    linear_combination (b : 𝓞 E) ^ 2 * ((s : 𝓞 E) ^ 2 + (t : 𝓞 E) ^ 2) * hρ_sq
  · -- `q` is unramified at `P`, since otherwise `P` would divide the different.
    have h_unram : ↑q ∉ P.asIdeal ^ 2 :=
      fun hq2 ↦ h_different (le_of_dvd (dvd_differentIdeal_of_mem_sq hq2) (absNorm_mem _))
    have hq_val : P.intValuation q = WithZero.exp (-1) := by
      simp [hP, h_unram, intValuation_eq_exp_neg_multiplicity,
        multiplicity_eq_of_dvd_of_not_dvd (k := 1), NeZero.ne]
    refine (valuation_of_algebraMap ..).trans ?_
    simp [hCP, hq_val]
  · -- above `2`: even natural numbers lie in `w`, and `ρ ≡ 1` since `(ρ - 1) ^ 2 = 2 (4 - ρ)`
    have h_even (m : ℕ) (hm : Even m) : (m : 𝓞 E) ∈ w.asIdeal := by
      obtain ⟨c, rfl⟩ := hm
      rw [← two_mul, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (by simpa using hw)
    have h_odd (m : ℕ) (hm : Odd m) : (m : 𝓞 E) - 1 ∈ w.asIdeal := by
      obtain ⟨c, rfl⟩ := hm
      have h := h_even (2 * c) (even_two_mul c)
      simpa using h
    have hρ_one : ρ - 1 ∈ w.asIdeal := by
      refine w.isPrime.mem_of_pow_mem 2 ?_
      have h_eq : (ρ - 1) ^ 2 = 2 * (4 - ρ) := by linear_combination hρ_sq
      rw [h_eq]
      exact Ideal.mul_mem_right _ _ hw
    have hb1 : Even (1 + b) := by
      rw [add_comm]
      exact hb_odd.add_one
    refine ⟨sub_mem (Ideal.mul_mem_right _ _ (h_even _ hb1))
      (Ideal.mul_mem_left _ _ (h_even t ht_even)), ?_⟩
    have h_eq : ((1 + b : ℕ) : 𝓞 E) * t + ρ * b * s - 1 =
        ((1 + b : ℕ) : 𝓞 E) * t + (ρ - 1) * ((b * s : ℕ) : 𝓞 E) + (((b * s : ℕ) : 𝓞 E) - 1) := by
      push_cast
      ring
    rw [h_eq]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ (h_even _ hb1))
      (Ideal.mul_mem_right _ _ hρ_one)) (h_odd _ (hb_odd.mul hs_odd))

open scoped Classical in
/-- Gluing at the places over `n`: let `ξm = star ξp`, and suppose that at every place over `n` one
of `ξp`, `ξm` is a unit. Then there is a nonzero real `t` such that at every `w ∣ n` either `t` is
congruent modulo `w ^ k` to one of `ξp`, `ξm` that is a unit at `w`, or `star w = w` and
`t ≡ 1` modulo `w ^ k`. -/
lemma exists_real_twist_of_star {E : Type*} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}
    (hn : n ≠ 0) (hk : k ≠ 0) {ξp ξm : 𝓞 E} (h_star : star ξp = ξm)
    (h_unit : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ξp ∉ w.asIdeal ∨ ξm ∉ w.asIdeal) :
    ∃ t : 𝓞 E, t ≠ 0 ∧ star t = t ∧ ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      (ξp ∉ w.asIdeal ∧ t - ξp ∈ w.asIdeal ^ k) ∨ (ξm ∉ w.asIdeal ∧ t - ξm ∈ w.asIdeal ^ k) ∨
      (star w = w ∧ t - 1 ∈ w.asIdeal ^ k) := by
  have h_star' : star ξm = ξp := by rw [← h_star, star_star]
  by_cases h_none : ∀ w : FinPlace E, ↑n ∉ w.asIdeal
  · exact ⟨1, one_ne_zero, star_one _, fun w hw ↦ absurd hw (h_none w)⟩
  -- Order the places to pick one of each pair `w ≠ star w`. At the smaller one `s` is congruent to
  -- one of `ξp`, `ξm` that is a unit there; at the other places over `n`, `s ≡ 1`.
  obtain ⟨_, -⟩ := exists_wellFoundedLT (FinPlace E)
  have : NeZero n := ⟨hn⟩
  let T (w : FinPlace E) : 𝓞 E :=
    if w < star w then (if ξp ∉ w.asIdeal then ξp else ξm) else 1
  have hT_unit (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) : T w ∉ w.asIdeal := by
    simp only [T]
    split_ifs with h1 h2
    · exact (h_unit w hw).resolve_left (not_not.2 h2)
    · exact h2
    · exact one_notMem w.asIdeal
  obtain ⟨s, h_mod⟩ : ∃ s : 𝓞 E, ∀ w : FinPlace E, ↑n ∈ w.asIdeal → s - T w ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := (finite_natCast_mem n).toFinset) asIdeal
      (fun _ ↦ k) (by simp [prime]) (by grind [asIdeal_inj]) fun w ↦ T w.val
  have h_pow_le (w : FinPlace E) : w.asIdeal ^ k ≤ w.asIdeal := pow_le_self hk
  have h_mod_star (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) :
      star s - star (T (star w)) ∈ w.asIdeal ^ k := by
    simpa [starRingEnd_apply] using le_comap_pow _ k (h_mod (star w) (by simpa))
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := not_forall.1 h_none
    exact hT_unit w (not_not.1 hw) (by simpa using h_pow_le w (h_mod w (not_not.1 hw)))
  refine ⟨s * star s, by simpa, by simp [mul_comm], fun w hw ↦ ?_⟩
  have hw_star : ↑n ∈ (star w).asIdeal := by simpa
  have h1 := h_mod w hw
  have h2 := h_mod_star w hw
  -- `s * star s - x * y = (s - x) * star s + x * (star s - y)`
  have h_comb (x y : 𝓞 E) (hx : s - x ∈ w.asIdeal ^ k) (hy : star s - y ∈ w.asIdeal ^ k) :
      s * star s - x * y ∈ w.asIdeal ^ k := by
    have h_eq : s * star s - x * y = (s - x) * star s + x * (star s - y) := by ring
    rw [h_eq]
    exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
  rcases lt_trichotomy w (star w) with hlt | heq | hgt
  · -- `s ≡ ξ` at `w` and `star s ≡ 1`
    have hT : T (star w) = 1 := by simp only [T, star_star, hlt.asymm, ↓reduceIte]
    rw [hT, star_one] at h2
    by_cases hξ : ξp ∉ w.asIdeal
    · have hTw : T w = ξp := by simp only [T, hlt, hξ, not_false_eq_true, ↓reduceIte]
      rw [hTw] at h1
      exact .inl ⟨hξ, by simpa using h_comb ξp 1 h1 h2⟩
    · have hTw : T w = ξm := by simp only [T, hlt, hξ, ↓reduceIte]
      rw [hTw] at h1
      exact .inr (.inl ⟨(h_unit w hw).resolve_left hξ, by simpa using h_comb ξm 1 h1 h2⟩)
  · have hTw : T w = 1 := by simp only [T, ← heq, lt_self_iff_false, ↓reduceIte]
    have hT : T (star w) = 1 := by simp only [T, ← heq, lt_self_iff_false, ↓reduceIte]
    rw [hTw] at h1
    rw [hT, star_one] at h2
    exact .inr (.inr ⟨heq.symm, by simpa using h_comb 1 1 h1 h2⟩)
  · -- `s ≡ 1` at `w` and `star s ≡ star ξ`, where `ξ` is a unit at `star w`
    have hTw : T w = 1 := by simp only [T, hgt.asymm, ↓reduceIte]
    rw [hTw] at h1
    by_cases hξ : ξp ∉ (star w).asIdeal
    · have hT : T (star w) = ξp := by
        simp only [T, star_star, hgt, hξ, not_false_eq_true, ↓reduceIte]
      rw [hT, h_star] at h2
      refine .inr (.inl ⟨fun h ↦ hξ ?_, by simpa using h_comb 1 ξm h1 h2⟩)
      rw [mem_star_place, h_star]
      exact h
    · have hT : T (star w) = ξm := by simp only [T, star_star, hgt, hξ, ↓reduceIte]
      rw [hT, h_star'] at h2
      refine .inl ⟨fun h ↦ (h_unit _ hw_star).resolve_left hξ ?_, by simpa using h_comb 1 ξp h1 h2⟩
      rw [mem_star_place, h_star']
      exact h

/-- A place of `ℚ(√-D)` that contains `(D + 1) / 4` is split and prime to `D`. -/
lemma IsSplitPrimeToDisc.of_mem {D : ℕ} [Fact (D % 4 = 3)] {v : FinPlace (QuadField D)}
    (hv_mem : ↑((D + 1) / 4) ∈ v.asIdeal) :
    IsSplitPrimeToDisc v := by
  -- With `betaK = (1 + √-D) / 2`, the prime `v` contains `betaK * (1 - betaK)`, hence `betaK` or
  -- `betaK - 1`. As `star betaK = 1 - betaK`, each adds up with its conjugate to `1` or `-1`, so it
  -- is coprime to it.
  have h_prod : betaK D * (1 - betaK D) ∈ v.asIdeal := by rwa [betaK_mul_one_sub D]
  obtain hc | hc := v.isPrime.mem_or_mem h_prod
  · -- `b = 0`: `x = betaK` lies in `v`, and `x + star x = 1`
    exact ⟨0, by simpa using hc, 1, 1, by simp⟩
  · -- `b = 1`: `x = betaK - 1` lies in `v`, and `x + star x = -1`
    exact ⟨1, by simpa using neg_mem hc, -1, -1, by simp⟩

/-- The inertia group at a place `A` of `Ω` lies in the decomposition group at `A`. -/
lemma inertiaGroup_le_decompGroup {E : Type*} [Field E] [Algebra E Ω] {A : ClosurePlace} :
    inertiaGroup Gal(Ω/E) A ≤ decompGroup Gal(Ω/E) A :=
  fun _ hg_inertia ↦ hg_inertia.left

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `α * t ∉ w` and `2 ∉ w`. Then the
inertia group at `A` fixes `b`: by `apply_sqrt_eq_self_of_mem_pow` in the first case, and because
`b ^ 2` and `2` are units at `A` in the second. -/
lemma apply_eq_of_mem_inertiaGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
    g b = b := by
  rcases h_local with ⟨u, hu⟩ | ⟨hαt, h2⟩
  · exact apply_sqrt_eq_self_of_mem_pow hA hk (inertiaGroup_le_decompGroup hg) hb hu
  · have h2_val : A.valuation (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.mpr h2
    have hαt_val : A.valuation (algebraMap E Ω ↑(α * t)) = 1 :=
      hA.valuationVia_eq_one_iff.mpr ((valuation_eq_one_iff_notMem ..).mpr hαt)
    have h_fix : g • algebraMap E Ω ↑(α * t) = algebraMap E Ω ↑(α * t) := by simp
    exact inertia_fixes_root_of_unit hg h2_val hb hαt_val h_fix

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `star w = w`, `α * t ∉ w` and
`2 ∉ w`. If `w` is split (`star w ≠ w`), which excludes the second case, then the decomposition
group at `A` fixes `b`. -/
lemma apply_eq_of_mem_decompGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    (h_split : w.IsSplit) {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) :
    g b = b := by
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k :=
    h_local.resolve_right fun ⟨h_star_eq, _⟩ ↦ h_split h_star_eq
  exact apply_sqrt_eq_self_of_mem_pow hA hk hg hb hu

/-- Let `i * i = -1`, let `t ≠ 0` be real, let `α * star α = D`, and let `b ^ 2 = α * t`. Then
`y = (i / t) * b * cmConj b` is a square root of `-D`. -/
lemma sq_eq_neg_natCast_of_sq_eq_mul {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {i α t : 𝓞 E} {D : ℕ} (hi_sq : i * i = -1) (ht : t ≠ 0) (ht_real : star t = t)
    (hα : α * star α = D) {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t)) :
    (algebraMap E Ω (i / t) * b * cmConj b) ^ 2 = algebraMap E Ω (-D : 𝓞 E) := by
  have hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t)) := by
    rw [← map_pow, hb, cmConj_algebraMap]
  simp_rw [mul_pow, hb, hb_conj, ← map_pow, ← _root_.map_mul]
  congr
  field_simp (disch := simp [ht])
  norm_cast
  grind [star_mul]

open scoped Classical in
/-- Let `χ` be the quadratic character of `E(b)` (`hχ`), where `b ≠ 0` and `b ^ 2 = x`, and let
`c ≠ 0` in `E`. Then `symmetrise χ` vanishes at `g` exactly when `g` fixes `c * b * cmConj b`: both
say that `g` has the same sign on `b` and on `cmConj b`. -/
lemma symmetrise_apply_eq_zero_iff {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {χ : QZChar Gal(Ω/E)} {b : Ω} {x : 𝓞 E}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹)
    (hb : b ^ 2 = algebraMap E Ω ↑x)
    (hb0 : b ≠ 0) {c : E} (hc : c ≠ 0) (g : Gal(Ω/E)) :
    (symmetrise χ).val g = 0 ↔
      g (algebraMap E Ω c * b * cmConj b) = algebraMap E Ω c * b * cmConj b := by
  have hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑x) := by
    rw [← map_pow, hb, cmConj_algebraMap]
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg g hb_conj <;>
    simp [*, conjGal, QZChar.comap, neg_eq_self]

open scoped Classical in
/-- Let `E` be a CM field and `χ` the character of `Gal(Ω/E)` that is `0` at the `g` with `g b = b`
and `1 / 2` elsewhere. Let `symmetrise χ` be `g ↦ χ g + χ gᶜ`, where `gᶜ` is the conjugate of `g` by
complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ into which `E` is embedded
(`EmbeddedNumberField E`). Let `P` be a finite place with `n ∉ P`, let `σ` lie in the inertia group
at `placeOver P` (a chosen place of `Ω` over `P`) with `symmetrise χ σ ≠ 0`, and let the subgroup
`H` contain the inertia groups at all places of `Ω` above finite places of `E` prime to `n` of norm
`q` at most that of `P`; then every `g` has some `h ∈ H` with `g * h` in the kernels of both
`symmetrise χ` and `χ`. -/
lemma exists_mul_mem_ker_symmetrise_inf_ker {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {χ : QZChar Gal(Ω/E)} {b : Ω}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹) {n : ℕ} {P : FinPlace E}
    (hnP : ↑n ∉ P.asIdeal) {σ : decompGroup Gal(Ω/E) (placeOver P)}
    (hσ_inertia : σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P))
    (hσ_sym : (symmetrise χ).val σ ≠ 0) {H : Subgroup Gal(Ω/E)}
    (hH : inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ P.q} ⊆ H) (g : Gal(Ω/E)) :
    ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ := by
  -- `H` contains `σ` (inertia over `P`) and `conjGal σ` (inertia over `star P`).
  have hσH : (σ : Gal(Ω/E)) ∈ H := hH ⟨P, by simp [hnP], _, P.isPlaceOver_placeOver, hσ_inertia⟩
  have hσH' : conjGal (σ : Gal(Ω/E)) ∈ H :=
    hH ⟨star P, by simp [hnP], _, P.isPlaceOver_placeOver.conjPlace_star,
      hσ_inertia.conjPlace_conjGal⟩
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  -- membership in `QZChar` is continuity and the cocycle identity, here for the trivial action
  obtain ⟨-, h_mul⟩ := χ.property
  -- The subgroup in the goal is the kernel of `g ↦ (χ g, χ (conjGal g))`, with values in
  -- `{0, 1 / 2} ^ 2`. By `hσ_sym` the images of `σ` and `conjGal σ` are `(1 / 2, 0)` and
  -- `(0, 1 / 2)` in some order, so some `σ ^ a * conjGal σ ^ c` cancels the image of `g`.
  have h_mem (g' : Gal(Ω/E)) :
      g' ∈ ker (symmetrise χ) ⊓ ker χ ↔ χ.val g' = 0 ∧ χ.val (conjGal g') = 0 := by
    change χ.val g' + χ.val (conjGal g') = 0 ∧ χ.val g' = 0 ↔ _
    grind
  obtain ⟨a, c, hac⟩ : ∃ a c : Fin 2,
      g * ((σ : Gal(Ω/E)) ^ (a : ℕ) * conjGal (σ : Gal(Ω/E)) ^ (c : ℕ)) ∈
        ker (symmetrise χ) ⊓ ker χ := by
    revert hσ_sym
    -- The goal becomes a disjunction over the four choices of `a` and `c`; it is a case check over
    -- the values `0` and `1 / 2` of `χ` at `g`, `conjGal g`, `σ` and `conjGal σ`.
    simp [-Subgroup.mem_inf, h_mem, h_mul, QZChar.comap, hχ]
    split_ifs <;> simp [*]
  exact ⟨_, mul_mem (pow_mem hσH a) (pow_mem hσH' c), hac⟩

/-- Let `k` be the norm of the ideal `(4)`. No power `w ^ k` of a finite place `w` contains `4`:
else `N(w) ^ k` would divide the norm of `4`, whose absolute value is `k`, while
`N(w) ^ k ≥ 2 ^ k > k`. -/
lemma four_notMem_pow_absNorm_span_four {E : Type*} [Field E] [NumberField E] (w : FinPlace E) :
    4 ∉ w.asIdeal ^ (span {(4 : 𝓞 E)}).absNorm := by
  intro h_mem
  have h_le : w.q ^ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs ≤ (Algebra.norm ℤ (4 : 𝓞 E)).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem h_mem) (by simp)
  exact not_le.mpr (Nat.lt_pow_self w.one_lt_q) h_le

/-- Let `x ≠ 0` in `𝓞 E` be a uniformiser at the place `P`, and let `y ^ 2 = x`. Then some `σ` in
the inertia group at `placeOver P` (a place of `Ω` over `P`) sends `y` to `-y`. -/
lemma exists_mem_inertiaGroup_smul_eq_neg {E : Type} [Field E] [EmbeddedNumberField E]
    {P : FinPlace E} {x : 𝓞 E} (hx_ne : (x : E) ≠ 0)
    (hP : P.valuation E ↑x = WithZero.exp (-1)) {y : Ω} (hy : y ^ 2 = algebraMap E Ω ↑x) :
    ∃ σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P), σ • y = -y := by
  -- `x` stays a uniformiser of the decomposition field, and inertia is transitive on the square
  -- roots of a uniformiser.
  obtain ⟨h_local, -, h_unif⟩ :=
    P.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/E)
  exact h_local.exists_inertia_smul_eq_of_pow_eq
    (h_unif (π := .mk0 (x : E) hx_ne) (P.isPlaceOver_placeOver.isUniformiser_iff.mpr hP))
    two_pos hy (neg_sq y)

/-- A `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and a natural number `D` form a quadratic step over
`E` for the integer `n`. Here `symmetrise χ` is `g ↦ χ g + χ gᶜ`, with `gᶜ` the conjugate of `g` by
complex conjugation, and `stepField χ`, the fixed field of its kernel, contains `ℚ(√-D)`. -/
structure IsQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [StablyUnramified E] (n : ℕ) (χ : QZChar Gal(Ω/E)) (D : ℕ)
    [HasQuadSubfield D (stepField χ)] : Prop where
  /-- `stepField χ`, with the idele character of `χ`, is a step over `E`. -/
  isStep : IsStep (stepField χ) (ideleChar χ)
  /-- For some `m`, every subgroup that contains the inertia groups at the places prime to `n` of
  norm at most `m` generates `Gal(Ω/E)` together with `ker (symmetrise χ) ⊓ ker χ`. -/
  exists_mul_mem_of_inertiaAbove_subset : ∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
    inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
    ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ
  /-- The places of `stepField χ` over `n` lie over split places of `QuadField D` prime to `D`. -/
  isSplitPrimeToDisc_below : ∀ u : FinPlace (stepField χ), ↑n ∈ u.asIdeal →
    IsSplitPrimeToDisc (u.below (QuadField D))
  /-- At a place over `n`, the decomposition group fixes `stepField χ`. -/
  decompGroup_le_ker_symmetrise : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ)
  /-- At a place over `n`, the inertia group fixes `stepField χ`, and `χ` vanishes on it. -/
  inertiaGroup_le_ker_inf : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ
  /-- At a split place over `n`, the same holds for the whole decomposition group. -/
  decompGroup_le_ker_inf_of_isSplit : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → w.IsSplit → decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) ⊓ ker χ

/-- Let `k` be the norm of the ideal `(8)`. No power `w ^ k` of a finite place `w` contains `8`. -/
lemma eight_notMem_pow_absNorm_span_eight {E : Type*} [Field E] [NumberField E] (w : FinPlace E) :
    8 ∉ w.asIdeal ^ (span {(8 : 𝓞 E)}).absNorm := by
  intro h_mem
  have h_le : w.q ^ (Algebra.norm ℤ (8 : 𝓞 E)).natAbs ≤ (Algebra.norm ℤ (8 : 𝓞 E)).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem h_mem) (by simp)
  exact not_le.mpr (Nat.lt_pow_self w.one_lt_q) h_le

/-- For `E` a stably unramified CM field (`New.StablyUnramified E`) and `n ≠ 0`, there are a
`ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and `D ≡ 3 (mod 4)` with the following properties. The
field `stepField χ`, the fixed field of the kernel of `g ↦ χ g + χ gᶜ` (`gᶜ` is the conjugate of
`g` by complex conjugation), contains `ℚ(√-D)`. Moreover `χ` and `D` form a quadratic step over `E`
for `n` (`New.GaloisRep.IsQuadraticStep`): `stepField χ` is a step over `E` with prescribed
splitting and ramification at the places over `n`.

No square root of `-1` in `E` is used. The character `χ` has order four: it is the restriction to
`Gal(Ω/E)` of the character of a cyclic quartic extension of the maximal real subfield, cut out by
`β` with `β ^ 2 = t (δ + a j y₀)`, where `y₀ ^ 2 = -D`, `j` is purely imaginary and
`δ = -j ^ 2 D = a ^ 2 + b ^ 2` is a sum of two squares of real integers. -/
lemma exists_isQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [StablyUnramified E] (n : ℕ) (hn : n ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsQuadraticStep E n χ D := by
  classical
  -- With `K` the norm of `8`, no `w ^ K` contains `8` or `4`.
  let K : ℕ := (span {(8 : 𝓞 E)}).absNorm
  have hK (w : FinPlace E) : (8 : 𝓞 E) ∉ w.asIdeal ^ K := eight_notMem_pow_absNorm_span_eight w
  have hK4 (w : FinPlace E) : (4 : 𝓞 E) ∉ w.asIdeal ^ K := fun h ↦ hK w (by
    have h8 : (8 : 𝓞 E) = 2 * 4 := by norm_num
    rw [h8]
    exact Ideal.mul_mem_left _ _ h)
  have hK0 : K ≠ 0 := fun h0 ↦ by
    obtain ⟨w, -⟩ := FinPlace.exists_natCast_mem E 2
    have h := hK w
    rw [h0, pow_zero, Ideal.one_eq_top] at h
    exact h trivial
  have h_pow_le (w : FinPlace E) : w.asIdeal ^ K ≤ w.asIdeal := pow_le_self hK0
  have h2n : 2 * n ≠ 0 := by positivity
  -- `j` purely imaginary, prime to `2 * n`, with `-j ^ 2 = x ^ 2 + y ^ 2`
  obtain ⟨j, x, y, hj, hx, hy, hjxy, hj_unit, hx_unit⟩ :=
    StablyUnramified.exists_imaginary_sq_add_sq (E := E) (2 * n) h2n
  -- The modulus makes `D ≡ 3 (mod 4)`, `n ∣ (D + 1) / 4` and `D ≡ -1 (mod w ^ K)` for `w ∣ 2 * n`.
  obtain ⟨D, a₀, b₁, P, ⟨M', hM'⟩, ha₀, hb₁, hab, hnP, hP, h_two⟩ :=
    exists_sq_add_sq_uniformiser E (R := 4 * n * (2 * n) ^ K) (by positivity)
      ((dvd_mul_right 4 n).mul_right _) hn
  have hD4 : Fact (D % 4 = 3) := ⟨by grind⟩
  have hD0 : D ≠ 0 := fun h ↦ by have := hD4.out; omega
  have hD (w : FinPlace E) (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : ↑(D + 1) ∈ w.asIdeal ^ K := by
    simp [hM', pow_mem_pow (w.isPrime.mul_mem_iff_mem_or_mem.mpr hw), mul_mem_left, mul_mem_right]
  have h_or (w : FinPlace E) (hw : ↑(2 * n) ∈ w.asIdeal) : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal := by
    simpa [w.isPrime.mul_mem_iff_mem_or_mem] using hw
  -- `δ = -j ^ 2 * D = a ^ 2 + b ^ 2`
  obtain ⟨a, ha_def⟩ : ∃ a : 𝓞 E, a = x * a₀ - y * b₁ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : 𝓞 E, b = x * b₁ + y * a₀ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝓞 E, δ = -j ^ 2 * D := ⟨_, rfl⟩
  have h_ab : a ^ 2 + b ^ 2 = δ := by
    rw [ha_def, hb_def, hδ]
    linear_combination (x ^ 2 + y ^ 2) * hab - (D : 𝓞 E) * hjxy
  have ha_star : star a = a := by rw [ha_def]; simp [hx, hy, ha₀, hb₁]
  have hb_star : star b = b := by rw [hb_def]; simp [hx, hy, ha₀, hb₁]
  have hδ_star : star δ = δ := by rw [hδ]; simp [hj]
  -- the two conjugate integers `ξp = δ + a j`, `ξm = δ - a j`; one of them is a unit at `w ∣ 2 n`
  have hξ_star : star (δ + a * j) = δ - a * j := by simp [hδ_star, ha_star, hj, sub_eq_add_neg]
  have hD1 (w : FinPlace E) (hw : ↑(2 * n) ∈ w.asIdeal) : (D : 𝓞 E) + 1 ∈ w.asIdeal := by
    simpa using h_pow_le w (hD w (h_or w hw))
  have hDw (w : FinPlace E) (hw : ↑(2 * n) ∈ w.asIdeal) : (D : 𝓞 E) ∉ w.asIdeal := fun h ↦
    one_notMem w.asIdeal (by simpa using sub_mem (hD1 w hw) h)
  have hδw (w : FinPlace E) (hw : ↑(2 * n) ∈ w.asIdeal) : δ ∉ w.asIdeal := fun h ↦ by
    rw [hδ] at h
    rcases w.isPrime.mem_or_mem h with h' | h'
    · exact hj_unit w hw (w.isPrime.mem_of_pow_mem 2 (by simpa using h'))
    · exact hDw w hw h'
  have hξ_unit (w : FinPlace E) (hw : ↑(2 * n) ∈ w.asIdeal) :
      δ + a * j ∉ w.asIdeal ∨ δ - a * j ∉ w.asIdeal := by
    by_cases h2 : (2 : 𝓞 E) ∈ w.asIdeal
    · -- above `2`: `a₀ ≡ 0`, `b₁ ≡ 1`, so `a ≡ -y`; if `δ + a j ∈ w` then `j ≡ -a ≡ y` and
      -- `x ^ 2 = -(j - y) (j + y) - 2 y ^ 2 ∈ w`
      refine .inl fun hξ ↦ hx_unit w h2 (w.isPrime.mem_of_pow_mem 2 ?_)
      obtain ⟨ha₀w, hb₁w⟩ := h_two w h2
      have h1 : j + a ∈ w.asIdeal := by
        have h_eq : j * (j + a) = δ + a * j + j ^ 2 * ((D : 𝓞 E) + 1) := by rw [hδ]; ring
        have h_mem : j * (j + a) ∈ w.asIdeal := by
          rw [h_eq]
          exact add_mem hξ (Ideal.mul_mem_left _ _ (hD1 w hw))
        exact (w.isPrime.mem_or_mem h_mem).resolve_left (hj_unit w hw)
      have h2' : a + y ∈ w.asIdeal := by
        have h_eq : a + y = x * a₀ - y * (b₁ - 1) := by rw [ha_def]; ring
        rw [h_eq]
        exact sub_mem (Ideal.mul_mem_left _ _ ha₀w) (Ideal.mul_mem_left _ _ hb₁w)
      have h3 : j - y ∈ w.asIdeal := by
        have h_eq : j - y = j + a - (a + y) := by ring
        rw [h_eq]
        exact sub_mem h1 h2'
      have h_eq : x ^ 2 = -(j - y) * (j + y) - 2 * y ^ 2 := by linear_combination -hjxy
      rw [h_eq]
      exact sub_mem (Ideal.mul_mem_right _ _ (neg_mem h3)) (Ideal.mul_mem_right _ _ h2)
    · -- away from `2`: the sum `2 δ` is a unit
      by_contra h_both
      rw [not_or, not_not, not_not] at h_both
      have h_sum : 2 * δ ∈ w.asIdeal := by
        have h_eq : 2 * δ = δ + a * j + (δ - a * j) := by ring
        rw [h_eq]
        exact add_mem h_both.1 h_both.2
      exact hδw w hw ((w.isPrime.mem_or_mem h_sum).resolve_left h2)
  obtain ⟨t, ht, ht_real, ht_local⟩ := exists_real_twist_of_star h2n hK0 hξ_star hξ_unit
  -- `j`, `a`, `b` are nonzero: `-D` is not a square in `E`, as it is a uniformiser at `P`
  have hj0 : j ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem E 2
    exact hj_unit w (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (by simpa using hw))
      (zero_mem _)
  have h_nsq (z : E) : z ^ 2 ≠ ((-D : 𝓞 E) : E) := fun hz ↦ by
    have hv := congrArg (P.valuation E) hz
    rw [map_pow, hP] at hv
    have h_log := congrArg WithZero.log hv
    rw [WithZero.log_pow, WithZero.log_exp] at h_log
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h_log
    omega
  have hjE : (j : E) ≠ 0 := by simpa using hj0
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine h_nsq ((b : E) / j) ?_
    have h := congrArg (fun z : 𝓞 E ↦ (z : E)) (h_ab.trans hδ)
    simp only [map_add, map_pow, map_zero, map_mul, map_neg, map_natCast] at h
    field_simp
    simp only [map_neg, map_natCast]
    linear_combination h
  have hb0 : b ≠ 0 := by
    rintro rfl
    refine h_nsq ((a : E) / j) ?_
    have h := congrArg (fun z : 𝓞 E ↦ (z : E)) (h_ab.trans hδ)
    simp only [map_add, map_pow, map_zero, map_mul, map_neg, map_natCast] at h
    field_simp
    simp only [map_neg, map_natCast]
    linear_combination h
  -- `emb` is the inclusion of the integers of `E` in `Ω`
  let emb : 𝓞 E →+* Ω := (algebraMap E Ω).comp (algebraMap (𝓞 E) E)
  have hemb_inj : Function.Injective emb :=
    (algebraMap E Ω).injective.comp RingOfIntegers.coe_injective
  have hemb0 {z : 𝓞 E} (hz : z ≠ 0) : emb z ≠ 0 := (map_ne_zero_iff emb hemb_inj).2 hz
  have hemb_g (g : Gal(Ω/E)) (z : 𝓞 E) : g (emb z) = emb z := g.commutes _
  have hemb_conj (z : 𝓞 E) : cmConj (emb z) = emb (star z) := by
    change cmConj (algebraMap E Ω (z : E)) = algebraMap E Ω ((star z : 𝓞 E) : E)
    rw [cmConj_algebraMap]
    rfl
  -- `y₀ ^ 2 = -D`
  obtain ⟨y₀, hy₀⟩ := Variety.IsAbsIntegrallyClosed.exists_pow_eq 2 (algebraMap E Ω (-D : 𝓞 E))
  have hy₀emb : y₀ ^ 2 = emb (-D) := hy₀
  have hDemb : emb (-D) ≠ 0 := hemb0 (by simpa using hD0)
  have hy₀0 : y₀ ≠ 0 := fun h ↦ hDemb (by rw [← hy₀emb, h]; ring)
  have hy₀_neg : -y₀ ≠ y₀ := fun h ↦ hy₀0 (by linear_combination -h / 2)
  -- `β ^ 2 = t (δ + a j y₀)` and `β' ^ 2 = t (δ - a j y₀)`, with `β β' = t b j y₀`
  have h_id : (t * δ) ^ 2 - (t * a * j) ^ 2 * (-D) = (t * b * j) ^ 2 * (-D) := by
    linear_combination (t ^ 2 * j ^ 2 * (D : 𝓞 E)) * h_ab + t ^ 2 * δ * hδ
  have h_prod : (emb (t * δ) + emb (t * a * j) * y₀) * (emb (t * δ) - emb (t * a * j) * y₀) =
      (emb (t * b * j) * y₀) ^ 2 := by
    have hE := congrArg emb h_id
    simp only [map_sub, map_mul, map_pow] at hE
    simp only [map_mul]
    linear_combination hE - (emb t ^ 2 * emb a ^ 2 * emb j ^ 2 + emb t ^ 2 * emb b ^ 2 * emb j ^ 2) * hy₀emb
  have hc0 : emb (t * b * j) * y₀ ≠ 0 :=
    mul_ne_zero (hemb0 (mul_ne_zero (mul_ne_zero ht hb0) hj0)) hy₀0
  have hv0 : emb (t * a * j) * y₀ ≠ 0 :=
    mul_ne_zero (hemb0 (mul_ne_zero (mul_ne_zero ht ha0) hj0)) hy₀0
  have h_ne : emb (t * δ) + emb (t * a * j) * y₀ ≠ 0 :=
    left_ne_zero_of_mul (h_prod ▸ pow_ne_zero 2 hc0)
  obtain ⟨β, hβ⟩ := Variety.IsAbsIntegrallyClosed.exists_pow_eq 2
    (emb (t * δ) + emb (t * a * j) * y₀)
  have hβ0 : β ≠ 0 := fun h ↦ h_ne (by rw [← hβ, h]; ring)
  obtain ⟨β', hβ'_def⟩ : ∃ β' : Ω, β' = emb (t * b * j) * y₀ / β := ⟨_, rfl⟩
  have h_mul : β * β' = emb (t * b * j) * y₀ := by rw [hβ'_def]; field_simp
  have hβ'0 : β' ≠ 0 := by rw [hβ'_def]; exact div_ne_zero hc0 hβ0
  have hβ' : β' ^ 2 = emb (t * δ) - emb (t * a * j) * y₀ := by
    rw [hβ'_def, div_pow, hβ, ← h_prod]
    field_simp
  have h_cases := quartic_apply_cases hy₀ hβ hβ' h_mul hβ0 hβ'0
  obtain ⟨χ, M, hM0, hM1, hM2, hM3, hχ⟩ := exists_qzChar_of_quartic hy₀ hβ hβ' h_mul hβ0 hβ'0 hv0
  -- complex conjugation negates `y₀` and multiplies `β`, `β'` by a common sign, so `χ gᶜ = χ g`
  have hcy : cmConj y₀ = -y₀ := cmConj_eq_neg_of_sq_eq_neg hD0 (by rw [hy₀emb]; simp [emb])
  have hc_sq : cmConj β ^ 2 = β ^ 2 := by
    rw [← map_pow, hβ, map_add, map_mul cmConj, hemb_conj, hemb_conj, hcy]
    simp [ht_real, hδ_star, ha_star, hj]
  have hc_mul : cmConj β * cmConj β' = β * β' := by
    rw [← map_mul, h_mul, map_mul cmConj, hemb_conj, hcy]
    simp [ht_real, hb_star, hj]
  have hc_cases : (cmConj β = β ∧ cmConj β' = β') ∨ (cmConj β = -β ∧ cmConj β' = -β') := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc_sq with h | h
    · rw [h] at hc_mul
      exact .inl ⟨h, mul_left_cancel₀ hβ0 hc_mul⟩
    · rw [h] at hc_mul
      exact .inr ⟨h, mul_left_cancel₀ hβ0 (by linear_combination -hc_mul)⟩
  have h_conjβ (g : Gal(Ω/E)) : conjGal g β = g β := by
    have h_apply : conjGal g β = cmConj (g (cmConj β)) := rfl
    rw [h_apply]
    rcases hc_cases with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
      rcases h_cases g with ⟨-, hg, -⟩ | ⟨-, hg, -⟩ | ⟨-, hg, -⟩ | ⟨-, hg, -⟩ <;>
      simp [hc, hc', hg]
  have hχ_conj (g : Gal(Ω/E)) : χ.val (conjGal g) = χ.val g := by rw [hχ, hχ, h_conjβ]
  have h_sym_val (g : Gal(Ω/E)) : (symmetrise χ).val g = QZ.ofZMod 4 (2 * M (g β)) := by
    change χ.val g + χ.val (conjGal g) = _
    rw [hχ_conj, hχ, ← map_add, two_mul]
  have h_ofZ {m : ZMod 4} : QZ.ofZMod 4 m = 0 ↔ m = 0 :=
    ⟨fun h ↦ QZ.ofZMod_injective (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  have h21 : (2 * 1 : ZMod 4) ≠ 0 := by decide
  have h22 : (2 * 2 : ZMod 4) = 0 := by decide
  have h23 : (2 * 3 : ZMod 4) ≠ 0 := by decide
  -- `symmetrise χ` vanishes at `g` iff `g` fixes `y₀`
  have h_sym (g : Gal(Ω/E)) : (symmetrise χ).val g = 0 ↔ g y₀ = y₀ := by
    rw [h_sym_val, h_ofZ]
    rcases h_cases g with ⟨hgy, hg, -⟩ | ⟨hgy, hg, -⟩ | ⟨hgy, hg, -⟩ | ⟨hgy, hg, -⟩
    · rw [hg, hM0, hgy]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
    · rw [hg, hM2, hgy]
      exact ⟨fun _ ↦ rfl, fun _ ↦ h22⟩
    · rw [hg, hM1, hgy]
      exact ⟨fun h ↦ absurd h h21, fun h ↦ absurd h hy₀_neg⟩
    · rw [hg, hM3, hgy]
      exact ⟨fun h ↦ absurd h h23, fun h ↦ absurd h hy₀_neg⟩
  have hχ_ker {g : Gal(Ω/E)} (hg : g β = β) : g ∈ ker χ := by
    change χ.val g = 0
    rw [hχ, hg, hM0, map_zero]
  -- The local test with `1 - (-D) * 1 ^ 2 = D + 1`: decomposition groups over `2 * n` fix `y₀`.
  have h_dec {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w)
      (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) := by
    exact fun g hg ↦ (h_sym g).mpr <|
      apply_sqrt_eq_self_of_mem_pow hA (hK4 w) hg hy₀ (u := 1) (by simpa [add_comm] using hD w hw)
  -- As `-D` is a uniformiser at `P`, some `σ` in the inertia group over `P` sends `y₀` to `-y₀`.
  obtain ⟨σ, hσ_inertia, hσ⟩ :=
    exists_mem_inertiaGroup_smul_eq_neg (by simpa using hD0) hP hy₀
  have hσ_sym : (symmetrise χ).val σ ≠ 0 :=
    mt (h_sym σ).mp (hσ.trans_ne (by simpa [neg_eq_self] using hy₀0))
  have h_sym_ne : symmetrise χ ≠ 0 := fun h_zero ↦ hσ_sym (by simp [h_zero])
  have h4m : ∀ m : ZMod 4, 2 • (m + m) = 0 := by decide
  obtain ⟨h_step, -⟩ := isStep_stepField_of_symmetrise χ prime_two
    (fun g ↦ by rw [hχ_conj, hχ, ← map_add, ← map_nsmul, h4m, map_zero]) h_sym_ne
    fun hA hw g hg ↦ h_dec hA (.inl hw) (inertiaGroup_le_decompGroup hg)
  -- `y₀` lies in `stepField χ`, which therefore contains `ℚ(√-D)`.
  let y' : stepField χ := ⟨y₀, fun g ↦ (h_sym _).mp g.prop⟩
  have hy'_sq : y' ^ 2 = -(D : stepField χ) := Subtype.ext (by simp [y', hy₀])
  let : Algebra (QuadField D) (stepField χ) := (embOfSqrt D (y := y') hy'_sq).toAlgebra
  let h_quad : HasQuadSubfield D (stepField χ) := {}
  -- the local statement over `n`: decomposition groups at split places and inertia groups fix `β`
  have h_fix {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) (hw : ↑n ∈ w.asIdeal)
      {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A)
      (h_case : w.IsSplit ∨ g ∈ inertiaGroup Gal(Ω/E) A) : g β = β := by
    have hw2 : ↑(2 * n) ∈ w.asIdeal := by
      rw [Nat.cast_mul]
      exact Ideal.mul_mem_left _ _ hw
    have hgy : g y₀ = y₀ := (h_sym g).mp (h_dec hA (.inr hw) hg)
    -- `g` multiplies `β` and `β'` by a common sign
    have hg_cases : (g β = β ∧ g β' = β') ∨ (g β = -β ∧ g β' = -β') := by
      rcases h_cases g with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
      · exact .inl ⟨h, h'⟩
      · exact .inr ⟨h, h'⟩
      · exact absurd (h0.symm.trans hgy) hy₀_neg
      · exact absurd (h0.symm.trans hgy) hy₀_neg
    have hgβ : g β = β ∨ g β = -β := hg_cases.imp And.left And.left
    have hgβ' : g β' = β' ∨ g β' = -β' := hg_cases.imp And.right And.right
    have h_of' (h : g β' = β') : g β = β := by
      rcases hg_cases with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd (h.symm.trans h2) fun h' ↦ hβ'0 (by linear_combination h' / 2)
    -- integrality at `A`
    have h_int (z : 𝓞 E) : A.valuation (emb z) ≤ 1 := hA.valuation_algebraMap_le_one z
    have h8Ω : algebraMap E Ω ((8 : 𝓞 E) : E) = 8 := by
      rw [show ((8 : 𝓞 E) : E) = 8 from map_ofNat (algebraMap (𝓞 E) E) 8, map_ofNat]
    have hm : A.valuation (emb ((D : 𝓞 E) + 1)) < A.valuation (8 : Ω) := by
      have hD' : (D : 𝓞 E) + 1 ∈ w.asIdeal ^ K := by
        have h := hD w (.inr hw)
        rwa [Nat.cast_add, Nat.cast_one] at h
      have h := hA.valuation_algebraMap_lt_of_mem_pow hD' (hK w)
      rw [h8Ω] at h
      exact h
    have hy_int : A.valuation y₀ ≤ 1 := by
      have h : A.valuation y₀ ^ 2 ≤ 1 := by rw [← map_pow, hy₀emb]; exact h_int _
      exact (pow_le_one_iff_of_nonneg _root_.zero_le two_ne_zero).1 h
    have hζ_eq : β ^ 2 = emb t * (emb δ + emb (a * j) * y₀) := by
      rw [hβ]
      simp only [map_mul]
      ring
    have hζ'_eq : β' ^ 2 = emb t * (emb δ - emb (a * j) * y₀) := by
      rw [hβ']
      simp only [map_mul]
      ring
    have hζ_int : A.valuation (emb δ + emb (a * j) * y₀) ≤ 1 :=
      A.valuation.map_add_le (h_int _) (by rw [map_mul]; exact mul_le_one' (h_int _) hy_int)
    have hζ'_int : A.valuation (emb δ - emb (a * j) * y₀) ≤ 1 :=
      A.valuation.map_sub_le (h_int _) (by rw [map_mul]; exact mul_le_one' (h_int _) hy_int)
    rcases ht_local w hw2 with ⟨hξu, htξ⟩ | ⟨hξu, htξ⟩ | ⟨h_inert, ht1⟩
    · -- `t ≡ δ + a j`, a unit at `w`
      have h8 : A.valuation (emb (t - (δ + a * j))) < A.valuation (8 : Ω) := by
        have h := hA.valuation_algebraMap_lt_of_mem_pow htξ (hK w)
        rw [h8Ω] at h
        exact h
      have he : A.valuation (emb (δ + a * j)) = 1 := hA.valuation_algebraMap_eq_one hξu
      rcases valuation_two_mul_sub_le_or (A := A) (y₀ := y₀) (m := emb ((D : 𝓞 E) + 1))
        (by rw [hy₀emb]; simp) with h | h
      · exact apply_eq_self_of_sq_eq_mul_of_close hg (e := emb (δ + a * j)) (r := emb (a * j))
          (s := y₀ - 1) hζ_eq hgβ (hemb_g g _) he hζ_int (h_int _) (by simp only [map_add]; ring)
          (by rw [← map_sub]; exact h8) (h.trans_lt hm)
      · exact h_of' (apply_eq_self_of_sq_eq_mul_of_close hg (e := emb (δ + a * j))
          (r := -emb (a * j)) (s := y₀ + 1) hζ'_eq hgβ' (hemb_g g _) he hζ'_int
          (by rw [Valuation.map_neg]; exact h_int _) (by simp only [map_add]; ring)
          (by rw [← map_sub]; exact h8) (h.trans_lt hm))
    · -- `t ≡ δ - a j`, a unit at `w`
      have h8 : A.valuation (emb (t - (δ - a * j))) < A.valuation (8 : Ω) := by
        have h := hA.valuation_algebraMap_lt_of_mem_pow htξ (hK w)
        rw [h8Ω] at h
        exact h
      have he : A.valuation (emb (δ - a * j)) = 1 := hA.valuation_algebraMap_eq_one hξu
      rcases valuation_two_mul_sub_le_or (A := A) (y₀ := y₀) (m := emb ((D : 𝓞 E) + 1))
        (by rw [hy₀emb]; simp) with h | h
      · exact h_of' (apply_eq_self_of_sq_eq_mul_of_close hg (e := emb (δ - a * j))
          (r := -emb (a * j)) (s := y₀ - 1) hζ'_eq hgβ' (hemb_g g _) he hζ'_int
          (by rw [Valuation.map_neg]; exact h_int _) (by simp only [map_sub]; ring)
          (by rw [← map_sub]; exact h8) (h.trans_lt hm))
      · exact apply_eq_self_of_sq_eq_mul_of_close hg (e := emb (δ - a * j)) (r := emb (a * j))
          (s := y₀ + 1) hζ_eq hgβ (hemb_g g _) he hζ_int (h_int _) (by simp only [map_sub]; ring)
          (by rw [← map_sub]; exact h8) (h.trans_lt hm)
    · -- `star w = w`: then `g` is in the inertia group, `2` and `t` are units, and one of
      -- `β ^ 2`, `β' ^ 2` is a unit because their sum `2 t δ` is
      have hg_in : g ∈ inertiaGroup Gal(Ω/E) A := h_case.resolve_left fun h ↦ h h_inert
      have h2 : (2 : 𝓞 E) ∉ w.asIdeal := fun h ↦ StablyUnramified.isSplit_of_two_mem h h_inert
      have h2_val : A.valuation (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.mpr h2
      have ht_unit : A.valuation (emb t) = 1 := hA.valuation_algebraMap_eq_one fun h ↦
        one_notMem w.asIdeal (by simpa using sub_mem h (h_pow_le w ht1))
      have hδ_unit : A.valuation (emb δ) = 1 := hA.valuation_algebraMap_eq_one (hδw w hw2)
      have h_one : A.valuation (emb δ + emb (a * j) * y₀) = 1 ∨
          A.valuation (emb δ - emb (a * j) * y₀) = 1 := by
        by_contra h_both
        rw [not_or] at h_both
        have h_lt := A.valuation.map_add_lt (lt_of_le_of_ne hζ_int h_both.1)
          (lt_of_le_of_ne hζ'_int h_both.2)
        rw [show emb δ + emb (a * j) * y₀ + (emb δ - emb (a * j) * y₀) = 2 * emb δ by ring, map_mul,
          h2_val, hδ_unit, one_mul] at h_lt
        exact lt_irrefl _ h_lt
      rcases h_one with h | h
      · exact inertia_fixes_root_of_unit hg_in (n := 2) (by simpa using h2_val) hζ_eq
          (by rw [map_mul, ht_unit, h, one_mul])
          (by simp [hemb_g, hgy])
      · exact h_of' (inertia_fixes_root_of_unit hg_in (n := 2) (by simpa using h2_val) hζ'_eq
          (by rw [map_mul, ht_unit, h, one_mul])
          (by simp [hemb_g, hgy]))
  -- the value of `χ` on products with powers
  have h_pow (g τ : Gal(Ω/E)) (m : ℕ) : χ.val (g * τ ^ m) = χ.val g + m • χ.val τ := by
    have h := map_mul (toHom χ) g (τ ^ m)
    rw [map_pow] at h
    exact congrArg Multiplicative.toAdd h
  refine ⟨χ, D, h_quad,
    { isStep := h_step
      exists_mul_mem_of_inertiaAbove_subset := ⟨P.q, fun H hH g ↦ ?_⟩
      isSplitPrimeToDisc_below := ?_
      decompGroup_le_ker_symmetrise := fun hA hw ↦ h_dec hA (.inr hw)
      inertiaGroup_le_ker_inf := fun {A w} hA hw g hg ↦
        ⟨h_dec hA (.inr hw) (inertiaGroup_le_decompGroup hg),
          hχ_ker (h_fix hA hw (inertiaGroup_le_decompGroup hg) (.inr hg))⟩
      decompGroup_le_ker_inf_of_isSplit := fun {A w} hA hw h_split g hg ↦
        ⟨h_dec hA (.inr hw) hg, hχ_ker (h_fix hA hw hg (.inl h_split))⟩ }⟩
  · -- `H` contains `σ`, inertia over `P`; `χ σ` has order four, so a power of `σ` cancels `χ g`.
    have hσH : (σ : Gal(Ω/E)) ∈ H := hH ⟨P, by simp [hnP], _, P.isPlaceOver_placeOver, hσ_inertia⟩
    have hσM : M ((σ : Gal(Ω/E)) β) = 1 ∨ M ((σ : Gal(Ω/E)) β) = 3 := by
      have hσy : (σ : Gal(Ω/E)) y₀ = -y₀ := hσ
      rcases h_cases σ with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · exact absurd (hσy.symm.trans h0) hy₀_neg
      · exact absurd (hσy.symm.trans h0) hy₀_neg
      · exact .inl (by rw [h, hM1])
      · exact .inr (by rw [h, hM3])
    have h_dec4 : ∀ m s : ZMod 4, s = 1 ∨ s = 3 → ∃ c : Fin 4, m + (c : ℕ) • s = 0 := by decide
    obtain ⟨c, hc⟩ := h_dec4 (M (g β)) _ hσM
    have h_val : χ.val (g * (σ : Gal(Ω/E)) ^ (c : ℕ)) = 0 := by
      rw [h_pow, hχ, hχ, ← map_nsmul, ← map_add, hc, map_zero]
    refine ⟨_, pow_mem hσH c, ?_⟩
    change (symmetrise χ).val _ = 0 ∧ χ.val _ = 0
    refine ⟨?_, h_val⟩
    change χ.val _ + χ.val (conjGal _) = 0
    rw [hχ_conj, h_val, add_zero]
  · -- A place over `n` contains `(D + 1) / 4`.
    simp +contextual [IsSplitPrimeToDisc.of_mem, hM', mul_assoc, mul_mem_right]

/-- For `E` a stably unramified CM field (`New.StablyUnramified E`) and `n ≠ 0` there are a character `χ` of
`G_E = Gal(Ω/E)` and `D ≡ 3 (mod 4)` such that `E' = stepField χ` contains `ℚ(√-D)` and has the
properties (a)–(d) below, where `U` is the kernel of `symmetrise χ` and `N = U ⊓ ker χ`;
`inertiaAbove S` holds the inertia groups at the places of `Ω` above places in `S`. These are the
fields of `New.GaloisRep.IsQuadraticStep`, written out. -/
lemma exists_isStep_hasQuadSubfield (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [StablyUnramified E] (n : ℕ) (hn : n ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      let E' : IntermediateField E Ω := stepField χ
      let U : Subgroup Gal(Ω/E) := ker (symmetrise χ)
      let N : Subgroup Gal(Ω/E) := U ⊓ ker χ
      ∃ (D : ℕ) (_ : HasQuadSubfield D E'),
        -- (a) `E'` is a step over `E`
        IsStep E' (ideleChar χ) ∧
        -- (b) inertia away from `n` generates `Gal(Ω/E)` modulo `N`
        (∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
          inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
          ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N) ∧
        -- (c) the places of `E'` over `n` lie over split places of `QuadField D`
        (∀ u : FinPlace E', ↑n ∈ u.asIdeal → IsSplitPrimeToDisc (u.below (QuadField D))) ∧
        -- (d) decomposition and inertia groups at the places of `E` over `n`
        ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → ↑n ∈ w.asIdeal →
          decompGroup Gal(Ω/E) A ≤ U ∧
          inertiaGroup Gal(Ω/E) A ≤ N ∧
          (w.IsSplit → decompGroup Gal(Ω/E) A ≤ N) := by
  obtain ⟨χ, D, h_sub, h_step⟩ := exists_isQuadraticStep E n hn
  exact ⟨χ, D, h_sub, h_step.isStep, h_step.exists_mul_mem_of_inertiaAbove_subset,
    h_step.isSplitPrimeToDisc_below, fun hA hw ↦ ⟨h_step.decompGroup_le_ker_symmetrise hA hw,
      h_step.inertiaGroup_le_ker_inf hA hw, h_step.decompGroup_le_ker_inf_of_isSplit hA hw⟩⟩

end QuadraticStep

end New.GaloisRep
