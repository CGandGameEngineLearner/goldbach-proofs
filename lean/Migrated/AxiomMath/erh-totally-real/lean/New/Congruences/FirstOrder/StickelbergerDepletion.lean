import Mathlib.Algebra.MonoidAlgebra.Basic
import New.Congruences.FirstOrder.OddClasses

/-!
# Stickelberger Euler-factor depletion, smoothing, and `layerClassInvActHom`

This file proves the consumer-side group-ring Stickelberger depletion and smoothing identities
(`#1823` `erh-11` item 4(a) for `T2` and DKSW Lemma 2.3(b)–(c) for `T1`) and the linear
endomorphism `layerClassInvActHom` on `layerCharsMinus` (`#1823` `erh-27` item 2(c)(ii)):

1. **Group-ring Stickelberger elements and `#` involution (`MonoidAlgebra ℤ G`):**
   * `New.OddPart.groupRingInvolution`: the `R`-algebra involution `of g ↦ of g⁻¹` on
     `MonoidAlgebra R G`.
   * `New.OddPart.stickelbergerElem` (`∑ g, single g⁻¹ (θ g)`) and
     `New.OddPart.stickelbergerElemSharp` (`∑ g, single g (θ g)`), linked by
     `groupRingInvolution_stickelbergerElemR`.
   * Algebraic single-prime depletion (`stickelbergerElem{,Sharp}_deplete_eq_mul`: multiplying by
     `1 - σ_v⁻¹` / `1 - σ_v`) and smoothing (`stickelbergerElem{,Sharp}_smooth_eq_mul`: multiplying
     by `1 - N𝔮 · σ_𝔮⁻¹` / `1 - N𝔮 · σ_𝔮`).

2. **Analytic Euler-factor depletion on `New.IsDirichletValue` at `s = 0` (`S ∪ U`):**
   * `New.OddPart.depletePrime` & `New.OddPart.depleteFinset`: depleting a class-indicator family
     `c : G → Ideal (𝓞 F) → ℂ` at one finite place `v` or a finite set `U : Finset (FinPlace F)`.
   * `New.OddPart.isDirichletValue_depletePrime`, `New.OddPart.isDirichletValue_depletePrime_zero`,
     and `New.OddPart.isDirichletValue_depleteFinset_zero`: exact Euler-factor formula at `s = 0`
     in `MonoidAlgebra ℂ G`.
   * `New.OddPart.stickelbergerElem{,Sharp}_depleteFinset_eq_prod_mul`,
     `New.OddPart.stickelbergerElemSharp_depleteFinset_mem_span`, and
     `New.OddPart.map_stickelbergerElemSharp_depleteFinset_mem_span`: for any finite set `U` of
     unramified primes and any integer lifts `θ, θ_U : G → ℤ` of the `𝔮`-smoothed partial zeta
     values before and after depleting `U`,
     `Θ_{S ∪ U, T}^# = (∏ v ∈ U, (1 - of (cls v))) * Θ_{S, T}^# ∈ Ideal.span {Θ_{S, T}^#}`,
     and the same ideal inclusion holds after mapping along any ring homomorphism
     `f : MonoidAlgebra ℤ G →+* R` (e.g. `ℤ[G_b] → ℤ_[ℓ][G_b]`, `ℤ_[ℓ][Γ_b]`, or
     `ℤ_[ℓ][X] ⧸ (X^m - 1)`).

3. **`layerClassInvAct` as an `O`-linear endomorphism of `layerCharsMinus` (`erh-27` item 2(c)(ii)):**
   * `New.OddPart.layerClassInvActHom` & `New.OddPart.layerClassInvActHom_apply`: for ANY
     conjugation- and `conjGal`-stable `I` (covering `inertiaAwayFrom E 𝔮`, `splitInertia ℓ E`,
     and `raySplitInertia ℓ E 𝔮`), `x ↦ layerClassInvAct p φ x` is an element of `layerCharsMinus`,
     defining an `O`-linear endomorphism `layerCharsMinus hI_star →ₗ[O] layerCharsMinus hI_star`.
-/

noncomputable section

open Finset NumberField

namespace New.OddPart

section GroupRingStickelberger

variable {R G : Type*} [CommRing R] [CommGroup G]

/-- The inversion involution `# : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G` sending `of g ↦ of g⁻¹`. -/
noncomputable def groupRingInvolution (R G : Type*) [CommRing R] [CommGroup G] :
    MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.mapDomainAlgHom R R (MulEquiv.inv G : G →* G))
    (MonoidAlgebra.mapDomainAlgHom R R (MulEquiv.inv G : G →* G))
    (by
      ext g
      simp)
    (by
      ext g
      simp)

@[simp]
lemma groupRingInvolution_single (g : G) (r : R) :
    groupRingInvolution R G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  simp [groupRingInvolution, MonoidAlgebra.mapDomainAlgHom_apply]

lemma groupRingInvolution_involutive (x : MonoidAlgebra R G) :
    groupRingInvolution R G (groupRingInvolution R G x) = x :=
  (groupRingInvolution R G).symm_apply_apply x

/-- The group-ring element `Θ(θ) = ∑_{g ∈ G} θ(g) · g⁻¹` in `MonoidAlgebra R G`. -/
noncomputable def stickelbergerElemR [Fintype G] (θ : G → R) : MonoidAlgebra R G :=
  ∑ g : G, MonoidAlgebra.single g⁻¹ (θ g)

/-- The `#`-involuted group-ring element `Θ(θ)^# = ∑_{g ∈ G} θ(g) · g` in `MonoidAlgebra R G`. -/
noncomputable def stickelbergerElemSharpR [Fintype G] (θ : G → R) : MonoidAlgebra R G :=
  ∑ g : G, MonoidAlgebra.single g (θ g)

/-- Integral Stickelberger element `Θ(θ) = ∑_{g ∈ G} θ(g) · g⁻¹` in `MonoidAlgebra ℤ G`. -/
abbrev stickelbergerElem [Fintype G] (θ : G → ℤ) : MonoidAlgebra ℤ G :=
  stickelbergerElemR θ

/-- Integral `#`-involuted Stickelberger element `Θ(θ)^# = ∑_{g ∈ G} θ(g) · g` in `MonoidAlgebra ℤ G`. -/
abbrev stickelbergerElemSharp [Fintype G] (θ : G → ℤ) : MonoidAlgebra ℤ G :=
  stickelbergerElemSharpR θ

omit [CommGroup G] in
@[simp]
lemma stickelbergerElemSharpR_coeff [Fintype G] (θ : G → R) (p : G) :
    (stickelbergerElemSharpR θ).coeff p = θ p := by
  classical
  unfold stickelbergerElemSharpR
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom p) (∑ i : G, (MonoidAlgebra.single i (θ i)).coeff) = θ p
  rw [map_sum, Finset.sum_eq_single p]
  · simp [MonoidAlgebra.coeff_single]
  · intro g _ hgp
    change (MonoidAlgebra.single g (θ g)).coeff p = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hgp.symm]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

@[simp]
lemma stickelbergerElemR_coeff_inv [Fintype G] (θ : G → R) (p : G) :
    (stickelbergerElemR θ).coeff p⁻¹ = θ p := by
  classical
  unfold stickelbergerElemR
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom p⁻¹) (∑ i : G, (MonoidAlgebra.single i⁻¹ (θ i)).coeff) = θ p
  rw [map_sum, Finset.sum_eq_single p]
  · simp [MonoidAlgebra.coeff_single]
  · intro g _ hgp
    change (MonoidAlgebra.single g⁻¹ (θ g)).coeff p⁻¹ = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h ↦ hgp (inv_injective h.symm))]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

omit [CommGroup G] in
lemma eq_stickelbergerElemSharpR_coeff [Fintype G] (x : MonoidAlgebra R G) :
    x = stickelbergerElemSharpR (fun p ↦ x.coeff p) := by
  ext p
  rw [stickelbergerElemSharpR_coeff]

lemma groupRingInvolution_stickelbergerElemR [Fintype G] (θ : G → R) :
    groupRingInvolution R G (stickelbergerElemR θ) = stickelbergerElemSharpR θ := by
  simp [stickelbergerElemR, stickelbergerElemSharpR, map_sum]

lemma groupRingInvolution_stickelbergerElemSharpR [Fintype G] (θ : G → R) :
    groupRingInvolution R G (stickelbergerElemSharpR θ) = stickelbergerElemR θ := by
  simp [stickelbergerElemR, stickelbergerElemSharpR, map_sum]

/-- Multiplication of `stickelbergerElemSharpR θ` by `MonoidAlgebra.single q r` shifts indices by
`q⁻¹` and scales by `r`: `(single q r) * Θ^#(θ) = Θ^#(p ↦ r * θ (p * q⁻¹))`. -/
lemma single_mul_stickelbergerElemSharpR [Fintype G] (θ : G → R) (q : G) (r : R) :
    MonoidAlgebra.single q r * stickelbergerElemSharpR θ =
      stickelbergerElemSharpR (fun p ↦ r * θ (p * q⁻¹)) := by
  unfold stickelbergerElemSharpR
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun g ↦ ?_
  change MonoidAlgebra.single q r * MonoidAlgebra.single g (θ g) =
    MonoidAlgebra.single (q * g) (r * θ (q * g * q⁻¹))
  rw [MonoidAlgebra.single_mul_single]
  have hg : q * g * q⁻¹ = g := by rw [mul_comm q g, mul_assoc, mul_inv_cancel, mul_one]
  rw [hg]

/-- **General single-factor identity on `Θ^#`:** if `θ' p = θ p - r * θ (p * q⁻¹)` for all `p : G`,
then `Θ^#(θ') = (1 - single q r) * Θ^#(θ)`. -/
theorem stickelbergerElemSharpR_sub_mul_eq [Fintype G] {θ θ' : G → R} {q : G} {r : R}
    (h : ∀ p, θ' p = θ p - r * θ (p * q⁻¹)) :
    stickelbergerElemSharpR θ' = (1 - MonoidAlgebra.single q r) * stickelbergerElemSharpR θ := by
  rw [sub_mul, one_mul, single_mul_stickelbergerElemSharpR]
  ext p
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, stickelbergerElemSharpR_coeff,
    stickelbergerElemSharpR_coeff, stickelbergerElemSharpR_coeff, h p]

/-- **General single-factor identity on `Θ`:** if `θ' p = θ p - r * θ (p * q⁻¹)` for all `p : G`,
then `Θ(θ') = (1 - single q⁻¹ r) * Θ(θ)`. -/
theorem stickelbergerElemR_sub_mul_eq [Fintype G] {θ θ' : G → R} {q : G} {r : R}
    (h : ∀ p, θ' p = θ p - r * θ (p * q⁻¹)) :
    stickelbergerElemR θ' = (1 - MonoidAlgebra.single q⁻¹ r) * stickelbergerElemR θ := by
  have h1 := congrArg (groupRingInvolution R G) (stickelbergerElemSharpR_sub_mul_eq h)
  simpa [map_mul, map_sub, map_one, groupRingInvolution_stickelbergerElemSharpR] using h1

/-- **Integral single-prime depletion (`Θ^#`):** if `θ' p = θ p - θ (p * p_v⁻¹)`, then
`Θ^#(θ') = (1 - single p_v 1) * Θ^#(θ)`. -/
theorem stickelbergerElemSharp_deplete_eq_mul [Fintype G] {θ θ' : G → ℤ} {p_v : G}
    (h : ∀ p, θ' p = θ p - θ (p * p_v⁻¹)) :
    stickelbergerElemSharp θ' = (1 - MonoidAlgebra.single p_v 1) * stickelbergerElemSharp θ :=
  stickelbergerElemSharpR_sub_mul_eq (r := (1 : ℤ)) (fun p ↦ by simpa using h p)

/-- **Integral single-prime depletion (`Θ`):** if `θ' p = θ p - θ (p * p_v⁻¹)`, then
`Θ(θ') = (1 - single p_v⁻¹ 1) * Θ(θ)`. -/
theorem stickelbergerElem_deplete_eq_mul [Fintype G] {θ θ' : G → ℤ} {p_v : G}
    (h : ∀ p, θ' p = θ p - θ (p * p_v⁻¹)) :
    stickelbergerElem θ' = (1 - MonoidAlgebra.single p_v⁻¹ 1) * stickelbergerElem θ :=
  stickelbergerElemR_sub_mul_eq (r := (1 : ℤ)) (fun p ↦ by simpa using h p)

/-- **Integral single-prime smoothing (`Θ^#`, DKSW Lemma 2.3(c)):** if
`θ' p = θ p - (N : ℤ) * θ (p * q₀⁻¹)`, then `Θ^#(θ') = (1 - single q₀ N) * Θ^#(θ)`. -/
theorem stickelbergerElemSharp_smooth_eq_mul [Fintype G] {θ θ' : G → ℤ} {q₀ : G} {N : ℕ}
    (h : ∀ p, θ' p = θ p - (N : ℤ) * θ (p * q₀⁻¹)) :
    stickelbergerElemSharp θ' =
      (1 - MonoidAlgebra.single q₀ (N : ℤ)) * stickelbergerElemSharp θ :=
  stickelbergerElemSharpR_sub_mul_eq h

/-- **Integral single-prime smoothing (`Θ`, DKSW Lemma 2.3(c)):** if
`θ' p = θ p - (N : ℤ) * θ (p * q₀⁻¹)`, then `Θ(θ') = (1 - single q₀⁻¹ N) * Θ(θ)`. -/
theorem stickelbergerElem_smooth_eq_mul [Fintype G] {θ θ' : G → ℤ} {q₀ : G} {N : ℕ}
    (h : ∀ p, θ' p = θ p - (N : ℤ) * θ (p * q₀⁻¹)) :
    stickelbergerElem θ' =
      (1 - MonoidAlgebra.single q₀⁻¹ (N : ℤ)) * stickelbergerElem θ :=
  stickelbergerElemR_sub_mul_eq h

end GroupRingStickelberger

section AnalyticEulerDepletion

variable {F G : Type*} [Field F] [NumberField F] [CommGroup G] [Fintype G]

open Classical in
/-- Deplete a class-indicator family `c : G → Ideal (𝓞 F) → ℂ` at one finite place `v`. -/
def depletePrime (c : G → Ideal (𝓞 F) → ℂ) (v : FinPlace F) (p : G) (I : Ideal (𝓞 F)) : ℂ :=
  if v.asIdeal ∣ I then 0 else c p I

open Classical in
/-- Deplete a class-indicator family `c : G → Ideal (𝓞 F) → ℂ` at a finite set `U` of finite places. -/
def depleteFinset (c : G → Ideal (𝓞 F) → ℂ) (U : Finset (FinPlace F)) (p : G)
    (I : Ideal (𝓞 F)) : ℂ :=
  if ∃ v ∈ U, v.asIdeal ∣ I then 0 else c p I

omit [CommGroup G] [Fintype G] in
lemma depleteFinset_empty (c : G → Ideal (𝓞 F) → ℂ) : depleteFinset c ∅ = c := by
  ext p I
  simp [depleteFinset]

omit [NumberField F] [CommGroup G] [Fintype G] in
lemma depleteFinset_insert [DecidableEq (FinPlace F)] (c : G → Ideal (𝓞 F) → ℂ) (v : FinPlace F)
    (U : Finset (FinPlace F)) :
    depleteFinset c (insert v U) = depletePrime (depleteFinset c U) v := by
  classical
  ext p I
  simp only [depleteFinset, depletePrime, Finset.mem_insert]
  by_cases hv : v.asIdeal ∣ I
  · rw [ite_eq_left ⟨v, Or.inl rfl, hv⟩, ite_eq_left hv]
  · rw [ite_eq_right hv]
    congr 1
    exact propext ⟨fun ⟨u, hu, hdu⟩ ↦
      ⟨u, hu.resolve_left fun h ↦ hv (h ▸ hdu), hdu⟩,
      fun ⟨u, hu, hdu⟩ ↦ ⟨u, Or.inr hu, hdu⟩⟩

omit [Fintype G] in
/-- **Single-prime Euler-factor depletion on `New.IsDirichletValue` (general `k : ℂ`):**
if `c p (v * J) = c (p * p_v⁻¹) J`, then depleting at `v` shifts the analytic continuation value
at `k` from `z p` to `z p - N(v)^(-k) * z (p * p_v⁻¹)`. -/
theorem isDirichletValue_depletePrime {c : G → Ideal (𝓞 F) → ℂ} {v : FinPlace F} {p_v : G}
    (hc : ∀ p J, c p (v.asIdeal * J) = c (p * p_v⁻¹) J)
    {k : ℂ} {z : G → ℂ} (hz : ∀ p, New.IsDirichletValue (c p) k (z p)) (p : G) :
    New.IsDirichletValue (depletePrime c v p) k (z p - (v.q : ℂ) ^ (-k) * z (p * p_v⁻¹)) := by
  classical
  have h1 : New.IsDirichletValue (fun I ↦ if v.asIdeal ∣ I then c p I else 0) k
      ((v.q : ℂ) ^ (-k) * z (p * p_v⁻¹)) :=
    (hz (p * p_v⁻¹)).shift v.ne_bot fun J ↦ hc p J
  have h2 := (hz p).add (h1.const_mul (-1 : ℂ))
  rw [neg_one_mul, ← sub_eq_add_neg] at h2
  refine h2.congr fun I _ ↦ ?_
  unfold depletePrime
  split_ifs <;> ring

omit [Fintype G] in
/-- **Single-prime Euler-factor depletion at `s = 0`:** `z_v(p) = z(p) - z(p * p_v⁻¹)`. -/
theorem isDirichletValue_depletePrime_zero {c : G → Ideal (𝓞 F) → ℂ} {v : FinPlace F} {p_v : G}
    (hc : ∀ p J, c p (v.asIdeal * J) = c (p * p_v⁻¹) J)
    {z : G → ℂ} (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p)) (p : G) :
    New.IsDirichletValue (depletePrime c v p) 0 (z p - z (p * p_v⁻¹)) := by
  simpa using isDirichletValue_depletePrime hc hz p

omit [Fintype G] in
private lemma depleteFinset_mul_prime {c : G → Ideal (𝓞 F) → ℂ} {U : Finset (FinPlace F)}
    {v : FinPlace F} (hvU : v ∉ U) {p_v : G}
    (hc : ∀ p J, c p (v.asIdeal * J) = c (p * p_v⁻¹) J) (p : G) (J : Ideal (𝓞 F)) :
    depleteFinset c U p (v.asIdeal * J) = depleteFinset c U (p * p_v⁻¹) J := by
  classical
  unfold depleteFinset
  have h_iff : (∃ u ∈ U, u.asIdeal ∣ v.asIdeal * J) ↔ ∃ u ∈ U, u.asIdeal ∣ J := by
    refine ⟨fun ⟨u, hu, hdu⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hdu⟩ ↦ ⟨u, hu, hdu.mul_left _⟩⟩
    have hmul : v.asIdeal * J ≤ u.asIdeal := Ideal.dvd_iff_le.1 hdu
    rcases u.isPrime.mul_le.1 hmul with hvu | hJu
    · exfalso
      have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
      have heq : v.asIdeal = u.asIdeal := hmax.eq_of_le u.isPrime.ne_top hvu
      exact hvU (IsDedekindDomain.HeightOneSpectrum.ext heq ▸ hu)
    · exact Ideal.dvd_iff_le.2 hJu
  simp only [h_iff, hc p J]

/-- **Finite-set Euler-factor depletion at `s = 0` (`erh-11` item 4(a) + DKSW Lemma 2.3(b)):**
depleting a class-indicator family `c` at any finite set `U` of unramified primes replaces
`Θ^#(z) ∈ MonoidAlgebra ℂ G` by `(∏ v ∈ U, (1 - single (cls v) 1)) * Θ^#(z)`. -/
theorem isDirichletValue_depleteFinset_zero {c : G → Ideal (𝓞 F) → ℂ} (U : Finset (FinPlace F))
    (cls : FinPlace F → G)
    (hc : ∀ v ∈ U, ∀ p J, c p (v.asIdeal * J) = c (p * (cls v)⁻¹) J)
    {z : G → ℂ} (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p)) (p : G) :
    New.IsDirichletValue (depleteFinset c U p) 0
      (((∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℂ))) *
        stickelbergerElemSharpR z).coeff p) := by
  classical
  induction U using Finset.induction_on generalizing p with
  | empty =>
    rw [depleteFinset_empty, Finset.prod_empty, one_mul, stickelbergerElemSharpR_coeff]
    exact hz p
  | @insert v U hvU ih =>
    have hcU : ∀ u ∈ U, ∀ q J, c q (u.asIdeal * J) = c (q * (cls u)⁻¹) J :=
      fun u hu ↦ hc u (Finset.mem_insert_of_mem hu)
    have hcv : ∀ q J, c q (v.asIdeal * J) = c (q * (cls v)⁻¹) J :=
      hc v (Finset.mem_insert_self v U)
    have hzU : ∀ q, New.IsDirichletValue (depleteFinset c U q) 0
        (((∏ u ∈ U, (1 - MonoidAlgebra.single (cls u) (1 : ℂ))) *
          stickelbergerElemSharpR z).coeff q) :=
      fun q ↦ ih hcU q
    have hstep := isDirichletValue_depletePrime_zero
      (depleteFinset_mul_prime hvU hcv) hzU p
    rw [← depleteFinset_insert] at hstep
    convert hstep using 1
    rw [Finset.prod_insert hvU, mul_assoc]
    set X : MonoidAlgebra ℂ G :=
      (∏ u ∈ U, (1 - MonoidAlgebra.single (cls u) (1 : ℂ))) * stickelbergerElemSharpR z
    have hmul : (1 - MonoidAlgebra.single (cls v) (1 : ℂ)) * X =
        stickelbergerElemSharpR (fun q ↦ X.coeff q - X.coeff (q * (cls v)⁻¹)) := by
      conv_lhs => rw [eq_stickelbergerElemSharpR_coeff X]
      exact (stickelbergerElemSharpR_sub_mul_eq (θ := fun q ↦ X.coeff q)
        (θ' := fun q ↦ X.coeff q - X.coeff (q * (cls v)⁻¹)) (q := cls v) (r := (1 : ℂ))
        (fun q ↦ by simp)).symm
    rw [hmul, stickelbergerElemSharpR_coeff]

private noncomputable def intToComplexGroupRing (G : Type*) [CommGroup G] :
    MonoidAlgebra ℤ G →ₐ[ℤ] MonoidAlgebra ℂ G :=
  MonoidAlgebra.lift ℤ (MonoidAlgebra ℂ G) G (MonoidAlgebra.of ℂ G)

omit [Fintype G] in
private lemma intToComplexGroupRing_single (g : G) (a : ℤ) :
    intToComplexGroupRing G (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a : ℂ) := by
  rw [intToComplexGroupRing, MonoidAlgebra.lift_single, MonoidAlgebra.of_apply]
  ext p
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  by_cases h : g = p
  · subst h
    simp [Finsupp.single_eq_same, zsmul_eq_mul]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma intToComplexGroupRing_coeff (x : MonoidAlgebra ℤ G) (p : G) :
    (intToComplexGroupRing G x).coeff p = ((x.coeff p : ℤ) : ℂ) := by
  have hx := eq_stickelbergerElemSharpR_coeff x
  conv_lhs => rw [hx]
  unfold stickelbergerElemSharpR
  rw [map_sum]
  have hsum : ∑ g : G, intToComplexGroupRing G (MonoidAlgebra.single g (x.coeff g)) =
      stickelbergerElemSharpR (fun g ↦ ((x.coeff g : ℤ) : ℂ)) := by
    unfold stickelbergerElemSharpR
    exact Finset.sum_congr rfl fun g _ ↦ intToComplexGroupRing_single g (x.coeff g)
  rw [hsum, stickelbergerElemSharpR_coeff]

/-- **Integral Stickelberger depletion formula (`Θ^#`, `erh-11` item 4(a) + DKSW Lemma 2.3(b)):**
for any finite set `U` of unramified primes and any integer-valued `θ, θ_U : G → ℤ` lifting the
`𝔮`-smoothed `s = 0` partial zeta values before and after depleting `U`,
`Θ^#(θ_U) = (∏ v ∈ U, (1 - single (cls v) 1)) * Θ^#(θ)` in `MonoidAlgebra ℤ G`. -/
theorem stickelbergerElemSharp_depleteFinset_eq_prod_mul {c : G → Ideal (𝓞 F) → ℂ}
    (U : Finset (FinPlace F)) (cls : FinPlace F → G)
    (hc : ∀ v ∈ U, ∀ p J, c p (v.asIdeal * J) = c (p * (cls v)⁻¹) J)
    {z z_U : G → ℂ}
    (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p))
    (hz_U : ∀ p, New.IsDirichletValue (depleteFinset c U p) 0 (z_U p))
    {N : ℕ} {q₀ : G} {θ θ_U : G → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (N : ℂ) * z (p * q₀⁻¹))
    (hθ_U : ∀ p, (θ_U p : ℂ) = z_U p - (N : ℂ) * z_U (p * q₀⁻¹)) :
    stickelbergerElemSharp θ_U =
      (∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℤ))) * stickelbergerElemSharp θ := by
  classical
  have hz_U_eq (p : G) :
      z_U p = ((∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℂ))) *
        stickelbergerElemSharpR z).coeff p :=
    (hz_U p).unique zero_ne_one (isDirichletValue_depleteFinset_zero U cls hc hz p)
  have hcast : intToComplexGroupRing G (stickelbergerElemSharp θ_U) =
      intToComplexGroupRing G
        ((∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℤ))) * stickelbergerElemSharp θ) := by
    have hmap_sharp (f : G → ℤ) :
        intToComplexGroupRing G (stickelbergerElemSharp f) =
          stickelbergerElemSharpR (fun p ↦ (f p : ℂ)) := by
      unfold stickelbergerElemSharp stickelbergerElemSharpR
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ intToComplexGroupRing_single p (f p)
    have hmap_prod :
        intToComplexGroupRing G (∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℤ))) =
          ∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℂ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [map_sub, map_one, intToComplexGroupRing_single, Int.cast_one]
    rw [map_mul, hmap_prod, hmap_sharp, hmap_sharp]
    have hθ_eq : stickelbergerElemSharpR (fun p ↦ (θ p : ℂ)) =
        (1 - MonoidAlgebra.single q₀ (N : ℂ)) * stickelbergerElemSharpR z :=
      stickelbergerElemSharpR_sub_mul_eq hθ
    have hθU_eq : stickelbergerElemSharpR (fun p ↦ (θ_U p : ℂ)) =
        (1 - MonoidAlgebra.single q₀ (N : ℂ)) * stickelbergerElemSharpR z_U :=
      stickelbergerElemSharpR_sub_mul_eq hθ_U
    have hzU_sharp : stickelbergerElemSharpR z_U =
        (∏ v ∈ U, (1 - MonoidAlgebra.single (cls v) (1 : ℂ))) * stickelbergerElemSharpR z := by
      ext p
      rw [stickelbergerElemSharpR_coeff, hz_U_eq p]
    rw [hθU_eq, hθ_eq, hzU_sharp, mul_left_comm]
  ext p
  have hp := congrArg (fun x : MonoidAlgebra ℂ G ↦ x.coeff p) hcast
  rw [intToComplexGroupRing_coeff, intToComplexGroupRing_coeff] at hp
  exact Int.cast_injective hp

/-- **Integral Stickelberger depletion formula (`Θ`):**
`Θ(θ_U) = (∏ v ∈ U, (1 - single (cls v)⁻¹ 1)) * Θ(θ)` in `MonoidAlgebra ℤ G`. -/
theorem stickelbergerElem_depleteFinset_eq_prod_mul {c : G → Ideal (𝓞 F) → ℂ}
    (U : Finset (FinPlace F)) (cls : FinPlace F → G)
    (hc : ∀ v ∈ U, ∀ p J, c p (v.asIdeal * J) = c (p * (cls v)⁻¹) J)
    {z z_U : G → ℂ}
    (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p))
    (hz_U : ∀ p, New.IsDirichletValue (depleteFinset c U p) 0 (z_U p))
    {N : ℕ} {q₀ : G} {θ θ_U : G → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (N : ℂ) * z (p * q₀⁻¹))
    (hθ_U : ∀ p, (θ_U p : ℂ) = z_U p - (N : ℂ) * z_U (p * q₀⁻¹)) :
    stickelbergerElem θ_U =
      (∏ v ∈ U, (1 - MonoidAlgebra.single (cls v)⁻¹ (1 : ℤ))) * stickelbergerElem θ := by
  have h1 := congrArg (groupRingInvolution ℤ G)
    (stickelbergerElemSharp_depleteFinset_eq_prod_mul U cls hc hz hz_U hθ hθ_U)
  simpa [map_mul, map_prod, map_sub, map_one, groupRingInvolution_stickelbergerElemSharpR] using h1

/-- **Ideal membership (`erh-11` item 4(a)):** `Θ_{S ∪ U, T}^# ∈ Ideal.span {Θ_{S, T}^#}` in
`MonoidAlgebra ℤ G`. -/
theorem stickelbergerElemSharp_depleteFinset_mem_span {c : G → Ideal (𝓞 F) → ℂ}
    (U : Finset (FinPlace F)) (cls : FinPlace F → G)
    (hc : ∀ v ∈ U, ∀ p J, c p (v.asIdeal * J) = c (p * (cls v)⁻¹) J)
    {z z_U : G → ℂ}
    (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p))
    (hz_U : ∀ p, New.IsDirichletValue (depleteFinset c U p) 0 (z_U p))
    {N : ℕ} {q₀ : G} {θ θ_U : G → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (N : ℂ) * z (p * q₀⁻¹))
    (hθ_U : ∀ p, (θ_U p : ℂ) = z_U p - (N : ℂ) * z_U (p * q₀⁻¹)) :
    stickelbergerElemSharp θ_U ∈ Ideal.span {stickelbergerElemSharp θ} := by
  rw [stickelbergerElemSharp_depleteFinset_eq_prod_mul U cls hc hz hz_U hθ hθ_U]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- **Ideal membership in ANY target commutative ring `R` (`ℤ_[ℓ][G_b]`, `ℤ_[ℓ][Γ_b]`, or
`ℤ_[ℓ][X] ⧸ (X^m - 1)`):** for any ring homomorphism `f : MonoidAlgebra ℤ G →+* R`,
`f (Θ_{S ∪ U, T}^#) ∈ Ideal.span {f (Θ_{S, T}^#)}`. -/
theorem map_stickelbergerElemSharp_depleteFinset_mem_span {R : Type*} [CommRing R]
    (f : MonoidAlgebra ℤ G →+* R) {c : G → Ideal (𝓞 F) → ℂ}
    (U : Finset (FinPlace F)) (cls : FinPlace F → G)
    (hc : ∀ v ∈ U, ∀ p J, c p (v.asIdeal * J) = c (p * (cls v)⁻¹) J)
    {z z_U : G → ℂ}
    (hz : ∀ p, New.IsDirichletValue (c p) 0 (z p))
    (hz_U : ∀ p, New.IsDirichletValue (depleteFinset c U p) 0 (z_U p))
    {N : ℕ} {q₀ : G} {θ θ_U : G → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (N : ℂ) * z (p * q₀⁻¹))
    (hθ_U : ∀ p, (θ_U p : ℂ) = z_U p - (N : ℂ) * z_U (p * q₀⁻¹)) :
    f (stickelbergerElemSharp θ_U) ∈ Ideal.span {f (stickelbergerElemSharp θ)} := by
  rw [stickelbergerElemSharp_depleteFinset_eq_prod_mul U cls hc hz hz_U hθ hθ_U, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

end AnalyticEulerDepletion

section LayerClassInvActHom

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ} {I : Set Gal(New.Ω / E)}

/-- **`erh-27` item 2(c)(ii) — `layerClassInvAct` preserves `layerCharsMinus`:**
for any conjugation- and `conjGal`-stable vanishing set `I` (covering `inertiaAwayFrom E 𝔮`,
`splitInertia ℓ E`, and `raySplitInertia ℓ E 𝔮`) and any `p : (ZMod (ℓ ^ b))ˣ × ℤˣ`,
`φ ↦ (x ↦ layerClassInvAct hI_star p φ x)` is an `O`-linear endomorphism of `layerCharsMinus`. -/
noncomputable def layerClassInvActHom
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star →ₗ[O]
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star := by
  classical
  exact if hex : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹ then
    if hex.choose_spec.choose then
      -New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star hex.choose⁻¹
    else
      New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star hex.choose⁻¹
  else 0

/-- Evaluation formula for `layerClassInvActHom`: on every `φ` and `x`, it equals
`layerClassInvAct hI_star p φ x` verbatim. -/
theorem layerClassInvActHom_apply
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star)
    (x : New.OddPart.layerKer ℓ E b) :
    (layerClassInvActHom (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star p φ).1.1 x =
      New.OddPart.layerClassInvAct hI_star p φ x := by
  classical
  unfold layerClassInvActHom
  by_cases hex : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹
  · simp only [dite_eq_left hex]
    set g := hex.choose
    set ε := hex.choose_spec.choose
    have hge : layerClass ℓ E b g ε = p⁻¹ := hex.choose_spec.choose_spec
    rw [New.OddPart.layerClassInvAct_eq hI_star hge φ x]
    cases hε : ε
    · simp only [Bool.false_eq_true, ↓reduceIte, twistConj, Bool.cond_false]
      refine congrArg φ.1.1 (Subtype.ext ?_)
      change (g⁻¹)⁻¹ * (x : Gal(New.Ω / E)) * g⁻¹ = g * (x : Gal(New.Ω / E)) * g⁻¹
      simp
    · simp only [↓reduceIte, twistConj, Bool.cond_true]
      have hminus : New.OddPart.layerCharsStar (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star φ.1 +
          φ.1 = 0 := φ.2
      let y : New.OddPart.layerKer ℓ E b :=
        ⟨g * (x : Gal(New.Ω / E)) * g⁻¹, by
          have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
          change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g * x.1 * g⁻¹) = 1
          have hx : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x.1 = 1 := x.2
          simp [map_mul, map_inv, hx]⟩
      have h_star_y : φ.1.1 ⟨New.conjGal y.1, by
          have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
          change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (New.conjGal y.1) = 1
          have hy : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) y.1 = 1 := y.2
          rw [New.cyclotomicCharMod_prime_pow_eq] at hy ⊢
          simpa using hy⟩ + φ.1.1 y = 0 :=
        congrFun (congrArg Subtype.val hminus) y
      have h_neg : -φ.1.1 y = φ.1.1 ⟨New.conjGal y.1, by
          have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
          change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (New.conjGal y.1) = 1
          have hy : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) y.1 = 1 := y.2
          rw [New.cyclotomicCharMod_prime_pow_eq] at hy ⊢
          simpa using hy⟩ := (eq_neg_of_add_eq_zero_left h_star_y).symm
      change -(φ.1.1 ⟨(g⁻¹)⁻¹ * (x : Gal(New.Ω / E)) * g⁻¹, _⟩) = _
      have hy_eq : (⟨(g⁻¹)⁻¹ * (x : Gal(New.Ω / E)) * g⁻¹, by
          have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
          change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) ((g⁻¹)⁻¹ * x.1 * g⁻¹) = 1
          have hx : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x.1 = 1 := x.2
          simp [map_mul, map_inv, hx]⟩ : New.OddPart.layerKer ℓ E b) = y :=
        Subtype.ext (by simp [y])
      rw [hy_eq, h_neg]
  · simp only [dite_eq_right hex, New.OddPart.layerClassInvAct]
    rfl

end LayerClassInvActHom

end New.OddPart
