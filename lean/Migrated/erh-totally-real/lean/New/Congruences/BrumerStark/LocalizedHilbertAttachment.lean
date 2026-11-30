import New.Congruences.BrumerStark.HilbertLocalizedTrace

/-! # Ordinary attachments for the localized stabilized Hilbert points of DK §8.5

The source point is the all-cusp, normalized eigenform of `localizedPoint`. Both
the good characteristic polynomials and the Frobenius of the ordinary quotient read
its coefficient at the same prime ideal. The native global and local source theorems
remain separate, and are statements about the same representation.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] {n : Ideal (𝓞 F)} {hn : n ≠ 0}

local notation "K" => PadicAlgCl p
local notation "Cl" => RayIdealClass F n hn

omit [Algebra F Ω] in
/-- Sufficiently high weights in T2 meet any specified Ribet precision. -/
theorem exists_odd_weight_for_ribet_above {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* K) (ι : K →+* ℂ) (π : Cl →* G) (χ : G →* Oˣ) (family : Ψ → G →* Oˣ)
    (h : cofinalOrdinaryCuspidalCongruence inc ι π χ family p) (d bound : ℕ) :
    ∃ k, (max 2 bound < k ∧ Odd k) ∧ (p^d).totient ∣ k - 1 ∧ ordinaryCuspidalCongruence inc ι π χ family p k := by
  obtain ⟨N, hN⟩ := h
  let period := (p-1) * p^N
  let step := (p^d).totient * period
  have hp := (Fact.out : p.Prime).one_lt
  have hs : 0 < step := Nat.mul_pos (Nat.totient_pos.mpr (pow_pos (by omega) _))
    (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  let a := 2 * (max 2 bound + 1)
  have hle := Nat.le_mul_of_pos_right a hs
  have hk : max 2 bound < 1 + a * step := by dsimp [a] at *; omega
  have odd : Odd (1 + a * step) := ⟨(max 2 bound + 1) * step, by dsimp [a]; ring⟩
  refine ⟨_, ⟨hk,odd⟩, ?_, hN N le_rfl _ ((le_max_left 2 bound).trans_lt hk) ?_⟩
  · refine ⟨a * period, ?_⟩
    simp [step, Nat.mul_left_comm]
  · change (1 + a * step) % period = 1 % period
    simp [step, Nat.add_mod, ← Nat.mul_assoc]

omit [Algebra F Ω] in
theorem exists_weight_for_ribet_above {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* K) (ι : K →+* ℂ) (π : Cl →* G) (χ : G →* Oˣ) (family : Ψ → G →* Oˣ)
    (h : cofinalOrdinaryCuspidalCongruence inc ι π χ family p) (d bound : ℕ) :
    ∃ k, max 2 bound < k ∧ (p^d).totient ∣ k - 1 ∧ ordinaryCuspidalCongruence inc ι π χ family p k := by
  obtain ⟨k,hk,hd,hc⟩ := exists_odd_weight_for_ribet_above inc ι π χ family h d bound
  exact ⟨k,hk.1,hd,hc⟩

omit [Algebra F Ω] in
/-- Sufficiently high weights in T2 meet any specified Ribet precision. -/
theorem exists_weight_for_ribet {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* K) (ι : K →+* ℂ) (π : Cl →* G) (χ : G →* Oˣ) (family : Ψ → G →* Oˣ)
    (h : cofinalOrdinaryCuspidalCongruence inc ι π χ family p) (d : ℕ) :
    ∃ k, 2 < k ∧ (p^d).totient ∣ k - 1 ∧ ordinaryCuspidalCongruence inc ι π χ family p k :=
  exists_weight_for_ribet_above inc ι π χ family h d 2

/-- The T2 input supplying the localized points indexed by the characteristic-zero
coordinates of the ordinary Hecke order. The residual character is shared. -/
structure LocalizedHeckeFamily (ι : K →+* ℂ) (k : ℕ) (χ : Cl →* K) (f : Type) where
  character : f → Cl →* K
  coeff : f → Ideal (𝓞 F) → K
  point : ∀ i, localizedPoint ι p k (character i) χ (coeff i)

variable {ι : PadicAlgCl p →+* ℂ} {k : ℕ} {χ : RayIdealClass F n hn →* PadicAlgCl p} {f : Type}
  (H : LocalizedHeckeFamily (p := p) (F := F) (n := n) (hn := hn) ι k χ f)

/-- The canonical narrow Artin map sends good Frobenius to the ideal class. -/
noncomputable abbrev LocalizedHeckeFamily.nebentype (i : f) := hilbertRayAvatar (H.character i)

/-- At the prime v this is the good T coefficient or the stabilized U coefficient
of the form selected by T2, according to the level. -/
def LocalizedHeckeFamily.reading (i : f) (v : FinPlace F) : K := H.coeff i v.asIdeal

omit [Algebra F Ω] in
/-- In particular the ramified reading cannot be set equal to zero. -/
theorem LocalizedHeckeFamily.norm_reading (i : f) (v : FinPlace F) (hv : v.asIdeal ∈ above F p) :
    ‖(H.reading i v : K)‖ = 1 := by
  obtain ⟨_, _, _, _, Φ, hΦ, hT, hU⟩ := (H.point i).1
  exact (hU v.asIdeal hv).2.1

omit [Algebra F Ω] [IsTotallyReal F] in
/-- A place whose residue cardinality is divisible by p belongs to the
ideal-theoretic set of primes above p. -/
theorem finPlace_mem_above_of_dvd (v : FinPlace F) (hv : p ∣ v.q) : v.asIdeal ∈ above F p := by
  obtain ⟨r, e, _, hr, hprime, he⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  change p ∣ v.asIdeal.absNorm at hv
  rw [he] at hv
  have hpr := (Fact.out : p.Prime).dvd_of_dvd_pow hv
  have h : p = r := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hprime).1 hpr
  subst r
  apply Multiset.mem_toFinset.mpr
  apply (Ideal.mem_normalizedFactors_iff (I := Ideal.span {(p : 𝓞 F)}) ?_).mpr
  · exact ⟨v.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hr⟩
  · exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)

omit [Algebra F Ω] in
/-- The primes indexed by the local attachment read units, including ramified primes. -/
theorem LocalizedHeckeFamily.norm_reading_of_dvd (i : f) (v : FinPlace F) (hv : p ∣ v.q) :
    ‖H.reading i v‖ = 1 :=
  H.norm_reading i v (finPlace_mem_above_of_dvd v hv)

/-- Finite set outside which the source is unramified. It includes the tame level
and the ordinary primes of the curve at every specialization. -/
def CoversHilbertLevel (n : Ideal (𝓞 F)) (p : ℕ) (bad : Finset (FinPlace F)) : Prop :=
  ∀ v : FinPlace F, v ∉ bad → ¬v.asIdeal ∣ n ∧ v.asIdeal ∉ above F p

/-- The global compact weight algebra and its classical Galois representations.
The distinguished specialization and the auxiliary points have common good
Frobenius polynomials. At the distinguished point the readings are those of
the given normalized form. -/
structure HilbertPointSystem (η : Cl →* K) (a : Ideal (𝓞 F) → K) (k : ℕ)
    (bad : Finset (FinPlace F)) where
  Coeff : Type
  Aux : Type
  [ring : CommRing Coeff]
  [topology : TopologicalSpace Coeff]
  [compact : CompactSpace Coeff]
  point : Option Aux → Coeff →+* K
  continuous_point : ∀ i, Continuous (point i)
  separates : Function.Injective fun x : Coeff ↦ fun i : Aux ↦ point (some i) x
  rho : Option Aux → Gal(Ω/F) →* GL (Fin 2) K
  continuous_rho : ∀ i, Continuous (rho i)
  conjugation : Gal(Ω/F)
  square_one : conjugation * conjugation = 1
  odd : ∀ i, (rho (some i) conjugation).val.det = -1
  badAux : Aux → Finset (FinPlace F)
  traceCoeff : FinPlace F → Coeff
  detCoeff : FinPlace F → Coeff
  good : ∀ (i : Option Aux) (v : FinPlace F), v ∉ i.elim bad badAux → ∀ A : ClosurePlace, IsPlaceOver A v →
    (∀ g ∈ inertiaGroup Gal(Ω/F) A, rho i g = 1) ∧ ∀ g : Gal(Ω/F), IsFrob A v.q g →
      (rho i g).val.charpoly = X^2 - C (point i (traceCoeff v)) * X + C (point i (detCoeff v))
  eigen : ∀ v, point none (traceCoeff v) = a v.asIdeal
  constant : ∀ (v : FinPlace F), v ∉ bad → ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
    point none (detCoeff v) = rayWeight η v.asIdeal * (v.q : K) ^ (k-1)

attribute [instance] HilbertPointSystem.ring HilbertPointSystem.topology HilbertPointSystem.compact

variable {η : RayIdealClass F n hn →* PadicAlgCl p} {a : Ideal (𝓞 F) → PadicAlgCl p}
  {bad : Finset (FinPlace F)}
  (S : HilbertPointSystem (F := F) (p := p) (n := n) (hn := hn) η a k bad)

/-- Ordinary local-global compatibility on the auxiliary classical points. -/
def HilbertPointSystem.AuxiliaryOrdinary : Prop :=
  ∀ v : FinPlace F, p ∣ v.q → ∀ A : ClosurePlace, IsPlaceOver A v → ∀ i : S.Aux,
    ∃ (α : decompGroup Gal(Ω/F) A →* Kˣ) (M : GL (Fin 2) K),
      Continuous α ∧ (∀ g, g.val ∈ inertiaGroup Gal(Ω/F) A → α g = 1) ∧
      (∀ g, IsFrob A v.q g.val → (α g : K) = S.point (some i) (S.traceCoeff v)) ∧
      ∀ g : decompGroup Gal(Ω/F) A, (M⁻¹ * S.rho (some i) g.val * M).val 1 0 = 0 ∧
        (M⁻¹ * S.rho (some i) g.val * M).val 1 1 = α g

/-- Irreducibility on the distinguished representation in this same family. -/
def HilbertPointSystem.TargetIrreducible : Prop :=
  ∀ V : Submodule K (Fin 2 → K), (∀ g x, x ∈ V → (S.rho none g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤

/-- Specialize the oriented quotient and read both global characters by narrow
Artin reciprocity. The residual conclusion is at the individual classical point. -/
theorem HilbertPointSystem.ordinary (ht : localizedPoint ι p k η χ a)
    (hl : S.AuxiliaryOrdinary) (hi : S.TargetIrreducible) :
    IsOrdinaryHilbertRepresentation F p k bad (hilbertRayAvatar η) (fun v ↦ a v.asIdeal) (S.rho none) ∧
    ∀ g : Gal(Ω/F), ‖(S.rho none g).val.trace - (1 + (hilbertRayAvatar χ g : K))‖ < 1 :=
  ordinary_representation_of_localized_hilbert_point S.point S.continuous_point S.separates S.rho
    S.continuous_rho hi S.conjugation S.square_one S.odd (fun i ↦ i.elim bad S.badAux)
    S.traceCoeff S.detCoeff S.good ht S.eigen S.constant hl

variable (F p)

/-- Global interpolation for each localized, normalized, all-cusp point. -/
def StabilizedGlobalInput : Type 1 :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ} (_ : 2 < k) {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K} (_ : localizedPoint ι p k η χ a)
    (bad : Finset (FinPlace F)) (_ : CoversHilbertLevel n p bad), HilbertPointSystem η a k bad

/-- Arithmetic ordinary filtrations at the auxiliary points of the global producer. -/
def StabilizedOrdinaryInput (G : StabilizedGlobalInput F p) : Prop :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ} (hk : 2 < k) {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K} (ht : localizedPoint ι p k η χ a)
    (bad : Finset (FinPlace F)) (hb : CoversHilbertLevel n p bad), (G hk ht bad hb).AuxiliaryOrdinary

/-- Irreducibility of the distinguished specialization with these local filtrations. -/
def StabilizedIrreducibilityInput (G : StabilizedGlobalInput F p) : Prop :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ} (hk : 2 < k) {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K} (ht : localizedPoint ι p k η χ a)
    (bad : Finset (FinPlace F)) (hb : CoversHilbertLevel n p bad),
    (G hk ht bad hb).AuxiliaryOrdinary → (G hk ht bad hb).TargetIrreducible

variable {F p}

/-- Attachment of every coordinate in the specified integral Hecke family. -/
theorem LocalizedHeckeFamily.represented (hk : 2 < k) (bad : Finset (FinPlace F))
    (hb : CoversHilbertLevel n p bad) (G : StabilizedGlobalInput F p)
    (ordinary : StabilizedOrdinaryInput F p G) (irr : StabilizedIrreducibilityInput F p G) (i : f) :
    IsOrdinaryHilbertRepresentation F p k bad (H.nebentype i) (H.reading i)
      ((G hk (H.point i) bad hb).rho none) := by
  have hloc := ordinary hk (H.point i) bad hb
  exact ((G hk (H.point i) bad hb).ordinary (H.point i) hloc (irr hk (H.point i) bad hb hloc)).1

end ERH.DKRibet
end
