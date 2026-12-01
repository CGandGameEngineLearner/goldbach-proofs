import Lib.Adelic.Adeles.LocalFactors
import Lib.ClassField.Places.TameInertia
import Lib.Weil.DualPair.GaloisLawTo

/-! # The signed local factor of the CM torsion diagram

On a level-`N` division label, changing an integral adelic multiplier modulo
`N` changes its theta translate by an `N`th root of unity. Modulo `N²` the
signed vectors coincide. Above an exceptional prime the fixed-support labels
are already integral. Their entire local factor can be removed from the signed
translate before computing any Taylor coefficient.
-/

noncomputable section

namespace New.Space

open Matrix stdLattice NumberField

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε)

/-- Changing the lift of a torsion point multiplies the signed translate by
the value of the integral trace-one Heisenberg cocycle. -/
theorem finHeisenbergOp_vacuum_period (x y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
    V.finHeisenbergOp x V.vacElem =
      selfDualAddChar E (star traceOneAdele * (star y ⬝ᵥ x)) •
        V.finHeisenbergOp (x + y) V.vacElem := by
  simpa only [finHeisenbergOp_vacElem hy] using V.finHeisenbergOp_finHeisenbergOp x y V.vacElem

omit [DecidableEq n] in
/-- On an `N`-division label the change-of-lift cocycle has order dividing
`N`, with the trace-one refinement also at 2. -/
theorem torsion_period_phase_pow {N : ℕ} {x y : n → 𝔸f E}
    (hx : N • x ∈ stdLattice E n) (hy : y ∈ stdLattice E n) :
    (selfDualAddChar E (star traceOneAdele * (star y ⬝ᵥ x))) ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  apply selfDualAddChar_eq_one_of_mem
  have h := mul_mem (star_mem_Ô (traceOneAdele_mem (E := E))) (star_dotProduct_mem hx hy)
  simpa only [dotProduct_smul, mul_smul_comm] using h

/-- Congruent integral adelic multipliers at the division level act on its
labelled vacuum line through the same point and an explicit torsion scalar. -/
theorem finHeisenbergOp_congr_level {N : ℕ} {x : n → 𝔸f E}
    (hx : N • x ∈ stdLattice E n) (a b c : Ô E) (hab : b = a + (N : Ô E) * c) :
    ∃ ζ : ℂ, ζ ^ N = 1 ∧ V.finHeisenbergOp (a.val • x) V.vacElem =
        ζ • V.finHeisenbergOp (b.val • x) V.vacElem := by
  let y := c.val • (N • x)
  have hy : y ∈ stdLattice E n := smul_mem_stdLattice c.property hx
  have heq : b.val • x = a.val • x + y := by
    rw [hab, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, add_smul, mul_comm (N : 𝔸f E),
      mul_smul, Nat.cast_smul_eq_nsmul]
  refine ⟨_, torsion_period_phase_pow (x := a.val • x) (y := y) ?_ hy, heq ▸ V.finHeisenbergOp_vacuum_period _ _ hy⟩
  rw [smul_comm]
  exact smul_mem_stdLattice a.property hx

/-- The modulus `N` is exact on the labelled lines. Distinct classes are
detected by the orthogonality of translations, evaluated at the single
constant division label `1/N` at any marked coordinate. -/
theorem finHeisenbergOp_congr_level_iff {N : ℕ} (hN : N ≠ 0) (j : n) (a b : Ô E) :
    (∀ x : n → 𝔸f E, N • x ∈ stdLattice E n → ∃ ζ : ℂ, ζ ^ N = 1 ∧
      V.finHeisenbergOp (a.val • x) V.vacElem = ζ • V.finHeisenbergOp (b.val • x) V.vacElem) ↔
      (N : Ô E) ∣ b - a := by
  constructor
  · intro h
    let r : 𝔸f E := algebraMap E _ (N : E)⁻¹
    have hr : (N : 𝔸f E) * r = 1 := by
      change (N : 𝔸f E) * algebraMap E _ (N : E)⁻¹ = 1
      rw [← map_natCast (algebraMap E (𝔸f E)) N, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), map_one]
    let x (_ : n) := r
    have hx : N • x ∈ stdLattice E n := by
      intro i
      change N • r ∈ Ô E
      simpa only [nsmul_eq_mul, hr] using (one_mem (Ô E))
    obtain ⟨ζ, hζ, heq⟩ := h x hx
    have hz : ζ ≠ 0 := by rintro rfl; simp [hN] at hζ
    have hl : b.val • x - a.val • x ∈ stdLattice E n := by
      by_contra hbad
      have ho := V.dataInner_finHeisenbergOp_vacElem_eq_zero_of_sub_notMem hbad
      rw [heq, map_smul, V.dataInner_finHeisenbergOp, dataInner_vacElem_vacElem,
        smul_eq_mul, mul_one] at ho
      exact hz ho
    have hmem : (b.val - a.val) * r ∈ Ô E := by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, x] using (mem_stdLattice.mp hl j)
    refine ⟨⟨_,hmem⟩, Subtype.ext ?_⟩
    change b.val - a.val = (N : 𝔸f E) * ((b.val - a.val) * r)
    rw [mul_left_comm, hr, mul_one]
  · rintro ⟨c, hc⟩ x hx
    apply V.finHeisenbergOp_congr_level hx a b c
    exact eq_add_of_sub_eq' hc

/-- The principal level `N²` acts trivially on the signed vector itself. No
invertibility assumption at the reading prime is needed. -/
theorem finHeisenbergOp_congr_level_sq {N : ℕ} {x : n → 𝔸f E}
    (hx : N • x ∈ stdLattice E n) (a b c : Ô E) (hab : b = a + (N : Ô E)^2 * c) :
    V.finHeisenbergOp (a.val • x) V.vacElem = V.finHeisenbergOp (b.val • x) V.vacElem := by
  let z := c.val • (N • x)
  have hz : z ∈ stdLattice E n := smul_mem_stdLattice c.property hx
  have hy : N • z ∈ stdLattice E n := (stdLattice E n).nsmul_mem hz N
  have hN : N • (a.val • x) ∈ stdLattice E n := by
    rw [smul_comm]
    exact smul_mem_stdLattice a.property hx
  have hphase : star (N • z) ⬝ᵥ (a.val • x) ∈ Ô E := by
    rw [star_nsmul, smul_dotProduct, ← dotProduct_smul]
    exact star_dotProduct_mem hN hz
  have heq : b.val • x = a.val • x + N • z := by
    rw [hab, Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, add_smul, sq]
    simp only [z, mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul]
    exact congrArg (fun t : n → 𝔸f E ↦ a.val • x + N • t) (smul_comm N c.val x)
  simpa only [heq, selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) hphase), one_smul]
    using V.finHeisenbergOp_vacuum_period (a.val • x) (N • z) hy

/-- Integral components on a conjugation-stable set of places may be deleted
from the signed translate. The mixed character is exactly one because the
two adelic components have disjoint support. -/
theorem finHeisenbergOp_remove_integral_places (S : Set (FinPlace E))
    (hS : star ⁻¹' S = S) (x : n → 𝔸f E) (hx : idem S • x ∈ stdLattice E n) :
    V.finHeisenbergOp (idem Sᶜ • x) V.vacElem = V.finHeisenbergOp x V.vacElem := by
  have hdisj : star (idem S • x) ⬝ᵥ (idem Sᶜ • x) = 0 := by
    rw [star_smul, star_idem, hS, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, idem_compl, mul_sub, mul_one, idem_mul_self, sub_self, zero_mul]
  have hsum : idem Sᶜ • x + idem S • x = x := by
    rw [← add_smul, idem_compl, sub_add_cancel, one_smul]
  simpa only [hdisj, mul_zero, AddChar.map_zero_eq_one, one_smul, hsum] using
    V.finHeisenbergOp_vacuum_period (idem Sᶜ • x) (idem S • x) hx

/-- An integral multiplier equal to one off a conjugation-stable set of places
acts trivially on a label integral there. This also holds at dyadic places. -/
theorem finHeisenbergOp_local_multiplier (S : Set (FinPlace E)) (hS : star ⁻¹' S = S)
    (x : n → 𝔸f E) (hx : idem S • x ∈ stdLattice E n)
    (u : Ô E) (hu : ∀ w ∉ S, u.val w = 1) :
    V.finHeisenbergOp (u.val • x) V.vacElem = V.finHeisenbergOp x V.vacElem := by
  have hi : idem S • (u.val • x) ∈ stdLattice E n := by
    rw [smul_comm]
    exact smul_mem_stdLattice u.property hx
  have he : idem Sᶜ * u.val = idem Sᶜ := by
    classical
    ext w
    by_cases hw : w ∈ S <;> simp [hw, hu]
  rw [← V.finHeisenbergOp_remove_integral_places S hS _ hi, ← mul_smul, he]
  exact V.finHeisenbergOp_remove_integral_places S hS x hx

end New.Space

namespace New

open Matrix stdLattice NumberField

/-- Local support in the splitting-field product formula for the reflex norm.
For a unit at a place of the reflex field over `p`, the descended product of
the inverse-type embeddings is integral and is exactly one away from `p`. -/
theorem reflexProduct_locIdele_support {R E K : Type} [Field R] [NumberField R] [Field E]
    [NumberField E] [Field K] [NumberField K] [Algebra E K] {ι : Type*}
    (T : Finset ι) (φ : ι → R →+* K) {p : ℕ} {v : FinPlace R} (hv : (p : 𝓞 R) ∈ v.asIdeal)
    (u : (LocField v)ˣ) (hu : Valued.v u.val = 1) {b : 𝔸f E}
    (hb : finAdeleIncl E K b = ∏ i ∈ T, adeleMap (φ i) (locIdele v u).val) :
    b ∈ Ô E ∧ ∀ w : FinPlace E, (p : 𝓞 E) ∉ w.asIdeal → b w = 1 := by
  constructor
  · apply (adeleMap_mem_Ô (algebraMap E K)).mp
    rw [← show finAdeleIncl E K = adeleMap (algebraMap E K) from rfl, hb]
    exact (Ô K).prod_mem fun i _ ↦ (adeleMap_mem_Ô (φ i)).mpr
      ((idelesUnitOff_empty.le (locIdele_mem_idelesUnitOff hu)).1)
  · intro w hw
    obtain ⟨W, hW⟩ := FinPlace.comap_surjective (algebraMap E K) w
    have hpW : (p : 𝓞 K) ∉ W.asIdeal := by
      rwa [← hW, FinPlace.mem_comap, map_natCast] at hw
    apply (locMap (algebraMap E K) hW).injective
    rw [map_one, ← adeleMap_apply _ hW]
    change evalAt W (finAdeleIncl E K b) = 1
    rw [hb, map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hne : W.comap (φ i) ≠ v := by
      intro he
      rw [← he, FinPlace.mem_comap, map_natCast] at hv
      exact hpW hv
    rw [evalAt_apply, adeleMap_apply _ rfl, locIdele_apply_of_ne hne, map_one]

/-- A local reflex unit fixes the signed translate of every marked label
integral over its residue characteristic, even at wild or level primes. -/
theorem Space.finHeisenbergOp_reflex_local_unit
    {R E K n : Type} [Field R] [NumberField R] [Field E] [CMType E] [WeilData E]
    [Field K] [NumberField K] [Algebra E K] [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε) {ι : Type*} (T : Finset ι) (φ : ι → R →+* K)
    {p : ℕ} {v : FinPlace R} (hv : (p : 𝓞 R) ∈ v.asIdeal) (u : (LocField v)ˣ)
    (hu : Valued.v u.val = 1) {b : 𝔸f E}
    (hb : finAdeleIncl E K b = ∏ i ∈ T, adeleMap (φ i) (locIdele v u).val)
    (x : n → 𝔸f E) (hx : ∀ i (w : FinPlace E), (p : 𝓞 E) ∈ w.asIdeal → Valued.v (x i w) ≤ 1) :
    V.finHeisenbergOp (b • x) V.vacElem = V.finHeisenbergOp x V.vacElem := by
  obtain ⟨hi, ho⟩ := reflexProduct_locIdele_support T φ hv u hu hb
  let S := {w : FinPlace E | (p : 𝓞 E) ∈ w.asIdeal}
  have hS : star ⁻¹' S = S := by
    ext w
    change (p : 𝓞 E) ∈ (star w).asIdeal ↔ (p : 𝓞 E) ∈ w.asIdeal
    rw [mem_star_place, star_natCast]
  exact V.finHeisenbergOp_local_multiplier S hS x (fun i ↦ idem_mul_mem_Ô.mpr (hx i)) ⟨b, hi⟩ ho

private theorem semichar_nsmul {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (N : ℕ) (x : n → 𝔸f E) : semichar (N • x) = semichar x ^ (N ^ 2) := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    semichar_smul_of_star_mul_eq_natCast (a := (N : 𝔸f E)) (N := N ^ 2)
      (by simp [sq]) x

/-- The finite semicharacter is multiplicative across complementary conjugation-stable sets of places. -/
theorem stdLattice.semichar_idem_mul_compl {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (S : Set (FinPlace E)) (hS : star ⁻¹' S = S) (x : n → 𝔸f E) :
    semichar (idem Sᶜ • x) * semichar (idem S • x) = semichar x := by
  have restrictPhase (T : Set (FinPlace E)) (hT : star ⁻¹' T = T) :
      semichar (idem T • x) = selfDualAddChar E (traceOneAdele * half * (idem T * (star x ⬝ᵥ x))) := by
    rw [semichar, star_smul, star_idem, hT, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc (idem T), idem_mul_self]
  rw [restrictPhase S hS, restrictPhase Sᶜ (by rw [Set.preimage_compl, hS]),
    ← AddChar.map_add_eq_mul, ← mul_add, ← add_mul, idem_compl, sub_add_cancel, one_mul]
  rfl

/-- An integral label supported where two is a unit has trivial finite semicharacter. -/
theorem stdLattice.semichar_idem_eq_one {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (S : Set (FinPlace E)) (x : n → 𝔸f E) (hx : idem S • x ∈ stdLattice E n)
    (hhalf : idem S * half ∈ Ô E) : semichar (idem S • x) = 1 := by
  let y := (idem S * half) • (idem S • x)
  have hy : y ∈ stdLattice E n := smul_mem_stdLattice hhalf hx
  have h2 : (2 : ℕ) • y = idem S • x := by
    rw [← Nat.cast_smul_eq_nsmul (R := 𝔸f E)]
    simp only [y, Nat.cast_ofNat, ← mul_smul]
    have he : (2 : 𝔸f E) * (idem S * half) * idem S = idem S := by
      calc _ = (2 * half) * (idem S * idem S) := by ring
           _ = _ := by rw [two_mul_half, one_mul, idem_mul_self]
    rw [← mul_assoc, he]
  rw [← h2, semichar_nsmul, sq, pow_mul]
  norm_num [sq, semichar_mul_self hy]

/-- The integral phase law of a two-space Galois transport determines its
phase on every division point up to an explicit root of order dividing
`N²`, including levels divisible by the residue characteristic. The target
may use any lift of the conjugate point in the marked period lattice. -/
theorem Space.ScalesTranslationsTo.map_division_vacElem
    {E E' n : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ β L) {c : ℂ} (hc : L V.vacElem = c • V'.vacElem)
    {N : ℕ} {x : n → 𝔸f E} (hx : N • x ∈ stdLattice E n)
    {y : n → 𝔸f E'} (hβ : N • (β ∘ x) ∈ stdLattice E' n)
    (hy : y - β ∘ x ∈ stdLattice E' n) :
    ∃ ζ : ℂ, ζ ^ (N ^ 2) = 1 ∧
      L (V.finHeisenbergOp x V.vacElem) = (c * ζ) • V'.finHeisenbergOp y V'.vacElem := by
  let r := σ (semichar x) / semichar (β ∘ x)
  have hcomp : β ∘ (N • x) = N • (β ∘ x) := funext fun i ↦ map_nsmul β N (x i)
  have hr : r ^ (N ^ 2) = 1 := by
    have h := hL.map_semichar hx
    rw [hcomp, semichar_nsmul, semichar_nsmul, map_pow] at h
    rw [div_pow, h, div_self (pow_ne_zero _ (Space.semichar_ne_zero _))]
  let t := selfDualAddChar E' (star traceOneAdele * (star (y - β ∘ x) ⬝ᵥ (β ∘ x)))
  have ht : t ^ N = 1 := Space.torsion_period_phase_pow hβ hy
  have hshift : V'.finHeisenbergOp (β ∘ x) V'.vacElem = t • V'.finHeisenbergOp y V'.vacElem := by
    simpa only [add_sub_cancel] using V'.finHeisenbergOp_vacuum_period (β ∘ x) (y - β ∘ x) hy
  refine ⟨r * t, ?_, ?_⟩
  · rw [mul_pow, hr, one_mul, sq, pow_mul, ht, one_pow]
  · calc
      L (V.finHeisenbergOp x V.vacElem)
          = (c * r) • V'.finHeisenbergOp (β ∘ x) V'.vacElem := by
            rw [hL.map_finHeisenbergOp_vacElem hc]
            simp only [Space.finHeisenbergOp, _root_.smul_apply, smul_smul, r, mul_assoc,
              div_mul_cancel₀ _ (Space.semichar_ne_zero _)]
      _ = _ := by rw [hshift, smul_smul, mul_assoc]

/-- The rational division diagram only has to commute modulo the target
half-ideal. The residual phase has order dividing `N²`. At a residue-`p`
reading, inertia fixes its prime-to-`p` component, also when `p ∣ N`. -/
theorem Space.ScalesTranslationsTo.map_rational_division_vacElem
    {E E' n : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ β L) {c : ℂ} (hc : L V.vacElem = c • V'.vacElem)
    {N : ℕ} (hN : N ≠ 0) {γ : n → E} {δ : n → E'}
    (hγ : N • γ ∈ idealLattice E n) (hδ : N • δ ∈ idealLattice E' n)
    (hdiag : finiteImage δ - β ∘ finiteImage γ ∈ stdLattice E' n) :
    ∃ ζ : ℂ, ζ ^ (N ^ 2) = 1 ∧
      L (V.finHeisenbergOp (finiteImage γ) V.vacElem) =
        (c * ζ) • V'.finHeisenbergOp (finiteImage δ) V'.vacElem ∧
      ∀ {p : ℕ}, p.Prime → ∀ (A : ValuationSubring ℂ), A.valuation p < 1 →
        ∀ τ ∈ inertiaGroup (ℂ ≃+* ℂ) A,
          τ (ζ ^ ((p ^ N.factorization p) ^ 2)) = ζ ^ ((p ^ N.factorization p) ^ 2) := by
  have hsource : N • finiteImage γ ∈ stdLattice E n := by simpa only [map_nsmul] using mem_idealLattice.mp hγ
  have htarget : N • finiteImage δ ∈ stdLattice E' n := by simpa only [map_nsmul] using mem_idealLattice.mp hδ
  have hd := (stdLattice E' n).nsmul_mem hdiag N
  rw [nsmul_sub] at hd
  obtain ⟨ζ, hζ, he⟩ := hL.map_division_vacElem hc hsource
    (by simpa only [sub_sub_cancel] using sub_mem htarget hd) hdiag
  refine ⟨ζ, hζ, he, fun {p} hp A hA τ hτ ↦ ?_⟩
  let q := N / p ^ N.factorization p
  have hcop : p.Coprime q := Nat.coprime_ordCompl hp hN
  have hfact : p ^ N.factorization p * q = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hroot : (ζ ^ ((p ^ N.factorization p) ^ 2)) ^ (q ^ 2) = 1 := by
    rw [← pow_mul, ← mul_pow, hfact, hζ]
  exact Cohomology.inertia_fixes_root_of_unit hτ ((hcop.pow_right 2).valuation_eq_one hA)
    hroot (map_one _) (smul_one _)

end New
