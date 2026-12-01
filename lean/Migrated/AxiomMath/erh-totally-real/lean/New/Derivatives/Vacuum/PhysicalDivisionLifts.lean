import New.Derivatives.Vacuum.PhysicalThetaTransport

/-!
# Rational representatives of finite translates on a marked division level

Moving a representative by twice the level times an integral period kills
both characters in the ordinary finite Weil translate, including at two.
-/

noncomputable section

open New New.Space New.stdLattice Matrix NumberField

namespace ERH.PhysicalTransport

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- On a level-`N` label, shifting by `2N` times a period kills the half-pairing
and the integral semicharacter separately. -/
theorem division_period_characters {N : ℕ} {y z : n → 𝔸f E}
    (hy : N • y ∈ stdLattice E n) (hz : z ∈ stdLattice E n) :
    selfDualAddChar E (half * (star ((2 * N) • z) ⬝ᵥ y)) = 1 ∧
      semichar ((2 * N) • z) = 1 := by
  have hint := star_dotProduct_mem hy hz
  constructor
  · apply selfDualAddChar_eq_one_of_mem
    rw [star_nsmul, smul_dotProduct, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      ← mul_assoc, ← mul_assoc, mul_comm half, two_mul_half, one_mul]
    rwa [dotProduct_smul, nsmul_eq_mul] at hint
  · let t := N • z
    have ht : t ∈ stdLattice E n := (stdLattice E n).nsmul_mem hz N
    rw [mul_smul]
    change semichar (2 • t) = 1
    have hpow := semichar_smul_of_star_mul_eq_natCast (a := (2 : 𝔸f E)) (N := 4)
      (by norm_num) t
    have hsq : semichar t ^ 2 = 1 := by simpa only [sq] using semichar_mul_self ht
    simpa only [ofNat_smul_eq_nsmul, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, one_pow] using hpow

/-- The actual scalar used by the ordinary Weil translation formula is one
on these representatives. The equality also applies to the entire function. -/
theorem rho_finVec_eq_of_division_period [DecidableEq n] (V : Space E n 1) [V.IsStd]
    {N : ℕ} {x : n → 𝔸f E} (δ : n → E) (hy : N • finiteImage δ ∈ stdLattice E n)
    {z : n → 𝔸f E} (hz : z ∈ stdLattice E n) (hu : x - finiteImage δ = (2 * N) • z) :
    V.ϱ (finVec x) V.vacElem = V.ϱ (finVec (finiteImage δ)) V.vacElem ∧
      V.entireTheta (V.ϱ (finVec x) V.vacElem) = ratShift (-δ) (V.entireTheta V.vacElem) := by
  have hmem : x - finiteImage δ ∈ stdLattice E n := hu ▸ (stdLattice E n).nsmul_mem hz _
  obtain ⟨hχ, hε⟩ := division_period_characters hy hz
  simpa only [hu, hχ, hε, OneMemClass.coe_one, inv_one, mul_one, one_smul] using
    rho_finVec_eq_phase_smul_finiteImage V x δ hmem

/-- All finite translates killed modulo the period lattice by `N` admit
a rational representative with trivial ordinary translation factors. -/
theorem exists_rational_division_lift [DecidableEq n] {N : ℕ} (hN : N ≠ 0)
    (x : n → 𝔸f E) (hx : N • x ∈ stdLattice E n) :
    ∃ δ : n → E, N • finiteImage δ ∈ stdLattice E n ∧
      x - finiteImage δ ∈ stdLattice E n ∧
      selfDualAddChar E (half * (star (x - finiteImage δ) ⬝ᵥ finiteImage δ)) = 1 ∧
      semichar (x - finiteImage δ) = 1 ∧
      ∀ (V : Space E n 1) [V.IsStd],
        V.ϱ (finVec x) V.vacElem = V.ϱ (finVec (finiteImage δ)) V.vacElem ∧
        V.entireTheta (V.ϱ (finVec x) V.vacElem) = ratShift (-δ) (V.entireTheta V.vacElem) := by
  let d := (isUnit_natCast_finAdele (E := E) (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hN)).unit
  have hopen : IsOpen {y : n → 𝔸f E | d.inv • (x - y) ∈ stdLattice E n} :=
    isOpen_stdLattice.preimage (f := fun y : n → 𝔸f E ↦ d.inv • (x - y)) (by fun_prop)
  obtain ⟨δ, hz⟩ := denseRange_finiteImage.exists_mem_open hopen ⟨x, by simp⟩
  let z := d.inv • (x - finiteImage δ)
  change z ∈ stdLattice E n at hz
  have hu : x - finiteImage δ = (2 * N) • z := by
    rw [← Nat.cast_smul_eq_nsmul (R := 𝔸f E)]
    change x - finiteImage δ = d.val • (d.inv • (x - finiteImage δ))
    rw [← mul_smul, d.val_inv, one_smul]
  have hmem : x - finiteImage δ ∈ stdLattice E n := hu ▸ (stdLattice E n).nsmul_mem hz _
  have hy : N • finiteImage δ ∈ stdLattice E n := by
    have hh := (stdLattice E n).sub_mem hx ((stdLattice E n).nsmul_mem hmem N)
    rwa [smul_sub, sub_sub_cancel] at hh
  obtain ⟨hc, hs⟩ := division_period_characters hy hz
  exact ⟨δ, hy, hmem, hu ▸ hc, hu ▸ hs, fun V _ ↦ rho_finVec_eq_of_division_period V δ hy hz hu⟩

end ERH.PhysicalTransport
