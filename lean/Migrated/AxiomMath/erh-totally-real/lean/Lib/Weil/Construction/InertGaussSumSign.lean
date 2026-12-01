import Lib.Adelic.Adeles.Basic
import Lib.General.NumberTheory.InertResidueOrder
import Lib.Weil.Construction.GaussSumOrbitSign

/-!
# The sign of a hermitian Gauss sum at a place fixed by conjugation, without roots of unity

`New.stdLattice.eq_one_of_gauss_sum_of_inert` (`Lib.Weil.Construction.FiniteCocycle`) determines
the sign of the Gauss sum in the finite Weil cocycle at an inert place `w` from two facts special
to fields containing a square root `i` of `-1`: multiplication by `i` preserves the terms, and the
residue cardinality `r` of the real place below satisfies `-r ≡ 1` modulo `4`.

`New.eq_one_of_gauss_sum_of_star_eq` is the same statement for an arbitrary CM field, an arbitrary
additive character `ψ` of the finite adeles with roots of unity as values and any `r` with
`r ^ 2 = w.q`: the only hypothesis on the field at `w` is an integer `y` with `y - ȳ ∉ w`. The
rotation by `i` is replaced by `q ↦ x • (x̄ •)⁻¹ q` for an integer `x ∉ w` whose quotient `x / x̄`
has order `r + 1` in the residue field (`New.exists_sq_eq_q_and_order_of_star_eq`), and the
congruence by `-r ≡ 1` modulo `r + 1`. That the sum is real is a hypothesis here, as it is proved
separately in the application.
-/

noncomputable section

namespace New

open NumberField Valued
open scoped Pointwise

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}
  {Q : Type*} [AddCommGroup Q] [Module (Ô E) Q]

/-- The element of `Ô E` that is `1` off `w = w̄` and `0` at it. -/
private def offIdem (w : FinPlace E) : Ô E := ⟨idem (star {w})ᶜ, idem_mem_Ô (star {w})ᶜ⟩

/-- An integer outside `w = w̄`, changed to `1` at the other places, is a unit of `Ô E`. -/
private theorem isUnit_localize (hw : star w = w) {z : 𝓞 E} (hz : z ∉ w.asIdeal) :
    IsUnit (algebraMap (𝓞 E) (Ô E) z + offIdem w * (1 - algebraMap (𝓞 E) (Ô E) z)) := by
  have h_val : Valued.v (algebraMap E (LocField w) z) = 1 := v_algebraMap_eq_one hz
  refine isUnit_Ô.2 fun u ↦ ?_
  obtain rfl | hu := eq_or_ne w u
  · norm_num [offIdem, hw, h_val, hz]
  · norm_num [offIdem, star_injective.eq_iff' hw, hu.symm]

/-- On a module killed by the idempotent off `w`, the unit of `isUnit_localize` acts as `z`. -/
private theorem localize_smul (h_kill : ∀ q : Q, offIdem w • q = 0) (z : 𝓞 E) (q : Q) :
    (algebraMap (𝓞 E) (Ô E) z + offIdem w * (1 - algebraMap (𝓞 E) (Ô E) z)) • q =
      algebraMap (𝓞 E) (Ô E) z • q := by
  rw [add_smul, mul_comm, mul_smul, h_kill, smul_zero, add_zero]

/-- Multiplication by an integer outside `w = w̄`, as a permutation of a module killed by the
idempotent off `w`. -/
private def smulPerm (hw : star w = w) (_h_kill : ∀ q : Q, offIdem w • q = 0) {z : 𝓞 E}
    (hz : z ∉ w.asIdeal) : Equiv.Perm Q :=
  MulAction.toPerm (isUnit_localize hw hz).unit

private theorem smulPerm_apply (hw : star w = w) (h_kill : ∀ q : Q, offIdem w • q = 0) {z : 𝓞 E}
    (hz : z ∉ w.asIdeal) (q : Q) :
    smulPerm hw h_kill hz q = algebraMap (𝓞 E) (Ô E) z • q :=
  localize_smul h_kill z q

private theorem smulPerm_pow_apply (hw : star w = w) (h_kill : ∀ q : Q, offIdem w • q = 0)
    {z : 𝓞 E} (hz : z ∉ w.asIdeal) (d : ℕ) (q : Q) :
    (smulPerm hw h_kill hz ^ d) q = algebraMap (𝓞 E) (Ô E) (z ^ d) • q := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, smulPerm_apply, smul_smul, ← map_mul, ← pow_succ]

private theorem smulPerm_comm (hw : star w = w) (h_kill : ∀ q : Q, offIdem w • q = 0)
    {z z' : 𝓞 E} (hz : z ∉ w.asIdeal) (hz' : z' ∉ w.asIdeal) :
    Commute (smulPerm hw h_kill hz) (smulPerm hw h_kill hz') := by
  ext q
  simp only [Equiv.Perm.mul_apply, smulPerm_apply, smul_smul, mul_comm]

/-- **The sign of the hermitian Gauss sum at a place fixed by conjugation.** Let `w = w̄` be a
finite place of the CM field `E`, `y` an integer with `y - ȳ ∉ w`, and `r ^ 2 = w.q`. Let `Q` be a
finite `Ô E`-module killed by the idempotent off `w`, and `γ` hermitian-quadratic modulo the
kernel of an additive character `ψ` with roots of unity as values, with real Gauss sum. If
`‖c‖ = 1` and `c * (-r) ^ k` is the Gauss sum of `γ` times `(-r) ^ m`, then `c = 1`. -/
theorem eq_one_of_gauss_sum_of_star_eq [Fintype Q] (ψ : AddChar (𝔸f E) ℂ)
    (hψ : ∀ z : 𝔸f E, IsOfFinOrder (ψ z)) (hw : star w = w) {y : 𝓞 E}
    (hy : y - star y ∉ w.asIdeal) {γ : Q → 𝔸f E}
    (h_smul : ∀ (t : Ô E) (q : Q), ψ (γ (t • q)) = ψ (star (t : 𝔸f E) * t * γ q))
    (h_kill : ∀ q : Q, (⟨idem (star {w})ᶜ, idem_mem_Ô (star {w})ᶜ⟩ : Ô E) • q = 0)
    (h_real : IsSelfAdjoint (∑ q : Q, ψ (γ q)))
    {r : ℕ} (hr_sq : r ^ 2 = w.q) {k m : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (h_eq : c * (-(r : ℂ)) ^ k = (∑ q : Q, ψ (γ q)) * (-(r : ℂ)) ^ m) : c = 1 := by
  obtain ⟨r', hr2, hr', x, hx, hper⟩ := exists_sq_eq_q_and_order_of_star_eq hw hy
  obtain rfl : r' = r := Nat.pow_left_injective (n := 2) (by norm_num) (hr'.trans hr_sq.symm)
  have hxs : star x ∉ w.asIdeal := fun h ↦ hx (by
    have h' : x ∈ (star w).asIdeal := mem_star_place.2 h
    rwa [hw] at h')
  let A := smulPerm hw h_kill hx
  let B := smulPerm hw h_kill hxs
  have hAB : Commute A B := smulPerm_comm hw h_kill hx hxs
  have hA (q : Q) : A q = algebraMap (𝓞 E) (Ô E) x • q := smulPerm_apply hw h_kill hx q
  have hB (q : Q) : B q = algebraMap (𝓞 E) (Ô E) (star x) • q := smulPerm_apply hw h_kill hxs q
  have hApow (d : ℕ) (q : Q) : (A ^ d) q = algebraMap (𝓞 E) (Ô E) (x ^ d) • q :=
    smulPerm_pow_apply hw h_kill hx d q
  have hBpow (d : ℕ) (q : Q) : (B ^ d) q = algebraMap (𝓞 E) (Ô E) (star x ^ d) • q :=
    smulPerm_pow_apply hw h_kill hxs d q
  have hB0 : B 0 = 0 := by rw [hB, smul_zero]
  have hBpow0 (d : ℕ) : (B ^ d) 0 = 0 := by rw [hBpow, smul_zero]
  -- the terms are invariant under `A * B⁻¹`
  have h_term (p : Q) : ψ (γ (A p)) = ψ (γ (B p)) := by
    rw [hA, hB, h_smul, h_smul]
    congr 2
    have e' : star ((algebraMap (𝓞 E) (Ô E) x : Ô E) : 𝔸f E) =
        ((algebraMap (𝓞 E) (Ô E) (star x) : Ô E) : 𝔸f E) := by
      simp only [coe_algebraMap_Ô]
      exact star_algebraMap_finAdele (x : E)
    have e : star ((algebraMap (𝓞 E) (Ô E) (star x) : Ô E) : 𝔸f E) =
        ((algebraMap (𝓞 E) (Ô E) x : Ô E) : 𝔸f E) := by
      rw [← e', star_star]
    rw [e, e', mul_comm]
  have h_inv (q : Q) : ψ (γ ((A * B⁻¹) q)) = ψ (γ q) := by
    rw [Equiv.Perm.mul_apply, h_term]
    simp
  have h_zero : ψ (γ (0 : Q)) = 1 := by simpa using h_smul 0 0
  have hT0 : (A * B⁻¹) 0 = 0 := by
    have hB0' : B⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hB0]
    rw [Equiv.Perm.mul_apply, hB0', hA, smul_zero]
  have h_per : ∀ q : Q, q ≠ 0 → ∀ d : ℕ, ((A * B⁻¹) ^ d) q = q → (r' + 1) ∣ d := by
    intro q hq d hd
    refine hper d ?_
    by_contra hz
    -- then `x̄ ^ d - x ^ d` acts invertibly, but it kills `(B ^ d)⁻¹ q ≠ 0`
    rw [hAB.inv_right.mul_pow, inv_pow, Equiv.Perm.mul_apply] at hd
    set p := (B ^ d)⁻¹ q with hp
    have hq' : q = (B ^ d) p := by rw [hp]; simp
    have h1 : algebraMap (𝓞 E) (Ô E) (x ^ d) • p = algebraMap (𝓞 E) (Ô E) (star x ^ d) • p := by
      rw [← hApow, ← hBpow]
      exact hd.trans hq'
    have h2 : algebraMap (𝓞 E) (Ô E) (star x ^ d - x ^ d) • p = 0 := by
      rw [map_sub, sub_smul, h1, sub_self]
    have h3 := (isUnit_localize hw hz).smul_eq_zero.1
      ((localize_smul h_kill _ p).trans h2)
    apply hq
    rw [hq', h3]
    exact hBpow0 d
  have hr : (-(r' : ℤ)) ≡ 1 [ZMOD ((r' + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by push_cast; ring⟩
  exact eq_one_of_perm_period_dvd (A * B⁻¹) hT0 (N := r' + 1) (by omega) h_per h_inv
    (fun q ↦ hψ _) h_zero h_real hr hc (by simpa using h_eq)

end New
