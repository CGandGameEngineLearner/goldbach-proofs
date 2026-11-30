import New.Colmez.LocalFourier

/-!
# The Weyl element of the Weil representation on the standard function at an unramified place

Source: Yuan–Zhang–Zhang, *The Gross–Zagier formula on Shimura curves*, §2.1.3 (the formula
`r(w) φ(x, u) = γ(V, u) ∫_V φ(y, u) ψ(u ⟨x, y⟩) d_u y` for the Weyl element `w = (0 1; -1 0)`),
used in Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2 and §7.2 through the invariance of
the standard Schwartz function under `GL₂(O_v)`.

Let `K` be a number field, `w` a finite place not dividing the different of `K / ℚ`, `ψ_w` the
local additive character and the Haar measure on `K_w` with `vol(O_w) = 1`. On `V = K_w^n` take
the pairing `⟨x, y⟩ = x ⬝ᵥ G *ᵥ y` for a matrix `G` with entries in `O_w` that has an inverse
with entries in `O_w` (a unimodular lattice `O_w^n`).

* `integral_pi_localAddChar_bilin`: `∫_{O_w^n} ψ_w(⟨x, y⟩) dy` is the characteristic function of
  `O_w^n`;
* `weylWeil γ G φ`: the operator `φ ↦ (x, u) ↦ γ(u) ∫ φ(y, u) ψ_w(u ⟨x, y⟩) dy`;
* `stdFun`: the standard function, the characteristic function of `O_w^n × O_w^×`;
* `weylWeil_stdFun`: if `γ(u) = 1` for units `u`, the operator fixes the standard function.

Not in this file: the Weil index `γ(V, u)` itself and the fact that it is `1` on units at such a
place; the statement that `weylWeil` together with the operators of the upper triangular group
(`ERH.Colmez.borelWeil`) defines a representation of `GL₂(K_w)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory Matrix

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- The standard lattice `O_w^n` of `K_w^n`. -/
abbrev stdLattice (n : Type*) : Set (n → LocField w) :=
  Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))

variable {w} in
omit [Fintype n] in
lemma mem_stdLattice {x : n → LocField w} : x ∈ stdLattice K w n ↔ ∀ i, x i ∈ LocInt w := by
  simp [stdLattice, Set.mem_pi]

/-- **The Fourier transform of the characteristic function of a unimodular lattice** at a place
not dividing the different is the characteristic function of the lattice. -/
theorem integral_pi_localAddChar_bilin [DecidableEq n]
    (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (G H : Matrix n n (LocField w))
    (hG : ∀ i j, G i j ∈ LocInt w) (hH : ∀ i j, H i j ∈ LocInt w) (hHG : H * G = 1)
    (x : n → LocField w) :
    ∫ y in stdLattice K w n, ((localAddChar K w (x ⬝ᵥ G *ᵥ y) : Circle) : ℂ) =
      (stdLattice K w n).indicator 1 x := by
  have h1 : ∀ y : n → LocField w, x ⬝ᵥ G *ᵥ y = ∑ i, (x ᵥ* G) i * y i := fun y ↦ by
    rw [dotProduct_mulVec]
    rfl
  simp_rw [h1]
  rw [integral_pi_localAddChar K w hw]
  have h2 : x ᵥ* G ∈ stdLattice K w n ↔ x ∈ stdLattice K w n := by
    rw [mem_stdLattice, mem_stdLattice]
    constructor
    · intro h i
      have h3 : x = (x ᵥ* G) ᵥ* H := by
        rw [vecMul_vecMul, mul_eq_one_comm.1 hHG, vecMul_one]
      rw [h3]
      exact sum_mem fun j _ ↦ mul_mem (h j) (hH j i)
    · intro h i
      exact sum_mem fun j _ ↦ mul_mem (h j) (hG j i)
  by_cases hx : x ∈ stdLattice K w n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.2 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hc ↦ hx (h2.1 hc))]

/-- The operator of the Weyl element on functions on `K_w^n × K_w^×`, for the pairing with matrix
`G` and a factor `γ` (in the Weil representation: the Weil index):
`(x, u) ↦ γ(u) ∫ φ(y, u) ψ_w(u ⟨x, y⟩) dy`. -/
def weylWeil (γ : (LocField w)ˣ → ℂ) (G : Matrix n n (LocField w))
    (φ : (n → LocField w) → (LocField w)ˣ → ℂ) (x : n → LocField w) (u : (LocField w)ˣ) : ℂ :=
  γ u * ∫ y, φ y u * ((localAddChar K w ((u : LocField w) * (x ⬝ᵥ G *ᵥ y)) : Circle) : ℂ)

open Classical in
/-- The standard function on `K_w^n × K_w^×`: the characteristic function of `O_w^n × O_w^×`. -/
def stdFun (n : Type*) (x : n → LocField w) (u : (LocField w)ˣ) : ℂ :=
  if x ∈ stdLattice K w n ∧ Valued.v (u : LocField w) = 1 then 1 else 0

/-- **The Weyl element fixes the standard function** at a place not dividing the different, for
a unimodular lattice, when the factor `γ` is `1` on units. -/
theorem weylWeil_stdFun [DecidableEq n] (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal)
    (G H : Matrix n n (LocField w)) (hG : ∀ i j, G i j ∈ LocInt w) (hH : ∀ i j, H i j ∈ LocInt w)
    (hHG : H * G = 1) (γ : (LocField w)ˣ → ℂ)
    (hγ : ∀ u : (LocField w)ˣ, Valued.v (u : LocField w) = 1 → γ u = 1) :
    weylWeil K w γ G (stdFun K w n) = stdFun K w n := by
  classical
  funext x u
  by_cases hu : Valued.v (u : LocField w) = 1
  · -- `u` is a unit: the integral is the Fourier transform of the lattice for the pairing `u G`
    have hu' : (u : LocField w) ∈ LocInt w := le_of_eq hu
    have hu'' : ((u⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
      change Valued.v ((u⁻¹ : (LocField w)ˣ) : LocField w) ≤ 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
    have h1 : ∀ y : n → LocField w,
        stdFun K w n y u * ((localAddChar K w ((u : LocField w) * (x ⬝ᵥ G *ᵥ y)) : Circle) : ℂ) =
        (stdLattice K w n).indicator (fun y ↦ ((localAddChar K w
          (x ⬝ᵥ ((u : LocField w) • G) *ᵥ y) : Circle) : ℂ)) y := fun y ↦ by
      by_cases hy : y ∈ stdLattice K w n
      · rw [Set.indicator_of_mem hy, stdFun, ite_eq_left (⟨hy, hu⟩ : _ ∧ _), one_mul, smul_mulVec,
          dotProduct_smul, smul_eq_mul]
      · rw [Set.indicator_of_notMem hy, stdFun, ite_eq_right (fun hc ↦ hy hc.1), zero_mul]
    have hmeas : MeasurableSet (stdLattice K w n) :=
      MeasurableSet.univ_pi fun _ ↦ (Valued.isOpen_integer (LocField w)).measurableSet
    simp only [weylWeil, h1]
    rw [integral_indicator hmeas, integral_pi_localAddChar_bilin K w hw
      ((u : LocField w) • G) (((u⁻¹ : (LocField w)ˣ) : LocField w) • H)
      (fun i j ↦ mul_mem hu' (hG i j)) (fun i j ↦ mul_mem hu'' (hH i j))
      (by rw [smul_mul_smul_comm, hHG, Units.inv_mul, one_smul]), hγ u hu, one_mul]
    by_cases hx : x ∈ stdLattice K w n
    · rw [Set.indicator_of_mem hx, stdFun, ite_eq_left (⟨hx, hu⟩ : _ ∧ _)]
      rfl
    · rw [Set.indicator_of_notMem hx, stdFun, ite_eq_right (fun hc ↦ hx hc.1)]
  · -- `u` is not a unit: both sides vanish
    have h1 : ∀ y : n → LocField w,
        stdFun K w n y u * ((localAddChar K w ((u : LocField w) * (x ⬝ᵥ G *ᵥ y)) : Circle) : ℂ) =
        0 := fun y ↦ by
      rw [stdFun, ite_eq_right (fun hc ↦ hu hc.2), zero_mul]
    simp only [weylWeil, h1, integral_zero, mul_zero]
    rw [stdFun, ite_eq_right (fun hc ↦ hu hc.2)]

end ERH.Colmez
