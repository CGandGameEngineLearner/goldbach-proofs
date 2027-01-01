import Conjectures.Liuxiv.FunctionFieldLinearSystems
import Conjectures.Liuxiv.FunctionFieldQuadraticApproximation

/-!
# Detecting squares in all completions of a global function field

Liu, liuxiv:2612.0205v1, p. 62, proof of Theorem 4.11.
A hypothetical adelic root of a nonsquare gives a uniform upper bound for
counts of effective divisor pairs. Cutting the degree in different ways
gives an extra unbounded factor in the lower bound.
-/

noncomputable section
namespace Liuxiv.FunctionFieldSquarePrinciple
open FunctionFieldLinearSystems FunctionFieldQuadraticApproximation FunctionFieldIdeleDivisor
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality FunctionFieldIdeleDegree
open FunctionFieldRationalDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F)
    (B P H : GlobalFunctionFieldPlace k F →₀ ℤ)
    (a : Fˣ) (r : (FunctionFieldAdeleRing k F)ˣ)
    (hn : ∀ b : F, a.val ≠ b ^ 2) (hr : r.val ^ 2 = diagonalEmbedding h a.val)
    (t : ℤ)

/-- Two sections and the residual effective divisors after simultaneous approximation. -/
abbrev Records := Variables h B r × pairs k F (2 * weighted B - t)

def records (p : pairs k F t) (q : Records h B r t) : Prop :=
  ∃ u v : (FunctionFieldAdeleRing k F)ˣ,
    u.val = diagonalEmbedding h q.1.1.val + r.val * diagonalEmbedding h q.1.2.val ∧
    v.val = diagonalEmbedding h q.1.1.val - r.val * diagonalEmbedding h q.1.2.val ∧
    q.2.val.1 = B + divisor h u - p.val.1 ∧ q.2.val.2 = B + divisor h v - p.val.2

include hn hr in
theorem record_exists (ht : t < 2 * (1 + weighted B - riemannConstant h)) (p : pairs k F t) :
    ∃ q : Records h B r t, records h B r t p q := by
  obtain ⟨x, hx, y, hy, u, v, hu, hv, h₁, h₂, hz⟩ :=
    approximate h B p.val.1 p.val.2 r a p.property.1 p.property.2.1 hn hr
      (p.property.2.2.trans_lt ht)
  have he := remainder_degree h B p.val.1 p.val.2 u v hz
  rw [p.property.2.2] at he
  exact ⟨((⟨x, hx⟩, ⟨y, hy⟩), ⟨(_, _), sub_nonneg.mpr h₁, sub_nonneg.mpr h₂, he⟩),
    u, v, hu, hv, rfl, rfl⟩

/-- A pair can have many records, but no record represents two different pairs. -/
theorem record_unique (p p' : pairs k F t) (q : Records h B r t)
    (hp : records h B r t p q) (hp' : records h B r t p' q) : p = p' := by
  obtain ⟨u, v, hu, hv, h₁, h₂⟩ := hp
  obtain ⟨u', v', hu', hv', h₁', h₂'⟩ := hp'
  have eu : u' = u := Units.ext (hu'.trans hu.symm)
  have ev : v' = v := Units.ext (hv'.trans hv.symm)
  subst u' v'
  exact Subtype.ext (Prod.ext (sub_right_injective (h₁.symm.trans h₁'))
    (sub_right_injective (h₂.symm.trans h₂')))

theorem finite_records : Finite (Records h B r t) := by
  have h₁ : Finite (space h B) := space_finite h B
  have h₂ : Finite (space h (B + divisor h r)) := space_finite h (B + divisor h r)
  have := finite_pairs h (2 * weighted B - t)
  unfold Records Variables
  infer_instance

include hn hr in
theorem pair_bound (ht : t < 2 * (1 + weighted B - riemannConstant h)) :
    Nat.card (pairs k F t) ≤ Nat.card k ^ (ell h B + ell h (B + divisor h r)) *
      Nat.card (pairs k F (2 * weighted B - t)) := by
  choose f hf using record_exists h B a r hn hr t ht
  have hi : Function.Injective f := by
    intro p p' he
    exact record_unique h B r t p p' (f p') (he ▸ hf p) (hf p')
  have := finite_records h B r t
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  unfold Records Variables
  rw [Nat.card_prod, Nat.card_prod, card_space, card_space, pow_add]

theorem upper (hb : 0 ≤ weighted B) : (ell h B : ℤ) ≤ 1 + weighted B := by
  by_cases he : ell h B = 0
  · omega
  exact ell_upper B h (Nat.pos_of_ne_zero he)

variable (n : ℕ)

def window (P H : GlobalFunctionFieldPlace k F →₀ ℤ) (n : ℕ) :
    GlobalFunctionFieldPlace k F →₀ ℤ :=
  step P (H + H) n

def total (P H : GlobalFunctionFieldPlace k F →₀ ℤ) (n : ℕ) : ℤ :=
  ((2*n : ℕ) : ℤ) * weighted P + 2 * weighted H

omit [Algebra (RatFunc k) F] in
theorem window_degree :
    weighted (window P H n) = 2 * weighted H + n * weighted P := by
  rw [window, degree_step, map_add, two_mul]

omit [Algebra (RatFunc k) F] in
theorem complementary : 2 * weighted (window P H n) - total P H n = 2 * weighted H := by
  rw [window_degree, total, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem admissible (hh : riemannConstant h ≤ weighted H) :
    total P H n < 2 * (1 + weighted (window P H n) - riemannConstant h) := by
  have := complementary P H n
  omega

include hr in
theorem exponent_bound (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) :
    ell h (window P H n) + ell h (window P H n + divisor h r) ≤
      (2 + 4 * (weighted H).toNat) + 2*n * (weighted P).toNat := by
  have hH := le_trans (constant_nonneg h) hh
  have hw : 0 ≤ weighted (window P H n) := by rw [window_degree]; positivity
  have he : weighted (window P H n + divisor h r) = weighted (window P H n) := by
    rw [map_add, root_degree h r a hr, add_zero]
  have h₁ := upper h _ hw
  have h₂ := upper h _ (he.symm ▸ hw : 0 ≤ weighted (window P H n + divisor h r))
  rw [he] at h₂
  rw [window_degree] at h₁ h₂
  zify
  rw [Int.toNat_of_nonneg hH, Int.toNat_of_nonneg hp.le]
  linarith

/-- The cost of the residual pair is independent of n. -/
def budget (k F : Type*) [Field k] [Field F] [Algebra k F]
    (H : GlobalFunctionFieldPlace k F →₀ ℤ) : ℕ :=
  Nat.card k ^ (2 + 4 * (weighted H).toNat) * Nat.card (pairs k F (2 * weighted H))

include hn hr in
theorem pair_window (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) :
    Nat.card (pairs k F (total P H n)) ≤
      budget k F H * (Nat.card k ^ (2*n * (weighted P).toNat)) := by
  have : Finite k := h.1
  have he := pair_bound h (window P H n) a r hn hr _ (admissible h P H n hh)
  rw [complementary] at he
  refine he.trans ?_
  unfold budget
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right Nat.card_pos (exponent_bound h P H a r hr n hp hh))

include hn hr in
theorem impossible (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) : False := by
  have : Finite k := h.1
  let N := budget k F H
  have he := (many_pairs h P H (2*N) hp hh).trans (pair_window h P H a r hn hr N hp hh)
  have hc : 2*N+1 ≤ N := Nat.le_of_mul_le_mul_right he (pow_pos Nat.card_pos _)
  omega

include h in
theorem positive_step : ∃ P : GlobalFunctionFieldPlace k F →₀ ℤ, 0 < weighted P := by
  have := FunctionFieldDivisorFiniteness.infinite_places h
  obtain ⟨v⟩ := (inferInstance : Nonempty (GlobalFunctionFieldPlace k F))
  refine ⟨Finsupp.single v 1, ?_⟩
  rw [weighted_single, mul_one]
  exact Int.natCast_pos.mpr (degree_pos v h)

theorem large_base (hp : 0 < weighted P) :
    ∃ H : GlobalFunctionFieldPlace k F →₀ ℤ, riemannConstant h ≤ weighted H := by
  refine ⟨riemannConstant h • P, ?_⟩
  rw [map_zsmul, zsmul_eq_mul]
  exact le_mul_of_one_le_right (constant_nonneg h) (by omega)

theorem rational_root (hr : r.val ^ 2 = diagonalEmbedding h a.val) :
    ∃ b : F, a.val = b ^ 2 := by
  by_contra! hn
  obtain ⟨P, hp⟩ := positive_step h
  obtain ⟨H, hh⟩ := large_base h P hp
  exact impossible h P H a r hn hr hp hh

omit [Algebra (RatFunc k) F] in
theorem integral_root (v : GlobalFunctionFieldPlace k F) (y : v.localField)
    (hy : y ^ 2 ∈ v.localIntegers) : y ∈ v.localIntegers := by
  change valuationAt v (y ^ 2) ≤ 1 at hy
  rw [map_pow] at hy
  change valuationAt v y ≤ 1
  exact le_of_not_gt fun he => hy.not_gt (one_lt_pow₀ he (by decide))

/-- Choose roots place by place. Integrality of the square controls the tail,
and its invertibility makes the assembled adele a unit. -/
theorem assemble (hs : ∀ v : GlobalFunctionFieldPlace k F,
    ∃ y : v.localField, algebraMap F v.localField a.val = y ^ 2) :
    ∃ u : (FunctionFieldAdeleRing k F)ˣ, u.val ^ 2 = diagonalEmbedding h a.val := by
  choose y hy using hs
  let x : FunctionFieldAdeleRing k F := ⟨y,
    (diagonalEmbedding h a.val).property.mono fun v hv => integral_root v (y v)
      (by rw [← hy v]; exact hv)⟩
  have hx : x ^ 2 = diagonalEmbedding h a.val := by
    apply RestrictedProduct.ext
    intro v
    have e := map_pow (RestrictedProduct.evalRingHom
      (fun w : GlobalFunctionFieldPlace k F => w.localField)
      (B := fun w => w.localIntegers) v) x 2
    exact e.trans (hy v).symm
  have hu : IsUnit x := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (hx.symm ▸ (diagonalUnitsEmbedding h a).isUnit)
  exact ⟨hu.unit, hu.unit_spec.symm ▸ hx⟩

include h in
theorem square_iff (x : F) : (∃ b : F, x = b ^ 2) ↔
    ∀ v : GlobalFunctionFieldPlace k F, ∃ y : v.localField, algebraMap F v.localField x = y ^ 2 := by
  constructor
  · rintro ⟨b, rfl⟩ v
    exact ⟨_, map_pow (algebraMap F v.localField) b 2⟩
  · intro hs
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨u, hu⟩ := assemble h (Units.mk0 x hx) hs
    exact rational_root h (Units.mk0 x hx) u hu

include h in
theorem nonsquare_place (x : F) (hx : ∀ b : F, x ≠ b ^ 2) :
    ∃ v : GlobalFunctionFieldPlace k F, ∀ y : v.localField, algebraMap F v.localField x ≠ y ^ 2 := by
  by_contra! hs
  obtain ⟨b,hb⟩ := (square_iff h x).mpr hs
  exact hx b hb

include h in
theorem isSquare_iff (x : F) : IsSquare x ↔
    ∀ v : GlobalFunctionFieldPlace k F, IsSquare (algebraMap F v.localField x) := by
  simp only [isSquare_iff_exists_sq, square_iff h x]

theorem diagonal_iff (x : F) :
    IsSquare (diagonalEmbedding h x) ↔ IsSquare x := by
  refine ⟨fun hs => (isSquare_iff h x).mpr fun v => ?_, IsSquare.map (diagonalEmbedding h)⟩
  exact hs.map (RestrictedProduct.evalRingHom
    (fun w : GlobalFunctionFieldPlace k F => w.localField) (B := fun w => w.localIntegers) v)

/-- A nonzero square in the field lifts to a square of units. -/
private theorem lift_unit (u : Fˣ) (hs : IsSquare u.val) : IsSquare u := by
  obtain ⟨b, hb⟩ := hs
  have hn : b ≠ 0 := fun e => u.ne_zero (by rw [hb, e, zero_mul])
  exact ⟨Units.mk0 b hn, Units.ext hb⟩

theorem diagonal_units_iff :
    IsSquare (diagonalUnitsEmbedding h a) ↔ IsSquare a := by
  refine ⟨fun hs => lift_unit a ((diagonal_iff h a.val).mp ?_), IsSquare.map _⟩
  exact hs.map (Units.coeHom _)

theorem units_iff : IsSquare a ↔
    ∀ v, IsSquare (ideleGroupEquiv k F (diagonalUnitsEmbedding h a) v) := by
  constructor
  · rintro ⟨b, rfl⟩ v
    rw [map_mul, map_mul]
    exact ⟨_, rfl⟩
  · intro hs
    apply lift_unit
    apply (isSquare_iff h a.val).mpr
    exact fun v => (hs v).map (Units.coeHom _)

end Liuxiv.FunctionFieldSquarePrinciple
