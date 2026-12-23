import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book021
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book022
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book023

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.JetCancellation
section
/-!
# Cancellation of finite jets

For a formal homomorphism v over a field with a finite p-basis and an
order m, `exists_jet_factorization` constructs an additive substitution that
gives a factorization `α(v) = e^(q) H` with entrywise Frobenius power q.
The factor e agrees with the identity through order m. The weighted degree
of H and the degree of the substitution polynomial are at most q.

We split at several powers of p and combine the resulting tails to
increase the order of vanishing. Counting coordinates over p-power
subfields bounds q in terms of m, the matrix size and the p-rank.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

variable {n : ℕ} {k : Type*} [Field k] {v : Unitriangular n k⟦X⟧}

/-! ### Weighted degree -/

/-- Degree bound weighted by distance from the diagonal. -/
def WeightedDegreeLE (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ i j, HasDegreeLE (v i j) ((j.val - i.val) * d)

variable {d : ℕ}

private theorem weightedDegreeLE_coe (h : Unitriangular n (Polynomial k)) :
    WeightedDegreeLE (Unitriangular.map Polynomial.coeToPowerSeries.ringHom h) d ↔ h.WeightedDegreeLE d :=
  forall_congr' fun _ => forall_congr' fun _ => hasDegreeLE_coe

theorem WeightedDegreeLE.lift (hv : WeightedDegreeLE v d) :
    ∃ h : Unitriangular n (Polynomial k),
      h.WeightedDegreeLE d ∧ Unitriangular.map Polynomial.coeToPowerSeries.ringHom h = v := by
  obtain ⟨h, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  exact ⟨_, (weightedDegreeLE_coe h).mp hv, rfl⟩

theorem WeightedDegreeLE.mul {w : Unitriangular n k⟦X⟧} (hv : WeightedDegreeLE v d)
    (hw : WeightedDegreeLE w d) :
    WeightedDegreeLE (v * w) d := by
  obtain ⟨_, hv', rfl⟩ := hv.lift
  obtain ⟨_, hw', rfl⟩ := hw.lift
  rw [← map_mul, weightedDegreeLE_coe]
  exact hv'.mul hw'

theorem weightedDegreeLE_of_entry (hv : ∀ i j, HasDegreeLE (v i j) d) :
    WeightedDegreeLE v d := by
  obtain ⟨_, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  rw [weightedDegreeLE_coe]
  exact Unitriangular.WeightedDegreeLE.of_entry fun i j => hasDegreeLE_coe.mp (hv i j)

/-! ### Merging factorizations

Splitting v at q = p^a gives an initial factorization at height a
with c(X) = X. We combine these factorizations to cancel the
coefficients of e through the prescribed order.

For heights a > b with data c₁, e₁, H₁ and c₂, e₂, H₂,
and a scalar r, we can take

* c(X) = c₁(X) + c₂(rX)^s, with s = p^(a-b),
* e(X) = e₂(rX) e₁(X),
* H(X) = H₁(X) H₂(rX)^(s) (entrywise s-power).

This uses the homomorphism identity for e₁ and e₂ and their commutation in
independent variables.
-/

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A factorization at height a. The series e remains a formal homomorphism and
preserves all independent-variable commutations of v. -/
private def JetFactor (p : ℕ) [Fact p.Prime] [CharP k p] (v : Unitriangular n k⟦X⟧)
    (a : ℕ) (e : Unitriangular n k⟦X⟧) : Prop :=
  FormalAdditiveHom e ∧ (∀ z, CommuteInVariables z v → CommuteInVariables z e) ∧
    ∃ (A : AdditiveSubstitution p k) (H : Unitriangular n k⟦X⟧), A.twist = a ∧
      A.cover.natDegree ≤ p ^ a ∧
      WeightedDegreeLE H (p ^ a) ∧
      Unitriangular.map A.twistedMap v = Unitriangular.map (iterateFrobenius _ p a) e * H

variable (p) in
private theorem initial (hv : FormalAdditiveHom v) (a : ℕ) : ∃ e, JetFactor p v a e := by
  have cut := formalAdditiveHom_splitsAt hv (p ^ a)
  obtain ⟨H, hH, hsplit⟩ := cut.split
  let A := {AdditiveSubstitution.id p k with twist := a}
  let φ := map (iterateFrobenius k p a)
  refine ⟨tail p v a, cut.formal_tail, fun z h => h.tail_right _,
    A, Unitriangular.map φ H, rfl, ?_, weightedDegreeLE_of_entry (fun i j =>
      (hH i j).map (iterateFrobenius k p a)), ?_⟩
  · simpa [A] using (show 1 ≤ p ^ a from NeZero.pos (p ^ a))
  · have ea : A.twistedMap = φ := by ext : 1; simp [AdditiveSubstitution.twistedMap_apply, A, φ]
    have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ a) = 0 := by simp [NeZero.ne p]
    have ec : φ.comp (reparam (X ^ p ^ a)) = iterateFrobenius _ p a := by
      ext : 1
      rw [RingHom.comp_apply, map_reparam _ hx, map_pow, map_X, reparam_map_iterateFrobenius]
      rfl
    rw [ea]
    conv_lhs => rw [hsplit]
    rw [map_mul, ← Unitriangular.map_comp, ec]

private theorem deg_rescale {f : k⟦X⟧} (h : HasDegreeLE f d) (r : k) :
    HasDegreeLE (rescale r f) d :=
  fun i hi => by rw [coeff_rescale, h i hi, mul_zero]

/-- Add a lower-height substitution (transformed to match heights). -/
private theorem merge_substitution (A B : AdditiveSubstitution p k)
    (h : B.twist < A.twist) (hA : A.cover.natDegree ≤ p ^ A.twist)
    (hB : B.cover.natDegree ≤ p ^ B.twist)
    (r : k) :
    ∃ D : AdditiveSubstitution p k, D.twist = A.twist ∧ D.cover.natDegree ≤ p ^ A.twist ∧
      (D.cover : k⟦X⟧) = A.cover + rescale r (B.cover : k⟦X⟧) ^ p ^ (A.twist - B.twist) := by
  let t := A.twist - B.twist
  obtain ⟨P, hP, eP⟩ := (deg_rescale (hasDegreeLE_coe.mpr hB) r).exists_polynomial
  have ha : IsAdditivePolynomial p P := fun i hi => B.isAdditive i fun hz =>
    hi (by rw [← Polynomial.coeff_coe, eP, coeff_rescale, Polynomial.coeff_coe, hz, mul_zero])
  refine ⟨⟨A.twist, A.cover + P ^ p ^ t, A.isAdditive.add (ha.pow _), ?_⟩, rfl, ?_, ?_⟩
  · have hnd : ¬ p ^ t ∣ 1 := by
      have : 1 < p ^ t := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
      exact fun hd => this.not_ge (Nat.le_of_dvd Nat.one_pos hd)
    rw [Polynomial.coeff_add, ← Polynomial.coeff_coe (φ := P ^ p ^ t),
      Polynomial.coe_pow, coeff_char_pow_iterate, ite_eq_right hnd, add_zero]
    exact A.linear_ne_zero
  · refine (Polynomial.natDegree_add_le ..).trans (max_le hA ?_)
    rw [Polynomial.natDegree_pow]
    refine (Nat.mul_le_mul_left _ hP).trans ?_
    rw [← pow_add, show t + B.twist = A.twist by omega]
  · simp [eP, t]

private theorem merge (hv : FormalAdditiveHom v)
    {a b : ℕ} (h : b < a) {e f : Unitriangular n k⟦X⟧}
    (ha : JetFactor p v a e) (hb : JetFactor p v b f) (r : k) :
    JetFactor p v a (Unitriangular.map (rescale r) f * e) := by
  obtain ⟨he, hce, A, H, rfl, hA, hH, h₁⟩ := ha
  obtain ⟨hf, hcf, B, K, rfl, hB, hK, h₂⟩ := hb
  obtain ⟨D, hDn, hDd, hDc⟩ := merge_substitution A B h hA hB r
  let t := A.twist - B.twist
  have eQ : p ^ B.twist * p ^ t = p ^ A.twist := by rw [← pow_add, show B.twist + t =
      A.twist by omega]
  let τ := (iterateFrobenius k⟦X⟧ p t).comp (rescale r)
  have cross (z) (hz : CommuteInVariables z v) :
      CommuteInVariables z (Unitriangular.map (rescale r) f) :=
    (hcf z hz).rescale_right r
  refine ⟨formal_mul (formal_rescale hf r) he (cross e (hce v (formalAdditiveHom_commute hv)).symm),
    fun z hz => (cross z hz).mul_right (hce z hz), D, H * Unitriangular.map τ K, hDn, hDd,
    hH.mul ?_, ?_⟩
  · intro i j
    rw [← eQ, ← mul_assoc]
    exact (deg_rescale (hK i j) r).pow _
  · -- α_D(v) = α_A(v) τ(α_B(v)) by formal additivity
    have hτc (x : k) : (τ.comp B.twistedMap) (C x) = C (x ^ p ^ A.twist) := by
      simp [τ, rescale_C, iterateFrobenius_def, ← eQ, pow_mul]
    have hAx : constantCoeff (A.twistedMap X) = 0 := by rw [A.twistedMap_X, A.constantCoeff_cover]
    have hD := formal_eval hv A.twistedMap (τ.comp B.twistedMap) D.twistedMap hAx
      (fun x => by rw [A.twistedMap_C, hτc])
      (adicallySeparated_of_constantCoeff (by rw [D.twistedMap_X, D.constantCoeff_cover]))
      (fun x => by rw [D.twistedMap_C, hDn, hτc])
      (by rw [D.twistedMap_X, A.twistedMap_X, RingHom.comp_apply, B.twistedMap_X]; exact hDc)
    -- Move the second tail to the far left
    have comm := (cross v (formalAdditiveHom_commute hv)).eval A.twistedMap
      (iterateFrobenius k⟦X⟧ p A.twist) hAx (fun x => by simp [iterateFrobenius_def])
    have hτ : τ.comp (iterateFrobenius k⟦X⟧ p B.twist) =
        (iterateFrobenius k⟦X⟧ p A.twist).comp (rescale r) := by
      ext : 1
      simp [τ, iterateFrobenius_def, ← eQ, pow_mul]
    rw [hD, Unitriangular.map_comp, h₂, map_mul, ← Unitriangular.map_comp, hτ,
      Unitriangular.map_comp,
      comm.left_comm, h₁, mul_assoc, map_mul, mul_assoc]

/-! ### Pivoting

Our merge operation behaves like a row operation on the leading
nonconstant coefficients, since their degrees are p-powers.
We make this precise using a general pivoting lemma and coordinates
in bases over a p-power subfield.
-/

/-- Successive row operations cancel the coordinates in order of increasing rank. -/
private theorem pivot {I E : Type*} [Finite I]
    (rank : I → ℕ) (v : E → I → k) (P : ℕ → E → Prop)
    (initialForm : ∀ a, ∃ e, P a e)
    (step : ∀ {a b}, b < a → ∀ {e f}, P a e → P b f → ∀ r : k,
      ∃ g, P a g ∧ ∀ i, (∀ j, rank j < rank i → v e j = 0) →
        v g i = r * v f i + v e i) :
    ∃ a ≤ Nat.card I, ∃ e, P a e ∧ ∀ i, v e i = 0 := by
  -- Break ties.
  let : LinearOrder I :=
    LinearOrder.lift' (fun i => toLex (rank i, Finite.equivFin I i)) (by
      intro i j h
      exact (Finite.equivFin I).injective (congrArg Prod.snd (toLex.injective h)))
  have prior {i j} (h : rank i < rank j) : i < j := Prod.Lex.left _ _ h
  by_contra! bad
  let N := Fin (Nat.card I + 1)
  have first (a : N) (e) (h : P a e) :
      ∃ i, v e i ≠ 0 ∧ ∀ j < i, v e j = 0 := by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | v e i ≠ 0}
      (bad a (Nat.le_of_lt_succ a.isLt) e h)
    exact ⟨i, hi, fun j hj => not_ne_iff.mp (fun h' => hmin j h' hj)⟩
  -- At each height take the furthest reachable slot.
  let S (a : N) : Set I := {i | ∃ e, P a e ∧ ∀ j < i, v e j = 0}
  have nonempty (a : N) : (S a).Nonempty := by
    obtain ⟨e, he⟩ := initialForm a
    obtain ⟨i, _, hi⟩ := first a e he
    exact ⟨i, e, he, hi⟩
  choose i hi max using fun a => wellFounded_gt.has_min (S a) (nonempty a)
  have stuck (a : N) (e) (h : P a e) (he : ∀ j < i a, v e j = 0) :
      v e (i a) ≠ 0 := by
    obtain ⟨j, hj, hj'⟩ := first a e h
    rcases lt_trichotomy j (i a) with hl | rfl | hl
    · exact (hj (he j hl)).elim
    · exact hj
    · exact (max a j ⟨e, h, hj'⟩ hl).elim
  have ne {a b : N} (hlt : b < a) : i b ≠ i a := by
    intro eq
    obtain ⟨e, he, he'⟩ := hi a
    obtain ⟨f, hf, hf'⟩ := hi b
    obtain ⟨g, hg, h⟩ := step hlt he hf (-v e (i a) / v f (i a))
    have nz := stuck b f hf hf'
    rw [eq] at nz hf'
    apply stuck a g hg
    · intro j hj
      rw [h, he' j hj, hf' j hj, mul_zero, add_zero]
      exact fun _ h' => he' _ ((prior h').trans hj)
    · rw [h, div_mul_cancel₀ _ nz, neg_add_cancel]
      exact fun _ h' => he' _ (prior h')
  have inj : Function.Injective i := fun _ _ h =>
    le_antisymm (le_of_not_gt (fun h' => ne h' h.symm))
      (le_of_not_gt (fun h' => ne h' h))
  have := Nat.card_le_card_of_injective i inj
  simp [N] at this

private def VanishesThrough (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ a, 0 < a → a < d → ∀ i j, coeff a (v i j) = 0

private theorem VanishesThrough.coeff_mul {w : Unitriangular n k⟦X⟧}
    (h : VanishesThrough v d) (hd : 0 < d)
    (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w) (i j) :
    coeff d ((w * v) i j) = coeff d (w i j) + coeff d (v i j) := by
  have term (r) : coeff d (w i r * v r j) =
      coeff d (w i r) * Unitriangular.map constantCoeff v r j +
      Unitriangular.map constantCoeff w i r * coeff d (v r j) := by
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ (show (d, 0) ∈ _ from
      Finset.mem_antidiagonal.mpr (add_zero d)),
      Finset.sum_eq_single_of_mem (0, d) (by simp [hd.ne])]
    · simp [coeff_zero_eq_constantCoeff]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hab hne
      rw [h b (by omega) (by omega), mul_zero]
  simp [Unitriangular.mul_apply, term, formalAdditiveHom_constantCoeff hv,
    formalAdditiveHom_constantCoeff hw, Unitriangular.one_apply,
    Finset.sum_add_distrib]

private theorem vanishesThrough_of_pow (hv : FormalAdditiveHom v)
    (h : ∀ r < d, ∀ i j, coeff (p ^ r) (v i j) = 0) :
    VanishesThrough v (p ^ d) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha hlt i j
    by_contra hn
    have pow : a = p ^ multiplicity p a := by
      apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat ha
      intro b hb
      rw [Finset.mem_Icc] at hb
      have e := formalAdditiveHom_iff_coeffIdentity.mp hv b (a - b) i j
      simp only [ih b (by omega) (by omega) (by omega), zero_mul, Finset.sum_const_zero,
        show b + (a - b) = a by omega] at e
      rw [← CharP.natCast_eq_natCast k p, Nat.cast_zero]
      exact (mul_eq_zero.mp e).resolve_right hn
    have : multiplicity p a < d :=
      lt_of_not_ge (fun hle => hlt.not_ge (pow.symm ▸ pow_le_pow_right₀
        (Nat.succ_le_of_lt (NeZero.pos p)) hle))
    exact hn (pow.symm ▸ h _ this i j)

/-- For each r < m, index the matrix entries of the p^r coefficient raised
to p^(m-r) and their coordinates in a basis over the p^m-power subfield. -/
private abbrev JetIndex (p n m : ℕ) (σ : Type*) :=
  Fin m × Fin n × Fin n × (σ → Fin (p ^ m))

variable {m : ℕ} {σ : Type*} [Finite σ] {x : σ → k} (hx : IsPBasis p x)

private def jetCoordinate (v : Unitriangular n k⟦X⟧) : JetIndex p n m σ → k
  | (r, i, j, e) =>
    (hx.pow m).coeff ((coeff (p ^ r.val) (v i j)) ^ p ^ (m - r.val)) e

private theorem vanishesThrough_of_jetCoordinate (hv : FormalAdditiveHom v) (hd : d ≤ m)
    (h : ∀ s : JetIndex p n m σ, s.1.val < d → jetCoordinate hx v s = 0) :
    VanishesThrough v (p ^ d) := by
  apply vanishesThrough_of_pow hv
  intro r hr i j
  suffices (coeff (p ^ r) (v i j)) ^ p ^ (m - r) = 0 from by_contra fun hn => pow_ne_zero _ hn this
  apply (hx.pow m).coeff_injective
  rw [(hx.pow m).coeff_zero]
  exact funext fun e => h (⟨r, hr.trans_le hd⟩, i, j, e) hr

private theorem jetCoordinate_mul {w : Unitriangular n k⟦X⟧} (hv : FormalAdditiveHom v)
    (hw : FormalAdditiveHom w)
    (c : k) (s : JetIndex p n m σ)
    (h : ∀ z : JetIndex p n m σ, z.1.val < s.1.val → jetCoordinate hx v z = 0) :
    jetCoordinate hx (Unitriangular.map (rescale c) w * v) s =
      c * jetCoordinate hx w s + jetCoordinate hx v s := by
  obtain ⟨r, i, j, e⟩ := s
  have hs := vanishesThrough_of_jetCoordinate hx hv r.isLt.le h
  rw [jetCoordinate, jetCoordinate, jetCoordinate,
    hs.coeff_mul (NeZero.pos _) hv (formal_rescale hw c),
    Unitriangular.map_apply, coeff_rescale, add_pow_char_pow, (hx.pow m).coeff_add, mul_pow,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le r.isLt.le, (hx.pow m).coeff_pow_mul]
  rfl

include hx in
/-- After an additive substitution of bounded degree, the formal factor
agrees with the identity modulo `X^(m + 1)`. -/
theorem exists_jet_factorization (hv : FormalAdditiveHom v) (m : ℕ) :
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ jetCount p n k m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H := by
  obtain ⟨a, ha, e, hc, he⟩ := pivot (fun s : JetIndex p n m σ => s.1.val)
    (jetCoordinate hx) (JetFactor p v) (initial p hv)
    (fun hlt _ _ he hf c => ⟨_, merge hv hlt he hf c, jetCoordinate_mul hx he.1 hf.1 c⟩)
  obtain ⟨he', _, A, H, rfl, hd, hH, eq⟩ := hc
  refine ⟨A, e, H, ?_, hd, he', ?_, hH, eq⟩
  · simpa [JetIndex, jetCount, hx.pRank_eq, Nat.card_fun] using ha
  · intro i j hij
    rw [X_pow_dvd_iff]
    intro b hb
    rcases b.eq_zero_or_pos with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply,
        formalAdditiveHom_constantCoeff he',
        Unitriangular.one_apply_ne hij.ne]
    · have hm : m < p ^ m := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
      exact vanishesThrough_of_jetCoordinate hx he' le_rfl (fun s _ => he s) b hpos (by omega) i j

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.JetCancellation

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.PolynomialFactors
section
/-!
# Polynomial factors from decimation

For a formal homomorphism v, if v⁻¹ ⋅ w is polynomial, jet cancellation
and a degree count give a factor in the stabilizer of w. To reduce to
this case, we first split a series with polynomial translation ratio
after an additive substitution into a reparametrized homomorphism
and a factor that is polynomial after substitution.

`exists_stabilizer_factor` gives the resulting factorization for a frame
action. For a scalar series we use a matrix of size two to derive
polynomiality from a rational or additive relation.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section Stabilizer

variable {p n : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R]

/-- Polynomiality reflects through Frobenius. -/
theorem isPolynomial_of_frobenius [CharP R p] [IsDomain R] {a : ℕ} {f : R⟦X⟧}
    (h : IsPolynomial (f ^ p ^ a)) : IsPolynomial f := by
  rwa [← reparam_map_iterateFrobenius, isPolynomial_reparam_X_pow (NeZero.ne _),
    isPolynomial_map_iff (iterateFrobenius_inj R p a)] at h

/-- A polynomial is zero if it vanishes through its degree. -/
theorem eq_zero_of_dvd_of_degree_lt {d e : ℕ} {f : R⟦X⟧} (hlt : d < e) (h : HasDegreeLE f d)
    (hd : X ^ e ∣ f) : f = 0 := by
  ext i
  rw [map_zero]
  rcases lt_or_ge i e with hi | hi
  · exact X_pow_dvd_iff.mp hd i hi
  · exact h _ (hlt.trans_le hi)

end

variable {k : Type u} [Field k] [CharP k p] {A : AdditiveSubstitution p k}
    {v f : Unitriangular n k⟦X⟧}

/-! ### Descent

We seek f which is both linked to v and a formal homomorphism.

1. Right multiplication by polynomial components doesn't disturb the
   polynomial translation ratio condition. Use gap splitting to factor
   a series v satisfying this condition into a formal homomorphism in
   X^q and a polynomial right factor. This works at any q = p^a.
2. Apply to α(v), project to find g linked to v.
3. g satisfies the condition too. So do a second gap splitting
   to reach f.
-/

private theorem delta_mul (hv : PolynomialTranslationRatio v) (hf : ∀ i j, IsPolynomial (f i j)) :
    PolynomialTranslationRatio (v * f) := by
  unfold PolynomialTranslationRatio
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ (Unitriangular.map translate v)]
  refine Unitriangular.EntriesIn.mul (s := polynomialSubring)
    (Unitriangular.EntriesIn.inv ?_) (Unitriangular.EntriesIn.mul hv ?_)
  · exact fun i j => (hf i j).map C
  · exact fun i j => (hf i j).translate

private theorem delta_of_frob (a : ℕ)
    (h : PolynomialTranslationRatio (Unitriangular.map (iterateFrobenius _ p a) v)) :
      PolynomialTranslationRatio v := by
  intro i j
  apply isPolynomial_of_frobenius (p := p) (a := a)
  rw [← iterateFrobenius_def, ← Unitriangular.map_apply, map_mul, map_inv,
    ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    ← RingHom.iterateFrobenius_comm, ← RingHom.iterateFrobenius_comm]
  exact h i j

variable (p) in
/-- Split off a homomorphism modulo a polynomial right factor. -/
theorem exists_formal_factor_after_frobenius (h : PolynomialTranslationRatio v) (a : ℕ) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧
      ∀ i j, IsPolynomial ((v⁻¹ * Unitriangular.map (reparam (X ^ p ^ a)) f) i j) := by
  let c := Unitriangular.map C (Unitriangular.map constantCoeff v)⁻¹
  have hc : ∀ i j, IsPolynomial (c i j) := fun _ _ => isPolynomial_C _
  have hb : Unitriangular.map constantCoeff (v * c) = 1 := by
    rw [map_mul]
    have : Unitriangular.map constantCoeff c = (Unitriangular.map constantCoeff v)⁻¹ := by
      apply Unitriangular.ext; intro i j; simp only [c, Unitriangular.map_apply, constantCoeff_C]
    rw [this, mul_inv_cancel]
  obtain ⟨t, hcut, ht⟩ := ((eventually_splitsAt p (delta_mul h hc) hb).and
    (Filter.eventually_ge_atTop a)).exists
  obtain ⟨H, hH, he⟩ := hcut.split
  refine ⟨_, formal_expand (p := p) hcut.formal_tail (t - a), ?_⟩
  have eq : (reparam (X ^ p ^ a)).comp (reparam (X ^ p ^ (t - a))) =
      reparam ((X : k⟦X⟧) ^ p ^ t) := by
    ext : 1
    rw [RingHom.comp_apply, reparam_reparam _ (by simp [NeZero.ne p]), map_pow,
      reparam_X (by simp [NeZero.ne p]), ← pow_mul, ← pow_add, Nat.add_sub_of_le ht]
  rw [← Unitriangular.map_comp, eq, eq_mul_inv_of_mul_eq he.symm,
    ← mul_assoc, inv_mul_cancel_left]
  exact Unitriangular.EntriesIn.mul (s := polynomialSubring) hc
    (Unitriangular.EntriesIn.inv (fun i j => (hH i j).isPolynomial))

variable (p) in
include p in
theorem exists_formal_factor (h : PolynomialTranslationRatio v) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧ ∀ i j, IsPolynomial ((v⁻¹ * f) i j) := by
  simpa using exists_formal_factor_after_frobenius p h 0

private def StabilizerRelation (v f : Unitriangular n k⟦X⟧) (A : AdditiveSubstitution p k) : Prop :=
  ∀ i j, (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) i j ∈ A.polynomialSubring

private theorem StabilizerRelation.trans {e : Unitriangular n k⟦X⟧} {B : AdditiveSubstitution p k}
    (hf : StabilizerRelation v f A) (he : StabilizerRelation f e B) :
    StabilizerRelation v e (A.trans B) := by
  have eq : v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e =
      (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) *
        Unitriangular.map (reparam A.coordinate)
          (f⁻¹ * Unitriangular.map (reparam B.coordinate) e) := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left, A.coordinate_trans]
    congr 1
    apply Unitriangular.ext; intro i j
    simp [reparam_reparam _ B.constantCoeff_coordinate]
  rw [StabilizerRelation, eq]
  exact Unitriangular.EntriesIn.mul (fun i j => A.polynomialSubring_le_trans B (hf i j))
    (fun i j => (A.reparam_coordinate_mem_trans_iff B _).mpr (he i j))

private theorem twistedMap_coordinate (A : AdditiveSubstitution p k) (f : Unitriangular n k⟦X⟧) :
    Unitriangular.map A.twistedMap (Unitriangular.map (reparam A.coordinate) f) =
      Unitriangular.map (iterateFrobenius _ p A.twist) f :=
  Unitriangular.ext (fun i j => A.twistedMap_reparam_coordinate (f i j))

private theorem StabilizerRelation.delta (hl : StabilizerRelation v f A)
    (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    PolynomialTranslationRatio f := by
  apply delta_of_frob (p := p) A.twist
  rw [← twistedMap_coordinate, ← mul_inv_cancel_left v (Unitriangular.map (reparam A.coordinate) f),
    map_mul]
  exact delta_mul h (fun i j => (A.mem_polynomialSubring_iff _).mp (hl i j))

private theorem exists_link (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ g, StabilizerRelation v g A := by
  obtain ⟨f, _, hf⟩ := exists_formal_factor_after_frobenius p h A.twist
  let G := Unitriangular.map (reparam (X ^ p ^ A.twist)) f
  -- Project α(v⁻¹) G to get v⁻¹ J.
  obtain ⟨π, h1, hmul, hpoly, hrange, _⟩ := A.exists_projection
  let J : Unitriangular n k⟦X⟧ :=
    { toMatrix := G.toMatrix.map π
      diag_one i := by simp [h1]
      below_diag_zero h := by simp [G.below_diag_zero h] }
  obtain ⟨g, hg⟩ := Unitriangular.exists_map (reparam A.coordinate) (g := J)
    (fun i j => hrange (f i j))
  refine ⟨g, ?_⟩
  rw [StabilizerRelation, hg]
  intro i j
  have := hpoly _ (hf i j)
  rw [← map_inv, Unitriangular.mul_apply, map_sum] at this
  rw [Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, hmul] at this
  exact this

private theorem descent (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ f, FormalAdditiveHom f ∧ StabilizerRelation v f A := by
  obtain ⟨g, hg⟩ := exists_link h
  obtain ⟨f, hf, hgf⟩ := exists_formal_factor p (hg.delta h)
  refine ⟨f, hf, ?_⟩
  rw [← A.trans_id]
  exact hg.trans (by simpa [StabilizerRelation, mem_polynomialSubring] using hgf)

/-! ### Action bounds -/

variable {ι σ : Type} [Fintype ι] [Finite σ]
  {U : FrameAction.{u} n ι} {w : ι → k} {x : σ → k}

theorem degree_twistedMap {d : ℕ} {z : k⟦X⟧}
    (hz : HasDegreeLE z d) (hA : A.cover.natDegree ≤ p ^ A.twist) :
    HasDegreeLE (A.twistedMap z) (d * p ^ A.twist) :=
  (hz.map _).reparam A.constantCoeff_cover (hasDegreeLE_coe.mpr hA)

private theorem deg_act (U : FrameAction.{u} n ι) {H : Unitriangular n k⟦X⟧}
    {d e : ℕ} (hle : e ≤ d) (hH : WeightedDegreeLE H e) {z : ι → k⟦X⟧}
    (hz : ∀ i, HasDegreeLE (z i) d) (i : ι) :
    HasDegreeLE (U.act H z i) (U.degree * d) := by
  let φ := Polynomial.coeToPowerSeries.ringHom (R := k)
  obtain ⟨H, hdeg, rfl⟩ := hH.lift
  choose y hy hy' using fun i => (hz i).exists_polynomial
  rw [show z = φ ∘ y from (funext hy').symm, ← U.map_act_apply]
  exact hasDegreeLE_coe.mpr (U.degree_act (hdeg.mono hle) hy i)

omit [Fintype ι] in
private theorem StabilizerRelation.act (hl : StabilizerRelation v f A)
    (hv : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∀ i, IsPolynomial (U.act f⁻¹ (C ∘ w) i) := by
  intro i
  rw [← A.reparam_coordinate_mem_polynomialSubring_iff, U.map_act_apply, map_inv]
  have hr : reparam A.coordinate ∘ C ∘ w = C ∘ w := funext fun _ => reparam_C ..
  have := U.act_mem A.polynomialSubring (Unitriangular.EntriesIn.inv hl) hv i
  rwa [mul_inv_rev, inv_inv, U.mul_act, U.act_inv_act, ← hr] at this

omit [Fintype ι] in
private theorem dvd_act {e : Unitriangular n k⟦X⟧} {X₀ : k⟦X⟧}
    (hd : ∀ i j, i < j → X₀ ∣ e i j)
    (U : FrameAction.{u} n ι) (z : ι → k⟦X⟧) (i : ι) :
    X₀ ∣ U.act e⁻¹ z i - z i := by
  let φ := Ideal.Quotient.mk (Ideal.span {X₀})
  have he : Unitriangular.map φ e = 1 := by
    apply Unitriangular.ext_lt
    intro i j hij
    rw [Unitriangular.map_apply, Unitriangular.one_apply_ne hij.ne]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i j hij))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    U.map_act_apply, map_inv, he, inv_one, U.one_act, Function.comp_apply, sub_self]

/-! ### Decimation -/

omit [Fintype ι] in
private def HasStabilizerFactor (U : FrameAction.{u} n ι) (w : ι → k) (v : Unitriangular n k⟦X⟧)
    (A : AdditiveSubstitution p k) : Prop :=
  ∃ e : Unitriangular n k⟦X⟧, Unitriangular.map constantCoeff e = 1 ∧
    U.act e (C ∘ w) = C ∘ w ∧ StabilizerRelation v e A

variable (p n k) in
/-- The cost of cancelling the first `m` jets of a formal additive matrix
homomorphism, measured by the number of Frobenius twists, is at most `b m`. -/
def BoundsJetTwist (b : ℕ → ℕ) : Prop :=
  ∀ {v : Unitriangular n k⟦X⟧}, FormalAdditiveHom v → ∀ m : ℕ,
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ b m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H

private theorem decimate_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hv : FormalAdditiveHom v)
    {d : ℕ} (hw : ∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) :
    ∃ (B : AdditiveSubstitution p k), HasStabilizerFactor U w v B ∧
      B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let m := U.degree * (d + 1)
  obtain ⟨B, e, H, hBn, hB, he, hord, hH, heq⟩ := hb hv m
  refine ⟨B, ⟨e, formalAdditiveHom_constantCoeff he, ?_, ?_⟩, ?_⟩
  · -- e fixes w: after taking qth powers, action has degree ≤ m q
    -- and agrees with w (also powered) through that degree.
    suffices hz : U.act e⁻¹ (C ∘ w) = C ∘ w from by
      conv_lhs => rw [← hz]
      rw [U.act_inv_act]
    funext i
    let F := iterateFrobenius k⟦X⟧ p B.twist
    have c : F ∘ C ∘ w = B.twistedMap ∘ C ∘ w := by
      funext j; simp [F, iterateFrobenius_def]
    have h₁ : HasDegreeLE (F (U.act e⁻¹ (C ∘ w) i)) (m * p ^ B.twist) := by
      have inv : Unitriangular.map F e⁻¹ = H * Unitriangular.map B.twistedMap v⁻¹ := by
        rw [map_inv, map_inv, heq, mul_inv_rev, mul_inv_cancel_left]
      rw [U.map_act_apply, inv, c, U.mul_act, ← U.map_act,
        show m * p ^ B.twist = _ from mul_assoc U.degree (d + 1) _]
      exact deg_act U (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hH
        (fun j => degree_twistedMap ((hw j).mono (Nat.le_succ _)) hB) i
    apply iterateFrobenius_inj k⟦X⟧ p B.twist
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) B.q_pos)
      (h₁.sub ?_) ?_
    · rw [Function.comp_apply, iterateFrobenius_def, ← map_pow]
      exact HasDegreeLE.C _
    · rw [← map_sub, iterateFrobenius_def, pow_mul]
      exact pow_dvd_pow_of_dvd (dvd_act hord U (C ∘ w) i) _
  · intro i j
    rw [B.mem_polynomialSubring_iff, ← Unitriangular.map_apply, map_mul, twistedMap_coordinate, map_inv, heq,
      mul_inv_rev, inv_mul_cancel_right]
    exact Unitriangular.EntriesIn.inv (s := polynomialSubring) (fun i j => (hH i j).isPolynomial) i j
  · exact hB.trans (Nat.pow_le_pow_right (NeZero.pos p) hBn)

/-- Any jet bound gives a stabilizer factor. For a formal homomorphism it
also bounds the degree of the required cover in terms of the orbit degree. -/
theorem BoundsJetTwist.exists_stabilizer_factor {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let S := {B | HasStabilizerFactor U w v (A.trans B)}
  have h : S.Nonempty := by
    obtain ⟨f, hf, hl⟩ := descent hΔ
    obtain ⟨d, hd⟩ := exists_hasDegreeLE (hl.act hw)
    obtain ⟨B, ⟨e, he, hs, hl'⟩, _⟩ := decimate_formal hb hf hd
    exact ⟨B, e, he, hs, hl.trans hl'⟩
  obtain ⟨B, ⟨e, he, hs, hl⟩, hm⟩ :=
    (measure (fun B : AdditiveSubstitution p k => B.cover.natDegree)).wf.has_min S h
  refine ⟨B, e, he, hs, hl, fun d hA hv hd => ?_⟩
  obtain ⟨B', hs', hb⟩ := decimate_formal hb hv hd
  refine le_trans (le_of_not_gt (hm B' ?_)) hb
  change HasStabilizerFactor ..; rwa [hA, AdditiveSubstitution.id_trans]

/-- If the translation ratio and the orbit of `w` are polynomial after substitution,
a further substitution factors the motion into a based stabilizer of `w` and a
polynomial factor. For a formal homomorphism the orbit degree bounds the degree
of the further cover. -/
theorem exists_stabilizer_factor (hx : IsPBasis p x) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ degreeBound p U k d := by
  have hb : BoundsJetTwist p n k (jetCount p n k) :=
    fun hv m => exists_jet_factorization hx hv m
  simpa only [degreeBound_eq] using hb.exists_stabilizer_factor hΔ hw

end Stabilizer

/-!
## Scalar decimation

Regard a scalar series as an off-diagonal entry of a unitriangular
matrix of size two. Splitting and jet cancellation then yield the
polynomiality of series satisfying a rational or additive relation.
-/

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {R : Type*} [CommRing R] {z : k⟦X⟧}

/-! ### Additive series as upper triangular matrices -/

private theorem add_entry (x y : Unitriangular 2 R) :
    (x * y) 0 1 = x 0 1 + y 0 1 := by
  simp [Unitriangular.mul_apply, Fin.sum_univ_two, add_comm]

private theorem sub_entry (x y : Unitriangular 2 R) :
    (x⁻¹ * y) 0 1 = y 0 1 - x 0 1 := by
  rw [eq_sub_iff_add_eq', ← add_entry, mul_inv_cancel_left]

private theorem exists_matrix (hz : IsPolynomial (translate z - map C z)) :
    ∃ v : Unitriangular 2 k⟦X⟧, PolynomialTranslationRatio v ∧ v 0 1 = z := by
  let v : Unitriangular 2 k⟦X⟧ := Unitriangular.ofUpper fun _ => z
  have he : v 0 1 = z := Unitriangular.ofUpper_apply _ zero_lt_one
  refine ⟨v, ?_, he⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show i = 0 by omega, show j = 1 by omega, sub_entry,
      Unitriangular.map_apply, Unitriangular.map_apply, he]
    exact hz
  · rw [Unitriangular.diag_one]; exact .one
  · rw [Unitriangular.below_diag_zero _ h]; exact .zero

/-! ### Rational case -/

private theorem isPolynomial_of_coefficientGap {q d : ℕ} {P : k⟦X⟧} (hP : HasDegreeLE P d) (hne : P ≠ 0)
    (hlt : d < q) (hz : CoefficientGap z q d) (h : HasDegreeLE (P * z) (q - 1)) :
      IsPolynomial z := by
  let H : k⟦X⟧ := trunc q z
  have hH : HasDegreeLE H (q - d - 1) := by
    intro i hi
    unfold H
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · exact hz _ (q - i) (by omega) (by omega) (by rw [show i + (q - i)=q by omega])
    · rfl
  have he : z = H := by
    apply mul_left_cancel₀ hne
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (show q - 1 < q by omega)
      (h.sub ((hP.mul hH).mono (by omega))) ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right (X_pow_dvd_iff.mpr fun i hi => ?_) _
    simp [H, coeff_trunc, hi]
  exact he.symm ▸ hH.isPolynomial

/-- A series with polynomial translation difference is a polynomial if a Frobenius
power is rational. -/
theorem isPolynomial_of_mul_pow (hz : IsPolynomial (translate z - map C z))
    {P : k⟦X⟧} (hP : IsPolynomial P) (hne : P ≠ 0) {n : ℕ} (h : IsPolynomial (P * z ^ p ^ n)) :
    IsPolynomial z := by
  have hz' : IsPolynomial (translate (z ^ p ^ n) - map C (z ^ p ^ n)) := by
    rw [map_pow, map_pow, ← sub_pow_char_pow]
    exact hz.pow _
  obtain ⟨v, hv, he⟩ := exists_matrix hz'
  obtain ⟨d, hd⟩ := hP.exists_hasDegreeLE
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  obtain ⟨t, ht, hge⟩ := ((eventually_coefficientGap p hv d).and
    (Filter.eventually_ge_atTop (max d d'))).exists
  have : t < p ^ t := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hgap := ht 0 1
  rw [he] at hgap
  exact isPolynomial_of_frobenius (isPolynomial_of_coefficientGap hd hne (by omega) hgap (hd'.mono (by omega)))

/-! ### Additive relation -/

private def additiveOperator (p : ℕ) (s : Finset ℕ) (P : ℕ → k⟦X⟧) (f : k⟦X⟧) : k⟦X⟧ :=
  ∑ j ∈ s, P j * f ^ p ^ j

variable {s : Finset ℕ} {P : ℕ → k⟦X⟧}

private theorem additiveOperator_sub (f g : k⟦X⟧) :
    additiveOperator p s P (f - g) = additiveOperator p s P f - additiveOperator p s P g := by
  simp [additiveOperator, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

omit [CharP k p] in
private theorem zero_of_additiveOperator {d n : ℕ} (hlt : d < n)
    (hP : ∀ j ∈ s, HasDegreeLE (P j) d) (hne : ∃ j ∈ s, P j ≠ 0)
    (hz : X ^ n ∣ z) (h : HasDegreeLE (additiveOperator p s P z) d) : z = 0 := by
  -- High order and low degree imply vanishing.
  have he := eq_zero_of_dvd_of_degree_lt hlt h (Finset.dvd_sum (fun j _ =>
    dvd_mul_of_dvd_right (hz.trans (dvd_pow_self z (NeZero.ne (p ^ j)))) _))
  by_contra hzn
  -- Use the lowest relevant exponent to see the same for a nonzero coefficient.
  obtain ⟨i, ⟨hi, hi'⟩, hm⟩ := wellFounded_lt.has_min {j | j ∈ s ∧ P j ≠ 0} hne
  suffices z ∣ P i from hi' (eq_zero_of_dvd_of_degree_lt hlt (hP i hi) (hz.trans this))
  apply (mul_dvd_mul_iff_right (pow_ne_zero (p ^ i) hzn)).mp
  rw [additiveOperator, ← Finset.add_sum_erase _ _ hi] at he
  rw [eq_neg_of_add_eq_zero_left he, dvd_neg, ← pow_succ']
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  by_cases h0 : P j = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt (hm j ⟨hj, h0⟩)) hji.symm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (pow_lt_pow_right₀
      (Fact.out : p.Prime).one_lt hlt)) _

private theorem exists_substitution_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    {v : Unitriangular 2 k⟦X⟧} (hv : FormalAdditiveHom v)
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (additiveOperator p s P (v 0 1))) : ∃ A : AdditiveSubstitution p k,
      v 0 1 ∈ A.polynomialSubring := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE (v := fun j : s => P j) (fun j => hP j j.prop)
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  let m := max d' (d + s.sup (p ^ ·))
  obtain ⟨A, e, H, _, hA, _, he, hH, heq⟩ := hb hv m
  have hH' : HasDegreeLE (H 0 1) (p ^ A.twist) := by simpa using hH 0 1
  -- The residual op has high order but low degree.
  let Q := A.twistedMap ∘ P
  have hQ (j) (hj : j ∈ s) : HasDegreeLE (Q j) (d * p ^ A.twist) :=
    degree_twistedMap (hd ⟨_, hj⟩) hA
  have hz : X ^ ((m + 1) * p ^ A.twist) ∣ A.twistedMap (v 0 1) - H 0 1 := by
    rw [pow_mul, ← Unitriangular.map_apply, heq, add_entry, add_sub_cancel_right]
    exact pow_dvd_pow_of_dvd (he 0 1 zero_lt_one) _
  have hdeg : HasDegreeLE (additiveOperator p s Q (A.twistedMap (v 0 1) - H 0 1))
      (m * p ^ A.twist) := by
    rw [additiveOperator_sub]
    refine HasDegreeLE.sub ?_ ?_
    · simpa [additiveOperator, Q] using
        degree_twistedMap (hd'.mono (le_max_left d' (d + s.sup (p ^ ·)))) hA
    · refine HasDegreeLE.sum fun j hj => ((hQ j hj).mul (hH'.pow _)).mono ?_
      rw [mul_comm (p ^ A.twist), ← add_mul]
      exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left (Finset.le_sup hj) _).trans
        (le_max_right ..))
  refine ⟨A, ?_⟩
  have hzero : A.twistedMap (v 0 1) - H 0 1 = 0 := by
    refine zero_of_additiveOperator (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) A.q_pos)
      (fun j hj => (hQ j hj).mono (Nat.mul_le_mul_right _ (by omega))) ?_ hz hdeg
    obtain ⟨j, hj, hj'⟩ := hne
    exact ⟨j, hj, (map_ne_zero_iff _ A.twistedMap_injective).mpr hj'⟩
  rw [A.mem_polynomialSubring_iff, sub_eq_zero.mp hzero]
  exact hH'.isPolynomial

/-- A jet bound for matrices of size two suffices for scalar decimation. -/
theorem BoundsJetTwist.exists_substitution_of_additive_relation {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    (hz : IsPolynomial (translate z - map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  change IsPolynomial (additiveOperator p s P z) at h
  obtain ⟨v, hv, he⟩ := exists_matrix hz
  obtain ⟨f, hf, hvf⟩ := exists_formal_factor p hv
  have hd : IsPolynomial (f 0 1 - z) := by rw [← he, ← sub_entry]; exact hvf ..
  have hd' : IsPolynomial (additiveOperator p s P (f 0 1 - z)) :=
    polynomialSubring.sum_mem (fun j hj => (hP j hj).mul (hd.pow _))
  rw [additiveOperator_sub] at hd'
  obtain ⟨A, hA⟩ := exists_substitution_formal hb hf hP hne
    (by simpa only [sub_add_cancel] using hd'.add h)
  exact ⟨A, by simpa only [sub_sub_cancel] using A.polynomialSubring.sub_mem hA (A.mem_polynomialSubring hd)⟩

/-- Under an additive relation with polynomial coefficients, a series with
polynomial translation difference becomes polynomial after an additive substitution. -/
theorem exists_substitution_of_additive_relation {σ : Type} [Finite σ] {x : σ → k} (hx : IsPBasis p x)
    (hz : IsPolynomial (translate z - map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  have hb : BoundsJetTwist p 2 k (jetCount p 2 k) :=
    fun hv m => exists_jet_factorization hx hv m
  exact hb.exists_substitution_of_additive_relation hz hP hne h

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.PolynomialFactors

-- >>> OAI.RingTheory.AdditiveSubstitution.Integral
section
/-!
# Additive substitutions with good reduction

For an additive substitution with integral coefficients and unit leading and linear
coefficients, both the twisted substitution and its distinguished coordinate are bounded.
The roots of the cover are integral and distinct roots have distance one.
The preimages of the polynomial and Tate subrings are compatible with
composition and extension of the coefficient field.
-/

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution

open OAI.Analysis.Nonarchimedean BoundedSeries

/-- A substitution with integral coefficients and unit linear and leading coefficients. -/

structure Integral (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    extends AdditiveSubstitution p K where
  integral : ‖ofPolynomial cover‖ ≤ 1
  linear_unit : ‖cover.coeff 1‖ = 1
  leading_unit : ‖cover.leadingCoeff‖ = 1

namespace Integral

variable {p : ℕ} {K L : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L]
    (A B : Integral p K)

theorem ext {A B : Integral p K} (h1 : A.twist = B.twist) (h2 : A.cover = B.cover) :
    A = B := by
  cases A; cases B
  have := AdditiveSubstitution.ext h1 h2
  congr

theorem norm_coeff_le_one (i : ℕ) : ‖A.cover.coeff i‖ ≤ 1 :=
  coeff_ofPolynomial i A.cover ▸ (norm_coeff_le ..).trans A.integral

section Roots

open Polynomial

/-- A nonzero root has norm one. Away from the unit sphere either the
linear term or the leading term strictly dominates the remaining terms. -/
theorem norm_root [NeZero p] {x : K} (hx : A.cover.eval x = 0) (hx0 : x ≠ 0) :
    ‖x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx0
  have absurd (i : ℕ) (h : ‖A.cover.coeff i‖ = 1)
      (hl : ∀ j, A.cover.coeff j ≠ 0 → j ≠ i → ‖x‖ ^ j < ‖x‖ ^ i) : False := by
    have hi : A.cover.coeff i ≠ 0 := norm_pos_iff.mp (h ▸ zero_lt_one)
    rw [eval_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (mem_support_iff.mpr hi)] at hx
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hx)
    rw [norm_mul, h, norm_pow, one_mul, norm_neg] at hnorm
    apply hnorm.not_gt
    refine Ultrametric.sum_lt (pow_pos hp _) fun j hj => ?_
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (A.norm_coeff_le_one j)).trans_lt
      (hl _ (mem_support_iff.mp hj) hne)
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · refine (absurd 1 A.linear_unit fun j hj hne => pow_lt_pow_right_of_lt_one₀ hp h
      (lt_of_le_of_ne ?_ hne.symm)).elim
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hj A.isAdditive.coeff_zero)
  · exact h
  · exact (absurd _ A.leading_unit fun j hj hne => pow_lt_pow_right₀ h
      ((le_natDegree_of_ne_zero hj).lt_of_ne hne)).elim

theorem norm_root_le [NeZero p] {x : K} (hx : A.cover.eval x = 0) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  exact (norm_root A hx h).le

theorem separable [CharP K p] : A.cover.Separable :=
  ⟨0, Polynomial.C (A.cover.coeff 1)⁻¹, by
    rw [A.isAdditive.derivative, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ A.linear_ne_zero, C_1]⟩

variable [Fact p.Prime] [CharP K p]

/-- Distinct roots remain distinct in the residue field. -/
theorem root_gap {x y : K} (hx : A.cover.eval x = 0) (hy : A.cover.eval y = 0)
    (hne : x ≠ y) : ‖x - y‖ = 1 :=
  norm_root A (by rw [A.isAdditive.eval_sub, hx, hy, sub_zero]) (sub_ne_zero.mpr hne)

end Roots

def id (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K] : Integral p K where
  toAdditiveSubstitution := AdditiveSubstitution.id p K
  integral := by simpa only [AdditiveSubstitution.cover_id, ofPolynomial_X] using (norm_X_le (R := K))
  linear_unit := by simp
  leading_unit := by simp

theorem toAdditiveSubstitution_id : (id p K).toAdditiveSubstitution = AdditiveSubstitution.id p K := rfl
@[simp] theorem twist_id : (id p K).twist = 0 := rfl
@[simp] theorem cover_id : (id p K).cover = Polynomial.X := rfl

def map (φ :ContractiveHom K L) : Integral p L where
  toAdditiveSubstitution := A.toAdditiveSubstitution.map φ.toRingHom
  integral := by
    rw [AdditiveSubstitution.cover_map, ← map_ofPolynomial]
    exact ((BoundedSeries.map φ).norm_le _).trans A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.coeff_map]
    exact (φ.norm_map _).trans A.linear_unit
  leading_unit := by
    rw [AdditiveSubstitution.cover_map, Polynomial.leadingCoeff_map_of_injective (RingHom.injective _)]
    exact (φ.norm_map _).trans A.leading_unit

theorem toAdditiveSubstitution_map (φ :ContractiveHom K L) :
    (A.map φ).toAdditiveSubstitution = A.toAdditiveSubstitution.map φ.toRingHom := rfl
@[simp] theorem twist_map (φ :ContractiveHom K L) : (A.map φ).twist = A.twist := rfl
@[simp] theorem cover_map (φ :ContractiveHom K L) : (A.map φ).cover = A.cover.map φ.toRingHom := rfl

def coordinate : BoundedSeries K :=
  reparam (X ^ p ^ A.twist) (compInverse (ofPolynomial A.cover))

@[simp] theorem constantCoeff_coordinate : constantCoeff A.coordinate = 0 := by simp [coordinate]

theorem norm_coordinate_le : ‖A.coordinate‖ ≤ 1 :=
  ((reparam _).norm_le _).trans (norm_compInverse_le _)

variable [Fact p.Prime]

theorem constantCoeff_cover : constantCoeff (ofPolynomial A.cover) = 0 :=
  A.toAdditiveSubstitution.constantCoeff_cover

theorem isReversible : IsReversible (ofPolynomial A.cover) :=
  isReversible_of_norm A.constantCoeff_cover A.integral (by rw [coeff_ofPolynomial, A.linear_unit])

@[simp] theorem toPowerSeries_coordinate : toPowerSeries A.coordinate =
    A.toAdditiveSubstitution.coordinate := by
  rw [coordinate, toPowerSeries_reparam_X_pow A.q_ne_zero, toPowerSeries_compInverse A.isReversible,
    toPowerSeries_ofPolynomial, ← PowerSeries.reparam_X_pow, AdditiveSubstitution.coordinate]

variable [CharP K p]

def twistedMap : BoundedSeries K →+* BoundedSeries K :=
  (reparam (ofPolynomial A.cover)).toRingHom.comp (mapFrobenius p A.twist)

theorem twistedMap_apply (f : BoundedSeries K) :
    A.twistedMap f = reparam (ofPolynomial A.cover) (mapFrobenius p A.twist f) := rfl

@[simp] theorem toPowerSeries_twistedMap (f : BoundedSeries K) :
    toPowerSeries (A.twistedMap f) = A.toAdditiveSubstitution.twistedMap (toPowerSeries f) := by
  rw [twistedMap_apply, toPowerSeries_reparam A.constantCoeff_cover A.integral,
    toPowerSeries_mapFrobenius, toPowerSeries_ofPolynomial, AdditiveSubstitution.twistedMap_apply]

theorem twistedMap_injective : Function.Injective A.twistedMap :=
  (reparam_compInverse_leftInverse A.isReversible).injective.comp (mapFrobenius_injective p A.twist)

@[simp] theorem norm_twistedMap (f : BoundedSeries K) : ‖A.twistedMap f‖ = ‖f‖ ^ p ^ A.twist := by
  rw [twistedMap_apply, norm_reparam A.isReversible, norm_mapFrobenius]

theorem norm_twistedMap_le_one {f : BoundedSeries K} (h : ‖f‖ ≤ 1) : ‖A.twistedMap f‖ ≤ 1 := by
  rw [norm_twistedMap]; exact pow_le_one₀ (norm_nonneg _) h

theorem continuous_twistedMap : Continuous A.twistedMap :=
  (reparam _).continuous.comp (continuous_mapFrobenius p A.twist)

@[simp] theorem twistedMap_C (a : K) : A.twistedMap (C a) = C (a ^ p ^ A.twist) := by
  rw [twistedMap_apply, mapFrobenius_C, reparam_C]

@[simp] theorem twistedMap_X : A.twistedMap X = ofPolynomial A.cover := by
  rw [twistedMap_apply, mapFrobenius_X, reparam_X A.constantCoeff_cover A.integral]

theorem twistedMap_X_eval₂ : A.twistedMap X = A.cover.eval₂ C.toRingHom X := by
  rw [twistedMap_X]
  exact ofPolynomial_eq_aeval A.cover

@[simp] theorem constantCoeff_twistedMap (f : BoundedSeries K) :
    constantCoeff (A.twistedMap f) = constantCoeff f ^ p ^ A.twist := by
  rw [twistedMap_apply, constantCoeff_reparam, constantCoeff_mapFrobenius]

@[simp] theorem twistedMap_coordinate : A.twistedMap A.coordinate = X ^ p ^ A.twist :=
  toPowerSeries_injective (by simp)

@[simp] theorem twistedMap_reparam_coordinate (f : BoundedSeries K) :
    A.twistedMap (reparam A.coordinate f) = f ^ p ^ A.twist := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
    toPowerSeries_coordinate, AdditiveSubstitution.twistedMap_reparam_coordinate, map_pow]

@[simp] theorem norm_reparam_coordinate (f : BoundedSeries K) : ‖reparam A.coordinate f‖ = ‖f‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) A.q_ne_zero).mp
  rw [← A.norm_twistedMap, twistedMap_reparam_coordinate, norm_pow]

theorem isometry_reparam_coordinate : Isometry (reparam A.coordinate) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr A.norm_reparam_coordinate

theorem reparam_coordinate_cover : reparam A.coordinate (ofPolynomial A.cover) = X ^ p ^ A.twist := by
  apply A.twistedMap_injective
  rw [twistedMap_reparam_coordinate, map_pow, twistedMap_X]

theorem eval₂_coordinate_cover : A.cover.eval₂ C.toRingHom A.coordinate = X ^ p ^ A.twist :=
  (reparam_ofPolynomial A.constantCoeff_coordinate A.norm_coordinate_le A.cover).symm.trans
    A.reparam_coordinate_cover

theorem coordinate_p_induction (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hy : A.coordinate ^ p ∈ T) : A.coordinate ∈ T :=
  A.toAdditiveSubstitution.mem_of_eval₂_pow_mem T C.toRingHom
    (fun _ => hC _ (A.norm_coeff_le_one _))
    (hC _ (by rw [norm_inv, A.linear_unit, inv_one]))
    (by rw [eval₂_coordinate_cover]; exact T.pow_mem hX _)
    1 (by rwa [pow_one])

@[simp] theorem twistedMap_id (f : BoundedSeries K) : (id p K).twistedMap f = f :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

@[simp] theorem coordinate_id : (id p K).coordinate = X :=
  toPowerSeries_injective (by simp [toAdditiveSubstitution_id])

theorem twistedMap_ofPolynomial (f : Polynomial K) :
    A.twistedMap (ofPolynomial f) = ofPolynomial ((f.map (iterateFrobenius K p A.twist)).comp A.cover) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_twistedMap, toPowerSeries_ofPolynomial, toPowerSeries_ofPolynomial,
    AdditiveSubstitution.twistedMap_coe]

theorem map_twistedMap [CharP L p] (φ :ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ (A.twistedMap f) = (A.map φ).twistedMap (BoundedSeries.map φ f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_map, toPowerSeries_twistedMap, AdditiveSubstitution.map_twistedMap,
    toAdditiveSubstitution_map]

theorem map_coordinate [CharP L p] (φ :ContractiveHom K L) :
    BoundedSeries.map φ A.coordinate = (A.map φ).coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_map, toPowerSeries_coordinate, AdditiveSubstitution.map_coordinate,
    toPowerSeries_coordinate, toAdditiveSubstitution_map]

/-- Composition of substitutions with good reduction. -/
def trans : Integral p K where
  toAdditiveSubstitution := A.toAdditiveSubstitution.trans B.toAdditiveSubstitution
  integral := by
    rw [AdditiveSubstitution.cover_trans, ← B.twistedMap_ofPolynomial]
    exact B.norm_twistedMap_le_one A.integral
  linear_unit := by
    rw [AdditiveSubstitution.cover_trans, (A.isAdditive.map _).coeff_one_comp, Polynomial.coeff_map,
        iterateFrobenius_def, norm_mul, norm_pow, A.linear_unit, B.linear_unit, one_pow, one_mul]
  leading_unit := by
    rw [AdditiveSubstitution.cover_trans, Polynomial.leadingCoeff_comp B.natDegree_cover_pos.ne',
        Polynomial.leadingCoeff_map_of_injective (RingHom.injective _),
        iterateFrobenius_def, norm_mul, norm_pow, norm_pow, A.leading_unit, B.leading_unit,
        one_pow, one_pow, one_mul]

theorem toAdditiveSubstitution_trans : (A.trans B).toAdditiveSubstitution =
    A.toAdditiveSubstitution.trans B.toAdditiveSubstitution := rfl

@[simp] theorem twist_trans : (A.trans B).twist = A.twist + B.twist := rfl

theorem cover_trans :
    (A.trans B).cover = (A.cover.map (iterateFrobenius K p B.twist)).comp B.cover := rfl

theorem ofPolynomial_cover_trans : ofPolynomial (A.trans B).cover = B.twistedMap (ofPolynomial A.cover) :=
  (B.twistedMap_ofPolynomial _).symm

theorem natDegree_cover_trans :
    (A.trans B).cover.natDegree = A.cover.natDegree * B.cover.natDegree :=
  A.toAdditiveSubstitution.natDegree_cover_trans _

omit [Fact p.Prime] [CharP K p] in
theorem toAdditiveSubstitution_injective : Function.Injective (toAdditiveSubstitution (p := p) (K := K)) :=
  fun _ _ h => Integral.ext (congrArg AdditiveSubstitution.twist h)
    (congrArg AdditiveSubstitution.cover h)

@[simp] theorem trans_id : A.trans (id p K) = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.trans_id

@[simp] theorem id_trans : (id p K).trans A = A :=
  toAdditiveSubstitution_injective A.toAdditiveSubstitution.id_trans

theorem trans_assoc (C : Integral p K) : (A.trans B).trans C = A.trans (B.trans C) :=
  toAdditiveSubstitution_injective (A.toAdditiveSubstitution.trans_assoc ..)

theorem twistedMap_trans (f : BoundedSeries K) :
    (A.trans B).twistedMap f = B.twistedMap (A.twistedMap f) := by
  apply toPowerSeries_injective
  simp only [toPowerSeries_twistedMap, toAdditiveSubstitution_trans, AdditiveSubstitution.twistedMap_trans]

theorem coordinate_trans : (A.trans B).coordinate = reparam A.coordinate B.coordinate := by
  apply toPowerSeries_injective
  rw [toPowerSeries_coordinate, toAdditiveSubstitution_trans, AdditiveSubstitution.coordinate_trans,
      toPowerSeries_reparam A.constantCoeff_coordinate A.norm_coordinate_le,
        toPowerSeries_coordinate, toPowerSeries_coordinate]

theorem map_trans [CharP L p] (φ :ContractiveHom K L) :
    (A.trans B).map φ = (A.map φ).trans (B.map φ) := by
  refine Integral.ext rfl ?_
  apply ofPolynomial_injective
  rw [cover_map, ← map_ofPolynomial, ofPolynomial_cover_trans, ofPolynomial_cover_trans,
    map_twistedMap, map_ofPolynomial, cover_map]

/-! ### Preimages of the polynomial and Tate subrings -/

/-- Bounded series whose twisted substitution is a polynomial. -/
def polynomialSubring : Subring (BoundedSeries K) := BoundedSeries.polynomialSubring.comap A.twistedMap

theorem mem_polynomialSubring_iff (f : BoundedSeries K) :
    f ∈ A.polynomialSubring ↔ IsPolynomial (A.twistedMap f) := .rfl

theorem C_mem_polynomialSubring (a : K) : C a ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_C]; exact isPolynomial_C _

theorem X_mem_polynomialSubring : X ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_X]; exact isPolynomial_ofPolynomial _

theorem coordinate_mem_polynomialSubring : A.coordinate ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_coordinate]; exact isPolynomial_X.pow _

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : f ∈ A.polynomialSubring :=
  BoundedSeries.polynomialSubring_le A.C_mem_polynomialSubring A.X_mem_polynomialSubring hf

@[simp] theorem polynomialSubring_id : (id p K).polynomialSubring = BoundedSeries.polynomialSubring := by
  ext f; rw [mem_polynomialSubring_iff, twistedMap_id]; rfl

theorem polynomialSubring_le_trans : A.polynomialSubring ≤ (A.trans B).polynomialSubring := by
  intro f hf
  rw [mem_polynomialSubring_iff, twistedMap_trans, ← mem_polynomialSubring_iff]
  exact B.mem_polynomialSubring ((A.mem_polynomialSubring_iff _).mp hf)

theorem reparam_coordinate_mem_polynomialSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).polynomialSubring ↔ f ∈ B.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius, isPolynomial_reparam_X_pow A.q_ne_zero,
    isPolynomial_mapFrobenius_iff, mem_polynomialSubring_iff]

theorem reparam_coordinate_mem_polynomialSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.polynomialSubring ↔ IsPolynomial f := by
  simpa only [trans_id, polynomialSubring_id, BoundedSeries.mem_polynomialSubring] using
    A.reparam_coordinate_mem_polynomialSubring_trans_iff (id p K) f

theorem map_mem_polynomialSubring_iff [CharP L p] (φ :ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, mem_polynomialSubring_iff, ← map_twistedMap,
    isPolynomial_map_iff φ.isometry.injective]

/-- Bounded series whose twisted substitution converges on the closed unit disk. -/
def tateSubring : Subring (BoundedSeries K) := BoundedSeries.tateSubring.comap A.twistedMap

theorem mem_tateSubring_iff (f : BoundedSeries K) : f ∈ A.tateSubring ↔ IsTate (A.twistedMap f) := .rfl

theorem C_mem_tateSubring (a : K) : C a ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_C]; exact isTate_C _

theorem X_mem_tateSubring : X ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_X]; exact isTate_ofPolynomial _

theorem coordinate_mem_tateSubring : A.coordinate ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_coordinate]; exact isTate_X.pow _

theorem polynomialSubring_le_tateSubring : A.polynomialSubring ≤ A.tateSubring :=
  fun _ h => BoundedSeries.polynomialSubring_le_tateSubring h

theorem isClosed_tateSubring : IsClosed (A.tateSubring : Set (BoundedSeries K)) :=
  BoundedSeries.isClosed_tateSubring.preimage A.continuous_twistedMap

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : f ∈ A.tateSubring :=
  BoundedSeries.tateSubring_le A.isClosed_tateSubring A.C_mem_tateSubring A.X_mem_tateSubring hf

@[simp] theorem tateSubring_id : (id p K).tateSubring = BoundedSeries.tateSubring := by
  ext f; rw [mem_tateSubring_iff, twistedMap_id]; rfl

theorem tateSubring_le_trans : A.tateSubring ≤ (A.trans B).tateSubring := by
  intro f hf
  rw [mem_tateSubring_iff, twistedMap_trans, ← mem_tateSubring_iff]
  exact B.mem_tateSubring ((A.mem_tateSubring_iff _).mp hf)

theorem reparam_coordinate_mem_tateSubring_trans_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ (A.trans B).tateSubring ↔ f ∈ B.tateSubring := by
  rw [mem_tateSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_X_pow_mapFrobenius,
      isTate_reparam_X_pow A.q_ne_zero, isTate_mapFrobenius_iff, mem_tateSubring_iff]

theorem reparam_coordinate_mem_tateSubring_iff (f : BoundedSeries K) :
    reparam A.coordinate f ∈ A.tateSubring ↔ IsTate f := by
  simpa only [trans_id, tateSubring_id, BoundedSeries.mem_tateSubring] using
    A.reparam_coordinate_mem_tateSubring_trans_iff (id p K) f

theorem map_mem_tateSubring_iff [CharP L p] (φ :ContractiveHom K L) (f : BoundedSeries K) :
    BoundedSeries.map φ f ∈ (A.map φ).tateSubring ↔ f ∈ A.tateSubring := by
  rw [mem_tateSubring_iff, mem_tateSubring_iff, ← map_twistedMap, isTate_map_iff φ.isometry]

/-- A formal substitution polynomial has a bounded lift. We may choose the
lift in any subring containing X, y and constants. -/
theorem formal_polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.toAdditiveSubstitution.polynomialSubring ≤ S.map toPowerSeries :=
  A.toAdditiveSubstitution.polynomialSubring_le (fun a => ⟨_, hC a, toPowerSeries_C a⟩)
    ⟨_, hX, toPowerSeries_X⟩ ⟨_, hy, A.toPowerSeries_coordinate⟩

theorem toPowerSeries_mem_polynomialSubring_iff (f : BoundedSeries K) :
    toPowerSeries f ∈ A.toAdditiveSubstitution.polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [AdditiveSubstitution.mem_polynomialSubring_iff, ← toPowerSeries_twistedMap,
    isPolynomial_toPowerSeries, mem_polynomialSubring_iff]

theorem polynomialSubring_le {S : Subring (BoundedSeries K)} (hC : ∀ a, C a ∈ S)
    (hX : X ∈ S) (hy : A.coordinate ∈ S) : A.polynomialSubring ≤ S := by
  intro f hf
  obtain ⟨g,hg,h⟩ := A.formal_polynomialSubring_le hC hX hy ((A.toPowerSeries_mem_polynomialSubring_iff _).mpr hf)
  exact toPowerSeries_injective h ▸ hg

end Integral

end OAI.RingTheory.AdditiveSubstitution
end
-- <<< OAI.RingTheory.AdditiveSubstitution.Integral


-- >>> OAI.RingTheory.AdditiveSubstitution.Interpolation
section
/-!
# Interpolation and descent along additive substitutions

Let `F` be an integral additive substitution with roots `j i` and corresponding
Lagrange interpolation polynomials `L i`. For a Tate series `h`, the weighted sum

`∑ i, L i(X) * h(X - j i)`

is a Tate series in `F(X)`. For polynomials of degree smaller than the degree of
`F`, interpolation gives the constant `h(0)`. Division by `F` extends the
result to arbitrary polynomials, and continuity gives the result for Tate series.
-/

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution

open OAI.Analysis.Nonarchimedean Finset

open Polynomial Lagrange in
/-- For a finite additive subgroup `S`, the polynomial `∏ x ∈ S, (X - x)` is additive. -/
theorem isAdditivePolynomial_nodal {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [Infinite K] {ι : Type*} [Fintype ι] [Group ι]
    (j : ι → K) (h : ∀ i k, j (i * k) = j i + j k)
    (inj : Function.Injective j) : IsAdditivePolynomial p (nodal univ j) := by
  let f := nodal univ j
  change IsAdditivePolynomial p f
  refine .of_eval_add fun x y => ?_
  -- The first difference is constant by interpolation.
  have eq : f - taylor y f = C (-(f.eval y)) := by
    refine eq_of_degrees_lt_of_eval_index_eq univ inj.injOn ?_ ?_ (fun i hi => ?_)
    · exact (degree_sub_lt_left (degree_taylor ..).symm nodal_ne_zero
        (leadingCoeff_taylor ..).symm).trans_eq degree_nodal
    · exact degree_C_le.trans_lt (by exact_mod_cast Fintype.card_pos (α := ι))
    · rw [taylor_apply, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C,
        eval_nodal_at_node hi, zero_sub, neg_inj, eval_nodal, eval_nodal]
      simpa [h] using (Equiv.prod_comp (Equiv.mulLeft i) (fun k => j i + y - j k)).symm
  have e := congrArg (eval x) eq
  rw [taylor_apply, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C] at e
  rw [← sub_eq_iff_eq_add', ← neg_inj, neg_sub, e]

/-- An enumeration of the roots of an additive substitution with good reduction. -/
structure RootEnumeration (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    (ι : Type*) [Fintype ι] where
  substitution : Integral p K
  point : ι → K
  eval_cover_eq_zero : ∀ i, substitution.cover.eval (point i) = 0
  norm_point_le_one : ∀ i, ‖point i‖ ≤ 1
  norm_sub_eq_one : Pairwise fun i k => ‖point i - point k‖ = 1
  degree_eq_card : substitution.cover.natDegree = Fintype.card ι

namespace RootEnumeration

universe u

open Polynomial in
/-- A split integral substitution of degree `n` has `n` distinct roots
at pairwise distance one. -/
theorem exists_of_splits {p : ℕ} [Fact p.Prime] {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CharP K p] (A : Integral p K) (hs : A.cover.Splits) :
    ∃ (ι : Type u) (_ : Fintype ι) (N : RootEnumeration p K ι), N.substitution = A := by
  classical
  let s := A.cover.roots.toFinset
  have hr (x : s) : A.cover.eval (x : K) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp x.property)
  refine ⟨s, inferInstance, {
    substitution := A
    point := Subtype.val
    eval_cover_eq_zero := hr
    norm_point_le_one := fun x => A.norm_root_le (hr x)
    norm_sub_eq_one := fun x y h => A.root_gap (hr x) (hr y) (mt Subtype.ext h)
    degree_eq_card := ?_ }, rfl⟩
  rw [hs.natDegree_eq_card_roots, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots A.separable)]

/-! ## Roots from additive labels -/

section

open Polynomial Lagrange Finset

variable {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K p] [Infinite K]
    {ι : Type*} [Fintype ι] [Group ι]

/-- An additive labeling of a finite group by integral elements at pairwise distance one
gives the roots of an integral substitution. Its cover is the nodal polynomial. -/
theorem exists_of_additive (j : ι → K) (h : ∀ i k, j (i * k) = j i + j k)
    (hb : ∀ i, ‖j i‖ ≤ 1) (gap : Pairwise fun i k => ‖j i - j k‖ = 1) :
    ∃ N : RootEnumeration p K ι, N.point = j ∧ N.substitution.cover = nodal univ j := by
  classical
  have inj : Function.Injective j := fun i k e => by
    by_contra hn
    simpa [e] using gap hn
  have isAdditive := isAdditivePolynomial_nodal (p := p) j h inj
  have hu : ‖(nodal univ j).coeff 1‖ = 1 := by
    have d := eval_nodal_derivative_eval_node_eq (v := j) (mem_univ 1)
    rw [isAdditive.derivative, eval_C, eval_nodal] at d
    rw [d, norm_prod]
    exact prod_eq_one fun _ hk => gap (mem_erase.mp hk).1.symm
  refine ⟨{
    substitution := {
      cover := nodal univ j
      twist := 0
      isAdditive := isAdditive
      linear_ne_zero := norm_pos_iff.mp (hu ▸ zero_lt_one)
      linear_unit := hu
      leading_unit := by rw [nodal_monic, norm_one]
      integral := ?_ }
    point := j
    eval_cover_eq_zero := fun i => eval_nodal_at_node (mem_univ _)
    norm_point_le_one := hb
    norm_sub_eq_one := gap
    degree_eq_card := natDegree_nodal }, rfl, rfl⟩
  rw [nodal, map_prod]
  let s := UnitBall.subring (BoundedSeries K)
  apply s.prod_mem
  intro i _
  rw [map_sub, BoundedSeries.ofPolynomial_X, BoundedSeries.ofPolynomial_C]
  exact s.sub_mem BoundedSeries.norm_X_le ((BoundedSeries.C.norm_le _).trans (hb _))

end

/-! ## Interpolation weights -/

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] (N : RootEnumeration p K ι)

section Weights

open Polynomial

theorem point_injective : Function.Injective N.point := by
  intro i k e
  by_contra h
  simpa [e] using N.norm_sub_eq_one h

include N in
theorem card_pos : 0 < Fintype.card ι := N.degree_eq_card ▸ N.substitution.natDegree_cover_pos

include N in
theorem nonempty : Nonempty ι := Fintype.card_pos_iff.mp N.card_pos

open Classical

/-- The Lagrange interpolation polynomial for the root indexed by `i`. -/
def lagrangeWeight (i : ι) : K[X] := Lagrange.basis univ N.point i

theorem eval_lagrangeWeight (i k : ι) : (N.lagrangeWeight i).eval (N.point k) = if i = k then 1 else 0 := by
  split
  · next h => subst k; exact Lagrange.eval_basis_self N.point_injective.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne ‹_› (mem_univ _)

theorem sum_lagrangeWeight : ∑ i, N.lagrangeWeight i = 1 :=
  have := N.nonempty
  Lagrange.sum_basis N.point_injective.injOn univ_nonempty

theorem degree_lagrangeWeight (i : ι) : (N.lagrangeWeight i).degree < (univ : Finset ι).card := by
  rw [lagrangeWeight, Lagrange.degree_basis N.point_injective.injOn (mem_univ _), card_univ]
  exact_mod_cast Nat.pred_lt N.card_pos.ne'

theorem map_lagrangeWeight (g : K →+* K) (e : Equiv.Perm ι) (he : ∀ k, g (N.point k) = N.point (e k))
    (i : ι) : (N.lagrangeWeight i).map g = N.lagrangeWeight (e i) := by
  refine eq_of_degrees_lt_of_eval_index_eq _ N.point_injective.injOn
    (degree_map_le.trans_lt (N.degree_lagrangeWeight _)) (N.degree_lagrangeWeight _) fun k _ => ?_
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [eval_lagrangeWeight, ← he, eval_map, eval₂_at_apply, eval_lagrangeWeight]
  by_cases i = k <;> simp_all

theorem translate_lagrangeWeight [Group ι]
    (h : ∀ i k, N.point (i * k) = N.point i + N.point k) (a i : ι) :
    (N.lagrangeWeight i).comp (X - C (N.point a)) = N.lagrangeWeight (a * i) := by
  refine eq_of_degrees_lt_of_eval_index_eq _ N.point_injective.injOn ?_
    (N.degree_lagrangeWeight _) fun k _ => ?_
  · rw [degree_comp (by rw [degree_X_sub_C]; exact zero_lt_one), degree_X_sub_C, mul_one]
    exact N.degree_lagrangeWeight _
  · obtain ⟨k, rfl⟩ := (Equiv.mulLeft a).surjective k
    rw [eval_lagrangeWeight]
    simp [eval_comp, h, eval_lagrangeWeight]

/-- Below the degree of the substitution, the weighted trace is evaluation at zero. -/
theorem weighted_trace_eq_const [Infinite K] (g : K[X])
    (hg : g.degree < N.substitution.cover.degree) :
    ∑ i, N.lagrangeWeight i * g.comp (X - C (N.point i)) = C (g.eval 0) := by
  apply Polynomial.funext
  intro x
  let f := g.comp (C x - X)
  have hd : f.degree < (univ : Finset ι).card := by
    have eq : (C x - X).degree = 1 := by rw [← neg_sub, degree_neg, degree_X_sub_C]
    rw [degree_comp (eq ▸ zero_lt_one), eq, mul_one, card_univ, ← N.degree_eq_card]
    exact hg.trans_le degree_le_natDegree
  simpa only [f, lagrangeWeight, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_comp,
    eval_sub, eval_X, eval_C, sub_self, mul_comm] using
    congrArg (eval x) (Lagrange.eq_interpolate N.point_injective.injOn hd).symm

end Weights

open BoundedSeries

/-- The Lagrange weight viewed as an element of the Tate algebra. -/
def tateWeight (i : ι) : Tate K 1 := Tate.ofPolynomial 1 (N.lagrangeWeight i)

theorem ofTate_tateWeight (i) : ofTate (N.tateWeight i) = ofPolynomial (N.lagrangeWeight i) := rfl

theorem norm_tateWeight (i) : ‖N.tateWeight i‖ ≤ 1 := by
  classical
  rw [← norm_ofTate, ofTate_tateWeight, lagrangeWeight, Lagrange.basis, map_prod]
  let s := UnitBall.subring (BoundedSeries K)
  apply s.prod_mem
  intro k hk
  rw [Lagrange.basisDivisor, map_mul, map_sub, ofPolynomial_X, ofPolynomial_C, ofPolynomial_C]
  apply s.mul_mem
  · change ‖_‖ ≤ (1 : ℝ)
    rw [norm_C, norm_inv, N.norm_sub_eq_one (mem_erase.mp hk).1.symm, inv_one]
  · exact s.sub_mem norm_X_le ((C.norm_le _).trans (N.norm_point_le_one _))

theorem norm_mul_tateWeight (i : ι) (u) : ‖N.tateWeight i * u‖ ≤ ‖u‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (N.norm_tateWeight i))

theorem sum_tateWeight : ∑ i, N.tateWeight i = 1 := by
  simp [tateWeight, ← map_sum, sum_lagrangeWeight]

theorem map_tateWeight (g :ContractiveHom K K) (e : Equiv.Perm ι) (he : ∀ k, g (N.point k) = N.point (e k))
    (i : ι) : Tate.map g (N.tateWeight i) = N.tateWeight (e i) := by
  rw [tateWeight, Tate.map_ofPolynomial, N.map_lagrangeWeight _ e he, tateWeight]

variable [CompleteSpace K]

/-- Translate a Tate series by minus a node. -/
def translate (i : ι) :ContractiveHom (Tate K 1) (Tate K 1) :=
  Tate.eval₂ Tate.C (Tate.X - Tate.C (N.point i))
    ((UnitBall.subring (Tate K 1)).sub_mem Tate.norm_X_le ((Tate.C.norm_le _).trans (N.norm_point_le_one i)))

theorem translate_C (i : ι) (x : K) : N.translate i (Tate.C x) = Tate.C x := Tate.eval₂_C ..

theorem translate_ofPolynomial (i : ι) (g : Polynomial K) :
    N.translate i (Tate.ofPolynomial 1 g) =
      Tate.ofPolynomial 1 (g.comp (Polynomial.X - Polynomial.C (N.point i))) := by
  let φ := (Tate.ofPolynomial (R := K) 1).toRingHom
  have : (N.translate i).toRingHom.comp φ =
      φ.comp (Polynomial.compRingHom (Polynomial.X - Polynomial.C (N.point i))) := by
    apply Polynomial.ringHom_ext <;> simp [translate, φ, Tate.ofPolynomial_C]
    · intro a; exact Tate.eval₂_C ..
    · exact Tate.eval₂_X ..
  exact DFunLike.congr_fun this g

theorem translate_tateWeight [Group ι] (h : ∀ i k, N.point (i * k) = N.point i + N.point k) (a i : ι) :
    N.translate a (N.tateWeight i) = N.tateWeight (a * i) := by
  rw [tateWeight, translate_ofPolynomial, N.translate_lagrangeWeight h, tateWeight]

variable [Infinite K] [Fact p.Prime] [CharP K p]

theorem translate_cover (i : ι) :
    N.translate i (Tate.ofPolynomial 1 N.substitution.cover) =
      Tate.ofPolynomial 1 N.substitution.cover := by
  rw [translate_ofPolynomial]
  apply congrArg
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    N.substitution.isAdditive.eval_sub, N.eval_cover_eq_zero, sub_zero]

/-- The weighted trace of an arbitrary Tate series descends along the additive
substitution. -/
theorem isTate_weighted_trace (v : Tate K 1) :
    IsTate (reparam (compInverse (ofPolynomial N.substitution.cover)) (ofTate (∑ i,
      N.tateWeight i * N.translate i v))) := by
  let ρ := (reparam (compInverse (ofPolynomial N.substitution.cover))).comp ofTate
  change IsTate (ρ _)
  refine Tate.denseRange_ofPolynomial.induction_on v (isClosed_tateSubring.preimage ?_) ?_
  · exact ρ.continuous.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (N.translate i).continuous)
  intro g
  induction g using (InvImage.wf Polynomial.degree wellFounded_lt).induction with
  | _ g ih =>
    by_cases hd : g.degree < N.substitution.cover.degree
    · simp only [tateWeight, translate_ofPolynomial, ← map_mul, ← map_sum, N.weighted_trace_eq_const g hd]
      change IsTate (reparam _ (ofPolynomial _))
      rw [ofPolynomial_C, reparam_C]
      exact isTate_C _
    have hc := Polynomial.natDegree_pos_iff_degree_pos.mp N.substitution.natDegree_cover_pos
    have hg := Polynomial.ne_zero_of_degree_gt (hc.trans_le (not_lt.mp hd))
    -- Split by F.cover.
    rw [← EuclideanDomain.mod_add_div g N.substitution.cover]
    simp_rw [map_add, mul_add]
    rw [sum_add_distrib, map_add]
    apply IsTate.add
    · exact ih _ ((Polynomial.degree_mod_lt _ (Polynomial.ne_zero_of_degree_gt hc)).trans_le
        (not_lt.mp hd))
    · have eq : ρ (Tate.ofPolynomial 1 N.substitution.cover) = X :=
        reparam_compInverse_right N.substitution.isReversible
      simp_rw [map_mul, translate_cover, mul_left_comm _ (Tate.ofPolynomial 1 N.substitution.cover)]
      rw [← mul_sum, map_mul, eq]
      exact isTate_X.mul (ih _ (Polynomial.degree_div_lt hg hc))

end RootEnumeration

end OAI.RingTheory.AdditiveSubstitution
end
-- <<< OAI.RingTheory.AdditiveSubstitution.Interpolation


-- >>> OAI.RingTheory.AdditiveSubstitution.Projection
section
/-!
# Semilinear projections on bounded series

Over a field with a finite orthogonal p-basis, the substitution on bounded series
admits a norm-nonincreasing semilinear projection. We use it to describe the closed
unit ball in the preimage of the Tate subring.
-/

open OAI.RingTheory.Frobenius

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution
namespace Integral

open OAI.Analysis.Nonarchimedean BoundedSeries

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
  [Fact p.Prime] [CharP K p] (A : Integral p K)
variable {ι : Type*} [Finite ι] {x : ι → K}

/-- A semilinear retraction of the twisted substitution on bounded series. It
preserves constants as a set and contracts norms after raising them to the
Frobenius power of the substitution. -/
structure IsProjection (π : BoundedSeries K →+ BoundedSeries K) : Prop where
  one : π 1 = 1
  mul : ∀ f g, π (A.twistedMap f * g) = f * π g
  constant : ∀ a, ∃ b, π (C a) = C b
  norm_le : ∀ f, ‖π f‖ ^ p ^ A.twist ≤ ‖f‖

omit [IsUltrametricDist K] in
theorem exists_scalar_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (n : ℕ) :
    ∃ P : K →+ K, P 1 = 1 ∧
        (∀ a b, P (a ^ p ^ n * b) = a * P b) ∧ (∀ a, ‖P a‖ ^ p ^ n ≤ ‖a‖) := by
  classical
  induction n with
  | zero => exact ⟨.id _, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, hm, hn⟩ := ih
    let Q : K →+ K :=
      { toFun := fun a => P (hx.coeff a 0)
        map_zero' := by simp
        map_add' := by simp [hx.coeff_add] }
    refine ⟨Q, ?_, fun a b => ?_, fun a => ?_⟩
    · change P _ = _
      rw [hx.coeff_one, Pi.single_eq_same, h1]
    · change P _ = _
      rw [pow_succ, pow_mul, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, hm]
      rfl
    · rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) (hn (hx.coeff a 0)) _).trans ?_
      simpa [pMonomial_zero] using hb.coeff_bound hx a 0

theorem exists_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) :
    ∃ π, A.IsProjection π := by
  obtain ⟨P, h1, hm, hn⟩ := exists_scalar_projection hx hb A.twist
  let U := (A.toAdditiveSubstitution.projection P).comp toPowerSeries.toAddMonoidHom
  have hc (f : BoundedSeries K) (n) : ‖PowerSeries.coeff n (U f)‖ ^ p ^ A.twist ≤ ‖f‖ := by
    have he : toPowerSeries (reparam (compInverse (ofPolynomial A.cover)) f) =
        PowerSeries.reparam (PowerSeries.compInverse A.cover) (toPowerSeries f) := by
      rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
          toPowerSeries_compInverse A.isReversible, toPowerSeries_ofPolynomial]
    change ‖PowerSeries.coeff _ (A.toAdditiveSubstitution.projection P (toPowerSeries f))‖ ^ _ ≤ _
    rw [AdditiveSubstitution.projection_apply, AdditiveSubstitution.coeff_coeffProjection, ← he,
    coeff_toPowerSeries]
    exact (hn _).trans ((norm_coeff_le ..).trans ((reparam _).norm_le _))
  let π : BoundedSeries K →+ BoundedSeries K := {
    toFun := fun f => ofPowerSeries (U f) ⟨max 1 ‖f‖, fun n =>
      le_of_pow_le_pow_left₀ A.q_ne_zero (by positivity)
        ((hc f n).trans ((le_max_right _ _).trans
          (le_self_pow₀ (le_max_left _ _) A.q_ne_zero)))⟩
    map_zero' := by apply toPowerSeries_injective; simp
    map_add' := by intro _ _; apply toPowerSeries_injective; simp
  }
  have hπ (f) : toPowerSeries (π f) = A.toAdditiveSubstitution.projection P (toPowerSeries f) := rfl
  refine ⟨π, ?_, fun f g => ?_, fun a => ⟨P a, ?_⟩, fun f => ?_⟩
  · apply toPowerSeries_injective
    rw [hπ, map_one, A.toAdditiveSubstitution.projection_one h1]
  · apply toPowerSeries_injective
    rw [hπ, map_mul, toPowerSeries_twistedMap, map_mul toPowerSeries, hπ]
    exact A.toAdditiveSubstitution.projection_twistedMap_mul hm _ _
  · apply toPowerSeries_injective
    rw [hπ, toPowerSeries_C, toPowerSeries_C, AdditiveSubstitution.projection_C]
  · rw [← norm_mapFrobenius]
    apply norm_le_iff.mpr
    intro n
    rw [coeff_mapFrobenius, norm_pow]
    exact hc f n

namespace IsProjection

variable {A} {π : BoundedSeries K →+ BoundedSeries K} (h : A.IsProjection π)
include h

theorem norm_le_one {f : BoundedSeries K} (hf : ‖f‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  le_of_pow_le_pow_left₀ A.q_ne_zero zero_le_one (by
    rw [one_pow]; exact (h.norm_le f).trans hf)

theorem twistedMap (f : BoundedSeries K) : π (A.twistedMap f) = f := by
  simpa only [h.one, mul_one] using h.mul f 1

theorem continuous : Continuous π := by
  rw [Metric.continuous_iff]
  refine fun b ε hε => ⟨_, pow_pos hε (p ^ A.twist), fun a ha => ?_⟩
  rw [dist_eq_norm_sub] at ha ⊢
  rw [← map_sub]
  exact lt_of_not_ge fun hh =>
    ha.not_ge ((pow_le_pow_left₀ hε.le hh _).trans (h.norm_le _))

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : π f ∈ A.polynomialSubring := by
  obtain ⟨S,hX,hC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul ⊤ (fun _ => trivial) (by trivial) A.polynomialSubring
    (fun a _ => by
      obtain ⟨b,hb⟩ := h.constant a
      change π (C a) ∈ A.polynomialSubring
      rw [hb]
      exact A.C_mem_polynomialSubring _)
    A.X_mem_polynomialSubring A.coordinate_mem_polynomialSubring
  exact hS _ (BoundedSeries.polynomialSubring_le (fun a => hC a (by trivial)) hX hf)

theorem mem_of_ball_polynomialSubring (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f : BoundedSeries K} (hf : IsPolynomial f) (hn : ‖f‖ ≤ 1) : π f ∈ T := by
  have hc a (ha : ‖a‖ ≤ 1) : π (C a) ∈ T := by
    have hb := h.norm_le_one (f := C a) (by rwa [norm_C])
    obtain ⟨b,he⟩ := h.constant a
    rw [he]
    exact hC _ (by rwa [he, norm_C] at hb)
  have hi : ‖(A.cover.coeff 1)⁻¹‖ ≤ 1 := by rw [norm_inv, A.linear_unit, inv_one]
  obtain ⟨S,sX,sC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul (UnitBall.subring K)
    A.norm_coeff_le_one hi T hc hX hy
  apply hS
  obtain ⟨g,rfl⟩ := hf
  rw [ofPolynomial_eq_aeval]
  change g.eval₂ C.toRingHom X ∈ S
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => S.mul_mem (sC _ ?_) (S.pow_mem sX _)
  exact coeff_ofPolynomial i g ▸ (norm_coeff_le ..).trans hn

theorem mem_closure_polynomialSubring {f : BoundedSeries K} (hf : IsTate f) :
    π f ∈ closure (A.polynomialSubring : Set (BoundedSeries K)) :=
  Set.MapsTo.closure (fun _ => h.mem_polynomialSubring) h.continuous (isTate_iff_closure.mp hf)

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : π f ∈ A.tateSubring :=
  closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring (h.mem_closure_polynomialSubring hf)

end IsProjection

variable (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
include hx hb

theorem tateSubring_eq_closure :
    (A.tateSubring : Set (BoundedSeries K)) = closure (A.polynomialSubring : Set (BoundedSeries K)) := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  refine Set.Subset.antisymm ?_ (closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring)
  intro f hf
  rw [← h.twistedMap f]
  exact h.mem_closure_polynomialSubring hf

theorem tateSubring_le {S : Subring (BoundedSeries K)}
    (hS : IsClosed (S : Set (BoundedSeries K)))
    (hC : ∀ a, C a ∈ S) (hX : X ∈ S) (hy : A.coordinate ∈ S) :
    A.tateSubring ≤ S := by
  change (A.tateSubring : Set (BoundedSeries K)) ⊆ S
  rw [A.tateSubring_eq_closure hx hb]
  exact closure_minimal (A.polynomialSubring_le hC hX hy) hS

theorem ball_polynomialSubring_le (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.polynomialSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  rw [← h.twistedMap f]
  exact h.mem_of_ball_polynomialSubring T hX hC hy hf (A.norm_twistedMap_le_one hn)

theorem ball_tateSubring_le (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.tateSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  have ho : IsOpen {g : BoundedSeries K | ‖g‖ ≤ 1} := by
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : BoundedSeries K) one_ne_zero
  change f ∈ (A.tateSubring : Set (BoundedSeries K)) at hf
  rw [A.tateSubring_eq_closure hx hb] at hf
  exact closure_minimal (s := {g : BoundedSeries K | ‖g‖ ≤ 1} ∩ (A.polynomialSubring : Set (BoundedSeries K)))
    (fun _ hg => A.ball_polynomialSubring_le hx hb T hX hC hy hg.2 hg.1) hT
    (ho.inter_closure ⟨hn, hf⟩)

/-- The closed unit ball in substitution Tate series is topologically generated by
integral constants, the variable and p-th powers. -/
theorem ball_induction (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hp : ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ^ p ∈ T) :
    ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ∈ T :=
  fun _ => A.ball_tateSubring_le hx hb T hT hX hC
    (A.coordinate_p_induction T hX hC (hp _ A.coordinate_mem_tateSubring A.norm_coordinate_le))

end Integral

end OAI.RingTheory.AdditiveSubstitution
end
-- <<< OAI.RingTheory.AdditiveSubstitution.Projection


-- >>> OAI.RingTheory.AdditiveSubstitution.Reduction
section
/-!
# Reduction and lifting of additive substitutions

An integral substitution reduces to a separable additive substitution of the same degree.
We also lift the series that become polynomial under the residue substitution.
-/

section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution
namespace Integral

open OAI.Analysis.Nonarchimedean BoundedSeries Reduction

variable {p : ℕ} {K L : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L]
    (A B : Integral p K)

/-- Reduction of a substitution with good reduction. -/
def reduction : AdditiveSubstitution p (ResidueRing K) where
  twist := A.twist
  cover := residuePolynomial A.cover
  isAdditive := isAdditivePolynomial_residuePolynomial A.isAdditive
  linear_ne_zero := by rw [coeff_residuePolynomial]; exact residue_ne_zero.mpr A.linear_unit

@[simp] theorem twist_reduction : A.reduction.twist = A.twist := rfl
theorem cover_reduction : A.reduction.cover = residuePolynomial A.cover := rfl

theorem reduceCoeff_cover : reduceCoeff (ofPolynomial A.cover) = A.reduction.cover :=
  reduceCoeff_ofPolynomial A.integral

theorem natDegree_cover_reduction : A.reduction.cover.natDegree = A.cover.natDegree :=
  natDegree_residuePolynomial A.leading_unit

@[simp] theorem reduction_id : (id p K).reduction = AdditiveSubstitution.id p (ResidueRing K) :=
  AdditiveSubstitution.ext rfl residuePolynomial_X

theorem reduction_map (φ :ContractiveHom K L) : (A.map φ).reduction = A.reduction.map (ResidueRing.map φ) :=
  AdditiveSubstitution.ext rfl (residuePolynomial_map φ A.integral)

open Polynomial in
/-- Lift a residue substitution to a substitution with good reduction. -/
theorem exists_reduction (D : AdditiveSubstitution p (ResidueRing K)) : ∃ A :
    Integral p K, A.reduction = D := by
  obtain ⟨c,hc,he,hs⟩ := exists_residuePolynomial D.cover
  have hn i (hi : c.coeff i ≠ 0) : D.cover.coeff i ≠ 0 :=
    mem_support_iff.mp (hs ▸ mem_support_iff.mpr hi)
  have hu i (hi : D.cover.coeff i ≠ 0) : ‖c.coeff i‖ = 1 :=
    residue_ne_zero.mp (by rw [← coeff_residuePolynomial, he]; exact hi)
  have hl : c.coeff 1 ≠ 0 := norm_ne_zero_iff.mp ((hu 1 D.linear_ne_zero).trans_ne one_ne_zero)
  exact ⟨{
    twist := D.twist
    cover := c
    isAdditive := fun i hi => D.isAdditive i (hn i hi)
    linear_ne_zero := hl
    integral := hc
    linear_unit := hu _ D.linear_ne_zero
    leading_unit := hu _ (hn _ (leadingCoeff_ne_zero.mpr
      (fun h => hl (by rw [h, coeff_zero]))))
  }, AdditiveSubstitution.ext rfl he⟩

variable [Fact p.Prime] [CharP K p]

theorem reduceCoeff_twistedMap (f : BoundedSeries K) :
    reduceCoeff (A.twistedMap f) = A.reduction.twistedMap (reduceCoeff f) := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · rw [twistedMap_apply, reduceCoeff_reparam A.constantCoeff_cover A.integral (norm_mapFrobenius_le_one p _ hf),
        reduceCoeff_cover, reduceCoeff_mapFrobenius p _ hf,
    AdditiveSubstitution.twistedMap_apply, twist_reduction]
  · rw [reduceCoeff_of_gt hf, map_zero]
    exact reduceCoeff_of_gt (by rw [norm_twistedMap]; exact one_lt_pow₀ hf A.q_ne_zero)

theorem reduceCoeff_coordinate : reduceCoeff A.coordinate = A.reduction.coordinate := by
  apply A.reduction.twistedMap_injective
  rw [← reduceCoeff_twistedMap, twistedMap_coordinate, reduceCoeff_pow norm_X_le, reduceCoeff_X,
    AdditiveSubstitution.twistedMap_coordinate, twist_reduction]

theorem reduction_trans : (A.trans B).reduction = A.reduction.trans B.reduction := by
  refine AdditiveSubstitution.ext rfl ?_
  apply Polynomial.coe_injective
  rw [← reduceCoeff_cover, ofPolynomial_cover_trans, reduceCoeff_twistedMap, reduceCoeff_cover,
    AdditiveSubstitution.twistedMap_coe, AdditiveSubstitution.cover_trans]

theorem reduceCoeff_mem_polynomialSubring {f : BoundedSeries K} (hf : f ∈ A.tateSubring) :
    reduceCoeff f ∈ A.reduction.polynomialSubring := by
  rw [AdditiveSubstitution.mem_polynomialSubring_iff, ← reduceCoeff_twistedMap]
  exact IsTate.reduceCoeff hf

theorem reduceCoeff_ne_zero {f : BoundedSeries K} (hf : f ∈ A.tateSubring) :
    reduceCoeff f ≠ 0 ↔ ‖f‖ = 1 := by
  refine ⟨norm_eq_of_reduceCoeff_ne_zero, fun hn he => ?_⟩
  have ht : IsTate (A.twistedMap f) := hf
  exact ht.reduceCoeff_ne_zero.mpr (by rw [norm_twistedMap, hn, one_pow])
    (by rw [reduceCoeff_twistedMap, he, map_zero])

theorem reduceCoeff_eq_reduceCoeff_iff {f g : BoundedSeries K}
    (hf : f ∈ A.tateSubring) (hg : g ∈ A.tateSubring) (hn : ‖f‖ ≤ 1) (hm : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ‖f - g‖ < 1 := by
  refine ⟨fun he => ?_, reduceCoeff_eq_of_norm_sub_lt⟩
  have hle : ‖f - g‖ ≤ 1 := (UnitBall.subring _).sub_mem hn hm
  refine hle.lt_of_ne fun h => (A.reduceCoeff_ne_zero (A.tateSubring.sub_mem hf hg)).mpr h ?_
  rw [reduceCoeff_sub hn hm, he, sub_self]

theorem exists_reduceCoeff {z} (hz : z ∈ A.reduction.polynomialSubring) :
    ∃ f ∈ A.polynomialSubring, ‖f‖ ≤ 1 ∧ reduceCoeff f = z := by
  let S := (A.polynomialSubring.comap UnitBall.coe).map (residueSeries.comp ResidueRing.mk)
  have mono {f} (hf : f ∈ A.polynomialSubring) (hn : ‖f‖ ≤ 1) : reduceCoeff f ∈ S :=
    ⟨⟨f,hn⟩, hf, by rw [reduceCoeff, residue_of_le hn]; rfl⟩
  have le : A.reduction.polynomialSubring ≤ S := by
    apply A.reduction.polynomialSubring_le
    · intro a
      obtain ⟨a,ha,rfl⟩ := exists_residue a
      rw [← reduceCoeff_C]
      exact mono (A.C_mem_polynomialSubring _) (by rwa [norm_C])
    · rw [← reduceCoeff_X]; exact mono A.X_mem_polynomialSubring norm_X_le
    · rw [← reduceCoeff_coordinate]; exact mono A.coordinate_mem_polynomialSubring A.norm_coordinate_le
  obtain ⟨f,hf,he⟩ := le hz
  exact ⟨f, hf, f.norm_le, by rw [reduceCoeff, residue_coe]; exact he⟩

theorem exists_reduceCoeff_constantCoeff_zero {z} (hz : z ∈ A.reduction.polynomialSubring)
    (h0 : PowerSeries.constantCoeff z = 0) :
    ∃ f ∈ A.polynomialSubring, ‖f‖ ≤ 1 ∧ reduceCoeff f = z ∧ constantCoeff f = 0 := by
  obtain ⟨f,hf,hn,rfl⟩ := A.exists_reduceCoeff hz
  have h : ‖C (constantCoeff f)‖ ≤ 1 := by
    rw [norm_C]; exact (constantCoeff.norm_le _).trans hn
  refine ⟨f - C (constantCoeff f), A.polynomialSubring.sub_mem hf (A.C_mem_polynomialSubring _),
    (UnitBall.subring _).sub_mem hn h, ?_, ?_⟩
  · rw [reduceCoeff_sub hn h, reduceCoeff_C, ← constantCoeff_reduceCoeff hn, h0, map_zero, sub_zero]
  · rw [map_sub, constantCoeff_C, sub_self]

end Integral

end OAI.RingTheory.AdditiveSubstitution
end
-- <<< OAI.RingTheory.AdditiveSubstitution.Reduction

