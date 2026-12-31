
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.TameGauss


/-!
# Quadratic residue-field converse

For a quadratic extension E/k of finite fields, the common central character and
the Gauss sums against every norm twist recover a regular character up to Frobenius.
All characters are extended to the field by zero. These are finite sums, with no
appeal to local harmonic analysis or to an assumed local converse theorem.
-/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.Converse
noncomputable section

open Fintype Algebra
variable {k E C : Type*} [Field k] [Field E] [Field C] [Fintype k] [Fintype E]
  [Algebra k E]

/-- Over a field the sum and product determine an unordered pair, including a
double root in characteristic two. -/
theorem unordered_roots {x y z w : C} (hs : x + y = z + w) (hp : x * y = z * w) :
    s(x, y) = s(z, w) := by
  have ha : (x - z) * (x - w) = 0 := by
    calc
      _ = x ^ 2 - x * (z + w) + z * w := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rw [Sym2.eq_iff]
  rcases mul_eq_zero.mp ha with h | h
  · have e := sub_eq_zero.mp h
    rw [e] at hs
    exact .inl ⟨e, add_left_cancel hs⟩
  · have e := sub_eq_zero.mp h
    rw [e, add_comm z w] at hs
    exact .inr ⟨e, add_left_cancel hs⟩

theorem quadratic_trace (h₂ : Module.finrank k E = 2) (x : E) :
    algebraMap k E (trace k E x) = x + x ^ card k := by
  simp [FiniteField.algebraMap_trace_eq_sum_pow, h₂, Finset.sum_range_succ,
    Nat.card_eq_fintype_card]

theorem quadratic_norm (h₂ : Module.finrank k E = 2) (x : E) :
    algebraMap k E (Algebra.norm k x) = x * x ^ card k := by
  simp [FiniteField.algebraMap_norm_eq_prod_pow, h₂, Finset.prod_range_succ,
    Nat.card_eq_fintype_card]

/-- The fibers of trace and norm are precisely the Frobenius orbits. -/
theorem fiber_eq_pair [DecidableEq k] [DecidableEq E] (h₂ : Module.finrank k E = 2) (x : E) :
    Finset.univ.filter (fun y : E =>
      trace k E y = trace k E x ∧ Algebra.norm k y = Algebra.norm k x) =
      {x, x ^ card k} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hn⟩
    have hs := congrArg (algebraMap k E) ht
    have hp := congrArg (algebraMap k E) hn
    rw [quadratic_trace h₂, quadratic_trace h₂] at hs
    rw [quadratic_norm h₂, quadratic_norm h₂] at hp
    exact (Sym2.eq_iff.mp (unordered_roots hs hp)).imp And.left And.left
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨trace_frob k x, norm_frob k x⟩

/-- The product of two conjugate values is the value on the embedded norm. -/
theorem product_of_center (h₂ : Module.finrank k E = 2) {χ χ' : MulChar E C}
    (hc : SameCenter k χ χ') (x : E) :
    χ x * χ (x ^ card k) = χ' x * χ' (x ^ card k) := by
  simpa only [quadratic_norm h₂, map_mul] using hc (Algebra.norm k x)

omit [Fintype E] in
/-- A character is determined by its value on a generator of the cyclic group Eˣ. -/
theorem generator_determines {χ χ' : MulChar E C} {a : Eˣ}
    (ha : ∀ y : Eˣ, y ∈ Submonoid.powers a) {n : ℕ} (hn : n ≠ 0)
    (h : χ a = χ' ((a : E) ^ n)) :
    ∀ x : E, χ x = χ' (x ^ n) := by
  intro x
  by_cases hx : x = 0
  · rw [hx, zero_pow hn, MulChar.map_zero, MulChar.map_zero]
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff ..).mp (ha (Units.mk0 x hx))
  have hx' : (a : E) ^ m = x := by
    rw [← Units.val_pow_eq_pow_val, hm]
    rfl
  rw [← hx', pow_right_comm, map_pow, map_pow χ' _ m, h]

variable [CharZero C] [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)]

/-- Inversion computes the sum of the two conjugate character values.
A singleton fiber has weight one in the Gauss sum, so double its contribution. -/
theorem sum_of_twists (h₂ : Module.finrank k E = 2) {χ χ' : MulChar E C}
    {ψ : AddChar k C} (hψ : ψ ≠ 1) (hχ : Regular k χ) (hχ' : Regular k χ')
    (hc : SameCenter k χ χ')
    (hg : ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1)
    {x : E} (hx : x ≠ 0) :
    χ x + χ (x ^ card k) = χ' x + χ' (x ^ card k) := by
  classical
  have h := joint_fiber hψ hχ hχ' hc hg (trace k E x) (Algebra.norm_ne_zero_iff.mpr hx)
  rw [fiber_eq_pair h₂] at h
  by_cases he : x = x ^ card k
  · rw [← he, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.sum_singleton, Finset.sum_singleton] at h
    rw [← he, h]
  · rwa [Finset.sum_pair he, Finset.sum_pair he] at h

/-- The two inertia eigenvalues at any unit, as an unordered pair in Cˣ. -/
theorem inertia_pair (h₂ : Module.finrank k E = 2) {χ χ' : MulChar E C}
    {ψ : AddChar k C} (hψ : ψ ≠ 1) (hχ : Regular k χ) (hχ' : Regular k χ')
    (hc : SameCenter k χ χ')
    (hg : ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1)
    (a : Eˣ) :
    s(χ.toUnitHom a, χ.toUnitHom a ^ card k) =
      s(χ'.toUnitHom a, χ'.toUnitHom a ^ card k) := by
  have h := unordered_roots (sum_of_twists h₂ hψ hχ hχ' hc hg a.ne_zero)
    (product_of_center h₂ hc a)
  simp only [Sym2.eq_iff, Units.ext_iff, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]
  simpa only [Sym2.eq_iff, map_pow] using h

/-- Finite-field converse for regular characters of a quadratic extension.
The same Frobenius power works at every element. -/
theorem quadratic_converse (h₂ : Module.finrank k E = 2) {χ χ' : MulChar E C}
    {ψ : AddChar k C} (hψ : ψ ≠ 1) (hχ : Regular k χ) (hχ' : Regular k χ')
    (hc : SameCenter k χ χ')
    (hg : ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1) :
    χ = χ' ∨ ∀ x : E, χ x = χ' (x ^ card k) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have h := unordered_roots (sum_of_twists h₂ hψ hχ hχ' hc hg a.ne_zero)
    (product_of_center h₂ hc a)
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₂', _⟩
  · left
    have he := generator_determines (χ := χ) (χ' := χ') ha one_ne_zero
      (by simpa only [pow_one] using h₁)
    exact MulChar.ext fun b => by simpa only [pow_one] using he b
  · exact .inr (generator_determines ha Fintype.card_ne_zero h₂')

omit [CharZero C] [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)] in
/-- Changing a character by Frobenius leaves each twisted Gauss sum unchanged. -/
theorem gauss_of_conjugate {χ χ' : MulChar E C}
    (hc : ∀ x, χ x = χ' (x ^ card k)) (η : MulChar k C) (ψ : AddChar k C) (b : k) :
    twistedGauss χ η ψ b = twistedGauss χ' η ψ b := by
  refine Fintype.sum_equiv (FiniteField.frobeniusAlgEquivOfAlgebraic k E).toEquiv _ _ ?_
  intro x
  change _ = χ' (x ^ card k) * η (Algebra.norm k (x ^ card k)) * ψ (b * trace k E (x ^ card k))
  rw [hc x, norm_frob, trace_frob]

/-- Exact equivalence for the finite-field invariants. -/
theorem quadratic_converse_iff (h₂ : Module.finrank k E = 2) {χ χ' : MulChar E C}
    {ψ : AddChar k C} (hψ : ψ ≠ 1) (hχ : Regular k χ) (hχ' : Regular k χ') :
    (SameCenter k χ χ' ∧
      ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1) ↔
    χ = χ' ∨ ∀ x : E, χ x = χ' (x ^ card k) := by
  constructor
  · exact fun ⟨hc, hg⟩ => quadratic_converse h₂ hψ hχ hχ' hc hg
  · rintro (rfl | h)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · refine ⟨fun b => ?_, fun η => gauss_of_conjugate h η ψ 1⟩
      rw [h, ← map_pow, FiniteField.pow_card]

end
end LanglandsGaloisGeo.LLCGL2Hitchin.Converse
