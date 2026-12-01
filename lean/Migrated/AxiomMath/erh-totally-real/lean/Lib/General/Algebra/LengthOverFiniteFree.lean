import Lib.General.Algebra.LengthOfCokernel
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Lengths of cokernels over a ring that is finite free over a discrete valuation ring

Let `O` be a discrete valuation ring and `R` an `O`-algebra, finite and free as an `O`-module
(a character group ring, a group ring `ℤ_ℓ[G]`, …).

* `New.length_quotient_range_eq_addVal_det`: for an endomorphism `T` of a finite free `O`-module,
  the cokernel has length `addVal (det T)`.
* `New.length_quotient_range_toLin'_eq_addVal_norm_det`: for a square matrix `A` over `R`,
  `length_O (R^n / A R^n) = addVal (N_{R/O} (det A))`.
* `New.length_quotient_span_singleton_eq_addVal_norm`: `length_O (R / (x)) = addVal (N_{R/O} x)`.
* `New.length_quotient_range_toLin'_eq_length_quotient_span_det`: hence a quadratically presented
  `R`-module `R^n / A R^n` and `R / (det A)` have the same length — the first equality of
  Lemma 2.6 of Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399), `#M = #(R / (x))`.
* `New.length_quotient_range_toLin'_ne_top_iff`: the module is of finite length if and only if
  `N_{R/O} (det A) ≠ 0`.
* `New.span_singleton_eq_of_mem_of_length_eq`: `x ∈ (θ)` and equal finite lengths of `R / (x)`,
  `R / (θ)` give `(x) = (θ)` (inclusion implies equality).
-/

namespace New

open Matrix Module Submodule LinearMap IsDiscreteValuationRing

variable {O : Type} [CommRing O] [DVR O]

/-- **The length of the cokernel of an endomorphism of a finite free module** over a discrete
valuation ring is the valuation of its determinant. -/
theorem length_quotient_range_eq_addVal_det {V : Type} [AddCommGroup V] [Module O V]
    [Module.Free O V] [Module.Finite O V] (T : V →ₗ[O] V) :
    length O (V ⧸ LinearMap.range T) = addVal O (LinearMap.det T) := by
  classical
  let b := Module.Free.chooseBasis O V
  let e : V ≃ₗ[O] (Module.Free.ChooseBasisIndex O V → O) := b.equivFun
  let T' : (Module.Free.ChooseBasisIndex O V → O) →ₗ[O] (Module.Free.ChooseBasisIndex O V → O) :=
    e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  have h_range : (LinearMap.range T).map (e : V →ₗ[O] _) = LinearMap.range T' := by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have h_det : LinearMap.det T' = LinearMap.det T := LinearMap.det_conj T e
  have h_mat : toLin' (LinearMap.toMatrix' T') = T' := toLin'_toMatrix' T'
  rw [(Submodule.Quotient.equiv _ _ e h_range).length_eq, ← h_mat,
    length_quotient_range_toLin', LinearMap.det_toMatrix', h_det]

variable {R : Type} [CommRing R] [Algebra O R] [Module.Free O R] [Module.Finite O R]

/-- For a square matrix `A` over `R`, the cokernel `R^n / A R^n` has `O`-length
`addVal (N_{R/O} (det A))`. -/
theorem length_quotient_range_toLin'_eq_addVal_norm_det {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    length O ((n → R) ⧸ LinearMap.range (toLin' A)) = addVal O (Algebra.norm O A.det) := by
  have h_range : LinearMap.range ((toLin' A).restrictScalars O) =
      (LinearMap.range (toLin' A)).restrictScalars O := by
    ext v
    simp
  have h_det : LinearMap.det ((toLin' A).restrictScalars O) = Algebra.norm O A.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin']
  rw [← h_det, ← length_quotient_range_eq_addVal_det, h_range]
  exact (Submodule.Quotient.restrictScalarsEquiv O (LinearMap.range (toLin' A))).length_eq.symm

/-- The quotient `R / (x)` has `O`-length `addVal (N_{R/O} x)`. -/
theorem length_quotient_span_singleton_eq_addVal_norm (x : R) :
    length O (R ⧸ Ideal.span {x}) = addVal O (Algebra.norm O x) := by
  have h_range : LinearMap.range (LinearMap.mul O R x) =
      (Ideal.span {x} : Submodule R R).restrictScalars O := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mul_apply', Submodule.restrictScalars_mem]
    exact (Ideal.mem_span_singleton'.trans ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [mul_comm, ha]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by rw [mul_comm, ha]⟩⟩).symm
  have h_eq : (Algebra.lmul O R x : R →ₗ[O] R) = LinearMap.mul O R x := rfl
  rw [Algebra.norm_apply, ← length_quotient_range_eq_addVal_det, h_eq, h_range]
  exact (Submodule.Quotient.restrictScalarsEquiv O (Ideal.span {x} : Submodule R R)).length_eq.symm

/-- **A quadratically presented module and the quotient by its determinant have the same
length** (Dasgupta–Kakde–Silliman–Wang, Lemma 2.6: `#M = #(R / (x))` for `Fitt M = (x)`). -/
theorem length_quotient_range_toLin'_eq_length_quotient_span_det {n : Type} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) :
    length O ((n → R) ⧸ LinearMap.range (toLin' A)) = length O (R ⧸ Ideal.span {A.det}) := by
  rw [length_quotient_range_toLin'_eq_addVal_norm_det, length_quotient_span_singleton_eq_addVal_norm]

/-- A quadratically presented module `R^n / A R^n` has finite length over `O` if and only if the
norm of `det A` is not `0`. -/
theorem length_quotient_range_toLin'_ne_top_iff {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    length O ((n → R) ⧸ LinearMap.range (toLin' A)) ≠ ⊤ ↔ Algebra.norm O A.det ≠ 0 := by
  rw [length_quotient_range_toLin'_eq_addVal_norm_det, Ne, addVal_eq_top_iff]

omit [DVR O] in
/-- An element of `R` whose norm is a unit of `O` is a unit of `R`. -/
lemma isUnit_of_isUnit_norm {a : R} (h : IsUnit (Algebra.norm O a)) : IsUnit a := by
  rw [Algebra.norm_apply] at h
  have h_bij := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h)
  obtain ⟨b, hb⟩ := h_bij.2 1
  exact IsUnit.of_mul_eq_one b hb

/-- **Inclusion and equal length imply equality** (the step "`(x) ⊂ (Θ)`, hence it suffices to
prove `#R / (x) = #R / (Θ)`" in the proof of Theorem 2.7 of Dasgupta–Kakde–Silliman–Wang): if
`x ∈ (θ)` and `R / (x)`, `R / (θ)` have the same finite `O`-length, then `(x) = (θ)`. -/
theorem span_singleton_eq_of_mem_of_length_eq {x θ : R} (hx : x ∈ Ideal.span {θ})
    (hfin : length O (R ⧸ Ideal.span {θ}) ≠ ⊤)
    (hlen : length O (R ⧸ Ideal.span {x}) = length O (R ⧸ Ideal.span {θ})) :
    Ideal.span {x} = Ideal.span {θ} := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [length_quotient_span_singleton_eq_addVal_norm,
    length_quotient_span_singleton_eq_addVal_norm, map_mul, addVal_mul] at hlen
  rw [length_quotient_span_singleton_eq_addVal_norm] at hfin
  have h0 : addVal O (Algebra.norm O a) = 0 := by
    have h1 : addVal O (Algebra.norm O a) + addVal O (Algebra.norm O θ) =
        0 + addVal O (Algebra.norm O θ) := by rw [zero_add, hlen]
    exact WithTop.add_right_cancel hfin h1
  have ha : IsUnit a := isUnit_of_isUnit_norm (addVal_eq_zero_iff.1 h0)
  obtain ⟨u, rfl⟩ := ha
  exact Ideal.span_singleton_mul_left_unit u.isUnit θ

end New
