import Lib.GroupScheme.Raynaud.LocalChartGenerator
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! # Valuations of the marked roots in a shifted CM determinant -/

noncomputable section

namespace New.Raynaud

open NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped NumberField

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

/-- Normalize the first ideal layer at the prime induced by the embedding
using the absolute p-adic norm on the target. -/
theorem logb_norm_uniformizer (τ : E →+* ℂ_[p]) (π : 𝓞 E)
    (mem : π ∈ (placeOfEmb τ).asIdeal) (first : π ∉ (placeOfEmb τ).asIdeal ^ 2) :
    -Real.logb p ‖τ π‖ = 1 / ((placeOfEmb τ).asIdeal.ramificationIdx ℤ : ℝ) := by
  let w := placeOfEmb τ
  let e := w.asIdeal.ramificationIdx ℤ
  have hp := (Fact.out : p.Prime)
  have nz : π ≠ 0 := fun h ↦ first (h ▸ Ideal.zero_mem _)
  have order : multiplicity w.asIdeal (Ideal.span {π}) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one, Ideal.dvd_span_singleton]; exact mem
    · rw [Ideal.dvd_span_singleton]; exact first
  have valπ : w.intValuation π = WithZero.exp (-1 : ℤ) := by
    rw [w.intValuation_eq_exp_neg_multiplicity nz, order, Nat.cast_one]
  have maxp := Int.ideal_span_isMaximal_of_prime p
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, maxp.isPrime, by simp [hp.ne_zero]⟩
  have under : v.asIdeal = w.asIdeal.under ℤ := maxp.eq_of_le (Ideal.IsPrime.comap _).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [w]))
  let : w.asIdeal.LiesOver v.asIdeal := ⟨under⟩
  have epos : 0 < e := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  have valp : w.intValuation (p : 𝓞 E) = WithZero.exp (-1 : ℤ) ^ e := by
    have h := v.intValuation_liesOver w (p : ℤ)
    rw [v.intValuation_singleton (Int.natCast_ne_zero.mpr hp.ne_zero) rfl] at h
    simpa [e] using h.symm
  have veq : w.valuation E ((π : E) ^ e) = w.valuation E (p : E) := by
    rw [map_pow, w.valuation_of_algebraMap π, valπ, ← valp, ← w.valuation_of_algebraMap (K := E) (p : 𝓞 E)]
    simp
  have h := (isEquiv_placeOfEmb τ).eq_iff.mpr veq
  have norms : ‖τ π‖ ^ e = (p : ℝ)⁻¹ := by
    simpa [Valuation.comap_apply, ← NNReal.coe_inj, norm_p_eq_inv] using h
  have logs := congrArg (Real.logb p) norms
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by exact_mod_cast hp.one_lt)] at logs
  apply (eq_div_iff (by exact_mod_cast epos.ne' : (e : ℝ) ≠ 0)).mpr
  change -Real.logb p ‖τ π‖ * (e : ℝ) = 1
  linarith [mul_comm (e : ℝ) (Real.logb p ‖τ π‖)]

/-- At a simple root of unity, the full power difference and the linear
difference generate the same ideal throughout its residue class. -/
theorem associated_pow_sub_one {R : Type*} [CommRing R] [IsLocalRing R]
    (x c : R) (n : ℕ) (hn : IsUnit (n : R)) (hc : IsUnit c) (root : c ^ n = 1)
    (close : x - c ∈ maximalIdeal R) : Associated (x ^ n - 1) (x - c) := by
  let f : R[X] := X ^ n - 1
  have der : IsUnit (f.derivative.eval c) := by
    simpa [f, derivative_X_pow] using hn.mul (hc.pow (n - 1))
  obtain ⟨q,hq⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add c (x - c)
  have unit : IsUnit (q * (x - c) + f.derivative.eval c) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add, map_mul, (residue_eq_zero_iff _).mpr close, mul_zero, zero_add]
    exact (residue_ne_zero_iff_isUnit _).mpr der
  have eq : (x - c) * (q * (x - c) + f.derivative.eval c) = x ^ n - 1 := by
    have sum : c + (x - c) = x := by abel
    rw [sum] at hq
    have atc : f.eval c = 0 := by simp [f,root]
    rw [atc,add_zero,show f.eval x = x ^ n - 1 by simp [f]] at hq
    rw [← hq]
    ring
  obtain ⟨u,hu⟩ := unit
  exact Associated.symm ⟨u,hu ▸ eq⟩

/-- A marked embedding contributes 1/e precisely in the residue class of
the selected lifted root. The same global element works at all embeddings
above all primes over p. -/
theorem logb_norm_shifted_root (w : FinPlace E) (a : 𝓞 E) {n : ℕ} (cop : p.Coprime n)
    (mem : a ^ n - 1 ∈ w.asIdeal) (first : a ^ n - 1 ∉ w.asIdeal ^ 2)
    (away : ∀ v : FinPlace E, (p : 𝓞 E) ∈ v.asIdeal → v ≠ w → a ∈ v.asIdeal)
    (τ : E →+* ℂ_[p]) {c : ℂ_[p]} (hc : c ^ n = 1) :
    τ a - c ≠ 0 ∧ -Real.logb p ‖τ a - c‖ =
      if ‖τ a - c‖ < 1 then 1 / (w.asIdeal.ramificationIdx ℤ : ℝ) else 0 := by
  have npos : n ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using cop)
  have cnorm : ‖c‖ = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero npos, hc⟩).norm_eq_one
  let C := valRingCp p
  let x : C := ⟨τ a, norm_ringOfIntegers_le τ a⟩
  let z : C := ⟨c, cnorm.le⟩
  let t := x - z
  have bound (v : C) : ‖(v : ℂ_[p])‖ ≤ 1 := v.property
  have unit (v : C) : IsUnit v ↔ ‖(v : ℂ_[p])‖ = 1 := Valued.integer.isUnit_iff_norm_eq_one
  have tiny (v : C) : v ∈ maximalIdeal C ↔ ‖(v : ℂ_[p])‖ < 1 := by
    rw [mem_maximalIdeal, mem_nonunits_iff, unit, (bound v).lt_iff_ne]
  have nz : τ a - c ≠ 0 := by
    intro h
    have zπ : a ^ n - 1 = 0 := by
      apply τ.injective.comp (IsFractionRing.injective (𝓞 E) E)
      simp [sub_eq_zero.mp h, hc]
    exact first (zπ ▸ Ideal.zero_mem _)
  refine ⟨nz, ?_⟩
  split_ifs with ht
  · have ht' : t ∈ maximalIdeal C := (tiny t).mpr ht
    have place : placeOfEmb τ = w := by
      by_contra ne
      have hx : x ∈ maximalIdeal C := (tiny x).mpr ((mem_placeOfEmb τ a).mp (away _ (natCast_mem_placeOfEmb τ) ne))
      have hz : z ∈ maximalIdeal C := by simpa [t] using (maximalIdeal C).sub_mem hx ht'
      exact (ne_of_lt ((tiny z).mp hz)) cnorm
    have assoc := associated_pow_sub_one x z n ((unit _).mpr (cop.norm_natCast_eq_one ℂ_[p]))
      ((unit _).mpr cnorm) (Subtype.ext hc) ht'
    obtain ⟨v,hv⟩ := assoc
    have nv : ‖((v.val : C) : ℂ_[p])‖ = 1 := (unit _).mp v.isUnit
    have eq : ‖τ ((a ^ n - 1 : 𝓞 E) : E)‖ = ‖τ a - c‖ := by
      have normeq := congrArg (fun y : C ↦ ‖(y : ℂ_[p])‖) hv
      simpa [x,z,norm_mul,nv] using normeq
    rw [← eq, ← place]
    exact logb_norm_uniformizer τ _ (place ▸ mem) (place ▸ first)
  · have eq : ‖τ a - c‖ = 1 := (bound t).antisymm (not_lt.mp ht)
    simp [eq]

open scoped Classical in
/-- The characteristic polynomial on a marked generic fibre gives the
normalized valuation of a shifted determinant. The numerator counts the
marked roots in this residue class, with their multiplicities. -/
theorem logb_norm_shifted_det {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T]
    (w : FinPlace E) (a : 𝓞 E) {n : ℕ} (cop : p.Coprime n)
    (mem : a ^ n - 1 ∈ w.asIdeal) (first : a ^ n - 1 ∉ w.asIdeal ^ 2)
    (away : ∀ v : FinPlace E, (p : 𝓞 E) ∈ v.asIdeal → v ≠ w → a ∈ v.asIdeal)
    (τ : T → E →+* ℂ_[p]) (M : Matrix κ κ ℂ_[p])
    (signature : M.charpoly = ∏ t, (X - C (τ t a))) {c : ℂ_[p]} (hc : c ^ n = 1) :
    -Real.logb p ‖(M - algebraMap ℂ_[p] (Matrix κ κ ℂ_[p]) c).det‖ =
      ((Finset.univ.filter fun t ↦ ‖τ t a - c‖ < 1).card : ℝ) / w.asIdeal.ramificationIdx ℤ := by
  have vals := fun t ↦ logb_norm_shifted_root w a cop mem first away (τ t) hc
  have ev := M.eval_charpoly c
  rw [signature,eval_prod] at ev
  have prod : ‖(M - algebraMap ℂ_[p] (Matrix κ κ ℂ_[p]) c).det‖ = ∏ t, ‖τ t a - c‖ := by
    change ‖(M - Matrix.scalar κ c).det‖ = _
    rw [← neg_sub (Matrix.scalar κ c) M, Matrix.det_neg, norm_mul, ← ev]
    simp [norm_prod, norm_sub_rev c]
  rw [prod, Real.logb_prod _ _ fun t _ ↦ norm_ne_zero_iff.mpr (vals t).1, ← Finset.sum_neg_distrib]
  simp_rw [(vals _).2]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Equality on an element with full Frobenius orbit tests equality of
two residue embeddings. The equalizer is a subfield. Its cardinality
bounds the orbit of any of its elements. -/
theorem residue_hom_ext_of_orbit {F D : Type*} [Field F] [Fintype F] [Semiring D]
    [CharP F p] {r : ℕ+} (card : Fintype.card F = p ^ (r : ℕ)) (a : F)
    (sep : Function.Injective fun i : Fin r ↦ a ^ p ^ i.val)
    (f g : F →+* D) (ha : f a = g a) : f = g := by
  classical
  let S := f.eqLocusField g
  let x : S := ⟨a,ha⟩
  by_contra ne
  have small : Fintype.card S < Fintype.card F := by
    apply Fintype.card_lt_of_injective_not_surjective S.subtype Subtype.val_injective
    intro surj
    apply ne
    ext z
    obtain ⟨y,rfl⟩ := surj z
    exact y.property
  obtain ⟨d,_,size⟩ := FiniteField.card S p
  rw [size,card] at small
  have lt : (d : ℕ) < (r : ℕ) := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp small
  have hx := congrArg Subtype.val (FiniteField.pow_card x)
  have eq : a ^ p ^ (d : ℕ) = a := by simpa [size,x] using hx
  have idx : (⟨d,lt⟩ : Fin r) = 0 := sep (by simpa using eq)
  exact d.ne_zero (congrArg Fin.val idx)

end New.Raynaud
