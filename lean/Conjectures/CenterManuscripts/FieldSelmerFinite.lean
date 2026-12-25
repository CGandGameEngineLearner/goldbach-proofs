import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldKummerFibres

/-!
The problem comes from Taoyu Zhu, *Hilbert X in Two Variables*, Arithmetic
Inputs. Compare the finiteness theorem in Poonen, *Weak Mordell-Weil*, §9.
The approved FieldMordellWeil module supplies the multiplicative Selmer
theorem of Michael Stoll's EllipticCurves project. FieldKummerFibres supplies
the point-action API and, through FieldDivisionGeometry, the division
counts based on OpenAI's formal geometry. We use Mathlib's projective addition
and subtraction identity to control local coordinates directly.

We prove finiteness already for the cocycles, before dividing by coboundaries.
Over one fixed number field splitting the torsion and its characters, a
character of the restriction is a Kummer character.  The local condition
supplies a *unit* with the same character outside a fixed finite set.  We
construct it by translating the local point and taking polynomial moments.
This avoids any assumption of finiteness of the Tate-Shafarevich group.
-/

noncomputable section
open WeierstrassCurve

namespace IntegralOrbit

section Valuations

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ)

lemma strict_mul {a b c : F} (h : v a < v c) (k : v b ≤ v c) :
    v (a * b) < v (c ^ 2) := by
  rw [map_mul, map_pow, sq]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h k zero_le (zero_le.trans_lt h)

lemma left_scale {a b : F} {g : Γ} (h : v a ≤ 1) (k : v b < g) :
    v (a * b) < g := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le h).trans_lt k

lemma scale_pair {a b c d : F} (h : v a ≤ 1) (k : v b ≤ v d) (l : v c < v d) :
    v (a * b * c) < v (d ^ 2) := by
  rw [mul_assoc, mul_comm b]
  exact left_scale v h (strict_mul v l k)

variable {E : Affine F}

structure Good (E : Affine F) : Prop where
  h2 : v E.b₂ ≤ 1
  h4 : v E.b₄ ≤ 1
  h6 : v E.b₆ ≤ 1
  h8 : v E.b₈ ≤ 1
  hd : v E.Δ⁻¹ ≤ 1

def nearZero (P : E.Point) : Prop :=
  v (P.xRep 1) < v (P.xRep 0)

lemma near_pair {P Q : E.Point} (hp : nearZero v P) (hq : nearZero v Q) :
    v (P.sym2x Q 1) < v (P.sym2x Q 0) ∧ v (P.sym2x Q 2) < v (P.sym2x Q 0) := by
  unfold nearZero at *
  simp only [Affine.Point.sym2x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  have h := zero_le.trans_lt hp
  have k := zero_le.trans_lt hq
  exact ⟨v.map_add_lt (by simpa only [map_mul] using mul_lt_mul_of_pos_left hq h)
    (by simpa only [map_mul] using mul_lt_mul_of_pos_right hp k),
    by change v (P.xRep 1 * Q.xRep 1) < _
       simp only [map_mul]
       exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp hq.le zero_le k⟩

lemma near_right {P Q : E.Point}
    (hy : v (P.sym2x Q 1) < v (P.sym2x Q 0))
    (hz : v (P.sym2x Q 2) < v (P.sym2x Q 0)) : nearZero v Q := by
  by_contra hn
  have hq := le_of_not_gt hn
  change v (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) < v (P.xRep 0 * Q.xRep 0) at hy
  change v (P.xRep 1 * Q.xRep 1) < v (P.xRep 0 * Q.xRep 0) at hz
  have h₁ : v (P.xRep 0 * Q.xRep 0) ≤ v (P.xRep 0 * Q.xRep 1) := by
    simp only [map_mul]; gcongr
  have h₂ : v (P.xRep 1 * Q.xRep 0) ≤ v (P.xRep 1 * Q.xRep 1) := by
    simp only [map_mul]; gcongr
  rw [v.map_add_eq_of_lt_left (h₂.trans_lt (hz.trans_le h₁))] at hy
  exact hy.not_ge h₁

set_option maxHeartbeats 600000 in
open MvPolynomial in
lemma near_sub [DecidableEq F] (hg : Good v E) {P Q : E.Point}
    (hp : nearZero v P) (hq : nearZero v Q) : nearZero v (P - Q) := by
  classical
  obtain ⟨hy,hz⟩ := near_pair v hp hq
  let X := P.sym2x Q
  let f (i : Fin 3) := (E.addSubMap i).eval X
  obtain ⟨t, _, he⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 : v (f 0) = v (X 0 ^ 2) := by
    simp only [f, addSubMap, Matrix.cons_val_zero, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have h4 := scale_pair v hg.h4 le_rfl hz
    have h6 := scale_pair v hg.h6 hy.le hz
    have h8 := left_scale v hg.h8 (show v (X 2 ^ 2) < v (X 0 ^ 2) by
      simpa only [sq] using strict_mul v hz hz.le)
    have u := v.map_sub_eq_of_lt_left h4
    have w := v.map_sub_eq_of_lt_left (h6.trans_eq u.symm)
    exact (v.map_sub_eq_of_lt_left (h8.trans_eq (w.trans u).symm)).trans (w.trans u)
  have h1 : v (f 1) < v (f 0) := by
    rw [h0]
    simp only [f, addSubMap, Matrix.cons_val_one, Matrix.cons_val_zero,
      eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have htwo : v 2 ≤ 1 := by simpa using v.map_natCast_le_one 2
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_
    · rw [mul_comm (2 * _), ← mul_assoc, mul_comm _ 2]
      exact scale_pair v htwo le_rfl hy
    · exact scale_pair v hg.h2 le_rfl hz
    · exact scale_pair v hg.h4 hy.le hz
    · exact left_scale v hg.h6 (by simpa only [sq] using strict_mul v hz hz.le)
  have h2 : v (f 2) < v (f 0) := by
    rw [h0]
    change v (eval X (MvPolynomial.X 1 ^ 2 - C 4 * MvPolynomial.X 0 * MvPolynomial.X 2)) < _
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    refine v.map_sub_lt ?_ (scale_pair v (by simpa using v.map_natCast_le_one 4) le_rfl hz)
    simpa only [sq] using strict_mul v hy hy.le
  have hf (i : Fin 3) : v (f i) = v t * v ((P + Q).sym2x (P - Q) i) := by
    rw [← map_mul]
    exact congrArg v (congrFun he i).symm
  rw [hf, hf] at h1 h2
  exact near_right v (lt_of_mul_lt_mul_left' h1) (lt_of_mul_lt_mul_left' h2)

lemma bounded_x {P : E.Point} (h : ¬ nearZero v P) :
    P.xRep 1 = 1 ∧ v (P.xRep 0) ≤ 1 := by
  cases P <;> simp [nearZero, Affine.Point.xRep] at h ⊢
  exact h

lemma sym_bound {P Q : E.Point} (hp : ¬ nearZero v P) (hq : ¬ nearZero v Q)
    (i : Fin 3) : v (P.sym2x Q i) ≤ 1 := by
  obtain ⟨ap,bp⟩ := bounded_x v hp
  obtain ⟨aq,bq⟩ := bounded_x v hq
  fin_cases i
  · change v (P.xRep 0 * Q.xRep 0) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le bp).trans bq
  · change v (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) ≤ 1
    rw [ap, aq, mul_one, one_mul]
    exact v.map_add_le bp bq
  · change v (P.xRep 1 * Q.xRep 1) ≤ 1
    simp [ap, aq]

lemma regular_mul {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a*b) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans hb

variable [E.IsElliptic]

set_option maxHeartbeats 600000 in
open MvPolynomial in
lemma regular_coeff (hg : Good v E) {X : Fin 3 → F} (hx : ∀ j, v (X j) ≤ 1)
    (i : Fin 3) : v ((C (↑E.Δ'⁻¹ : F) * addSubMapCoeff E (2,i)).eval X) ≤ 1 := by
  rw [eval_mul, eval_C, Units.val_inv_eq_inv_val, coe_Δ']
  apply regular_mul v hg.hd
  have n4 : v 4 ≤ 1 := by simpa using v.map_natCast_le_one 4
  have n5 : v 5 ≤ 1 := by simpa using v.map_natCast_le_one 5
  have n6 : v 6 ≤ 1 := by simpa using v.map_natCast_le_one 6
  have n8 : v 8 ≤ 1 := by simpa using v.map_natCast_le_one 8
  have n12 : v 12 ≤ 1 := by simpa using v.map_natCast_le_one 12
  have n27 : v 27 ≤ 1 := by simpa using v.map_natCast_le_one 27
  have n28 : v 28 ≤ 1 := by simpa using v.map_natCast_le_one 28
  have n32 : v 32 ≤ 1 := by simpa using v.map_natCast_le_one 32
  fin_cases i <;> simp [addSubMapCoeff] <;>
    repeat' first
      | assumption
      | exact hx _
      | exact hg.h2
      | exact hg.h4
      | exact hg.h6
      | exact hg.h8
      | apply v.map_add_le
      | apply v.map_sub_le
      | apply regular_mul
      | rw [sq]
      | rw [v.map_neg]

open MvPolynomial in
lemma separate [DecidableEq F] (hg : Good v E) {P Q : E.Point}
    (hp : ¬ nearZero v P) (hq : ¬ nearZero v Q)
    (ha : ¬ nearZero v (P+Q)) (hs : ¬ nearZero v (P-Q)) :
    v (P.xRep 0 - Q.xRep 0) = 1 := by
  have ap := (bounded_x v hp).1
  have aq := (bounded_x v hq).1
  obtain ⟨t, _, he⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have tval : t = (P.xRep 0 - Q.xRep 0)^2 := by
    have u := congrFun he 2
    change t * ((P+Q).xRep 1 * (P-Q).xRep 1) =
      eval (P.sym2x Q) (X 1 ^ 2 - C 4 * X 0 * X 2) at u
    rw [(bounded_x v ha).1, (bounded_x v hs).1, one_mul, mul_one, eval_sub, eval_pow, eval_X,
      eval_mul, eval_X, eval_mul, eval_X, eval_C] at u
    rw [u]
    change (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0)^2 -
      4 * (P.xRep 0 * Q.xRep 0) * (P.xRep 1 * Q.xRep 1) = _
    rw [ap, aq]
    ring
  apply le_antisymm (v.map_sub_le (bounded_x v hp).2 (bounded_x v hq).2)
  by_contra! h
  have ht : v t < 1 := by
    rw [tval, map_pow]
    exact pow_lt_one₀ zero_le h (by decide)
  have H := addSubMapCoeff_condition E (P.sym2x Q) 2
  change _ = (P.xRep 1 * Q.xRep 1)^4 at H
  rw [ap, aq, mul_one, one_pow] at H
  apply (lt_irrefl (1 : Γ))
  conv_lhs => rw [← v.map_one, ← H]
  apply v.map_sum_lt one_ne_zero
  intro j _
  rw [← show t * (P+Q).sym2x (P-Q) j = _ from congrFun he j]
  rw [v.map_mul, v.map_mul]
  exact (mul_le_of_le_one_left zero_le (regular_coeff v hg (sym_bound v hp hq) j)).trans_lt
    ((mul_le_of_le_one_right zero_le (sym_bound v ha hs j)).trans_lt ht)

open Finset in
/-- A family with distinct reductions detects a unit moment for every system of unit weights. -/
lemma unit_moment {J : Type} [Fintype J] (i : J) (x c : J → F)
    (hc : ∀ j, v (c j) = 1) (hx : ∀ j, v (x j) ≤ 1)
    (hd : ∀ j, j ≠ i → v (x i - x j) = 1) :
    ∃ k : ℕ, v (∑ j, c j * x j ^ k) = 1 := by
  classical
  by_contra h
  have h₀ (k : ℕ) : v (∑ j, c j * x j ^ k) < 1 := by
    refine lt_of_le_of_ne (v.map_sum_le fun j _ => ?_) (fun H => h ⟨k,H⟩)
    rw [v.map_mul, map_pow, hc, one_mul]
    exact pow_le_one₀ zero_le (hx j)
  have hp (S : Finset J) (k : ℕ) :
      v (∑ j, c j * x j ^ k * ∏ u ∈ S, (x j - x u)) < 1 := by
    induction S using Finset.induction_on generalizing k with
    | empty => simpa using h₀ k
    | @insert a S ha ih =>
      convert v.map_sub_lt (ih (k+1)) (left_scale v (hx a) (ih k)) using 2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [prod_insert ha, pow_succ]
      ring
  have H := hp (univ.erase i) 0
  rw [Finset.sum_eq_single_of_mem i (mem_univ i)] at H
  · have u : v (∏ t ∈ univ.erase i, (x i - x t)) = 1 := by
      rw [map_prod]
      exact prod_eq_one (fun j hj => hd j (mem_erase.mp hj).1)
    simp [v.map_mul, hc, u] at H
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ j⟩) (sub_self _), mul_zero]

variable [DecidableEq F] {T : Type} [AddCommGroup T]

omit [E.IsElliptic] in
lemma not_near_doubles (hg : Good v E) (e : T →+ E.Point) (R : E.Point)
    (hR : ∀ t, ¬ nearZero v (R + R + e t)) (P : E.Point) :
    ∃ U : E.Point, (U = 0 ∨ U = R) ∧
      ∀ t, ¬ nearZero v (P + U + (P + U) + e t) := by
  by_cases h : ∀ t, ¬ nearZero v (P + P + e t)
  · exact ⟨0, .inl rfl, by simpa using h⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  refine ⟨R, .inr rfl, fun t ht => hR (t-s) ?_⟩
  convert near_sub v hg ht hs using 1
  rw [map_sub]
  abel

lemma table (hg : Good v E) (e : T →+ E.Point)
    (he : ∀ t, t ≠ 0 → ¬ nearZero v (e t)) (P : E.Point)
    (hp : ∀ t, ¬ nearZero v (P + P + e t)) :
    (∀ t, v ((P + e t).xRep 0) ≤ 1) ∧
      ∀ t, t ≠ 0 → v ((P + e 0).xRep 0 - (P + e t).xRep 0) = 1 := by
  have u (t : T) : ¬ nearZero v (P + e t) := by
    intro h
    have h' : nearZero v (-(P + e t)) := by simpa only [nearZero, Affine.Point.xRep_neg] using h
    apply hp (t+t)
    convert near_sub v hg h h' using 1
    rw [map_add]
    abel
  refine ⟨fun t => (bounded_x v (u t)).2, fun t ht => separate v hg (u 0) (u t) ?_ ?_⟩
  · convert hp t using 2
    rw [map_zero]
    abel
  · convert he (-t) (neg_ne_zero.mpr ht) using 2
    rw [map_zero, map_neg]
    abel

end Valuations

open scoped NNReal

section Descent

variable {L F : Type} [Field L] [Field F] [Algebra L F]

/-- An elementary Hilbert 90 on any algebraic extension.  A single element
whose stabilizer is in the kernel suffices, by interpolation on its orbit. -/
lemma eigen_lift [Algebra.IsAlgebraic L F] (c : Gal(F/L) → F)
    (hc : ∀ σ, c σ ≠ 0) (hm : ∀ σ τ, c (σ * τ) = c σ * σ (c τ))
    (a : F) (ha : ∀ σ : Gal(F/L), σ a = a → c σ = 1) :
    ∃ w : F, w ≠ 0 ∧ ∀ σ : Gal(F/L), c σ * σ w = w := by
  classical
  let O := MulAction.orbit Gal(F/L) a
  have fin : O.Finite := by
    apply ((minpoly L a).aroots F).toFinset.finite_toSet.subset
    rintro x ⟨σ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
    rw [← minpoly.algHom_eq σ.toAlgHom σ.injective a]
    exact minpoly.aeval _ _
  let : Fintype O := fin.fintype
  have he (x : O) : ∃ σ : Gal(F/L), σ a = x.val := x.2
  choose r hr using he
  have heq (x : O) (σ : Gal(F/L)) (h : σ a = x.val) : c (r x) = c σ := by
    have hj : (σ⁻¹ * r x) a = a := by
      change σ.symm (r x a) = _
      rw [hr, ← h, σ.symm_apply_apply]
    have := hm σ (σ⁻¹ * r x)
    rwa [ha _ hj, map_one, mul_one, mul_inv_cancel_left] at this
  let j : O := ⟨a, MulAction.mem_orbit_self _⟩
  obtain ⟨k,hk⟩ := unit_moment (1 : Valuation F ℝ≥0) j Subtype.val (fun x => c (r x))
    (fun x => Valuation.one_apply_eq_one_iff.mpr (hc _))
    (fun _ => Valuation.one_apply_le_one _)
    (fun x hx => Valuation.one_apply_eq_one_iff.mpr
      (sub_ne_zero.mpr fun e => hx (Subtype.ext e.symm)))
  refine ⟨_, Valuation.one_apply_eq_one_iff.mp hk, fun σ => ?_⟩
  let e : O ≃ O := MulAction.toPerm σ
  rw [map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (e.sum_comp (fun x : O => c (r x) * x.val ^ k))
  apply Finset.sum_congr rfl
  intro x _
  have hs : (σ * r x) a = (e x).val := congrArg σ (hr x)
  rw [heq (e x) _ hs, hm, map_mul, map_pow, ← mul_assoc]
  rfl

end Descent

section LocalOrbit

variable {K F F' Γ : Type} [Field K] [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    [Algebra K F] [Algebra K F'] {E : Affine K}

abbrev pm (E : Affine K) (ι : F →ₐ[K] F') := Affine.Point.map (W' := E) ι

lemma pm_rep (ι : F →ₐ[K] F') (P : (E.baseChange F).Point) (j : Fin 2) :
    (pm E ι P).xRep j = ι (P.xRep j) := by
  cases P <;> fin_cases j <;> simp [pm, ← Affine.Point.zero_def, Affine.Point.map_some, Affine.Point.xRep]

/-- The unit carries the inverse character of the translations. All variables
are algebraic. No local compactness or analytic parametrization is needed. -/
lemma local_unit [LinearOrderedCommGroupWithZero Γ] [(E.baseChange F).IsElliptic]
    (v : Valuation F Γ) (hg : Good v (E.baseChange F))
    {T : Type} [AddCommGroup T] [Fintype T] (e : T →+ (E.baseChange F).Point)
    (he : ∀ t, t ≠ 0 → ¬ nearZero v (e t))
    (R : (E.baseChange F).Point) (hR : ∀ t, ¬ nearZero v (R+R+e t))
    (c : T → F) (hc : ∀ t, v (c t) = 1) (hm : ∀ s t, c (s+t) = c s * c t)
    (P : (E.baseChange F).Point) :
    ∃ f : F, v f = 1 ∧ ∀ (τ : F →ₐ[K] F) (s : T), (∀ t, τ (c t) = c t) →
      (∀ t, pm E τ (e t) = e t) → pm E τ R = R → pm E τ P = P + e s →
        c s * τ f = f := by
  obtain ⟨U,hU,h⟩ := not_near_doubles v hg e R hR P
  obtain ⟨hu,hd⟩ := table v hg e he (P+U) h
  let x (t : T) := (P+U+e t).xRep 0
  obtain ⟨k,hk⟩ := unit_moment v 0 x c hc hu hd
  refine ⟨_, hk, fun τ s hτ hT h₁ h₂ => ?_⟩
  have h₃ : pm E τ U = U := by rcases hU with rfl|rfl; exact map_zero _; exact h₁
  rw [map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft s) (fun t => c t * x t ^ k))
  apply Finset.sum_congr rfl
  intro t _
  have ht : τ (x t) = x (s+t) := by
    unfold x
    rw [← pm_rep, map_add, map_add, hT, h₃, h₂, map_add]
    apply congrArg (fun V : (E.baseChange F).Point => V.xRep 0)
    abel
  change _ = c (s+t) * x (s+t) ^ k
  rw [map_mul, map_pow, hτ, ht, hm, mul_assoc]

end LocalOrbit

section Lift

variable {K A Γ : Type} [Field K] [Field A] [Algebra K A]
    [LinearOrderedCommGroupWithZero Γ]

lemma lifting (v : Valuation K Γ) (A : Type) [Field A] [Algebra K A] :
    ∃ V : ValuationSubring A,
      (∀ x, v x ≤ 1 → V.valuation (algebraMap K A x) ≤ 1) ∧
      (∀ x, V.valuation (algebraMap K A x) = 1 → v x = 1) := by
  let f : v.valuationSubring →+* A :=
    (algebraMap K A).comp v.valuationSubring.toSubring.subtype
  obtain ⟨V,h,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict V.toSubring h
  have small (x : K) (hx : v x ≤ 1) (he : V.valuation (algebraMap K A x) = 1) :
      v x = 1 := by
    let t : v.valuationSubring := ⟨x,hx⟩
    have ht : IsUnit t := IsUnit.of_map g t ((V.valuation_eq_one_iff (g t)).mpr he)
    exact (Valuation.valuationSubring.integers v).one_of_isUnit ht
  refine ⟨V, fun x hx => (V.valuation_le_one_iff _).mpr (h ⟨x,hx⟩), fun x he => ?_⟩
  rcases v.valuationSubring.mem_or_inv_mem x with h₁|h₂
  · exact small x h₁ he
  have hi := small x⁻¹ h₂ (by rw [map_inv₀, map_inv₀, he, inv_one])
  simpa only [map_inv₀, inv_eq_one] using hi

lemma fixed_scalar [IsGalois K A] {x : A} (h : ∀ σ : Gal(A/K), σ x = x) :
    ∃ b : K, algebraMap K A b = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

lemma valuation_descent [IsGalois K A] {v : Valuation K Γ} {u : ValuationSubring A}
    (hu : ∀ x, u.valuation (algebraMap K A x) = 1 → v x = 1)
    (a : K) (m : ℕ) (w f : A) (hw : w ≠ 0)
    (he : w ^ m = algebraMap K A a) (hf : u.valuation f = 1)
    (hx : ∀ σ : Gal(A/K), σ (w / f) = w / f) :
    ∃ b : K, b ≠ 0 ∧ v a = v b ^ m := by
  have h0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨b,hb⟩ := fixed_scalar hx
  have hb0 : b ≠ 0 := fun h => div_ne_zero hw h0 (hb.symm.trans (by rw [h, map_zero]))
  have t : v (a / b^m) = 1 := by
    apply hu
    rw [map_div₀, map_pow, hb, ← he, div_pow, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _
      (pow_ne_zero _ hw), map_pow, hf, one_pow]
  rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (v.ne_zero_iff.mpr hb0))] at t
  exact ⟨b,hb0,t⟩

end Lift

open NumberField IsDedekindDomain
open scoped WithZero

abbrev Place (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section Primes

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma place_power (p : Place L) (a : Lˣ) (m : ℕ)
    (h : ∃ b : p.adicCompletion L, b ≠ 0 ∧
      Valued.v (algebraMap L (p.adicCompletion L) a.val) = Valued.v b ^ m) :
    p.valuationOfNeZeroMod m (QuotientGroup.mk a) = 1 := by
  rw [p.valuationOfNeZeroMod_mk_eq_one_iff]
  obtain ⟨b,hb,h⟩ := h
  let t := WithZero.unzero (Valued.v.ne_zero_iff.mpr hb)
  have hu : p.valuationOfNeZero a = t ^ m := by
    rw [p.valuationOfNeZero_eq_iff, WithZero.coe_pow, WithZero.coe_unzero, ← h]
    exact (HeightOneSpectrum.adicCompletion.valued_coe L p a.val).symm
  rw [hu, toAdd_pow, nsmul_eq_mul]
  exact dvd_mul_right _ _

open HeightOneSpectrum UniformSpace in
lemma over_place [Algebra K L] (p : Place L) :
    ∃ q : Place K, Nonempty (q.adicCompletion K →ₐ[K] p.adicCompletion L) := by
  let q := p.under (𝓞 K)
  have hl : p.asIdeal.LiesOver q.asIdeal := by
    dsimp [q, under]
    infer_instance
  let f := algebraMap (WithVal (q.valuation K)) (WithVal (p.valuation L))
  have hc : Continuous f := (uniformContinuous_algebraMap_liesOver K L q p).continuous
  let h := (adicCompletion.equiv L p).symm.toRingHom.comp
    ((Completion.mapRingHom f hc).comp (adicCompletion.equiv K q).toRingHom)
  refine ⟨q, ⟨⟨h, ?_⟩⟩⟩
  intro x
  apply (adicCompletion.equiv L p).injective
  change Completion.mapRingHom f hc (↑(WithVal.toVal (q.valuation K) x)) = _
  rw [Completion.mapRingHom_coe]
  rfl

end Primes

section Transport

variable {K F A : Type} [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra K A]

lemma pull_aut [Normal K F] (i : F →ₐ[K] A) (τ : Gal(A/K)) :
    ∃ σ : Gal(F/K), ∀ x, τ (i x) = i (σ x) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K F A := .of_algebraMap_eq fun x => (i.commutes x).symm
  exact ⟨τ.restrictNormal F, fun x => (τ.restrictNormal_commutes F x).symm⟩

lemma factor [Algebra.IsAlgebraic K F] {B : Type} [Field B] [Algebra K B]
    [IsAlgClosed B] (i : F →ₐ[K] A) (j : B →ₐ[K] A) :
    ∃ f : F →ₐ[K] B, j.comp f = i := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower K B A := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨f,rfl⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := K)
    (K := F) A B fun _ => IsAlgClosed.splits _).surjective i
  exact ⟨f, by ext x; exact (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply
    (F := K) A B (fun _ => IsAlgClosed.splits _) f x).symm⟩

lemma pm_res {V : Type} [Field V] [Algebra K V] [Algebra V F] [IsScalarTower K V F]
    [DecidableEq F] (E : Affine K) (τ : Gal(F/V)) (P : (E.baseChange F).Point) :
    Affine.Point.map (W' := E) τ.toAlgHom P = pm E (τ.restrictScalars K).toAlgHom P := by
  cases P <;> rfl

open ArithmeticFibre

/-- Local solubility is preserved by every extension of the local field. -/
lemma soluble_extend (E : WeierstrassCurve K) (z : G K → B E)
    {V W : Type} [Field V] [Field W] [Algebra K V] [Algebra K W]
    (i : V →ₐ[K] W) (h : soluble E z V) : soluble E z W := by
  classical
  intro ι
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K V W := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower K V (AlgebraicClosure W) := .to₁₂₄ K V W (AlgebraicClosure W)
  let j : AlgebraicClosure V →ₐ[V] AlgebraicClosure W := IsAlgClosed.lift
  let f := j.restrictScalars K
  obtain ⟨ι₀,rfl⟩ := factor ι f
  obtain ⟨P,hP⟩ := h ι₀
  refine ⟨pm E.toAffine f P, fun τ σ H => ?_⟩
  obtain ⟨ρ,hρ⟩ := pull_aut j (τ.restrictScalars V)
  have h₀ (x : L K) : ρ (ι₀ x) = ι₀ (σ x) :=
    j.injective ((hρ (ι₀ x)).symm.trans (H x))
  have ht : (τ.restrictScalars K).toAlgHom.comp f =
      f.comp (ρ.restrictScalars K).toAlgHom := by ext x; exact hρ x
  rw [← Affine.Point.map_map, hP ρ σ h₀, map_sub, pm_res _ ρ, pm_res _ τ]
  unfold pm
  rw [Affine.Point.map_map, Affine.Point.map_map, ht]

end Transport

open ArithmeticFibre Filter

section GoodPlaces

variable {M K : Type} [Field M] [NumberField M] [Field K]

lemma integral_cofinite (x : M) :
    ∀ᶠ p : Place M in cofinite, p.valuation M x ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  have u : ∀ᶠ p : Place M in cofinite, p.valuation M x = 1 :=
    eventually_cofinite.mpr (HeightOneSpectrum.finite_setOf_valuation_ne_one h)
  exact u.mono (fun _ he => he.le)

lemma good_places (W : Affine M) :
    ∀ᶠ p : Place M in cofinite, Good (p.valuation M) W := by
  filter_upwards [integral_cofinite W.b₂, integral_cofinite W.b₄, integral_cofinite W.b₆,
    integral_cofinite W.b₈, integral_cofinite W.Δ⁻¹] with p a b c d e
  exact ⟨a,b,c,d,e⟩

variable {A Γ : Type} [Field A] [Algebra K A] [Algebra K M] [Algebra M A]
    [IsScalarTower K M A] [LinearOrderedCommGroupWithZero Γ]

lemma good_transfer (E : Affine K) (p : Place M) (v : Valuation A Γ)
    (hp : Good (p.valuation M) (E.baseChange M))
    (hv : ∀ x, p.valuation M x ≤ 1 → v (algebraMap M A x) ≤ 1) :
    Good v (E.baseChange A) := by
  obtain ⟨a,b,c,d,e⟩ := hp
  constructor
  all_goals
    simp only [Affine.baseChange, baseChange, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈,
      WeierstrassCurve.map_Δ, IsScalarTower.algebraMap_apply K M A, ← map_inv₀] at *
    apply hv
    assumption

end GoodPlaces

open scoped Classical

section Split

variable {K : Type} [Field K] {E : WeierstrassCurve K}
    (M : IntermediateField K (L K))

lemma closure : IsAlgClosure M (L K) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) M⟩

def Fix (P : B E) := ∀ σ : Gal(L K/M), act E (σ.restrictScalars K) P = P

def IntegralAt [NumberField M] (p : Place M) (P : B E) : Prop :=
  P ≠ 0 ∧ ∃ x : M, algebraMap M (L K) x = P.xRep 0 ∧ p.valuation M x ≤ 1

lemma integral_at_cofinite [NumberField M] (P : B E) (hP : P ≠ 0) (hf : Fix M P) :
    ∀ᶠ p : Place M in cofinite, IntegralAt M p P := by
  have : IsAlgClosure M (L K) := closure M
  have hx (σ : Gal(L K/M)) : σ (P.xRep 0) = P.xRep 0 := by
    change σ.restrictScalars K (P.xRep 0) = _
    exact (pm_rep (E := E.toAffine) (σ.restrictScalars K).toAlgHom P 0).symm.trans
      (congrArg (fun Q : B E => Q.xRep 0) (hf σ))
  obtain ⟨x,hx'⟩ := fixed_scalar hx
  filter_upwards [integral_cofinite x] with p hp
  exact ⟨hP,x,hx',hp⟩

lemma integral_transfer [NumberField M] {A Γ : Type} [Field A] [Algebra M A] [Algebra K A]
    [IsScalarTower K M A] [DecidableEq A] [LinearOrderedCommGroupWithZero Γ]
    (p : Place M) (v : Valuation A Γ)
    (hv : ∀ x, p.valuation M x ≤ 1 → v (algebraMap M A x) ≤ 1)
    (ι : L K →ₐ[M] A) (P : B E) (h : IntegralAt M p P) :
    ¬ nearZero v (pm E.toAffine (ι.restrictScalars K) P) := by
  obtain ⟨hP,x,hx,hv'⟩ := h
  have hy : P.xRep 1 = 1 := by
    cases P
    · exact (hP rfl).elim
    · rfl
  unfold nearZero
  rw [pm_rep, pm_rep, hy, map_one, map_one, ← hx]
  change ¬ 1 < v (ι _)
  rw [ι.commutes]
  exact not_lt.mpr (hv _ hv')

end Split

section Specialize

variable {K : Type} [Field K] {E : WeierstrassCurve K}
    {M : IntermediateField K (L K)} [NumberField M]
    {T : Type} [AddCommGroup T]

structure Regular (p : Place M) (e : T →+ B E) (R : B E) : Prop where
  curve : Good (p.valuation M) (E.toAffine.baseChange M)
  tors : ∀ t, t ≠ 0 → IntegralAt M p (e t)
  aux : ∀ t, IntegralAt M p (R+R+e t)

lemma regular_cofinite [Finite T] {e : T →+ B E} (he : Function.Injective e)
    (he' : ∀ t, Fix M (e t)) (R : B E) (hR : Fix M R)
    (hoff : ∀ t, R+R+e t ≠ 0) :
    ∀ᶠ p : Place M in cofinite, Regular p e R := by
  have u : ∀ᶠ p : Place M in cofinite, ∀ t, t ≠ 0 → IntegralAt M p (e t) := by
    rw [eventually_all]
    intro t
    by_cases ht : t = 0
    · exact Eventually.of_forall fun _ h => (h ht).elim
    filter_upwards [integral_at_cofinite M (e t)
      (fun h => ht (he (h.trans (map_zero e).symm))) (he' t)] with _ hp
    exact fun _ => hp
  have w : ∀ᶠ p : Place M in cofinite, ∀ t, IntegralAt M p (R+R+e t) := by
    rw [eventually_all]
    intro t
    refine integral_at_cofinite M _ (hoff t) (fun σ => ?_)
    rw [map_add, map_add, hR σ, he' t σ]
  filter_upwards [good_places (E.toAffine.baseChange M), u, w] with p a b c
  exact ⟨a,b,c⟩

omit [NumberField M] in
lemma fix_commute {A : Type} [Field A] [Algebra K A] [Algebra M A] [IsScalarTower K M A]
    [DecidableEq A] (ι : L K →ₐ[M] A) (τ : Gal(A/K)) (σ : Gal(L K/M))
    (hσ : ∀ x, τ (ι x) = ι (σ x)) (R : B E) (hR : Fix M R) :
    pm E.toAffine τ.toAlgHom (pm E.toAffine (ι.restrictScalars K) R) =
      pm E.toAffine (ι.restrictScalars K) R := by
  have h : τ.toAlgHom.comp (ι.restrictScalars K) =
      (ι.restrictScalars K).comp (σ.restrictScalars K).toAlgHom := by ext x; exact hσ x
  unfold pm
  rw [Affine.Point.map_map, h, ← Affine.Point.map_map, show Affine.Point.map
    (W' := E.toAffine) (σ.restrictScalars K).toAlgHom R = R from hR σ]

abbrev Dual (T F : Type) [AddCommGroup T] [Field F] := Multiplicative T →* Fˣ

def valc (χ : Dual T (L K)) (s : T) : L K := ↑(χ (Multiplicative.ofAdd s))

lemma character_pow {t : T} {m : ℕ} (χ : Dual T (L K)) (h : m • t = 0) :
    valc χ t ^ m = 1 := by
  unfold valc
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, h, ofAdd_zero, map_one,
    Units.val_one]

lemma closed_lift {M A F : Type} [Field M] [Field F] [Field A] [Algebra M F]
    [Algebra M A] [IsAlgClosure M F] [IsAlgClosed A] : Nonempty (F →ₐ[M] A) :=
  ⟨IsAlgClosed.lift⟩

set_option maxHeartbeats 650000 in
lemma local_power [E.IsElliptic] [Fintype T] {e : T →+ B E} (he : ∀ t, Fix M (e t))
    (R : B E) (hR : Fix M R) (χ : Dual T (L K))
    (hχ : ∀ (σ : Gal(L K/M)) t, σ (valc χ t) = valc χ t)
    (p : Place M) (hp : Regular p e R)
    {m : ℕ} (hm : m ≠ 0) (hT : ∀ t : T, m • t = 0)
    {V Γ : Type} [Field V] [CharZero V] [Algebra M V] [Algebra K V] [IsScalarTower K M V]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation V Γ)
    (hv : ∀ x : M, p.valuation M x ≤ 1 → v (algebraMap M V x) ≤ 1)
    (z : G K → T) (hz : soluble E (fun σ => e (z σ)) V)
    (w : L K) (hw : w ≠ 0)
    (heig : ∀ σ : Gal(L K/M), valc χ (z (σ.restrictScalars K)) * σ w = w)
    (a : Mˣ) (ha : w ^ m = algebraMap M (L K) a.val) :
    ∃ b : V, b ≠ 0 ∧ v (algebraMap M V a.val) = v b ^ m := by
  let A := AlgebraicClosure V
  have : IsAlgClosure M (L K) := closure M
  have : IsScalarTower K M A := .to₁₂₄ K M V A
  have : (E.toAffine.baseChange A).IsElliptic :=
    ⟨by simpa only [Affine.baseChange, baseChange, WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K A)⟩
  obtain ⟨ι⟩ := closed_lift (M := M) (A := A) (F := L K)
  let i := ι.restrictScalars K
  let j := pm E.toAffine i
  obtain ⟨u,hu,hu'⟩ := lifting v A
  have small (x : M) (hx : p.valuation M x ≤ 1) : u.valuation (algebraMap M A x) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply M V A]
    exact hu _ (hv x hx)
  have hg := good_transfer E.toAffine p u.valuation hp.curve small
  have nb := integral_transfer (E := E) M p u.valuation small ι
  have tr (t : T) (ht : t ≠ 0) : ¬ nearZero u.valuation (j (e t)) :=
    nb _ (hp.tors t ht)
  have ar (t : T) : ¬ nearZero u.valuation (j R + j R + j (e t)) := by
    rw [← map_add, ← map_add]
    exact nb _ (hp.aux t)
  let c t := ι (valc χ t)
  have hc (t : T) : u.valuation (c t) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hm).mp
    unfold c
    rw [← map_pow, ← map_pow, character_pow χ (hT t), map_one, map_one]
  have hm' (s t : T) : c (s+t) = c s * c t := by
    unfold c valc
    rw [ofAdd_add, map_mul, Units.val_mul, map_mul]
  obtain ⟨P,hP⟩ := hz i
  obtain ⟨f,hf,huf⟩ := local_unit (E := E.toAffine) u.valuation hg (j.comp e) tr
    (j R) ar c hc hm' P
  refine valuation_descent hu' _ m (ι w) f ((map_ne_zero ι).mpr hw) ?_ hf ?_
  · rw [← map_pow, ha, ι.commutes, ← IsScalarTower.algebraMap_apply M V A]
  intro τ
  obtain ⟨σ,hσ⟩ := pull_aut ι (τ.restrictScalars M)
  let s := z (σ.restrictScalars K)
  have H := fix_commute (E := E) ι (τ.restrictScalars K) σ hσ
  have hp' : pm E.toAffine (τ.restrictScalars K).toAlgHom P = P + (j.comp e) s := by
    have b := hP τ (σ.restrictScalars K) hσ
    rw [pm_res] at b
    exact sub_eq_iff_eq_add.mp b.symm |>.trans (add_comm _ _)
  have tf : c s * τ f = f :=
    huf (τ.restrictScalars K).toAlgHom s
      (fun t => (hσ _).trans (congrArg ι (hχ σ t))) (fun t => H _ (he t)) (H R hR) hp'
  have tw : c s * τ (ι w) = ι w := by
    change ι _ * τ.restrictScalars M (ι w) = _
    rw [hσ, ← map_mul]
    exact congrArg ι (heig σ)
  have cn : c s ≠ 0 := fun h => one_ne_zero ((hc s).symm.trans (by rw [h,map_zero]))
  rw [map_div₀, ← mul_div_mul_left _ _ cn, tf, tw]

set_option maxHeartbeats 600000 in
lemma local_mem [NumberField K] [E.IsElliptic] [Fintype T]
    {e : T →+ B E} (he : ∀ t, Fix M (e t))
    (R : B E) (hR : Fix M R) (χ : Dual T (L K))
    (hχ : ∀ (σ : Gal(L K/M)) t, σ (valc χ t) = valc χ t)
    (p : Place M) (hp : Regular p e R)
    {m : ℕ} (hm : m ≠ 0) (hT : ∀ t : T, m • t = 0)
    (z : G K → T) (hz : ∀ q : Place K, soluble E (fun σ => e (z σ)) (q.adicCompletion K))
    (w : L K) (hw : w ≠ 0)
    (heig : ∀ σ : Gal(L K/M), valc χ (z (σ.restrictScalars K)) * σ w = w)
    (a : Mˣ) (ha : w ^ m = algebraMap M (L K) a.val) :
    p.valuationOfNeZeroMod m (QuotientGroup.mk a) = 1 := by
  obtain ⟨q, ⟨i⟩⟩ := over_place (K := K) p
  have h := soluble_extend E _ i (hz q)
  let V := p.adicCompletion M
  have : CharZero V := ⟨fun x y h => Nat.cast_injective (R := M)
    ((algebraMap M V).injective (by simpa only [map_natCast] using h))⟩
  exact place_power p a m
    (local_power he R hR χ hχ p hp hm hT (Valued.v (R := V))
      (fun x hx => (HeightOneSpectrum.adicCompletion.valued_coe M p x).trans_le hx)
      z h w hw heig a ha)

end Specialize

section Character

variable {D F : Type} [Field D] [Field F] [Algebra D F]

lemma same_eigen {m : ℕ} (fixed : ∀ (σ : Gal(F/D)) x, x ^ m = 1 → σ x = x)
    {a b : Dˣ} (he : (QuotientGroup.mk a : Units.modPow D m) = QuotientGroup.mk b)
    {w u : F} (hw : w ≠ 0) (hu : u ≠ 0)
    (ha : w ^ m = algebraMap D F a.val) (hb : u ^ m = algebraMap D F b.val)
    (σ : Gal(F/D)) (c d : F) (hc : c * σ w = w) (hd : d * σ u = u) :
    c = d := by
  obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp he)
  rw [powMonoidHom_apply] at hx
  let r := algebraMap D F x.val
  have hr : r ^ m = (w ^ m)⁻¹ * u ^ m := by
    rw [ha,hb,← map_inv₀,← map_mul]
    unfold r
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_mul, Units.val_inv_eq_inv_val]
  have hr0 : r ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  have t : (w / u * r)^m = 1 := by
    rw [mul_pow, div_pow, hr]
    field_simp
  have hσ := fixed σ _ t
  rw [map_mul, map_div₀, show σ r = r from σ.commutes x.val] at hσ
  have eq := (div_eq_div_iff ((map_ne_zero σ).mpr hu) hu).mp
    (mul_right_cancel₀ hr0 hσ)
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hw)
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hu)
  rw [hc, mul_right_comm d, hd]
  rw [← eq, mul_comm]

end Character

section Kernels

open Topology

variable {K : Type} [Field K] {E : WeierstrassCurve K} {m : ℕ}
    {T : Type} [AddCommGroup T]

lemma fixed_near (P : B E) : ∀ᶠ σ : G K in 𝓝 1, act E σ P = P := by
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (locally E P) 1
  have u : act E 1 P = P := by
    cases P
    · rfl
    · rfl
  filter_upwards [h] with σ hσ
  change act E σ P - P = act E 1 P - P at hσ
  exact (sub_left_inj.mp hσ).trans u

lemma split_field [Finite T] (e : T →+ B E) (R : B E) (hm : m ≠ 0) :
    ∃ M : IntermediateField K (L K), FiniteDimensional K M ∧ (∀ t, Fix M (e t)) ∧ Fix M R ∧
      ∀ (σ : Gal(L K/M)) x, x ^ m = 1 → σ x = x := by
  let μ := (Polynomial.nthRoots m (1 : L K)).toFinset
  have he : ∀ᶠ σ : G K in 𝓝 1, ∀ t, act E σ (e t) = e t :=
    eventually_all.mpr fun _ => fixed_near _
  have hu : ∀ᶠ σ : G K in 𝓝 1, ∀ x : μ, σ x = x :=
    eventually_all.mpr fun x => constant_coord (K := K) x.val 1
  obtain ⟨M,hM,h⟩ := (krullTopology_mem_nhds_one_iff K (L K) _).mp
    (he.and ((fixed_near R).and hu))
  have hfix (σ : Gal(L K/M)) : σ.restrictScalars K ∈ M.fixingSubgroup := by
    apply (M.mem_fixingSubgroup_iff _).mpr
    exact fun x hx => σ.commutes (⟨x,hx⟩ : M)
  refine ⟨M,hM,fun t σ => (h (hfix σ)).1 t, fun σ => (h (hfix σ)).2.1, ?_⟩
  intro σ x hx
  exact (h (hfix σ)).2.2 ⟨x,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hm)).mpr hx)⟩

/-- Only the finite-place portion of local solubility is needed here. -/
structure Admissible [NumberField K] (e : T →+ B E) (z : G K → T) : Prop where
  cont : IsLocallyConstant (fun σ => e (z σ))
  law : ∀ σ τ, e (z (σ * τ)) = e (z σ) + act E σ (e (z τ))
  sol : ∀ q : Place K, soluble E (fun σ => e (z σ)) (q.adicCompletion K)

variable [NumberField K] {e : T →+ B E} {z : G K → T}

lemma stabilizer_element (he : Function.Injective e) (hz : Admissible e z) :
    ∃ a : L K, ∀ σ : G K, σ a = a → z σ = 0 := by
  have h1 : e (z 1) = 0 := by
    have hh := hz.law 1 1
    rw [one_mul, show act E 1 (e (z 1)) = e (z 1) by cases e (z 1) <;> rfl] at hh
    exact (left_eq_add.mp hh)
  obtain ⟨M,_,h⟩ := (krullTopology_mem_nhds_one_iff K (L K) _).mp
    ((IsLocallyConstant.iff_eventually_eq _).mp hz.cont 1)
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K M
  have H : Algebra.adjoin K ({x} : Set M) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, hx, IntermediateField.top_toSubalgebra]
  refine ⟨x,fun σ hs => he ?_⟩
  have hh : σ.toAlgHom.comp M.val = M.val := by
    apply AlgHom.ext_of_adjoin_eq_top H
    rintro y (rfl : y = x)
    exact hs
  have hi : σ ∈ M.fixingSubgroup :=
    (M.mem_fixingSubgroup_iff σ).mpr fun y hy => DFunLike.congr_fun hh ⟨y,hy⟩
  rw [map_zero, ← h1]
  exact h hi

end Kernels

section Parameters

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
    {T : Type} [AddCommGroup T] {M : IntermediateField K (L K)}
    {e : T →+ B E} {R : B E} {m : ℕ}

set_option maxHeartbeats 600000 in
/-- A single finite extension works for every local condition and every cocycle. -/
lemma parameter [NumberField M] [E.IsElliptic] [Fintype T] (hm : m ≠ 0)
    (hT : ∀ t : T, m • t = 0) (hi : Function.Injective e) (he : ∀ t, Fix M (e t))
    (hR : Fix M R) (fixed : ∀ (σ : Gal(L K/M)) x, x ^ m = 1 → σ x = x)
    (χ : Dual T (L K)) (z : G K → T) (hz : Admissible e z) :
    ∃ a : Mˣ, (QuotientGroup.mk a : Units.modPow M m) ∈
        selmerGroup (K := M) (n := m) (S := {p : Place M | ¬ Regular p e R}) ∧
      ∃ w : L K, w ≠ 0 ∧ w ^ m = algebraMap M (L K) a.val ∧
        ∀ σ : Gal(L K/M), valc χ (z (σ.restrictScalars K)) * σ w = w := by
  have : IsAlgClosure M (L K) := closure M
  let c (σ : Gal(L K/M)) := valc χ (z (σ.restrictScalars K))
  have hχ (σ : Gal(L K/M)) (t : T) : σ (valc χ t) = valc χ t :=
    fixed σ _ (character_pow χ (hT _))
  have hc (σ) : c σ ≠ 0 := Units.ne_zero _
  have hl (σ τ : Gal(L K/M)) : c (σ*τ) = c σ * σ (c τ) := by
    have add : z ((σ * τ).restrictScalars K) = z (σ.restrictScalars K) +
        z (τ.restrictScalars K) := by
      apply hi
      change e (z (σ.restrictScalars K * τ.restrictScalars K)) = _
      rw [hz.law, he _ σ, map_add]
    unfold c
    rw [add, hχ]
    unfold valc
    rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨x,hx⟩ := stabilizer_element hi hz
  obtain ⟨w,hw,hw'⟩ := eigen_lift c hc hl x (fun σ hs => by
    unfold c valc
    rw [hx _ hs, ofAdd_zero, map_one, Units.val_one])
  have hpow (σ : Gal(L K/M)) : σ (w^m) = w^m := by
    have h := congrArg (fun r => r^m) (hw' σ)
    rw [map_pow]
    rw [mul_pow, show c σ ^ m = 1 from character_pow _ (hT _), one_mul] at h
    exact h
  obtain ⟨a,ha⟩ := fixed_scalar hpow
  have ha' : a ≠ 0 := fun h => pow_ne_zero m hw (ha.symm.trans (by rw [h, map_zero]))
  let b := Units.mk0 a ha'
  refine ⟨b, ?_, w, hw, ha.symm, hw'⟩
  intro p hp
  exact local_mem he R hR χ hχ p (not_not.mp hp) hm hT z hz.sol w hw hw' b ha.symm

/-- Values on one representative per embedding, together with the restriction
to the absolute group over the intermediate field, determine a cocycle. -/
lemma distinguish (M : IntermediateField K (L K)) [FiniteDimensional K M]
    (hi : Function.Injective e) :
    ∃ f : (M →ₐ[K] L K) → G K, ∀ x y : G K → T,
      Admissible e x → Admissible e y → (∀ t, x (f t) = y (f t)) →
      (∀ σ : Gal(L K/M), x (σ.restrictScalars K) = y (σ.restrictScalars K)) → x = y := by
  let r : G K → M →ₐ[K] L K := fun σ => σ.toAlgHom.comp M.val
  have pick (t : M →ₐ[K] L K) : ∃ σ, t ∈ Set.range r → r σ = t := by
    by_cases h : t ∈ Set.range r
    · obtain ⟨σ,rfl⟩ := h
      exact ⟨σ,fun _ => rfl⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose f hf using pick
  refine ⟨f,fun x y hx hy h₁ h₂ => ?_⟩
  funext σ
  let τ := f (r σ)
  have ht : r τ = r σ := hf _ ⟨σ,rfl⟩
  have hu : τ⁻¹ * σ ∈ M.fixingSubgroup := by
    rw [M.mem_fixingSubgroup_iff]
    intro x hx
    change τ.symm (σ x) = _
    exact τ.symm_apply_eq.mpr (DFunLike.congr_fun ht ⟨x,hx⟩).symm
  have key : x (τ⁻¹ * σ) = y (τ⁻¹ * σ) := h₂ (M.fixingSubgroupEquiv ⟨_,hu⟩)
  apply hi
  conv_lhs => rw [← mul_inv_cancel_left τ σ, hx.law, key, h₁]
  conv_rhs => rw [← mul_inv_cancel_left τ σ, hy.law]

set_option maxHeartbeats 650000 in
/-- Finiteness prior to taking any cohomology quotient. -/
theorem finite_maps [E.IsElliptic] [Finite T] (hm : m ≠ 0)
    (hT : ∀ t : T, m • t = 0) (hi : Function.Injective e)
    (hoff : ∀ t, R+R+e t ≠ 0) :
    Finite {z : G K → T // Admissible e z} := by
  obtain ⟨M,hM,he,hR,fixed⟩ := split_field e R hm
  have : NumberField M := NumberField.of_module_finite K M
  let S := {p : Place M | ¬ Regular p e R}
  have hS : S.Finite := eventually_cofinite.mp (regular_cofinite hi he R hR hoff)
  let D := selmerGroup (K := M) (n := m) (S := S)
  have : NeZero m := ⟨hm⟩
  have : Finite D := finite_selmerGroup_of_numberField M S m hS
  let : Fintype T := Fintype.ofFinite _
  have : Finite (Dual T (L K)) := Finite.of_equiv (Multiplicative T)
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative T) (L K)).some.symm.toEquiv
  obtain ⟨f,hf⟩ := distinguish M hi
  let Z := {z : G K → T // Admissible e z}
  choose a ha w hw hp eig using
    fun (z : Z) (χ : Dual T (L K)) => parameter hm hT hi he hR fixed χ z.val z.property
  let code (z : Z) : ((M →ₐ[K] L K) → T) × (Dual T (L K) → D) :=
    (fun t => z.val (f t), fun χ => ⟨QuotientGroup.mk (a z χ),ha z χ⟩)
  refine Finite.of_injective code ?_
  intro x y H
  apply Subtype.ext
  refine hf _ _ x.property y.property (fun t => congrFun (congrArg Prod.fst H) t)
    (fun σ => ?_)
  apply Multiplicative.ofAdd.injective
  apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative T) (M := L K)).mp
  intro χ
  have eq : (QuotientGroup.mk (a x χ) : Units.modPow M m) = QuotientGroup.mk (a y χ) :=
    congrArg Subtype.val (congrFun (congrArg Prod.snd H) χ)
  exact Units.ext (same_eigen fixed eq (hw x χ) (hw y χ) (hp x χ) (hp y χ) σ
    _ _ (eig x χ σ) (eig y χ σ))

end Parameters

section Torsion

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- An auxiliary shift avoiding every double that would collapse the chosen
x-coordinates. No extra rational point over the ground field is required. -/
lemma auxiliary (m : ℕ) (hm : 2 ≤ m) : ∃ R : B E, (m*2) • R ≠ 0 := by
  by_contra! h
  obtain ⟨u,hu⟩ := Conjectures.CenterManuscripts.FieldDivisionGeometry K E (m*2) (by omega) 0
  obtain ⟨_,hv⟩ := Conjectures.CenterManuscripts.FieldDivisionGeometry K E (m*2+1) (by omega) 0
  let f : {r : B E // (m*2+1) • r = 0} → {r : B E // (m*2) • r = 0} :=
    fun x => ⟨x.val, h _⟩
  have hc := Nat.card_le_card_of_injective f (fun _ _ he =>
    Subtype.ext (congrArg (fun y : {r : B E // (m*2) • r = 0} => y.val) he))
  rw [hu,hv] at hc
  nlinarith

end Torsion

end IntegralOrbit

open IntegralOrbit

theorem Conjectures.CenterManuscripts.FieldSelmerFinite : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ∀ m : ℕ, 2 ≤ m → let L := AlgebraicClosure K; let G := L ≃ₐ[K] L; let B := (E.toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V : Type) [Field V] [Algebra K V] => ∀ ι : L →ₐ[K] AlgebraicClosure V, ∃ P : (E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace K, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), lc z (v.adicCompletion K); let C := {z : G → B // Z z ∧ ∀ σ, m • z σ = 0}; let S := Quot (fun z w : C => ∃ T : B, m • T = 0 ∧ ∀ σ, z.val σ - w.val σ = act σ T - T); Finite S) := by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S
  let T := (m • AddMonoidHom.id B).ker
  have ht (x : B) : x ∈ T ↔ m • x = 0 := Iff.rfl
  have hT (x : T) : m • x = 0 := Subtype.ext ((ht x.val).mp x.property)
  have : Finite T := (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  obtain ⟨R,hR⟩ := auxiliary E m hm
  have off (x : T) : R+R+T.subtype x ≠ 0 := by
    intro he
    apply hR
    rw [mul_smul, two_smul]
    have hh := congrArg (fun P : B => m • P) he
    change m • (R + R + T.subtype x) = m • (0 : B) at hh
    rw [nsmul_add, ← map_nsmul, hT, map_zero, add_zero, nsmul_zero] at hh
    exact hh
  have hf := finite_maps (m := m) (by omega) hT T.subtype_injective off
  let lift (z : C) : G → T := fun σ => ⟨z.val σ,(ht _).mpr (z.property.2 σ)⟩
  have h (z : C) : Admissible (E := E) T.subtype (lift z) :=
    ⟨z.property.1.1,z.property.1.2.1,z.property.1.2.2.2⟩
  have : Finite C := Finite.of_injective
    (fun z : C => (⟨lift z,h z⟩ : {x // Admissible (E := E) T.subtype x}))
    (fun z w eq => Subtype.ext (funext fun σ =>
      congrArg Subtype.val (congrFun (congrArg Subtype.val eq) σ)))
  exact Finite.of_surjective (fun z : C => (Quot.mk _ z : S)) (fun q => Quot.exists_rep q)
