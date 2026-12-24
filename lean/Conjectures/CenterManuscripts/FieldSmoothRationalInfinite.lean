import Mathlib
import Conjectures.CenterManuscripts.FieldPlaceAffineModel

/-!
# Infinitude of base-field points on smooth genus-zero curves over number fields

Adapted from the verified rational-base modules in goldbach-proofs (Apache-2.0):
Conjectures.CenterManuscripts.PlaneGenusZeroOpen and
Conjectures.CenterManuscripts.FieldPlaceAffineModel,
generalized from the rationals to an arbitrary number field K.
-/

open scoped nonZeroDivisors

noncomputable section

namespace FieldSmoothRatInf

open MvPolynomial

abbrev AC (K : Type) [Field K] := AlgebraicClosure K
abbrev Geo (K : Type) [Field K] := RatFunc (AC K)
abbrev Chart (K : Type) [Field K] := Fin 2 → Geo K
abbrev coords {K : Type} [Field K] (v : Chart K) := IntermediateField.adjoin K (Set.range v)
def full {K : Type} [Field K] (v : Chart K) := IntermediateField.adjoin (AC K) (Set.range v) = ⊤
abbrev base {K : Type} [Field K] : AC K →+* Geo K := algebraMap (AC K) (Geo K)
abbrev T {K : Type} [Field K] : Geo K := RatFunc.X
abbrev GroupFor {K : Type} [Field K] (v : Chart K) := Geo K ≃ₐ[coords v] Geo K
abbrev Jet (K : Type) [Field K] := TrivSqZeroExt (Geo K) (Geo K)
abbrev emb {K : Type} [Field K] : Polynomial (AC K) →+* Geo K :=
  algebraMap (Polynomial (AC K)) (Geo K)
abbrev Quad (K : Type) [Field K] := AC K × AC K × AC K

private lemma irred_of_map {K : Type} [Field K] (p : MvPolynomial (Fin 2) K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AC K)) p)) : Irreducible p := by
  let f := algebraMap K (AC K)
  have reflect (q : MvPolynomial (Fin 2) K) (hq : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨h₁, h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hq
    rw [coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C, coeff_map, ← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma normalize {K : Type} [Field K] (p : MvPolynomial (Fin 2) K)
    (hp : ∃ x y : Geo K, aeval ![x, y] (MvPolynomial.map (algebraMap K (AC K)) p) = 0 ∧
      ¬ (IsAlgebraic (AC K) x ∧ IsAlgebraic (AC K) y)) :
    ∃ v : Chart K, aeval v p = 0 ∧ full v ∧ ∃ i, Transcendental (AC K) (v i) := by
  obtain ⟨x, y, hxy, ht⟩ := hp
  let w : Chart K := ![x, y]
  let E := IntermediateField.adjoin (AC K) (Set.range w)
  have hw (i : Fin 2) : w i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, Transcendental (AC K) (w i) := by
    by_contra! h
    exact ht ⟨not_not.mp (h 0), not_not.mp (h 1)⟩
  have hE : E ≠ ⊥ := by
    intro he
    have hm := hw i
    rw [he, IntermediateField.mem_bot] at hm
    obtain ⟨c, hc⟩ := hm
    exact hi (hc ▸ isAlgebraic_algebraMap c)
  let e := RatFunc.Luroth.algEquiv hE
  let g : Geo K →ₐ[AC K] Geo K := E.val.comp e.toAlgHom
  let v : Chart K := fun j => e.symm ⟨w j, hw j⟩
  have gv (j : Fin 2) : g (v j) = w j := by
    change (e (e.symm ⟨w j, hw j⟩)).val = _
    rw [e.apply_symm_apply]
  have hv_map : aeval v (MvPolynomial.map (algebraMap K (AC K)) p) = 0 := by
    apply g.injective
    change g _ = g 0
    rw [comp_aeval_apply, map_zero]
    have hgw : (fun j => g (v j)) = w := funext gv
    rw [hgw]
    exact hxy
  have hv_p : aeval v p = 0 := by
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, ← IsScalarTower.algebraMap_eq K (AC K) (Geo K),
      ← aeval_eq_eval₂Hom] at hv_map
    exact hv_map
  refine ⟨v, hv_p, ?_, i, fun h => hi (by rw [← gv]; exact h.algHom g)⟩
  unfold full
  apply top_unique
  intro z _
  have hm : g z ∈ E := (e z).property
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff (AC K) w _).mp hm
  apply (IntermediateField.mem_adjoin_range_iff (AC K) v z).mpr
  refine ⟨r, s, g.injective ?_⟩
  change g z = g (aeval v r / aeval v s)
  rw [map_div₀]
  change g z = g (aeval v r) / g (aeval v s)
  rw [comp_aeval_apply, comp_aeval_apply, show (fun j => g (v j)) = w from funext gv, h]

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

private lemma plane_kernel (p : MvPolynomial (Fin 2) K) (v : Fin 2 → L)
    (hi : Irreducible p) (hp : aeval v p = 0) (hv : ∃ i, Transcendental K (v i))
    (q : MvPolynomial (Fin 2) K) (hq : aeval v q = 0) : p ∣ q := by
  let A := MvPolynomial (Fin 2) K
  let I := Ideal.span ({p} : Set A)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  let f : (A ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (aeval v) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hp,zero_mul])
  have eq (a : A) : f (π a) = aeval v a := rfl
  by_contra h
  have hq0 : π q ≠ 0 := fun hh => h (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  let J := Ideal.span ({π q} : Set (A ⧸ I))
  have small : Module.Finite K ((A ⧸ I) ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero (R := K) (A := ((A ⧸ I) ⧸ J))).mpr
    rw [Ring.krullDimLE_iff,Nat.cast_zero]
    have a := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
    have b := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq0)
    have hd : ringKrullDim A = 2 := by
      unfold A
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 K)]
      norm_num [Nat.card_eq_fintype_card]
    have cancel : ∀ x y : WithBot ℕ∞, x + 1 ≤ y + 1 → x ≤ y :=
      fun _ _ => (WithBot.add_le_add_iff_right' (c := 1) (show (1 : WithBot ℕ∞) ≠ ⊥ from @WithBot.coe_ne_bot ℕ∞ 1)
        (fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
    apply cancel
    apply cancel
    exact (add_le_add b le_rfl).trans (a.trans (by rw [hd]; norm_num))
  let g : ((A ⧸ I) ⧸ J) →ₐ[K] L := Ideal.Quotient.liftₐ J f (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,eq,hq,zero_mul])
  obtain ⟨i,hi'⟩ := hv
  have halg : IsAlgebraic K (Ideal.Quotient.mk J (π (X i))) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  apply hi'
  rw [← aeval_X (R := K) v i]
  exact halg.algHom g
end

private lemma change_field {K E : Type} [Field K] [Field E] [Algebra K E]
    (g : E →ₐ[K] Geo K) {x : E} (h : IsAlgebraic K x) : IsAlgebraic (AC K) (g x) :=
  h.ringHom_of_comp_eq (algebraMap K (AC K)) g.toRingHom (algebraMap K (AC K)).injective
    (RingHom.ext fun c => by
      change algebraMap (AC K) (Geo K) (algebraMap K (AC K) c) = g (algebraMap K E c)
      rw [← IsScalarTower.algebraMap_apply K (AC K) (Geo K), g.commutes])

private lemma simple_map {K E : Type} [Field K] [Field E] [Algebra K E] (x : E)
    (h : Transcendental K x) :
    ∃ g : RatFunc K →ₐ[K] E, ∀ y ∈ IntermediateField.adjoin K {x}, ∃ a, g a = y := by
  let D := IntermediateField.adjoin K ({x} : Set E)
  let e := RatFunc.algEquivOfTranscendental x h
  refine ⟨D.val.comp e.toAlgHom, fun y hy => ?_⟩
  refine ⟨e.symm ⟨y, hy⟩, ?_⟩
  change (e (e.symm ⟨y, hy⟩)).val = y
  rw [e.apply_symm_apply]

def constants {K : Type} [Field K] (F : IntermediateField K (Geo K)) :=
  ∀ c : AC K, algebraMap (AC K) (Geo K) c ∈ F → c ∈ Set.range (algebraMap K (AC K))

lemma constants_eq {K : Type} [Field K] [CharZero K] (p : MvPolynomial (Fin 2) K)
    {v : Chart K} (ha : Irreducible (MvPolynomial.map (algebraMap K (AC K)) p))
    (h : aeval v p = 0) (ht : ∃ i, Transcendental (AC K) (v i)) :
    constants (coords v) := by
  intro c hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr
  intro σ
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_range_iff K v _).mp hc
  by_cases hs : aeval v s = 0
  · rw [hs, div_zero] at he
    have h0 := (algebraMap (AC K) (Geo K)).injective (he.trans (map_zero _).symm)
    rw [h0, map_zero]
  let f := MvPolynomial.map (σ := Fin 2) (algebraMap K (AC K))
  let P := f p
  have fixed (q : MvPolynomial (Fin 2) K) :
      MvPolynomial.map σ.toRingEquiv.toRingHom (f q) = f q := by
    unfold f
    rw [map_map, show σ.toRingEquiv.toRingHom.comp (algebraMap K (AC K)) = algebraMap K (AC K)
      from RingHom.ext (fun x => σ.commutes x)]
  have compat (q : MvPolynomial (Fin 2) K) : aeval v (f q) = aeval v q := by
    unfold f
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, ← IsScalarTower.algebraMap_eq K (AC K) (Geo K),
      aeval_eq_eval₂Hom]
  have ph : aeval v P = 0 := (compat p).trans h
  have hd : P ∣ f r - C c * f s := by
    apply plane_kernel _ _ ha ph ht
    rw [map_sub, map_mul, aeval_C, compat, compat, ← (eq_div_iff hs).mp he, sub_self]
  have hd' := map_dvd (MvPolynomial.map (σ := Fin 2) σ.toRingEquiv.toRingHom) hd
  have ip : MvPolynomial.map σ.toRingEquiv.toRingHom P = P := fixed p
  rw [ip, map_sub, map_mul, map_C, fixed, fixed] at hd'
  obtain ⟨q, hq⟩ := hd'
  have hh := congrArg (aeval v) hq
  rw [map_sub, map_mul, aeval_C, compat, compat, map_mul, ph, zero_mul, sub_eq_zero] at hh
  apply (algebraMap (AC K) (Geo K)).injective
  apply mul_right_cancel₀ hs
  exact hh.symm.trans ((eq_div_iff hs).mp he).symm

def splits {K : Type} [Field K] (F : IntermediateField K (Geo K)) :=
  ∃ z : Geo K, Transcendental K z ∧ F = IntermediateField.adjoin K {z}

def obstructs {K : Type} [Field K] (F : IntermediateField K (Geo K)) :=
  ∃ (r s : K) (X Y : Geo K), X ∈ F ∧ Y ∈ F ∧
    (∀ x y z : K, -x ^ 2 + r * y ^ 2 + s * z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    -X ^ 2 + algebraMap K (Geo K) r * Y ^ 2 + algebraMap K (Geo K) s = 0

private lemma generated {K : Type} [Field K] {v : Chart K} (hv : full v) :
    IntermediateField.adjoin (coords v) (Set.range (base (K := K))) = ⊤ := by
  apply top_unique
  intro z _
  have h : z ∈ IntermediateField.adjoin (AC K) (Set.range v) := by rw [show IntermediateField.adjoin (AC K) (Set.range v) = ⊤ from hv]; trivial
  refine ((IntermediateField.adjoin_subset_adjoin_iff (AC K)).mpr ?_ : (IntermediateField.adjoin (AC K) (Set.range v) : Set (Geo K)) ⊆
    IntermediateField.adjoin (coords v) (Set.range (base (K := K)))) h
  refine ⟨IntermediateField.subset_adjoin _ _,?_⟩
  rintro _ ⟨i,rfl⟩
  exact IntermediateField.algebraMap_mem _ (⟨v i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ : coords v)

private lemma normal_constants {K : Type} [Field K] (F : IntermediateField K (Geo K))
    (h : IntermediateField.adjoin F (Set.range (base (K := K))) = ⊤) :
    Normal F (Geo K) := by
  have split (y : Geo K) (hy : y ∈ Set.range (base (K := K))) :
      IsIntegral F y ∧ ((minpoly F y).map (algebraMap F (Geo K))).Splits := by
    obtain ⟨c,rfl⟩ := hy
    have hc := Algebra.IsIntegral.isIntegral (R := K) c
    have hb : IsIntegral K (base c) := (hc.isAlgebraic.ringHom_of_comp_eq
      (RingHom.id K) (base (K := K)) Function.injective_id
      (RingHom.ext fun x => IsScalarTower.algebraMap_apply K (AC K) (Geo K) x)).isIntegral
    have hm : ((minpoly K (base c)).map (algebraMap K (Geo K))).Splits := by
      rw [IsScalarTower.algebraMap_eq K (AC K) (Geo K), ← Polynomial.map_map]
      exact IsAlgClosed.splits_domain _
    rw [IsScalarTower.algebraMap_eq K F (Geo K), ← Polynomial.map_map] at hm
    exact ⟨hb.tower_top,hm.of_dvd (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hb)))
      ((Polynomial.map_dvd_map' _).mpr (minpoly.dvd_map_of_isScalarTower K F _))⟩
  have halg := IntermediateField.isAlgebraic_adjoin (K := F) (S := Set.range (base (K := K)))
    (fun x hx => (split x hx).1)
  rw [h] at halg
  apply normal_iff.mpr
  intro x
  have ha : IsAlgebraic F (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField F (Geo K))) :=
    Algebra.IsAlgebraic.isAlgebraic _
  refine ⟨(ha.algHom (⊤ : IntermediateField F (Geo K)).val).isIntegral,?_⟩
  exact IntermediateField.splits_of_mem_adjoin F (Geo K) split (by rw [h]; trivial)

private lemma fixed_iff {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (x : Geo K) :
    x ∈ coords v ↔ ∀ σ : Geo K ≃ₐ[coords v] Geo K, σ x = x := by
  have hn := normal_constants _ (generated hv)
  have : CharZero (coords v) :=
    charZero_of_injective_algebraMap (algebraMap K (coords v)).injective
  have hg : IsGalois (coords v) (Geo K) := isGalois_iff.mpr ⟨inferInstance, hn⟩
  rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩

private lemma constant_image {K : Type} [Field K] (σ : Geo K ≃ₐ[K] Geo K) (c : AC K) :
    ∃ b, σ (base c) = base b := by
  by_contra hn
  apply RatFunc.transcendental_of_ne_C (σ (base c)) hn
  have h := Algebra.IsAlgebraic.isAlgebraic (R := K) c
  exact h.ringHom_of_comp_eq (algebraMap K (AC K)) (σ.toRingHom.comp (base (K := K)))
    (algebraMap K (AC K)).injective (RingHom.ext fun x => by
      change algebraMap (AC K) (Geo K) (algebraMap K (AC K) x) =
        σ (algebraMap (AC K) (Geo K) (algebraMap K (AC K) x))
      rw [← IsScalarTower.algebraMap_apply K (AC K) (Geo K), σ.commutes])

private lemma aut_top {K : Type} [Field K] (σ : Geo K ≃ₐ[K] Geo K) :
    IntermediateField.adjoin (AC K) {σ T} = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := σ.surjective y
  have hx : x ∈ IntermediateField.adjoin (AC K) {T} := by rw [RatFunc.adjoin_X]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact IntermediateField.mem_adjoin_simple_self _ _
  | algebraMap a =>
    obtain ⟨b, hb⟩ := constant_image σ a
    rw [show σ (algebraMap (AC K) (Geo K) a) = base b from hb]
    exact IntermediateField.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact inv_mem ha

private lemma linear_fraction {K : Type} [Field K] (s : Geo K)
    (hs : IntermediateField.adjoin (AC K) {s} = ⊤) :
    ∃ a b c d : AC K, base c * T + base d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      s = (base a * T + base b) / (base c * T + base d) := by
  have deg := s.finrank_eq_max_natDegree
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr hs] at deg
  obtain ⟨a, b, hn⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_left _ _).trans deg.ge)
  obtain ⟨c, d, hd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_right _ _).trans deg.ge)
  have nz := RatFunc.map_denom_ne_zero (algebraMap (Polynomial (AC K)) (Geo K))
    (IsFractionRing.injective (Polynomial (AC K)) (Geo K)) s
  have e := s.num_div_denom.symm
  rw [hd, map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at nz
  change base c * T + base d ≠ 0 at nz
  rw [hn, hd, map_add, map_mul, map_add, map_mul] at e
  change s = (base a * T + base b) / (base c * T + base d) at e
  refine ⟨a, b, c, d, nz, ?_, e⟩
  have tr : Transcendental (AC K) s := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨z, he⟩
    have hb := IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (show s ∈ (⊥ : IntermediateField (AC K) (Geo K)) from ⟨z, he.symm⟩)
    have hm : T ∈ (⊥ : IntermediateField (AC K) (Geo K)) := by rw [← hb, hs]; trivial
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hm
    exact RatFunc.transcendental_X (hr ▸ isAlgebraic_algebraMap r)
  intro h
  have heq := congrArg (base (K := K)) h
  rw [map_sub, map_mul, map_mul, map_zero] at heq
  have val := (eq_div_iff nz).mp e
  by_cases hc : base c = 0
  · have hd' : base d ≠ 0 := by simpa only [hc, zero_mul, zero_add] using nz
    have ha : base a = 0 :=
      (mul_eq_zero.mp (by simpa only [hc, mul_zero, sub_zero] using heq)).resolve_right hd'
    have eq : s = base (b / d) := by
      rw [map_div₀, eq_div_iff hd']
      simpa only [ha, hc, zero_mul, zero_add] using val
    exact tr (eq.symm ▸ isAlgebraic_algebraMap (b / d))
  · have eq : s = base (a / c) := by
      rw [map_div₀, eq_div_iff hc]
      apply mul_right_cancel₀ nz
      linear_combination base c * val - heq
    exact tr (eq.symm ▸ isAlgebraic_algebraMap (a / c))

private lemma algebraic_const {K : Type} [Field K] (c : AC K) : IsAlgebraic K (base c) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := K) c).ringHom_of_comp_eq
    (RingHom.id K) (base (K := K)) Function.injective_id
    (RingHom.ext fun x => IsScalarTower.algebraMap_apply K (AC K) (Geo K) x)

private lemma scalar_span {K : Type} [Field K] (F : IntermediateField K (Geo K))
    (hg : IntermediateField.adjoin F (Set.range (base (K := K))) = ⊤)
    (x : Geo K) : x ∈ Submodule.span (AC K) (F : Set (Geo K)) := by
  let S := Set.range (base (K := K))
  have eq : Algebra.adjoin F S = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (F := F) (S := S) ?_).mp
    · exact hg
    · rintro _ ⟨c,rfl⟩
      exact (algebraic_const c).tower_top F
  have hx : x ∈ (Algebra.adjoin F S).toSubmodule := by rw [eq]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  have sub : (Submonoid.closure S : Set (Geo K)) ⊆ S :=
    show Submonoid.closure S ≤ base.range.toSubmonoid from Submonoid.closure_le.mpr
      (fun _ h => h)
  let W := Submodule.span (AC K) (F : Set (Geo K))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,rfl⟩ := sub hy
    simpa only [Algebra.smul_def,mul_one] using
      W.smul_mem c (Submodule.subset_span (show (1 : Geo K) ∈ (F : Set (Geo K)) from F.one_mem))
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem ha hb
  | smul a b hmem hb =>
    clear hmem
    change (a : Geo K) * b ∈ W
    induction hb using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (F.mul_mem a.property hy)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ ih ik => rw [mul_add]; exact W.add_mem ih ik
    | smul c y _ ih => rw [mul_smul_comm]; exact W.smul_mem _ ih

private lemma finite_conjugates {K : Type} [Field K] {v : Chart K} (hv : full v) (x : Geo K) :
    (Set.range (fun σ : GroupFor v => σ x)).Finite := by
  have hn := normal_constants _ (generated hv)
  apply (Polynomial.rootSet_finite (minpoly (coords v) x) (Geo K)).subset
  rintro _ ⟨σ,rfl⟩
  exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (hn.isIntegral x),by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

private def Stable {K : Type} [Field K] (v : Chart K) (W : Submodule (AC K) (Geo K)) :=
  ∀ σ : GroupFor v, ∀ x ∈ W, σ x ∈ W

private lemma average {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    (W U : Submodule (AC K) (Geo K))
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U)
    (x : Geo K) (hx : x ∈ W) (hd : ∀ σ : GroupFor v, σ x - x ∈ U) : x ∈ U := by
  classical
  let s := (finite_conjugates hv x).toFinset
  have mem (y : Geo K) : y ∈ s ↔ ∃ σ : GroupFor v, σ x = y :=
    (finite_conjugates hv x).mem_toFinset
  have hsum : ∑ y ∈ s, y ∈ W := by
    refine W.sum_mem fun y hy => ?_
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hw σ x hx
  have fix : ∑ y ∈ s, y ∈ coords v := by
    apply (fixed_iff hv _).mpr
    intro σ
    rw [map_sum]
    refine Finset.sum_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun _ _ => rfl)
    · intro y hy
      obtain ⟨τ,rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨τ.trans σ,rfl⟩
    · intro y hy
      obtain ⟨τ,rfl⟩ := (mem y).mp hy
      exact ⟨σ.symm (τ x),(mem _).mpr ⟨τ.trans σ.symm,rfl⟩,σ.apply_symm_apply _⟩
  have hdiff : ∑ y ∈ s, (y - x) ∈ U := by
    refine U.sum_mem fun y hy => ?_
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hd σ
  rw [Finset.sum_sub_distrib,Finset.sum_const] at hdiff
  have hm : s.card • x ∈ U := by simpa using U.sub_mem (hu _ hsum fix) hdiff
  have hs : s.Nonempty := ⟨x,(mem x).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  have hn : (s.card : AC K) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul (AC K)] at hm
  simpa [smul_smul, hn] using U.smul_mem (s.card : AC K)⁻¹ hm

private lemma stable_span {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    {W U : Submodule (AC K) (Geo K)}
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U) : W ≤ U := by
  classical
  have aux (s : Finset (Geo K)) : (s : Set (Geo K)) ⊆ coords v →
      ∀ x ∈ Submodule.span (AC K) (s : Set (Geo K)), x ∈ W → x ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.coe_insert,Set.insert_subset_iff]
      rintro ⟨ha,hs⟩ x hx hW
      obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hx
      by_cases hc : c = 0
      · subst c
        simp only [zero_smul,zero_add] at hW ⊢
        exact ih hs z hz hW
      let y := c⁻¹ • z
      have hy : y ∈ Submodule.span (AC K) (s : Set (Geo K)) := Submodule.smul_mem _ _ hz
      have hwy : a+y ∈ W := by
        simpa only [smul_add,inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hW
      have hmem : a+y ∈ U := by
        apply average hv W U hw hu _ hwy
        intro σ
        refine ih hs _ ?_ (W.sub_mem (hw σ _ hwy) hwy)
        rw [map_add,(fixed_iff hv _).mp ha σ,add_sub_add_left_eq_sub]
        apply Submodule.sub_mem _ _ hy
        have preserve (b : Geo K) (hb : b ∈ Submodule.span (AC K) (s : Set (Geo K))) :
            σ b ∈ Submodule.span (AC K) (s : Set (Geo K)) := by
          induction hb using Submodule.span_induction with
          | mem t ht => rw [(fixed_iff hv _).mp (hs ht) σ]; exact Submodule.subset_span ht
          | zero => rw [map_zero]; exact zero_mem _
          | add t u _ _ ht' hu' => rw [map_add]; exact add_mem ht' hu'
          | smul r t _ ht' =>
            obtain ⟨d, hd⟩ := constant_image (σ.restrictScalars K) r
            rw [Algebra.smul_def, map_mul, show σ (algebraMap (AC K) (Geo K) r) = base d from hd]
            simpa only [Algebra.smul_def] using (Submodule.span (AC K) (s : Set (Geo K))).smul_mem d ht'
        exact preserve y hy
      simpa only [y,smul_add,smul_inv_smul₀ hc] using U.smul_mem c hmem
  intro x hx
  obtain ⟨s, hs, hm⟩ := Submodule.mem_span_finite_of_mem_span (scalar_span _ (generated hv) x)
  exact aux s hs x hm hx


private lemma conj_span {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    {s : Set (Geo K)} (hs : s ⊆ coords v)
    (σ : GroupFor v) {y : Geo K} (hy : y ∈ Submodule.span (AC K) s) :
    σ y ∈ Submodule.span (AC K) s := by
  induction hy using Submodule.span_induction with
  | mem t ht => rw [(fixed_iff hv _).mp (hs ht) σ]; exact Submodule.subset_span ht
  | zero => rw [map_zero]; exact zero_mem _
  | add t u _ _ ht hu => rw [map_add]; exact add_mem ht hu
  | smul r t _ ht =>
    obtain ⟨d, hd⟩ := constant_image (σ.restrictScalars K) r
    rw [Algebra.smul_def, map_mul, show σ (algebraMap (AC K) (Geo K) r) = base d from hd]
    simpa only [Algebra.smul_def] using (Submodule.span (AC K) s).smul_mem d ht

private lemma recover {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    (hc : constants (coords v))
    (J : IntermediateField K (Geo K)) (hj : J ≤ coords v)
    (hg : IntermediateField.adjoin J (Set.range (base (K := K))) = ⊤) :
    coords v = J := by
  classical
  have step (s : Finset (Geo K)) : (s : Set (Geo K)) ⊆ J →
      ∀ x ∈ Submodule.span (AC K) (s : Set (Geo K)), x ∈ coords v → x ∈ J := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s _ ih =>
      simp only [Finset.coe_insert,Set.insert_subset_iff]
      rintro ⟨hy,hs⟩ x hx hF
      let W := Submodule.span (AC K) (s : Set (Geo K))
      obtain ⟨c, z, hz, he⟩ := Submodule.mem_span_insert.mp hx
      rw [Algebra.smul_def] at he
      by_cases hm : y ∈ W
      · refine ih hs x ?_ hF
        rw [he,← Algebra.smul_def]
        exact W.add_mem (W.smul_mem c hm) hz
      have hfix : base c ∈ coords v := by
        apply (fixed_iff hv _).mpr
        intro σ
        have hconj := congrArg σ he
        rw [(fixed_iff hv _).mp hF σ,map_add,map_mul,(fixed_iff hv _).mp (hj hy) σ] at hconj
        obtain ⟨d, hd⟩ := constant_image (σ.restrictScalars K) c
        change σ (base c) = base d at hd
        change x = σ (base c)*y + σ z at hconj
        rw [hd] at hconj ⊢
        by_contra hn
        have hd' : d - c ≠ 0 := sub_ne_zero.mpr (fun e => hn (congrArg (base (K := K)) e))
        have key : (d-c) • y ∈ W := by
          have hsub := W.sub_mem hz (conj_span hv (fun _ ht => hj (hs ht)) σ hz)
          rw [Algebra.smul_def,map_sub]
          change (base d - base c)*y ∈ W
          convert hsub using 1
          change x = base c*y + z at he
          linear_combination he - hconj
        exact hm (by simpa only [inv_smul_smul₀ hd'] using W.smul_mem (d-c)⁻¹ key)
      obtain ⟨q,hq⟩ := hc c hfix
      have hrat : algebraMap (AC K) (Geo K) c ∈ J := by
        rw [← hq, ← IsScalarTower.algebraMap_apply K (AC K) (Geo K)]
        exact IntermediateField.algebraMap_mem _ _
      have hp := J.mul_mem hrat hy
      have hzF : z ∈ coords v := by
        rw [he] at hF
        exact (add_mem_cancel_left (hj hp)).mp hF
      exact he.symm ▸ J.add_mem hp (ih hs z hz hzF)
  refine le_antisymm (fun x hx => ?_) hj
  obtain ⟨s, hs, hx'⟩ := Submodule.mem_span_finite_of_mem_span (scalar_span _ hg x)
  exact step s hs x hx' hx

private lemma generator {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    (hc : constants (coords v))
    (z : Geo K) (hz : z ∈ coords v) (hg : IntermediateField.adjoin (AC K) {z} = ⊤) :
    splits (coords v) := by
  let J := IntermediateField.adjoin K ({z} : Set (Geo K))
  have hj : J ≤ coords v := IntermediateField.adjoin_simple_le_iff.mpr hz
  have hgen : IntermediateField.adjoin J (Set.range (base (K := K))) = ⊤ := by
    apply top_unique
    intro a _
    have ha : a ∈ IntermediateField.adjoin (AC K) {z} := by rw [hg]; trivial
    refine ((IntermediateField.adjoin_subset_adjoin_iff (AC K)).mpr ?_ :
      (IntermediateField.adjoin (AC K) {z} : Set (Geo K)) ⊆
        IntermediateField.adjoin J (Set.range (base (K := K)))) ha
    refine ⟨IntermediateField.subset_adjoin _ _, Set.singleton_subset_iff.mpr ?_⟩
    exact IntermediateField.algebraMap_mem _ (⟨z, IntermediateField.mem_adjoin_simple_self _ _⟩ : J)
  refine ⟨z, ?_, recover hv hc J hj hgen⟩
  intro h
  have h' := change_field (AlgHom.id K (Geo K)) h
  have tr : Transcendental (AC K) z := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hz'⟩
    have hb := IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (show z ∈ (⊥ : IntermediateField (AC K) (Geo K)) from ⟨c, hz'.symm⟩)
    have hm : T ∈ (⊥ : IntermediateField (AC K) (Geo K)) := by rw [← hb, hg]; trivial
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hm
    exact RatFunc.transcendental_X (hr ▸ isAlgebraic_algebraMap r)
  exact tr h'

private def jetPoint (K : Type) [Field K] : Jet K := ⟨T, 1⟩

private def seed (K : Type) [Field K] : Polynomial (AC K) →+* Jet K :=
  (Polynomial.aeval (R := AC K) (jetPoint K)).toRingHom

private lemma seed_fst {K : Type} [Field K] (p : Polynomial (AC K)) :
    (seed K p).fst = emb p := by
  let f : Jet K →ₐ[AC K] Geo K := TrivSqZeroExt.fstHom (AC K) (Geo K) (Geo K)
  change f (Polynomial.aeval (jetPoint K) p) = emb p
  rw [← Polynomial.aeval_algHom_apply]
  exact RatFunc.aeval_X_left_eq_algebraMap p

private lemma seed_unit (K : Type) [Field K] (p : (Polynomial (AC K))⁰) :
    IsUnit (seed K p) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, seed_fst, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero p.property)

private def jet (K : Type) [Field K] : Geo K →+* Jet K :=
  IsLocalization.lift (seed_unit K)

private lemma jet_poly {K : Type} [Field K] (p : Polynomial (AC K)) :
    jet K (emb p) = seed K p :=
  IsLocalization.lift_eq (seed_unit K) p

private lemma jet_fst {K : Type} [Field K] (x : Geo K) : (jet K x).fst = x := by
  let f := (TrivSqZeroExt.fstHom (Geo K) (Geo K) (Geo K)).toRingHom.comp (jet K)
  have h : f = RingHom.id (Geo K) := by
    apply IsLocalization.ringHom_ext (Polynomial (AC K))⁰
    apply RingHom.ext
    intro p
    change (jet K (emb p)).fst = emb p
    rw [jet_poly, seed_fst]
  exact DFunLike.congr_fun h x

private def diff {K : Type} [Field K] (x : Geo K) : Geo K := (jet K x).snd

private lemma diff_add {K : Type} [Field K] (x y : Geo K) :
    diff (x + y) = diff x + diff y := by
  rw [diff, map_add, TrivSqZeroExt.snd_add]; rfl

private lemma diff_mul {K : Type} [Field K] (x y : Geo K) :
    diff (x * y) = x * diff y + diff x * y := by
  rw [diff, map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]; rfl

private lemma diff_base {K : Type} [Field K] (c : AC K) : diff (base c) = 0 := by
  change (jet K (emb (Polynomial.C c))).snd = 0
  rw [jet_poly]
  change (Polynomial.aeval (R := AC K) (jetPoint K) (Polynomial.C c)).snd = 0
  rw [Polynomial.aeval_C]
  rfl

private lemma diff_T {K : Type} [Field K] : diff (T (K := K)) = 1 := by
  change (jet K (emb Polynomial.X)).snd = 1
  rw [jet_poly]
  change (Polynomial.aeval (R := AC K) (jetPoint K) Polynomial.X).snd = 1
  rw [Polynomial.aeval_X]
  rfl

private lemma diff_inv {K : Type} [Field K] (x : Geo K) :
    diff x⁻¹ = -(diff x) / x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, diff]
  have h := diff_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, show diff (1 : Geo K) = 0 by simp [diff]] at h
  rw [eq_div_iff (pow_ne_zero _ hx)]
  linear_combination -x * h + diff x * (mul_inv_cancel₀ hx).symm

private lemma diff_some {K : Type} [Field K] {v : Chart K} (h : full v) :
    ∃ i, diff (v i) ≠ 0 := by
  by_contra! h0
  have vanish (x : Geo K) (hx : x ∈ IntermediateField.adjoin (AC K) (Set.range v)) : diff x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact h0 i
    | algebraMap c => exact diff_base c
    | add a b _ _ ha hb => rw [diff_add, ha, hb, zero_add]
    | mul a b _ _ ha hb => rw [diff_mul, ha, hb, mul_zero, zero_mul, zero_add]
    | inv a _ ha => rw [diff_inv, ha, neg_zero, zero_div]
  exact one_ne_zero (diff_T.symm.trans (vanish (T (K := K)) (by unfold full at h; rw [h]; trivial)))

private lemma chain {K : Type} [Field K] (σ : Geo K ≃ₐ[K] Geo K) (x : Geo K) :
    diff (σ x) = σ (diff x) * diff (σ T) := by
  have hx : x ∈ IntermediateField.adjoin (AC K) {T} := by rw [RatFunc.adjoin_X]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; rw [diff_T, map_one, one_mul]
  | algebraMap a =>
    obtain ⟨b, hb⟩ := constant_image σ a
    change diff (σ (base a)) = σ (diff (base a)) * _
    rw [hb, diff_base, diff_base, map_zero, zero_mul]
  | add a b _ _ ha hb => rw [map_add, diff_add, diff_add, ha, hb, map_add, add_mul]
  | mul a b _ _ ha hb =>
    rw [map_mul, diff_mul, diff_mul, ha, hb, map_add, map_mul, map_mul]
    ring
  | inv a _ ha =>
    rw [map_inv₀, diff_inv, ha, diff_inv, map_div₀, map_neg, map_pow]
    ring

private lemma diff_fraction {K : Type} [Field K] (a b c d : AC K) (_hn : base c * T + base d ≠ 0) :
    diff ((base a * T + base b) / (base c * T + base d)) =
      (base a * base d - base b * base c) / (base c * T + base d) ^ 2 := by
  rw [div_eq_mul_inv, diff_mul, diff_inv]
  simp only [diff_add, diff_mul, diff_base, diff_T]
  field_simp [_hn]
  ring

private def value {K : Type} [Field K] (p : Quad K) : Geo K := base p.1*T^2 + base p.2.1*T + base p.2.2
private def polar {K : Type} [Field K] (p q : Quad K) : AC K := p.2.1*q.2.1 - 2*(p.1*q.2.2+p.2.2*q.1)
private def disc {K : Type} [Field K] (p : Quad K) : AC K := polar p p
private def wr {K : Type} [Field K] (p q : Quad K) : Quad K :=
  (p.2.1*q.1-p.1*q.2.1,2*(p.2.2*q.1-p.1*q.2.2),p.2.2*q.2.1-p.2.1*q.2.2)

private lemma value_add {K : Type} [Field K] (p q : Quad K) : value (p+q) = value p + value q := by
  simp only [value,Prod.fst_add,Prod.snd_add,map_add]
  ring

private lemma value_scale {K : Type} [Field K] (a : AC K) (p : Quad K) : value (a • p) = base a * value p := by
  simp only [value,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
  ring

private lemma value_zero {K : Type} [Field K] : value (0 : Quad K) = 0 := by simp [value]

private lemma polar_symm {K : Type} [Field K] (p q : Quad K) : polar p q = polar q p := by unfold polar; ring

private lemma polar_add {K : Type} [Field K] (p q r : Quad K) : polar (p+q) r = polar p r + polar q r := by
  simp only [polar,Prod.fst_add,Prod.snd_add]
  ring

private lemma polar_scale {K : Type} [Field K] (a : AC K) (p q : Quad K) : polar (a • p) q = a * polar p q := by
  simp only [polar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private lemma disc_add {K : Type} [Field K] (p q : Quad K) : disc (p+q) = disc p + 2*polar p q + disc q := by
  simp only [disc,polar,Prod.fst_add,Prod.snd_add]
  ring

private lemma disc_scale {K : Type} [Field K] (a : AC K) (p : Quad K) : disc (a • p) = a^2 * disc p := by
  simp only [disc,polar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private lemma wr_left {K : Type} [Field K] (p q : Quad K) : polar (wr p q) p = 0 := by
  unfold polar wr
  dsimp
  ring

private lemma wr_right {K : Type} [Field K] (p q : Quad K) : polar (wr p q) q = 0 := by
  unfold polar wr
  dsimp
  ring

private lemma disc_wr {K : Type} [Field K] (p q : Quad K) : disc (wr p q) = polar p q ^ 2 - disc p * disc q := by
  simp only [disc,polar,wr]
  ring

private lemma value_wr {K : Type} [Field K] (p q : Quad K) :
    value (wr p q)^2 = base (disc p)*value q^2 - 2*base (polar p q)*value p*value q +
      base (disc q)*value p^2 := by
  simp only [disc,polar,value,wr,map_add,map_sub,map_mul,map_ofNat]
  ring

private lemma diff_value {K : Type} [Field K] (p : Quad K) : diff (value p) = 2*base p.1*T + base p.2.1 := by
  simp only [value,pow_two,diff_add,diff_mul,diff_T,diff_base]
  ring

private lemma value_inj {K : Type} [Field K] [CharZero K] : Function.Injective (value (K := K)) := by
  intro p q he
  have he' := congrArg diff he
  rw [diff_value,diff_value] at he'
  have he'' := congrArg diff he'
  have htwo : diff (2 : Geo K) = 0 := by rw [show (2 : Geo K) = base 2 from (map_ofNat (base (K := K)) 2).symm, diff_base]
  simp only [diff_add,diff_mul,diff_base,diff_T,htwo,zero_mul,mul_zero,mul_one,add_zero] at he''
  have h1 : p.1 = q.1 := (base (K := K)).injective (mul_left_cancel₀ (by norm_num : (2 : Geo K) ≠ 0) he'')
  rw [h1] at he'
  have h2 := (base (K := K)).injective (add_left_cancel he')
  rw [value,value,h1,h2] at he
  exact Prod.ext h1 (Prod.ext h2 ((base (K := K)).injective (add_left_cancel he)))

private def space {K : Type} [Field K] (h : Geo K) : Submodule (AC K) (Geo K) := by
  refine { carrier := {x | ∃ p : Quad K, x = h * value p}, add_mem' := ?_,
           zero_mem' := ⟨0,by rw [value_zero,mul_zero]⟩, smul_mem' := ?_ }
  ·
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,by rw [value_add,mul_add]⟩
  ·
    rintro c _ ⟨p,rfl⟩
    exact ⟨c • p,by rw [value_scale,Algebra.smul_def]; unfold base; ring⟩

private def Defined {K : Type} [Field K] (v : Chart K) (h : Geo K) (p : Quad K) := h * value p ∈ coords v

private lemma Defined.add {K : Type} [Field K] {v : Chart K} {h : Geo K} {p q : Quad K} (hp : Defined v h p) (hq : Defined v h q) :
    Defined v h (p+q) := by
  unfold Defined
  rw [value_add,mul_add]
  exact add_mem hp hq

private lemma Defined.scale {K : Type} [Field K] {v : Chart K} {h : Geo K} {p : Quad K} (hp : Defined v h p) {a : AC K}
    (ha : base a ∈ coords v) : Defined v h (a • p) := by
  unfold Defined
  rw [value_scale,mul_left_comm]
  exact mul_mem ha hp

private lemma diff_ratio {K : Type} [Field K] (σ : Geo K ≃ₐ[K] Geo K) (x z : Geo K) (hx : σ x = x) (hz : σ z = z)
    (h : diff x ≠ 0) : σ (diff z / diff x) = diff z / diff x := by
  have ex := chain σ x
  have ez := chain σ z
  rw [hx] at ex
  rw [hz] at ez
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff σ σ.injective).mpr h) h]
  calc
    _ = σ (diff z) * (σ (diff x) * diff (σ T)) := by rw [← ex]
    _ = _ := by rw [← mul_assoc,mul_right_comm,← ez]

private lemma defined_wr {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad K} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q) :
    Defined v (diff (v i)) (wr p q) := by
  let h := diff (v i)
  have closed (z : Geo K) (hz : z ∈ coords v) : diff z / h ∈ coords v := by
    apply (fixed_iff hv _).mpr
    intro σ
    exact diff_ratio (σ.restrictScalars K) _ _
      ((fixed_iff hv _).mp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ)
      ((fixed_iff hv _).mp hz σ) hi
  have he : h * value (wr p q) =
      h*value p*(diff (h*value q)/h) - h*value q*(diff (h*value p)/h) := by
    rw [diff_mul,diff_mul,diff_value,diff_value]
    have hn : h ≠ 0 := hi
    field_simp
    simp only [value,wr,map_sub,map_mul,map_ofNat]
    ring
  change h * value (wr p q) ∈ coords v
  rw [he]
  exact sub_mem (mul_mem hp (closed _ hq)) (mul_mem hq (closed _ hp))

private def pull {K : Type} [Field K] (a b c d : AC K) (p : Quad K) : Quad K :=
  (p.1*a^2+p.2.1*a*c+p.2.2*c^2,
   2*p.1*a*b+p.2.1*(a*d+b*c)+2*p.2.2*c*d,
   p.1*b^2+p.2.1*b*d+p.2.2*d^2)

private lemma disc_pull {K : Type} [Field K] (a b c d : AC K) (p : Quad K) :
    disc (pull a b c d p) = (a*d-b*c)^2*disc p := by
  simp only [pull,disc,polar]
  ring

private lemma pull_value {K : Type} [Field K] (a b c d : AC K) (p : Quad K) (hn : base c * T + base d ≠ 0) :
    value (pull a b c d p) = (base c*T+base d)^2 *
      (base p.1*((base a*T+base b)/(base c*T+base d))^2 +
        base p.2.1*((base a*T+base b)/(base c*T+base d)) + base p.2.2) := by
  simp only [value,pull,map_add,map_mul,map_pow,map_ofNat]
  field_simp [hn]
  ring

private lemma conjugate_quad {K : Type} [Field K] (σ : Geo K ≃ₐ[K] Geo K) (x : Geo K) (hx : σ x = x) (p : Quad K) :
    ∃ q : Quad K, σ (diff x * value p) = diff x * value q ∧
      σ (base (disc p)) = base (disc q) := by
  obtain ⟨a,b,c,d,hn,hd,he⟩ := linear_fraction (σ T) (aut_top σ)
  obtain ⟨r,hr⟩ := constant_image σ p.1
  obtain ⟨s,hs⟩ := constant_image σ p.2.1
  obtain ⟨t,ht⟩ := constant_image σ p.2.2
  let u : Quad K := (r, s, t)
  let k := a*d-b*c
  have hd' : k ≠ 0 := hd
  have e := chain σ x
  rw [hx,he,diff_fraction _ _ _ _ hn] at e
  refine ⟨k⁻¹ • pull a b c d u,?_,?_⟩
  · have ev : σ (value p) =
        base r*((base a*T+base b)/(base c*T+base d))^2 +
        base s*((base a*T+base b)/(base c*T+base d)) + base t := by
      rw [value,map_add,map_add,map_mul,map_mul,map_pow,hr,hs,ht,he]
    rw [map_mul,ev,value_scale,pull_value _ _ _ _ _ hn,map_inv₀]
    have hn' : base k ≠ 0 := fun h => hd' ((base (K := K)).injective (h.trans (map_zero _).symm))
    have hk : base k = base a*base d-base b*base c := by unfold k; rw [map_sub,map_mul,map_mul]
    rw [← hk] at e
    dsimp only [u]
    conv_rhs => rw [e]
    have cancel (z : Geo K) : σ (diff x) * z =
        σ (diff x) * (base k / (base c*T+base d)^2) *
          ((base k)⁻¹ * ((base c*T+base d)^2*z)) := by
      rw [div_eq_mul_inv]
      calc
        _ = σ (diff x) * z * (base k * (base k)⁻¹) *
              ((base c*T+base d)^2 * ((base c*T+base d)^2)⁻¹) := by
                rw [mul_inv_cancel₀ hn',mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one,mul_one]
        _ = _ := by ring
    exact cancel _
  · rw [disc_scale,disc_pull,show a*d-b*c = k from rfl,← mul_assoc,← mul_pow,
      inv_mul_cancel₀ hd',one_pow,one_mul]
    simp only [disc,polar,u,map_add,map_sub,map_mul,map_ofNat,hr,hs,ht]

private lemma stable_space {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (i : Fin 2) :
    Stable v (space (diff (v i))) := by
  rintro σ _ ⟨p,rfl⟩
  have hi := (fixed_iff hv _).mp
    (show v i ∈ coords v from IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ
  obtain ⟨q, hq, _⟩ := conjugate_quad (σ.restrictScalars K) _ hi p
  exact ⟨q,hq⟩

private lemma defined_disc {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p : Quad K} (hp : Defined v (diff (v i)) p) : base (disc p) ∈ coords v := by
  apply (fixed_iff hv _).mpr
  intro σ
  have hv' := (fixed_iff hv _).mp
    (show v i ∈ coords v from IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩) σ
  obtain ⟨q, hq, hq'⟩ := conjugate_quad (σ.restrictScalars K) _ hv' p
  have he : p = q := value_inj (mul_left_cancel₀ hi (((fixed_iff hv _).mp hp σ).symm.trans hq))
  exact hq'.trans (congrArg (fun z => base (disc z)) he.symm)

private lemma other {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0) (p : Quad K) :
    ∃ q, Defined v (diff (v i)) q ∧ ∀ c : AC K, q ≠ c • p := by
  let h := diff (v i)
  by_contra! he
  have le : space h ≤ Submodule.span (AC K) ({h * value p} : Set (Geo K)) := by
    apply stable_span hv (stable_space hv i)
    rintro _ ⟨q,rfl⟩ hq
    obtain ⟨c,rfl⟩ := he q hq
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,value_scale]; unfold base; ring⟩
  have allq (q : Quad K) : ∃ c : AC K, q = c • p := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (le (show h*value q ∈ space h from ⟨q,rfl⟩))
    refine ⟨c,value_inj (mul_left_cancel₀ hi ?_)⟩
    rw [value_scale,mul_left_comm]
    rw [Algebra.smul_def] at hc
    exact hc.symm
  obtain ⟨a,ha⟩ := allq (1,0,0)
  obtain ⟨b,hb⟩ := allq (0,1,0)
  have heq : b • ((1, 0, 0) : Quad K) = a • ((0, 1, 0) : Quad K) := by
    rw [ha,hb,smul_comm]
  have hb0 : b = 0 := by simpa using congrArg Prod.fst heq
  simp [hb0] at hb

private lemma value_ne {K : Type} [Field K] [CharZero K] {p : Quad K} (hp : p ≠ 0) : value p ≠ 0 :=
  fun h => hp (value_inj (h.trans value_zero.symm))

private lemma ratio_mem {K : Type} [Field K] {v : Chart K} {h : Geo K} (hn : h ≠ 0) {p q : Quad K}
    (hp : Defined v h p) (hq : Defined v h q) : value q / value p ∈ coords v := by
  have hm := (coords v).div_mem hq hp
  rwa [mul_div_mul_left _ _ hn] at hm

private lemma null_generator {K : Type} [Field K] [CharZero K] {p q : Quad K} (hp : p ≠ 0) (hn : disc p = 0)
    (ho : polar p q = 0) (hq : ∀ c : AC K, q ≠ c • p) :
    IntermediateField.adjoin (AC K) {value q / value p} = ⊤ := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  let p : Quad K := (a, b, c)
  let q : Quad K := (d, e, f)
  let z := value q / value p
  let J := IntermediateField.adjoin (AC K) ({z} : Set (Geo K))
  have hz : z ∈ J := IntermediateField.mem_adjoin_simple_self _ _
  have hC (x : AC K) : base x ∈ J := IntermediateField.algebraMap_mem _ x
  have hv : z * value p = value q := div_mul_cancel₀ _ (value_ne hp)
  have D : b^2-4*a*c = 0 := by
    simp only [disc,polar] at hn
    linear_combination hn
  have B : b*e-2*(a*f+c*d) = 0 := ho
  suffices hT : T ∈ J by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := AC K)]
    exact IntermediateField.adjoin_simple_le_iff.mpr hT
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using D
    subst b
    have hc : c ≠ 0 := by intro hc; subst c; exact hp rfl
    have hd : d = 0 := by
      simp only [zero_mul,zero_add,zero_sub,neg_eq_zero] at B
      exact (mul_eq_zero.mp ((mul_eq_zero.mp B).resolve_left two_ne_zero)).resolve_left hc
    subst d
    have he : e ≠ 0 := by
      intro he
      apply hq (f/c)
      subst e
      simp [div_mul_cancel₀ _ hc]
    have be : base e ≠ 0 := (map_ne_zero_iff (base (K := K)) (base (K := K)).injective).mpr he
    have heq : T = (z*base c-base f)/base e := by
      rw [eq_div_iff be]
      simp only [value,p,q,map_zero,zero_mul,zero_add] at hv
      linear_combination -hv
    rw [heq]
    exact J.div_mem (J.sub_mem (J.mul_mem hz (hC _)) (hC _)) (hC _)
  · have hdet : a*e-b*d ≠ 0 := by
      intro hd
      have e1 : e = d/a*b := by field_simp; linear_combination hd
      have e2 : f = d/a*c := by
        field_simp
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : AC K) ≠ 0) ha)
        linear_combination b*hd + d*D - a*B
      apply hq (d/a)
      exact Prod.ext (div_mul_cancel₀ _ ha).symm (Prod.ext e1 e2)
    have hnz : 2 * base (a*e-b*d) ≠ 0 :=
      mul_ne_zero two_ne_zero ((map_ne_zero_iff (base (K := K)) (base (K := K)).injective).mpr hdet)
    have relation : (base a*z-base d)*(2*base a*T+base b) = 2*base (a*e-b*d) := by
      apply mul_right_cancel₀ (value_ne hp)
      have hD := congrArg (base (K := K)) D
      have hB := congrArg (base (K := K)) B
      simp only [value,p,q,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] at hv hD hB ⊢
      linear_combination base a*(2*base a*T+base b)*hv +
        (base d*T+base e/2)*hD - (base a*T+base b/2)*hB
    have hu : base a*z-base d ≠ 0 := by
      intro h
      exact hnz (by rw [← relation,h,zero_mul])
    have hlin : 2*base a*T+base b ∈ J := by
      rw [show 2*base a*T+base b = 2*base (a*e-b*d)/(base a*z-base d) from
        (eq_div_iff hu).mpr ((mul_comm _ _).trans relation)]
      exact J.div_mem (J.mul_mem (show (2 : Geo K) ∈ J by rw [show (2 : Geo K) = 1 + 1 by norm_num]; exact add_mem J.one_mem J.one_mem) (hC _)) (J.sub_mem (J.mul_mem (hC _) hz) (hC _))
    have hu' : 2*base a ≠ 0 :=
      mul_ne_zero two_ne_zero ((map_ne_zero_iff (base (K := K)) (base (K := K)).injective).mpr ha)
    have H := J.div_mem (J.sub_mem hlin (hC b)) (J.mul_mem (show (2 : Geo K) ∈ J by rw [show (2 : Geo K) = 1 + 1 by norm_num]; exact add_mem J.one_mem J.one_mem) (hC a))
    rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ hu'] at H

private lemma nonsplit_disc {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (hc : constants (coords v)) (hs : ¬ splits (coords v))
    (i : Fin 2) (hi : diff (v i) ≠ 0) {p : Quad K} (hp : Defined v (diff (v i)) p)
    (hp0 : p ≠ 0) : disc p ≠ 0 := by
  intro hn
  obtain ⟨q,hq,hq'⟩ := other hv i hi p
  by_cases he : polar p q = 0
  · exact hs (generator hv hc _ (ratio_mem hi hp hq) (null_generator hp0 hn he hq'))
  · have hu := defined_wr hv i hi hp hq
    apply hs
    refine generator hv hc _ (ratio_mem hi hp hu) (null_generator hp0 hn ?_ ?_)
    · rw [polar_symm,wr_left]
    · intro a h
      have k := disc_wr p q
      rw [h,disc_scale,hn,mul_zero,zero_mul,sub_zero] at k
      exact pow_ne_zero 2 he k.symm

private lemma defined_polar {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad K} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q) :
    base (polar p q) ∈ coords v := by
  have h := defined_disc hv i hi (hp.add hq)
  rw [disc_add,map_add,map_add,map_mul,map_ofNat] at h
  have h' := (coords v).sub_mem ((coords v).sub_mem h (defined_disc hv i hi hq))
    (defined_disc hv i hi hp)
  rw [add_sub_cancel_right,add_sub_cancel_left] at h'
  have hh := (coords v).div_mem h' (show (2 : Geo K) ∈ coords v by rw [show (2 : Geo K) = 1 + 1 by norm_num]; exact add_mem (coords v).one_mem (coords v).one_mem)
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at hh

private lemma frame {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v) (hc : constants (coords v)) (hs : ¬ splits (coords v))
    (i : Fin 2) (hi : diff (v i) ≠ 0) :
    ∃ p q : Quad K, Defined v (diff (v i)) p ∧ Defined v (diff (v i)) q ∧
      disc p ≠ 0 ∧ disc q ≠ 0 ∧ polar p q = 0 := by
  obtain ⟨p,hp,hp'⟩ := other hv i hi 0
  have hn := nonsplit_disc hv hc hs i hi hp (by simpa using hp' 0)
  obtain ⟨q,hq,hq'⟩ := other hv i hi p
  let a := -(polar p q / disc p)
  have ha : base a ∈ coords v := by
    unfold a
    rw [map_neg,map_div₀]
    exact neg_mem ((coords v).div_mem (defined_polar hv i hi hp hq) (defined_disc hv i hi hp))
  have hr := hq.add (hp.scale ha)
  refine ⟨p,q+a • p,hp,hr,hn,nonsplit_disc hv hc hs i hi hr ?_,?_⟩
  · intro h
    exact hq' (-a) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
  · rw [polar_symm,polar_add,polar_scale,polar_symm q p]
    change polar p q + -(polar p q / disc p)*disc p = 0
    rw [neg_mul,div_mul_cancel₀ _ hn,add_neg_cancel]

private lemma disc_zero {K : Type} [Field K] {p : Quad K} (h : p = 0) : disc p = 0 := by simp [h,disc,polar]

private lemma orthogonal {K : Type} [Field K] {p q : Quad K} (ho : polar p q = 0) (a b : AC K) :
    disc (a • p + b • q) = a^2 * disc p + b^2 * disc q := by
  rw [disc_add,disc_scale,disc_scale,polar_scale,polar_symm p,polar_scale,
    polar_symm q p,ho,mul_zero,mul_zero,mul_zero,add_zero]

private lemma perp {K : Type} [Field K] {p q : Quad K} (a b : AC K) :
    polar (a • p + b • q) (wr p q) = 0 := by
  rw [polar_add,polar_scale,polar_scale,polar_symm p,polar_symm q,wr_left,wr_right]
  ring

private lemma independent {K : Type} [Field K] {p q : Quad K} (hp : disc p ≠ 0) (hq : disc q ≠ 0)
    (ho : polar p q = 0) (a b c : AC K)
    (he : a • p + b • q + c • wr p q = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have eq (r : Quad K) : a*polar p r + b*polar q r + c*polar (wr p q) r = 0 := by
    rw [← polar_scale,← polar_scale,← polar_scale,← polar_add,← polar_add,he]
    simp [polar]
  have ep := eq p
  have eq' := eq q
  have eu := eq (wr p q)
  rw [polar_symm q p,ho,wr_left,mul_zero,mul_zero,add_zero,add_zero] at ep
  rw [ho,wr_right,mul_zero,mul_zero,zero_add,add_zero] at eq'
  rw [polar_symm p,polar_symm q,wr_left,wr_right,mul_zero,mul_zero,zero_add,zero_add] at eu
  have hu : disc (wr p q) ≠ 0 := by
    rw [disc_wr,ho,zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hp hq)
  exact ⟨(mul_eq_zero.mp ep).resolve_right hp,(mul_eq_zero.mp eq').resolve_right hq,
    (mul_eq_zero.mp eu).resolve_right hu⟩

private lemma k_mem {K : Type} [Field K] (v : Chart K) (x : K) :
    base (algebraMap K (AC K) x) ∈ coords v := by
  rw [← IsScalarTower.algebraMap_apply K (AC K) (Geo K)]
  exact IntermediateField.algebraMap_mem _ _

private lemma anisotropic {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    (hc : constants (coords v)) (hs : ¬ splits (coords v)) (i : Fin 2) (hi : diff (v i) ≠ 0)
    {p q : Quad K} (hp : Defined v (diff (v i)) p) (hq : Defined v (diff (v i)) q)
    (dp : disc p ≠ 0) (dq : disc q ≠ 0) (ho : polar p q = 0)
    (x y z : K) (he : -(algebraMap K (AC K) x) ^ 2 + disc p * (algebraMap K (AC K) y) ^ 2 +
      disc q * (algebraMap K (AC K) z) ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  let a := algebraMap K (AC K) z * disc q
  let b := algebraMap K (AC K) y * disc p
  let c := algebraMap K (AC K) x
  let r := a • p + b • q + c • wr p q
  have ha : base a ∈ coords v := by
    rw [show a = algebraMap K (AC K) z * disc q from rfl, map_mul]
    exact mul_mem (k_mem v _) (defined_disc hv i hi hq)
  have hb : base b ∈ coords v := by
    unfold b
    rw [map_mul]
    exact mul_mem (k_mem v _) (defined_disc hv i hi hp)
  have hr : Defined v (diff (v i)) r :=
    ((hp.scale ha).add (hq.scale hb)).add ((defined_wr hv i hi hp hq).scale (k_mem v x))
  have dr : disc r = 0 := by
    unfold r
    rw [← one_smul (AC K) (a • p + b • q), orthogonal (perp a b), orthogonal ho, disc_wr, ho]
    unfold a b c
    linear_combination disc p * disc q * he
  have hr0 : r = 0 := Classical.byContradiction fun hn => nonsplit_disc hv hc hs i hi hr hn dr
  obtain ⟨h1, h2, h3⟩ := independent dp dq ho a b c hr0
  have inj := (algebraMap K (AC K)).injective
  have hx : x = 0 := inj (h3.trans (map_zero _).symm)
  have hy : y = 0 := inj (((mul_eq_zero.mp h2).resolve_right dp).trans (map_zero _).symm)
  have hz : z = 0 := inj (((mul_eq_zero.mp h1).resolve_right dq).trans (map_zero _).symm)
  exact ⟨hx, hy, hz⟩

lemma obstruction {K : Type} [Field K] [CharZero K] {v : Chart K} (hv : full v)
    (hc : constants (coords v)) (hs : ¬ splits (coords v)) : obstructs (coords v) := by
  obtain ⟨i, hi⟩ := diff_some hv
  obtain ⟨p, q, hp, hq, dp, dq, ho⟩ := frame hv hc hs i hi
  obtain ⟨r, hr⟩ := hc _ (defined_disc hv i hi hp)
  obtain ⟨s, hs'⟩ := hc _ (defined_disc hv i hi hq)
  refine ⟨r, s, value (wr p q) / value p, value q / value p,
    ratio_mem hi hp (defined_wr hv i hi hp hq), ratio_mem hi hp hq, ?_, ?_⟩
  · intro x y z he
    apply anisotropic hv hc hs i hi hp hq dp dq ho
    have e' := congrArg (algebraMap K (AC K)) he
    rwa [map_add, map_add, map_neg, map_pow, map_mul, map_pow, map_mul, map_pow,
      hr, hs', map_zero] at e'
  · have eq := value_wr p q
    rw [ho, map_zero, mul_zero, zero_mul, zero_mul, sub_zero] at eq
    have nz := value_ne (show p ≠ 0 from fun h => dp (disc_zero h))
    have hrG : algebraMap K (Geo K) r = base (disc p) := by
      rw [← hr, IsScalarTower.algebraMap_apply K (AC K) (Geo K)]
    have hsG : algebraMap K (Geo K) s = base (disc q) := by
      rw [← hs', IsScalarTower.algebraMap_apply K (AC K) (Geo K)]
    rw [hrG, hsG, div_pow, div_pow, eq]
    field_simp [nz]
    ring

private lemma res_zero_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    {w : {w : Subalgebra K F // w ≠ ⊤ ∧ ∀ x : F, x ∈ w ∨ x⁻¹ ∈ w}}
    (ρ : w.1 →ₐ[K] K) {x : F} (hx : x ∉ w.1) :
    ρ ⟨x⁻¹, (w.2.2 x).resolve_left hx⟩ = 0 := by
  let z : w.1 := ⟨x⁻¹, (w.2.2 x).resolve_left hx⟩
  change ρ z = 0
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ w.1.zero_mem)
  have hnz : (z : F) ≠ 0 := inv_ne_zero hx0
  have hni : (z : F)⁻¹ ∉ w.1 := by simpa [z] using hx
  by_contra hn
  let q := algebraMap K F (ρ z)
  have hq : q ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hn
  have iq : q⁻¹ ∈ w.1 := by
    unfold q
    rw [← map_inv₀]
    exact w.1.algebraMap_mem _
  let u : w.1 := z - algebraMap K w.1 (ρ z)
  have eq : (u : F) = (z : F) - q := rfl
  have hu : ρ u = 0 := by simp [u]
  have hnu : (u : F) ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp (eq.symm.trans he)
    apply hni
    rw [e]
    exact iq
  rcases w.2.2 ((z : F) / (u : F)) with hr | hr
  · have iu : (u : F)⁻¹ ∈ w.1 := by
      have e : (u : F)⁻¹ = ((z : F) / (u : F) - 1) * q⁻¹ := by
        field_simp
        rw [eq]
        ring
      rw [e]
      exact w.1.mul_mem (w.1.sub_mem hr w.1.one_mem) iq
    let a : w.1 := ⟨_, iu⟩
    have e : u * a = 1 := Subtype.ext (mul_inv_cancel₀ hnu)
    have p := congrArg ρ e
    rw [map_mul, hu, zero_mul, map_one] at p
    exact zero_ne_one p
  · rw [inv_div] at hr
    apply hni
    have e : (z : F)⁻¹ = (1 - (u : F) / (z : F)) * q⁻¹ := by
      field_simp
      rw [eq]
      ring
    rw [e]
    exact w.1.mul_mem (w.1.sub_mem w.1.one_mem hr) iq

lemma place_excludes_obstructs {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (f : MvPolynomial (Fin 2) K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AC K)) f))
    (v : Chart K) (hv : aeval v f = 0) (ht : ∃ i, Transcendental (AC K) (v i))
    (x₀ y₀ : F) (hxy : aeval ![x₀, y₀] f = 0) (htF : ¬ (IsAlgebraic K x₀ ∧ IsAlgebraic K y₀))
    (w : {w : Subalgebra K F // w ≠ ⊤ ∧ ∀ x : F, x ∈ w ∨ x⁻¹ ∈ w})
    (ρ : w.1 →ₐ[K] K) (hob : obstructs (coords v)) : False := by
  have hf : Irreducible f := irred_of_map f hi
  let A := MvPolynomial (Fin 2) K
  let I : Ideal A := Ideal.span {f}
  have : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  let vsub : Fin 2 → coords v := fun i => ⟨v i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hvsub : aeval vsub f = 0 := by
    apply Subtype.ext
    change (coords v).val (aeval vsub f) = 0
    rw [comp_aeval_apply]
    exact hv
  let f₁ : (A ⧸ I) →ₐ[K] coords v := Ideal.Quotient.liftₐ I (aeval vsub) (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hvsub, zero_mul])
  have hf₁_inj : Function.Injective f₁ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    apply plane_kernel f v hf hv
    · obtain ⟨i, hti⟩ := ht
      exact ⟨i, fun ha => hti (change_field (AlgHom.id K (Geo K)) ha)⟩
    · have hq : aeval vsub q = 0 := hz
      have hq' := congrArg (coords v).val hq
      rwa [comp_aeval_apply, map_zero] at hq'
  let f₂ : (A ⧸ I) →ₐ[K] F := Ideal.Quotient.liftₐ I (aeval ![x₀, y₀]) (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hxy, zero_mul])
  have hf₂_inj : Function.Injective f₂ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    apply plane_kernel f ![x₀, y₀] hf hxy
    · by_contra! h
      exact htF ⟨not_not.mp (h 0), not_not.mp (h 1)⟩
    · exact hz
  let Q := FractionRing (A ⧸ I)
  let g₁ : Q →ₐ[K] coords v := IsFractionRing.liftAlgHom hf₁_inj
  have hgl (q : A ⧸ I) : g₁ (algebraMap (A ⧸ I) Q q) = f₁ q :=
    IsFractionRing.lift_algebraMap (g := f₁.toRingHom) hf₁_inj q
  have hg₁_surj : Function.Surjective g₁ := by
    rintro ⟨z, hz⟩
    obtain ⟨n, d, hnd⟩ := (IntermediateField.mem_adjoin_range_iff K v z).mp hz
    by_cases hd : aeval v d = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp [hnd, hd]
    · refine ⟨algebraMap (A ⧸ I) Q (Ideal.Quotient.mk I n) /
        algebraMap (A ⧸ I) Q (Ideal.Quotient.mk I d), Subtype.ext ?_⟩
      rw [map_div₀, hgl, hgl]
      have hval (p : A) : (f₁ (Ideal.Quotient.mk I p) : Geo K) = aeval v p := by
        change (coords v).val (aeval vsub p) = aeval v p
        rw [comp_aeval_apply]
        rfl
      change (f₁ (Ideal.Quotient.mk I n) : Geo K) / (f₁ (Ideal.Quotient.mk I d) : Geo K) = z
      rw [hval, hval, hnd]
  let g₂ : Q →ₐ[K] F := IsFractionRing.liftAlgHom hf₂_inj
  let φ : coords v →ₐ[K] F :=
    g₂.comp (AlgEquiv.ofBijective g₁ ⟨g₁.injective, hg₁_surj⟩).symm.toAlgHom
  obtain ⟨r, s, X, Y, hX, hY, haniso, hconic⟩ := hob
  have hconic_sub : -(⟨X, hX⟩ : coords v) ^ 2 + algebraMap K (coords v) r * ⟨Y, hY⟩ ^ 2 +
      algebraMap K (coords v) s = 0 := Subtype.ext hconic
  let xF : F := φ ⟨X, hX⟩
  let yF : F := φ ⟨Y, hY⟩
  have hconicF : -xF ^ 2 + algebraMap K F r * yF ^ 2 + algebraMap K F s = 0 := by
    simpa only [xF, yF, map_add, map_neg, map_mul, map_pow, AlgHom.commutes, map_zero]
      using congrArg φ hconic_sub
  have case2 (hnx : xF ∉ w.1) (hyx : yF / xF ∈ w.1) : False := by
    have hx0 : xF ≠ 0 := fun e => hnx (e.symm ▸ w.1.zero_mem)
    have hxinv : xF⁻¹ ∈ w.1 := (w.2.2 xF).resolve_left hnx
    have heq : -(1 : F) + algebraMap K F r * (yF / xF) ^ 2 +
        algebraMap K F s * (xF⁻¹) ^ 2 = 0 := by
      field_simp [hx0]
      linear_combination hconicF
    have hsub : -(1 : w.1) + algebraMap K w.1 r * (⟨yF / xF, hyx⟩ : w.1) ^ 2 +
        algebraMap K w.1 s * (⟨xF⁻¹, hxinv⟩ : w.1) ^ 2 = 0 := Subtype.ext heq
    have hρ := congrArg ρ hsub
    simp only [map_add, map_neg, map_mul, map_pow, map_one, map_zero, AlgHom.commutes,
      Algebra.algebraMap_self_apply, res_zero_inv ρ hnx] at hρ
    have h0 := (haniso 1 (ρ ⟨yF / xF, hyx⟩) 0 (by simpa using hρ)).1
    exact one_ne_zero h0
  have case3 (hny : yF ∉ w.1) (hxy' : xF / yF ∈ w.1) : False := by
    have hy0 : yF ≠ 0 := fun e => hny (e.symm ▸ w.1.zero_mem)
    have hyinv : yF⁻¹ ∈ w.1 := (w.2.2 yF).resolve_left hny
    have heq : -(xF / yF) ^ 2 + algebraMap K F r * 1 +
        algebraMap K F s * (yF⁻¹) ^ 2 = 0 := by
      field_simp [hy0]
      linear_combination hconicF
    have hsub : -(⟨xF / yF, hxy'⟩ : w.1) ^ 2 + algebraMap K w.1 r * 1 +
        algebraMap K w.1 s * (⟨yF⁻¹, hyinv⟩ : w.1) ^ 2 = 0 := Subtype.ext heq
    have hρ := congrArg ρ hsub
    simp only [map_add, map_neg, map_mul, map_pow, map_one, map_zero, AlgHom.commutes,
      Algebra.algebraMap_self_apply, res_zero_inv ρ hny] at hρ
    have h0 := (haniso (ρ ⟨xF / yF, hxy'⟩) 1 0 (by simpa using hρ)).2.1
    exact one_ne_zero h0
  by_cases hx : xF ∈ w.1
  · by_cases hy : yF ∈ w.1
    · have hsub : -(⟨xF, hx⟩ : w.1) ^ 2 + algebraMap K w.1 r * (⟨yF, hy⟩ : w.1) ^ 2 +
          algebraMap K w.1 s = 0 := Subtype.ext hconicF
      have hρ := congrArg ρ hsub
      simp only [map_add, map_neg, map_mul, map_pow, map_zero, AlgHom.commutes,
        Algebra.algebraMap_self_apply] at hρ
      have h0 := (haniso (ρ ⟨xF, hx⟩) (ρ ⟨yF, hy⟩) 1 (by simpa using hρ)).2.2
      exact one_ne_zero h0
    · exact case3 hy (by rw [div_eq_mul_inv]; exact w.1.mul_mem hx ((w.2.2 yF).resolve_left hy))
  · by_cases hy : yF ∈ w.1
    · exact case2 hx (by rw [div_eq_mul_inv]; exact w.1.mul_mem hy ((w.2.2 xF).resolve_left hx))
    · rcases w.2.2 (yF / xF) with h | h
      · exact case2 hx h
      · rw [inv_div] at h
        exact case3 hy h

lemma split_to_ratFunc {K : Type} [Field K] (f : MvPolynomial (Fin 2) K)
    {v : Chart K} (h : aeval v f = 0) (ht : ∃ i, Transcendental (AC K) (v i))
    (hs : splits (coords v)) :
    ∃ w₀ w₁ : RatFunc K, aeval ![w₀, w₁] f = 0 ∧ ¬ (IsAlgebraic K w₀ ∧ IsAlgebraic K w₁) := by
  obtain ⟨z, hz, he⟩ := hs
  obtain ⟨G, hG⟩ := simple_map z hz
  have mem (i : Fin 2) : v i ∈ IntermediateField.adjoin K {z} := by
    rw [← he]
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  choose w gw using fun i => hG (v i) (mem i)
  refine ⟨w 0, w 1, ?_, ?_⟩
  · apply G.injective
    change G _ = G 0
    rw [comp_aeval_apply, map_zero]
    have heq : (fun i => G (![w 0, w 1] i)) = v := by
      funext i
      fin_cases i
      · exact gw 0
      · exact gw 1
    rw [heq]
    exact h
  · rintro ⟨h0, h1⟩
    obtain ⟨i, hi⟩ := ht
    apply hi
    rw [← gw]
    have hw : IsAlgebraic K (w i) := by fin_cases i <;> assumption
    exact change_field G hw

private lemma clear_denom_ratFunc {K : Type} [Field K] (terms : List (K × ℕ × ℕ)) (D : ℕ)
    (hD : ∀ t ∈ terms, t.2.1 ≤ D ∧ t.2.2 ≤ D)
    (n₀ d₀ n₁ d₁ : Polynomial K) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K)
      (terms.map fun t => Polynomial.C t.1 * n₀ ^ t.2.1 * d₀ ^ (D - t.2.1) *
        n₁ ^ t.2.2 * d₁ ^ (D - t.2.2)).sum =
    (algebraMap (Polynomial K) (RatFunc K) d₀) ^ D *
      (algebraMap (Polynomial K) (RatFunc K) d₁) ^ D *
      aeval ![algebraMap (Polynomial K) (RatFunc K) n₀ / algebraMap (Polynomial K) (RatFunc K) d₀,
        algebraMap (Polynomial K) (RatFunc K) n₁ / algebraMap (Polynomial K) (RatFunc K) d₁]
        (terms.map fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
          MvPolynomial.X 1 ^ t.2.2).sum := by
  have hD₀ : algebraMap (Polynomial K) (RatFunc K) d₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hd₀
  have hD₁ : algebraMap (Polynomial K) (RatFunc K) d₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hd₁
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, mul_add]
    rw [ih (fun u hu => hD u (List.mem_cons.mpr (Or.inr hu)))]
    congr 1
    obtain ⟨h1, h2⟩ := hD t (List.mem_cons.mpr (Or.inl rfl))
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_pow]
    have hC : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C t.1) =
        algebraMap K (RatFunc K) t.1 :=
      (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) t.1).symm
    rw [hC]
    have hp₀ : (algebraMap (Polynomial K) (RatFunc K) d₀) ^ D =
        (algebraMap (Polynomial K) (RatFunc K) d₀) ^ t.2.1 *
        (algebraMap (Polynomial K) (RatFunc K) d₀) ^ (D - t.2.1) := by
      rw [← pow_add, Nat.add_sub_cancel' h1]
    have hp₁ : (algebraMap (Polynomial K) (RatFunc K) d₁) ^ D =
        (algebraMap (Polynomial K) (RatFunc K) d₁) ^ t.2.2 *
        (algebraMap (Polynomial K) (RatFunc K) d₁) ^ (D - t.2.2) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hp₀, hp₁]
    field_simp [hD₀, hD₁]

private lemma eval_clear_denom {K : Type} [Field K] (terms : List (K × ℕ × ℕ)) (D : ℕ)
    (hD : ∀ t ∈ terms, t.2.1 ≤ D ∧ t.2.2 ≤ D)
    (n₀ d₀ n₁ d₁ : Polynomial K) (c : K) (hd₀ : d₀.eval c ≠ 0) (hd₁ : d₁.eval c ≠ 0) :
    (terms.map fun t : K × ℕ × ℕ => Polynomial.C t.1 * n₀ ^ t.2.1 * d₀ ^ (D - t.2.1) *
      n₁ ^ t.2.2 * d₁ ^ (D - t.2.2)).sum.eval c =
    (d₀.eval c) ^ D * (d₁.eval c) ^ D *
      (terms.map fun t : K × ℕ × ℕ => t.1 * (n₀.eval c / d₀.eval c) ^ t.2.1 *
        (n₁.eval c / d₁.eval c) ^ t.2.2).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, mul_add]
    rw [ih (fun u hu => hD u (List.mem_cons.mpr (Or.inr hu)))]
    congr 1
    obtain ⟨h1, h2⟩ := hD t (List.mem_cons.mpr (Or.inl rfl))
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, div_pow]
    have hp₀ : (d₀.eval c) ^ D = (d₀.eval c) ^ t.2.1 * (d₀.eval c) ^ (D - t.2.1) := by
      rw [← pow_add, Nat.add_sub_cancel' h1]
    have hp₁ : (d₁.eval c) ^ D = (d₁.eval c) ^ t.2.2 * (d₁.eval c) ^ (D - t.2.2) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hp₀, hp₁]
    field_simp [hd₀, hd₁]

private lemma nonconst_of_transcendental {K : Type} [Field K] (w : RatFunc K)
    (ht : Transcendental K w) (α : K) : w.num - Polynomial.C α * w.denom ≠ 0 := by
  intro h0
  have he : w.num = Polynomial.C α * w.denom := sub_eq_zero.mp h0
  have hd : algebraMap (Polynomial K) (RatFunc K) w.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
      (RatFunc.denom_ne_zero w)
  have hC : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C α) = algebraMap K (RatFunc K) α :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) α).symm
  have hw : w = algebraMap K (RatFunc K) α := by
    rw [← RatFunc.num_div_denom w, he, map_mul, mul_div_cancel_right₀ _ hd, hC]
  exact ht (hw ▸ isAlgebraic_algebraMap α)

private lemma infinite_image_rat {K : Type} [Field K] [CharZero K]
    (n d e : Polynomial K) (hd : d ≠ 0) (he : e ≠ 0)
    (hnc : ∀ α : K, n - Polynomial.C α * d ≠ 0) :
    {α : K | ∃ c : K, d.eval c ≠ 0 ∧ e.eval c ≠ 0 ∧ n.eval c / d.eval c = α}.Infinite := by
  classical
  intro hfin
  let bad : Finset K := (d * e).roots.toFinset
  let fib : K → Finset K := fun α => (n - Polynomial.C α * d).roots.toFinset
  let U : Finset K := bad ∪ hfin.toFinset.biUnion fib
  have hne : ∃ c : K, c ∉ U := by
    by_contra! hall
    exact Set.infinite_univ (U.finite_toSet.subset fun c _ => hall c)
  obtain ⟨c, hc⟩ := hne
  have hde : (d * e).eval c ≠ 0 := by
    intro h0
    apply hc
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
    exact (Polynomial.mem_roots (mul_ne_zero hd he)).mpr h0
  have hdc : d.eval c ≠ 0 := left_ne_zero_of_mul (by simpa [Polynomial.eval_mul] using hde)
  have hec : e.eval c ≠ 0 := right_ne_zero_of_mul (by simpa [Polynomial.eval_mul] using hde)
  let α := n.eval c / d.eval c
  have hα : α ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨c, hdc, hec, rfl⟩
  apply hc
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α, hα, Multiset.mem_toFinset.mpr ?_⟩)
  rw [Polynomial.mem_roots (hnc α), Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, α]
  rw [div_mul_cancel₀ _ hdc, sub_self]

lemma ratFunc_to_infinite {K : Type} [Field K] [CharZero K]
    (terms : List (K × ℕ × ℕ)) (w₀ w₁ : RatFunc K)
    (hw : aeval ![w₀, w₁]
      (terms.map fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2).sum = 0)
    (htr : ¬ (IsAlgebraic K w₀ ∧ IsAlgebraic K w₁)) :
    {u : K × K | (terms.map fun t => t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2).sum = 0}.Infinite := by
  let n₀ := w₀.num
  let d₀ := w₀.denom
  let n₁ := w₁.num
  let d₁ := w₁.denom
  have hd₀ : d₀ ≠ 0 := RatFunc.denom_ne_zero w₀
  have hd₁ : d₁ ≠ 0 := RatFunc.denom_ne_zero w₁
  let D : ℕ := (terms.map fun t => t.2.1 + t.2.2).sum
  have hD : ∀ t ∈ terms, t.2.1 ≤ D ∧ t.2.2 ≤ D := by
    suffices h : ∀ (L : List (K × ℕ × ℕ)) (t : K × ℕ × ℕ), t ∈ L →
        t.2.1 + t.2.2 ≤ (L.map fun u => u.2.1 + u.2.2).sum by
      intro t ht
      have hle := h terms t ht
      exact ⟨le_trans (Nat.le_add_right _ _) hle, le_trans (Nat.le_add_left _ _) hle⟩
    intro L
    induction L with
    | nil => intro _ ht; cases ht
    | cons u us ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · simp only [List.map_cons, List.sum_cons]; exact Nat.le_add_right _ _
      · simp only [List.map_cons, List.sum_cons]
        exact le_trans (ih t hmem) (Nat.le_add_left _ _)
  let Pclear : Polynomial K :=
    (terms.map fun t => Polynomial.C t.1 * n₀ ^ t.2.1 * d₀ ^ (D - t.2.1) *
      n₁ ^ t.2.2 * d₁ ^ (D - t.2.2)).sum
  have hPclear : Pclear = 0 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_zero]
    have hc := clear_denom_ratFunc terms D hD n₀ d₀ n₁ d₁ hd₀ hd₁
    rw [RatFunc.num_div_denom w₀, RatFunc.num_div_denom w₁, hw, mul_zero] at hc
    exact hc
  have hmem : ∀ c : K, d₀.eval c ≠ 0 → d₁.eval c ≠ 0 →
      (n₀.eval c / d₀.eval c, n₁.eval c / d₁.eval c) ∈
        {u : K × K | (terms.map fun t => t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2).sum = 0} := by
    intro c hc₀ hc₁
    have he := eval_clear_denom terms D hD n₀ d₀ n₁ d₁ c hc₀ hc₁
    have h0 : Pclear.eval c = 0 := by rw [hPclear, Polynomial.eval_zero]
    change Pclear.eval c = _ at he
    rw [h0] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (pow_ne_zero D hc₀) (pow_ne_zero D hc₁))
  by_cases h0 : IsAlgebraic K w₀
  · have ht₁ : Transcendental K w₁ := fun h1 => htr ⟨h0, h1⟩
    have hinf := infinite_image_rat n₁ d₁ d₀ hd₁ hd₀ (nonconst_of_transcendental w₁ ht₁)
    intro hfin
    apply hinf
    refine (hfin.image Prod.snd).subset ?_
    rintro α ⟨c, hc₁, hc₀, rfl⟩
    exact ⟨(n₀.eval c / d₀.eval c, n₁.eval c / d₁.eval c), hmem c hc₀ hc₁, rfl⟩
  · have ht₀ : Transcendental K w₀ := h0
    have hinf := infinite_image_rat n₀ d₀ d₁ hd₀ hd₁ (nonconst_of_transcendental w₀ ht₀)
    intro hfin
    apply hinf
    refine (hfin.image Prod.fst).subset ?_
    rintro α ⟨c, hc₀, hc₁, rfl⟩
    exact ⟨(n₀.eval c / d₀.eval c, n₁.eval c / d₁.eval c), hmem c hc₀ hc₁, rfl⟩

end FieldSmoothRatInf

end

theorem Conjectures.CenterManuscripts.FieldSmoothRationalInfinite : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Par a p → (Z a p).Nonempty → (Z a p).Infinite) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi K _ _ a l hl p hAbs hSm hPar hNE
  obtain ⟨u, hu⟩ := hNE
  obtain ⟨F, hF, hK, hR, hT, hD, x₀, y₀, ⟨hxy, htF⟩, hcover⟩ :=
    Conjectures.CenterManuscripts.FieldPlaceAffineModel K a l hl p hAbs hSm
  let : Field F := hF
  let : Algebra K F := hK
  obtain ⟨w, ρ, -, -, -, -⟩ := hcover u hu
  obtain ⟨v, hv, hfull, ht⟩ := FieldSmoothRatInf.normalize (H a p) hPar
  have hconst := FieldSmoothRatInf.constants_eq (H a p) hAbs hv ht
  have hsplit : FieldSmoothRatInf.splits (FieldSmoothRatInf.coords v) := by
    by_contra hns
    have hob := FieldSmoothRatInf.obstruction hfull hconst hns
    exact FieldSmoothRatInf.place_excludes_obstructs (H a p) hAbs v hv ht x₀ y₀ hxy htF w ρ hob
  obtain ⟨w₀, w₁, hw, htr⟩ := FieldSmoothRatInf.split_to_ratFunc (H a p) hv ht hsplit
  have hinf := FieldSmoothRatInf.ratFunc_to_infinite (p.map fun t => (val a t.1, t.2.1, t.2.2)) w₀ w₁
    (by
      have hmap : ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
          MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).sum = H a p := by
        simp [H, List.map_map, Function.comp_def]
      rw [hmap]
      exact hw) htr
  have hZ : {u : K × K | ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
      t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2).sum = 0} = Z a p := by
    ext u
    simp [Z, List.map_map, Function.comp_def]
  rwa [hZ] at hinf
