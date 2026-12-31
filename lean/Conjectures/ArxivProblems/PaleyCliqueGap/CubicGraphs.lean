import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Norm

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Killing the highest coefficients gives a quantitative low-degree vector. -/
theorem low_degree {n : ℕ} (f : V →ₗ[K] K[X]) (hi : Function.Injective f)
    (hne : ∃ v : V, f v ≠ 0) (hb : ∀ v, (f v).natDegree ≤ n) :
    ∃ v, f v ≠ 0 ∧ (f v).natDegree + finrank K V ≤ n+1 := by
  classical
  obtain ⟨w, hw⟩ := hne
  let _ : Nontrivial V := ⟨⟨w, 0, fun h => hw (by rw [h, map_zero])⟩⟩
  let r := finrank K V - 1
  let h : V →ₗ[K] Fin r → K := LinearMap.pi fun i => (lcoeff K (n - i.val)).comp f
  have hne' : LinearMap.ker h ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Fintype.card_fin]
    have hp := Module.finrank_pos (R := K) (M := V)
    unfold r
    omega
  obtain ⟨v, hv, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  have hn : f v ≠ 0 := (map_ne_zero_iff _ hi).mpr hz
  refine ⟨v, hn, ?_⟩
  by_contra! hd
  have hl := hb v
  have hlt : n - (f v).natDegree < r := by unfold r; omega
  have he := congrFun (LinearMap.mem_ker.mp hv) ⟨_, hlt⟩
  change (f v).coeff (n - (n - (f v).natDegree)) = 0 at he
  rw [Nat.sub_sub_self hl] at he
  exact leadingCoeff_ne_zero.mpr hn he

omit [Module.Finite K V] in
lemma maximal_degree {n : ℕ} (f : V →ₗ[K] K[X])
    (hne : ∃ v : V, f v ≠ 0) (hb : ∀ v, (f v).natDegree ≤ n) :
    ∃ v, f v ≠ 0 ∧ ∀ w, (f w).natDegree ≤ (f v).natDegree := by
  classical
  let P (m : ℕ) := ∃ v, f v ≠ 0 ∧ (f v).natDegree = m
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, he⟩ := Nat.findGreatest_spec (P := P) (hb v) ⟨v, hv, rfl⟩
  refine ⟨w, hw, fun u => ?_⟩
  by_cases hu : f u = 0
  · simp [hu]
  rw [he]
  exact Nat.le_findGreatest (hb u) ⟨u, hu, rfl⟩

def wedge {R : Type*} [CommRing R] (a b c d : R) := a*d - b*c

/-- In an M-dimensional space of two-column rows, some nonzero minor
loses at least M−2 degrees relative to the common upper bound. -/
theorem small_wedge {n D : ℕ} (f g : V →ₗ[K] K[X])
    (hinj : ∀ r, f r = 0 → g r = 0 → r = 0)
    (hex : ∃ r s, wedge (f r) (g r) (f s) (g s) ≠ 0)
    (hb : ∀ r, (f r).natDegree ≤ n)
    (hd : ∀ r s, (wedge (f r) (g r) (f s) (g s)).natDegree ≤ D) :
    ∃ r s, wedge (f r) (g r) (f s) (g s) ≠ 0 ∧
      (wedge (f r) (g r) (f s) (g s)).natDegree + finrank K V ≤ D + 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := hex
  have hne : ∃ r, f r ≠ 0 := by
    by_contra! h
    exact hxy (by simp [wedge, h])
  obtain ⟨a, ha, ham⟩ := maximal_degree f hne hb
  let δ : V →ₗ[K] K[X] := f a • g - g a • f
  have hδ (v) : δ v = wedge (f a) (g a) (f v) (g v) := rfl
  have hδn : ∃ r, δ r ≠ 0 := by
    by_contra! h
    apply mul_ne_zero ha hxy
    calc
      _ = f x * δ y - f y * δ x := by rw [hδ, hδ]; unfold wedge; ring
      _ = 0 := by rw [h, h]; ring
  let φ := f.domRestrict (LinearMap.ker δ)
  have hφ : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hh : f v.val = 0 := hv
    have he := LinearMap.mem_ker.mp v.property
    rw [hδ, wedge, hh, mul_zero, sub_zero] at he
    exact Subtype.ext (hinj _ hh ((mul_eq_zero.mp he).resolve_left ha))
  have hφn : ∃ v, φ v ≠ 0 :=
    ⟨⟨a, LinearMap.mem_ker.mpr (by rw [hδ, wedge, mul_comm, sub_self])⟩, ha⟩
  obtain ⟨⟨r,hr⟩,hrn,hdr⟩ := low_degree φ hφ hφn (n := (f a).natDegree)
    (fun v => ham v.val)
  change f r ≠ 0 at hrn
  change (f r).natDegree + _ ≤ _ at hdr
  obtain ⟨v, hv⟩ := hδn
  have hrange : ∃ v : LinearMap.range δ, v.val ≠ 0 := ⟨⟨δ v, ⟨v,rfl⟩⟩, hv⟩
  obtain ⟨⟨_,⟨s,rfl⟩⟩,hs,hds⟩ := low_degree (LinearMap.range δ).subtype
    Subtype.val_injective hrange (n := D) (by
      rintro ⟨_,⟨w,rfl⟩⟩
      exact hd a w)
  change δ s ≠ 0 at hs
  change (δ s).natDegree + _ ≤ _ at hds
  have he : f a * wedge (f r) (g r) (f s) (g s) = f r * δ s := by
    have hh := LinearMap.mem_ker.mp hr
    rw [hδ, wedge] at hh
    rw [hδ]
    unfold wedge
    linear_combination -f s * hh
  have hn := mul_ne_zero hrn hs
  rw [← he] at hn
  have hw := (mul_ne_zero_iff.mp hn).2
  refine ⟨r, s, hw, ?_⟩
  have hdeg := congrArg Polynomial.natDegree he
  rw [natDegree_mul ha hw, natDegree_mul hrn hs] at hdeg
  have hdim := LinearMap.finrank_range_add_finrank_ker δ
  omega


end PaleyClass.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

variable {ι : Type*}

/-- Collapse the second variable by Y = X^n. -/
def collapse (n : ℕ) : K[X][Y] →+* K[X] := evalRingHom (X ^ n)

lemma collapse_C (n : ℕ) (P : K[X]) : collapse n (C P) = P := eval_C

lemma collapse_X (n : ℕ) : collapse n (Y : K[X][Y]) = X^n := eval_X

lemma collapse_eval (n : ℕ) (P : K[X][Y]) (a : K) :
    (collapse n P).eval a = P.evalEval a (a ^ n) := by
  change (P.eval (X^n)).eval a = _
  have h := eval₂_at_apply (p := P) (evalRingHom a) (X^n)
  rw [← map_evalRingHom_eval, eval_map]
  simpa only [coe_evalRingHom, eval_X_pow] using h.symm

lemma collapse_degree (n : ℕ) (P : K[X][Y]) :
    (collapse n P).natDegree ≤ xdeg P + n * P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _), map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul, collapse_C, map_pow, collapse_X, ← pow_mul]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact Nat.add_le_add (coeff_bound _ _) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma collapse_inj₀ {n : ℕ} {P : K[X][Y]} (h : xdeg P < n) (hz : collapse n P = 0) :
    P = 0 := by
  by_contra hn
  have hv : Y - C (X ^ n) ∣ P := dvd_iff_isRoot.mpr hz
  have hh := natDegree_le_of_dvd (map_dvd swap hv) (by simpa using hn)
  rw [map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact h.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

lemma xdeg_C (P : K[X]) : xdeg (C P) = P.natDegree := by
  rw [xdeg, swap_C, natDegree_map_eq_of_injective C_injective]

lemma xdeg_mul_le (P Q : K[X][Y]) : xdeg (P*Q) ≤ xdeg P + xdeg Q := by
  rw [xdeg, map_mul]
  exact natDegree_mul_le

lemma xdeg_add_le (P Q : K[X][Y]) : xdeg (P+Q) ≤ max (xdeg P) (xdeg Q) := by
  rw [xdeg, map_add]
  exact natDegree_add_le _ _

lemma xdeg_sub_le (P Q : K[X][Y]) : xdeg (P-Q) ≤ max (xdeg P) (xdeg Q) := by
  rw [xdeg, map_sub]
  exact natDegree_sub_le _ _

lemma collapse_inj {n : ℕ} {P Q : K[X][Y]} (hP : xdeg P < n) (hQ : xdeg Q < n)
    (he : collapse n P = collapse n Q) : P = Q := by
  exact sub_eq_zero.mp (collapse_inj₀ ((xdeg_sub_le P Q).trans_lt (max_lt hP hQ))
    (by rw [map_sub, he, sub_self]))


end PaleyClass.Cubic

end

/-!
# The two Frobenius graphs at q = 125

Take the unique irreducible factor involving the linear coordinate. Each
discarded mark costs a degree of the univariate content. The other graph
comes from a coefficient endomorphism followed by interchanging variables.
-/

noncomputable section

namespace PaleyClass.FieldGraph

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K ι : Type*} [Field K]
variable {P F : K[X][Y]} {s : Finset ι} {x y : ι → K}

lemma switch (P : K[X][Y]) (a b : K) :
    (swap P).evalEval a b = P.evalEval b a := by
  simpa only [coe_aevalAeval_eq_evalEval] using aevalAeval_swap a b P

lemma pure (hx : Function.Injective x) (hP : P ≠ 0) (hy : P.natDegree = 0)
    (h : ∀ i ∈ s, P.evalEval (x i) (y i) = 0) : s.card ≤ xdeg P := by
  have eqn := eq_C_of_natDegree_eq_zero hy
  rw [eqn,xdeg,swap_C,natDegree_map_eq_of_injective C_injective]
  by_contra! he
  apply hP
  apply eqn.trans
  apply C_eq_zero.mpr
  have hi : Set.InjOn x ↑s := hx.injOn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi.injective _ (by simpa using he)
  intro i
  have ha := h i i.property
  rwa [eqn,evalEval_C] at ha

lemma pure_left (hy : Function.Injective y) (hP : P ≠ 0) (hx : xdeg P = 0)
    (h : ∀ i ∈ s, P.evalEval (x i) (y i) = 0) : s.card ≤ P.natDegree := by
  have hs : ∀ i ∈ s, (swap P).evalEval (y i) (x i) = 0 := by
    intro i hi
    rw [switch,h i hi]
  simpa only [xdeg,swap_swap_apply] using pure hy ((map_ne_zero_iff _ swap.injective).mpr hP) hx hs

lemma left_factor (hP : P ≠ 0) (hx : xdeg P = 1) :
    ∃ F Q : K[X][Y], P = F*Q ∧ Irreducible F ∧ xdeg F = 1 ∧ xdeg Q = 0 ∧ Q ≠ 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    have h : xdeg u = 0 := natDegree_eq_zero_of_isUnit (hu.map swap)
    omega
  | mul a f ha hf ih =>
    have he (P Q : K[X][Y]) (h1 : P ≠ 0) (h2 : Q ≠ 0) :
        xdeg (P*Q) = xdeg P + xdeg Q := by
      rw [xdeg,map_mul,natDegree_mul ((map_ne_zero_iff _ swap.injective).mpr h1)
        ((map_ne_zero_iff _ swap.injective).mpr h2)]
      rfl
    rw [he _ _ hf.ne_zero ha] at hx
    rcases eq_or_ne (xdeg f) 1 with h|h
    · exact ⟨f,a,rfl,hf,h,by omega,ha⟩
    obtain ⟨F,Q,hq,hF,hfx,hqx,hqn⟩ := ih ha (by omega)
    refine ⟨F,f*Q,by rw [hq,mul_left_comm],hF,hfx,?_,mul_ne_zero hf.ne_zero hqn⟩
    rw [he _ _ hf.ne_zero hqn]
    omega

lemma reduce (hy : Function.Injective y) (hP : P ≠ 0) (hx : xdeg P = 1)
    (hs : ∀ i ∈ s, P.evalEval (x i) (y i) = 0) :
    ∃ (F : K[X][Y]) (t : Finset ι), Irreducible F ∧ xdeg F = 1 ∧ F.natDegree ≤ P.natDegree ∧
       (∀ i ∈ t, F.evalEval (x i) (y i) = 0) ∧ s.card + F.natDegree ≤ t.card + P.natDegree := by
  classical
  obtain ⟨F,Q,rfl,hF,hfx,hqx,hq⟩ := left_factor hP hx
  let ok i := F.evalEval (x i) (y i) = 0
  have ho : ∀ i ∈ s.filter (fun i => ¬ok i), Q.evalEval (x i) (y i) = 0 := by
    intro i hi
    obtain ⟨his,hif⟩ := mem_filter.mp hi
    have ht := hs i his
    rw [evalEval_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left hif
  have hlim := pure_left hy hq hqx ho
  have := card_filter_add_card_filter_not (s := s) ok
  rw [natDegree_mul hF.ne_zero hq]
  exact ⟨F,s.filter ok,hF,hfx,by omega,fun _ hi => (mem_filter.mp hi).2,by omega⟩

/-- A polynomial whose Y-derivative vanishes has multiplicity at least
five along any irreducible component with a nonzero Y-derivative. -/
lemma five_dvd [CharP K 5] (hF : Irreducible F) (hd : F.natDegree ≠ 0)
    (hFD : derivative F ≠ 0) (hP : derivative P = 0) (hdiv : F ∣ P) : F^5 ∣ P := by
  have step (i : ℕ) (hi : i < 4) (h : F^(i+1) ∣ P) : F^(i+2) ∣ P := by
    obtain ⟨Q,hq⟩ := h
    have hzero := hP
    rw [hq,derivative_mul,derivative_pow,Nat.add_sub_cancel] at hzero
    have hz : F ∣ C ((i+1 : ℕ) : K[X]) * derivative F * Q := by
      refine ⟨-derivative Q,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero i hF.ne_zero)
      rw [pow_succ] at hzero
      linear_combination hzero
    have hn : C ((i+1 : ℕ) : K[X]) ≠ 0 := by
      rw [Ne,C_eq_zero,CharP.cast_eq_zero_iff K[X] 5]
      omega
    have hh : ¬ F ∣ C ((i+1 : ℕ) : K[X]) := by
      intro h'
      have := natDegree_le_of_dvd h' hn
      rw [natDegree_C] at this
      omega
    have hm : ¬ F ∣ derivative F := fun he =>
      (natDegree_derivative_lt hd).not_ge (natDegree_le_of_dvd he hFD)
    have hdq : F ∣ Q := (hF.prime.dvd_or_dvd hz).resolve_left
      (fun e => (hF.prime.dvd_or_dvd e).elim hh hm)
    rw [hq,pow_succ _ (i+1)]
    exact mul_dvd_mul_left _ hdq
  exact step 3 (by decide) (step 2 (by decide) (step 1 (by decide)
    (step 0 (by decide) (by simpa using hdiv))))

end PaleyClass.FieldGraph

end

/-!
# A Frobenius substitution and its derivative

For (X,Y) = (z,z²⁵), the 625th powers at a mark are (Y,X²⁵).
Substitute them into an irreducible graph F. More than the bidegree
intersection bound forces F to divide the result G. Its derivative
in Y is zero. If that of F were nonzero, F⁵ would divide G. The two
degree bounds would then force equality up to a constant, making
the derivative of F zero after interchanging the coordinates as well.
-/

noncomputable section
namespace PaleyClass.FieldGraph
open Polynomial Polynomial.Bivariate PaleyCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K : Type*} [Field K] [CharP K 5]

def twist (K : Type*) [Field K] [CharP K 5] : K[X] →+* K[X] :=
  (mapRingHom (iterateFrobenius K 5 2)).comp (iterateFrobenius K[X] 5 2)

lemma twist_inj : Function.Injective (twist K) := by
  intro a b h
  rw [twist,RingHom.comp_apply,RingHom.comp_apply] at h
  exact iterateFrobenius_inj K[X] 5 2 (mapPoly_injective (iterateFrobenius_inj K 5 2) h)

lemma twist_apply (p : K[X]) :
    twist K p = (p^25).map (iterateFrobenius K 5 2) := by
  rw [twist,RingHom.comp_apply,iterateFrobenius_def,show 5^2 = 25 by decide,
    coe_mapRingHom]

lemma twist_degree (p : K[X]) : (twist K p).natDegree = 25*p.natDegree := by
  rw [twist_apply]
  rw [natDegree_map_eq_of_injective (iterateFrobenius_inj K 5 2), natDegree_pow]

lemma twist_derivative (p : K[X]) : derivative (twist K p) = 0 := by
  rw [twist_apply]
  rw [derivative_map, derivative_pow, show ((25 : ℕ) : K) = 0 by
    rw [CharP.cast_eq_zero_iff K 5]; decide]
  simp

lemma twist_eval (p : K[X]) (a : K) : (twist K p).eval (a^25) = (p.eval a)^625 := by
  rw [twist_apply]
  let φ := iterateFrobenius K 5 2
  change ((p^25).map φ).eval (φ a) = _
  rw [eval_map_apply,eval_pow]
  change ((p.eval a)^25)^25 = _
  rw [← pow_mul]

lemma transformed_eval (F : K[X][Y]) (a : K) (ha : a^15625 = a) :
    (swap (F.map (twist K))).evalEval a (a^25) = (F.evalEval a (a^25))^625 := by
  let φ := iterateFrobenius K 5 4
  rw [switch]
  change _ = φ (F.evalEval a (a^25))
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [Polynomial.map_add, evalEval_add, evalEval_add, map_add, hF, hG]
  | monomial n p =>
    have heq : φ (a^25) = a := by
      change (a^25)^625 = a
      rw [← pow_mul]
      exact ha
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      evalEval_mul, evalEval_pow, evalEval_X, evalEval_C, twist_eval, evalEval_mul, evalEval_pow,
      evalEval_X, evalEval_C, map_mul, map_pow, heq]
    rfl

lemma transformed_degree {F : K[X][Y]} (hx : xdeg F = 1) :
    (swap (F.map (twist K))).natDegree ≤ 25 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [coeff_swap,coeff_map]
  have h := coeff_bound F j
  exact coeff_eq_zero_of_natDegree_lt (by rw [twist_degree]; omega)

omit [CharP K 5] in
lemma swapped_derivative (F : K[X][Y]) (hd : ∀ j, derivative (F.coeff j) = 0) :
    derivative (swap F) = 0 := by
  ext i j
  rw [coeff_derivative,← Nat.cast_succ,coeff_mul_natCast,coeff_swap]
  have h := congrArg (fun p : K[X] => p.coeff i) (hd j)
  rw [coeff_zero,coeff_zero]
  change (derivative (F.coeff j)).coeff i = (0 : K[X]).coeff i at h
  rw [coeff_derivative,← Nat.cast_succ,coeff_zero] at h
  exact h

lemma transformed_derivative (F : K[X][Y]) :
    derivative (swap (F.map (twist K))) = 0 := by
  apply swapped_derivative
  intro j
  rw [coeff_map,twist_derivative]

lemma force_derivative {F : K[X][Y]} (hf : Irreducible F) (hx : xdeg F = 1)
    (hy : F.natDegree ≠ 0) (hdiv : F ∣ swap (F.map (twist K))) : derivative F = 0 := by
  by_contra hfd
  let G := swap (F.map (twist K))
  have hG : G ≠ 0 := (map_ne_zero_iff _ swap.injective).mpr
    ((map_ne_zero_iff _ (mapPoly_injective twist_inj)).mpr hf.ne_zero)
  have hd : F^5 ∣ G := five_dvd hf hy hfd (transformed_derivative F) hdiv
  have hle := (natDegree_le_of_dvd hd hG).trans (transformed_degree hx)
  rw [natDegree_pow] at hle
  obtain ⟨H,hH⟩ := hd
  have he : F.map (twist K) = (swap F)^5 * swap H := by
    rw [← map_pow, ← map_mul, ← hH]
    exact (swap_swap_apply _).symm
  have hn := (map_ne_zero_iff _ swap.injective).mpr (right_ne_zero_of_mul (hH ▸ hG))
  have h₁ := pow_ne_zero 5 ((map_ne_zero_iff _ swap.injective).mpr hf.ne_zero)
  have hdeg := congrArg natDegree he
  rw [natDegree_map_eq_of_injective twist_inj, natDegree_mul h₁ hn, natDegree_pow,
    show (swap F).natDegree = 1 from hx] at hdeg
  have hzero : (swap H).natDegree = 0 := by omega
  have hD : derivative (F.map (twist K)) = 0 := by
    rw [he, eq_C_of_natDegree_eq_zero hzero, derivative_mul,derivative_C,derivative_pow,
      CharP.cast_eq_zero K[X] 5]
    simp
  rw [derivative_map] at hD
  exact hfd (Polynomial.map_injective (twist K) twist_inj (hD.trans (Polynomial.map_zero _).symm))

omit [CharP K 5] in
lemma shrink_eval (F : K[X][Y]) (x y : K) :
    (expand K[X] 5 F).evalEval x y = F.evalEval x (y^5) := by
  induction F using Polynomial.induction_on' with
  | add _ _ hF hG => rw [map_add,evalEval_add,evalEval_add,hF,hG]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow,expand_X,expand_C,
      evalEval_mul,evalEval_pow,evalEval_pow,evalEval_X,evalEval_C,
      evalEval_mul,evalEval_pow,evalEval_X,evalEval_C]

omit [CharP K 5] in
lemma contraction_bound (F : K[X][Y]) : xdeg (contract 5 F) ≤ xdeg F := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [coeff_swap, coeff_contract (by decide : (5 : ℕ) ≠ 0)]
  exact coeff_eq_zero_of_natDegree_lt ((coeff_bound _ _).trans_lt hi)

end PaleyClass.FieldGraph
end

/-! Graph bounds in the field of 125² elements, including any content. -/

noncomputable section
namespace PaleyClass
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K ι : Type*} [Field K] [CharP K 5] {z : ι → K}

lemma FieldGraph.inj25 (hz : Function.Injective z) :
    Function.Injective (fun i => z i ^ 25) :=
  (iterateFrobenius_inj K 5 2).comp hz

lemma FieldGraph.inj125 (hz : Function.Injective z) :
    Function.Injective (fun i => z i ^ 125) :=
  (iterateFrobenius_inj K 5 3).comp hz

lemma FieldGraph.part25 (hz : Function.Injective z)
    (hfix : ∀ i, z i ^ 15625 = z i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) → s.card ≤ 20)
    {F : K[X][Y]} (hF : Irreducible F) (hx : xdeg F = 1) (hy : F.natDegree ≤ 6)
    {s : Finset ι} (hs : ∀ i ∈ s, F.evalEval (z i) (z i^25) = 0) :
    s.card ≤ 25 + F.natDegree^2 := by
  by_cases hzero : F.natDegree = 0
  · have := pure hz hF.ne_zero hzero hs
    omega
  by_contra! hbig
  let G := swap (F.map (twist K))
  have hxg : xdeg G = F.natDegree := by
    rw [xdeg,show G = swap (F.map (twist K)) from rfl,swap_swap_apply,
      natDegree_map_eq_of_injective twist_inj]
  have hyg : G.natDegree ≤ 25 := transformed_degree hx
  have hG (i : ι) (hi : i ∈ s) : G.evalEval (z i) (z i^25) = 0 := by
    rw [show G = swap (F.map (twist K)) from rfl,transformed_eval F _ (hfix i),hs i hi,
      zero_pow (by decide : 625 ≠ 0)]
  have hd : F ∣ G := by
    apply divides_of_many hF hzero hz.injOn hs hG
    rw [hxg,hx,mul_one,← pow_two]
    omega
  have heq := expand_contract 5 (force_derivative hF hx hzero hd) (by decide)
  have hn : contract 5 F ≠ 0 := by
    intro e
    rw [e,map_zero] at heq
    exact hF.ne_zero heq.symm
  have hlow : (contract 5 F).natDegree ≤ 1 := by
    have he := congrArg natDegree heq
    rw [natDegree_expand] at he
    omega
  have hlim := hcap (contract 5 F) hn ((contraction_bound F).trans hx.le) hlow s (by
    intro i hi
    have he : z i^125 = (z i^25)^5 := by rw [← pow_mul]
    rw [he,← shrink_eval,heq,hs i hi])
  omega

lemma FieldGraph.part125 (hz : Function.Injective z)
    (hfix : ∀ i, z i ^ 15625 = z i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) → s.card ≤ 20)
    {F : K[X][Y]} (hF : Irreducible F) (hx : xdeg F = 1)
    {s : Finset ι} (hs : ∀ i ∈ s, F.evalEval (z i^125) (z i) = 0) :
    s.card ≤ max 20 (1 + F.natDegree^2) := by
  by_cases hzero : F.natDegree = 0
  · have := pure (inj125 hz) hF.ne_zero hzero hs
    omega
  by_contra! hbig
  let φ := iterateFrobenius K 5 3
  let G := swap (F.map (mapRingHom φ))
  have hi := mapPoly_injective φ.injective
  have hxg : xdeg G = F.natDegree := by
    unfold G xdeg
    rw [swap_swap_apply,natDegree_map_eq_of_injective hi]
  have hyg : G.natDegree = 1 := by
    unfold G
    rw [swap_mapHom,natDegree_map_eq_of_injective hi]
    exact hx
  have hG (i : ι) (hit : i ∈ s) : G.evalEval (z i^125) (z i) = 0 := by
    have hφ : φ (z i^125) = z i := by
      change (z i^125)^125 = z i
      rw [← pow_mul]
      exact hfix i
    have he := liftEval φ F (z i^125) (z i)
    rw [hφ,hs i hit,map_zero] at he
    unfold G
    rw [switch]
    exact he
  have hd : F ∣ G := by
    apply divides_of_many hF hzero (inj125 hz).injOn hs hG
    rw [hxg,hx,hyg,mul_one,← pow_two]
    omega
  have hgn : G ≠ 0 := by intro e; rw [e,natDegree_zero] at hyg; contradiction
  have hlim := hcap (swap F) ((map_ne_zero_iff _ swap.injective).mpr hF.ne_zero)
    (by rw [xdeg,swap_swap_apply]; exact (natDegree_le_of_dvd hd hgn).trans hyg.le)
    hx.le s (fun i hi => (switch _ _ _).trans (hs i hi))
  omega

theorem graph25_bound (hz : Function.Injective z) (hfix : ∀ i, z i ^ 15625 = z i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) → s.card ≤ 20)
    (P : K[X][Y]) (hp : P ≠ 0) (hx : xdeg P ≤ 6) (hy : P.natDegree ≤ 1)
    (s : Finset ι) (hs : ∀ i ∈ s, P.evalEval (z i ^ 25) (z i) = 0) :
    s.card ≤ 25 + (xdeg P)^2 := by
  by_cases h : P.natDegree = 0
  · have := pure (inj25 hz) hp h hs
    omega
  have h1 : xdeg (swap P) = 1 := by rw [xdeg,swap_swap_apply]; omega
  obtain ⟨F,t,hf,hfx,hfy,ht,hcard⟩ := FieldGraph.reduce (inj25 hz)
    ((map_ne_zero_iff _ swap.injective).mpr hp) h1 (s := s) (x := z)
    (fun i hi => (switch _ _ _).trans (hs i hi))
  change F.natDegree ≤ xdeg P at hfy
  change s.card + F.natDegree ≤ t.card + xdeg P at hcard
  have hlim := part25 hz hfix hcap hf hfx (hfy.trans hx) ht
  by_cases h0 : F.natDegree = xdeg P
  · rw [h0] at hlim hcard
    omega
  have he : F.natDegree + 1 ≤ xdeg P := by omega
  nlinarith only [hlim,hcard,Nat.pow_le_pow_left he 2]

theorem graph25 (hz : Function.Injective z) (hfix : ∀ i, z i ^ 15625 = z i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) → s.card ≤ 20)
    (P : K[X][Y]) (hp : P ≠ 0) (hx : xdeg P ≤ 6) (hy : P.natDegree ≤ 1)
    (s : Finset ι) (hs : ∀ i ∈ s, P.evalEval (z i ^ 25) (z i) = 0) : s.card ≤ 61 :=
  (graph25_bound hz hfix hcap P hp hx hy s hs).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left hx 2) 25)

theorem graph125 (hz : Function.Injective z) (hfix : ∀ i, z i ^ 15625 = z i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) → s.card ≤ 20)
    (P : K[X][Y]) (hp : P ≠ 0) (hx : xdeg P ≤ 6) (hy : P.natDegree ≤ 1)
    (s : Finset ι) (hs : ∀ i ∈ s, P.evalEval (z i) (z i ^ 125) = 0) : s.card ≤ 52 := by
  by_cases h : P.natDegree = 0
  · have := pure hz hp h hs
    omega
  have h1 : xdeg (swap P) = 1 := by rw [xdeg,swap_swap_apply]; omega
  obtain ⟨F,t,hf,hfx,hfy,ht,hcard⟩ := FieldGraph.reduce hz
    ((map_ne_zero_iff _ swap.injective).mpr hp) h1 (s := s) (x := fun i => z i^125)
    (fun i hi => (switch _ _ _).trans (hs i hi))
  have hlim := part125 hz hfix hcap hf hfx ht
  have hy' : (swap P).natDegree ≤ 6 := hx
  have := Nat.pow_le_pow_left (hfy.trans hy') 2
  omega

end PaleyClass
end

/-! A degree-seven graph cannot contain all marks in a low-degree row family. -/

noncomputable section
namespace PaleyClass
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

variable {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}

private lemma two_small {r H : ℕ} (hr : 3 ≤ r) (hH : H < 9*(r-1))
    (d : Fin r → ℕ) (hd : ∑ i, d i ≤ H) :
    ∃ i, d i ≤ 8 ∧ ∃ j, d j ≤ 8 ∧ i ≠ j := by
  let a := univ.filter fun i => d i ≤ 8
  let b := univ.filter fun i => ¬ d i ≤ 8
  have hsum : b.card * 9 ≤ H := by
    calc
      _ = ∑ _i ∈ b, 9 := by simp
      _ ≤ ∑ i ∈ b, d i := sum_le_sum (fun i hi => by
        have := (mem_filter.mp hi).2
        omega)
      _ ≤ ∑ i, d i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ H := hd
  have hc : a.card + b.card = r := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => d i ≤ 8))
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < a.card by omega)
  exact ⟨i,(mem_filter.mp hi).2,j,(mem_filter.mp hj).2,hij⟩

private lemma scalar_of_division {P F : K[X][Y]} (hP : P ≠ 0) (hF : F ≠ 0)
    (hn : P.natDegree ≤ F.natDegree) (hd : F ∣ P) :
    ∃ c : K[X], c ≠ 0 ∧ P = c • F := by
  obtain ⟨Q,rfl⟩ := hd
  have hQ := right_ne_zero_of_mul hP
  rw [natDegree_mul hF hQ] at hn
  have he := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  refine ⟨Q.coeff 0,fun e => hQ (he.trans (by rw [e,map_zero])),?_⟩
  rw [smul_eq_C_mul,mul_comm]
  exact congrArg (fun a => a*F) he

/-- If all 65 marks lie on a graph of degree seven, every row of first
degree at most eight contains that graph. Only one independent row of
this kind is possible. -/
theorem noConstant [CharP K 5] (hz : Function.Injective x) (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (hc : Fintype.card ι = 65) {r H : ℕ} (hr : 3 ≤ r) (hH : H < 9*(r-1))
    (g : Fin r → K[X][Y]) (hg : LinearIndependent K[X] g)
    (hgy : ∀ i, (g i).natDegree ≤ 7) (hgx : ∑ i, xdeg (g i) ≤ H)
    (hge : ∀ i j, (g i).evalEval (x j) (x j^25) = 0)
    (R : K[X][Y]) (hx : xdeg R ≤ 1) (hy : R.natDegree ≤ 7)
    (he : ∀ i, R.evalEval (x i) (x i^25) = 0) : R = 0 := by
  by_contra hn
  have hm (i : ι) (_ : i ∈ (univ : Finset ι)) := he i
  have hx' : xdeg R = 1 := by
    by_contra hne
    have := pure_left (inj25 hz) hn (by omega : xdeg R = 0) hm
    rw [card_univ,hc] at this
    omega
  obtain ⟨F,t,hf,hfx,hfy,ht,hcard⟩ := FieldGraph.reduce (inj25 hz) hn hx' hm
  rw [card_univ,hc] at hcard
  have hyf : F.natDegree = 7 := by
    by_contra heq
    have hle : F.natDegree ≤ 6 := by omega
    have hlim := part25 hz hfix hcap hf hfx hle ht
    by_cases h6 : F.natDegree = 6
    · rw [h6] at hlim
      omega
    have := Nat.pow_le_pow_left (show F.natDegree ≤ 5 by omega) 2
    omega
  have hct : 65 ≤ t.card := by omega
  have hd (i : Fin r) (hi : xdeg (g i) ≤ 8) : ∃ c : K[X], c ≠ 0 ∧ g i = c • F := by
    apply scalar_of_division (hg.ne_zero i) hf.ne_zero ((hgy i).trans_eq hyf.symm)
    apply divides_of_many hf (by omega) hz.injOn ht (fun j _ => hge i j)
    rw [hyf,hfx,mul_one]
    have := hgy i
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := two_small hr hH _ hgx
  obtain ⟨a,_,hai⟩ := hd i hi
  obtain ⟨b,hb,hbj⟩ := hd j hj
  exact hij (hg.eq_of_smul_apply_eq_smul_apply b a i j hb (by rw [hai,hbj,smul_comm]))

end PaleyClass
end

/-! Small rectangles and two-coordinate graph equations for the cubic case. -/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def affineForm (p q : K[X]) := C p + Y * C q

lemma affine_eval (p q : K[X]) (x y : K) :
    (affineForm p q).evalEval x y = p.eval x + y*q.eval x := by
  rw [affineForm,evalEval_add,evalEval_C,evalEval_mul,evalEval_X,evalEval_C]

lemma affine_y (p q : K[X]) : (affineForm p q).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

lemma affine_x {p q : K[X]} {b : ℕ} (hp : p.natDegree ≤ b) (hq : q.natDegree ≤ b) :
    xdeg (affineForm p q) ≤ b := by
  apply (xdeg_add_le _ _).trans
  apply max_le
  · rwa [xdeg_C]
  · apply (xdeg_mul_le _ _).trans
    rwa [xdeg_C,xdeg,swap_Y,natDegree_C,zero_add]

lemma affine_zero {p q : K[X]} (h : affineForm p q = 0) : p = 0 ∧ q = 0 := by
  constructor
  · simpa [affineForm] using congrArg (fun r : K[X][Y] => r.coeff 0) h
  · simpa [affineForm] using congrArg (fun r : K[X][Y] => r.coeff 1) h

lemma affine_of_degree {P : K[X][Y]} (hy : P.natDegree ≤ 1) :
    P = affineForm (P.coeff 0) (P.coeff 1) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 2 by omega)]
  simp [affineForm,sum_range_succ]

lemma collapse_affine {P : K[X][Y]} (hy : P.natDegree ≤ 1) :
    collapse 25 P = P.coeff 0 + X^25 * P.coeff 1 := by
  conv_lhs => rw [affine_of_degree hy]
  rw [affineForm,map_add,map_mul,collapse_C,collapse_C,collapse_X]

/-- Substitute the fifth power in the two coefficients and retain
the linear variable. -/
def spread (p q : K[X]) := collapse 5 (swap (affineForm p q))

lemma spread_eval (p q : K[X]) (a : K) :
    (spread p q).eval a = p.eval (a^5) + a*q.eval (a^5) := by
  rw [spread,collapse_eval,switch,affine_eval]

lemma spread_degree {p q : K[X]} {b : ℕ} (hp : p.natDegree ≤ b) (hq : q.natDegree ≤ b) :
    (spread p q).natDegree ≤ 1+5*b := by
  apply (collapse_degree 5 _).trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_left 5 (affine_x hp hq))
  rw [xdeg,swap_swap_apply]
  exact affine_y p q

lemma spread_zero {p q : K[X]} (h : spread p q = 0) : p = 0 ∧ q = 0 := by
  apply affine_zero
  apply (map_eq_zero_iff _ swap.injective).mp
  apply collapse_inj₀ _ h
  rw [xdeg,swap_swap_apply]
  exact (affine_y p q).trans_lt (by decide)

def column (f : W →ₗ[K] K[X][Y]) (j : ℕ) : W →ₗ[K] K[X] where
  toFun a := (f a).coeff j
  map_add' a b := by rw [map_add,coeff_add]
  map_smul' c a := by simp

def narrow (f : W →ₗ[K] K[X][Y]) : Prop :=
  ∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1 ∧
    ∀ n i, i ∈ ((f w).coeff n).support → i % 5 ≤ 2

variable {f g : W →ₗ[K] K[X][Y]}

lemma column_degree (hf : narrow f) (j : ℕ) (a : W) :
    (column f j a).natDegree ≤ 12 := (coeff_bound _ _).trans (hf a).1

lemma product_columns {P Q : K[X][Y]} (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 1) :
    (P*Q).coeff 0 = P.coeff 0*Q.coeff 0 ∧
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1 + P.coeff 1*Q.coeff 0 ∧
    (P*Q).coeff 2 = P.coeff 1*Q.coeff 1 := by
  have hp' := coeff_eq_zero_of_natDegree_lt (show P.natDegree < 2 by omega)
  have hq' := coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2 by omega)
  have h1 : HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  have h2 : HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  simp [coeff_mul,h1,h2,hp',hq']

/-- Split the identity in the last variable using the degree bound 24. -/
lemma three_equalities (hf : narrow f) (hg : narrow g) (a b : W)
    (hw : wedge (collapse 25 (f a)) (collapse 25 (g a))
      (collapse 25 (f b)) (collapse 25 (g b)) = 0) :
    column f 0 a * column g 0 b = column g 0 a * column f 0 b ∧
    column f 0 a * column g 1 b + column f 1 a * column g 0 b =
      column g 0 a * column f 1 b + column g 1 a * column f 0 b ∧
    column f 1 a * column g 1 b = column g 1 a * column f 1 b := by
  have he : f a * g b = g a * f b := by
    apply collapse_inj (n := 25)
    · exact (xdeg_mul_le _ _).trans_lt
        ((Nat.add_le_add (hf a).1 (hg b).1).trans_lt (by decide))
    · exact (xdeg_mul_le _ _).trans_lt
        ((Nat.add_le_add (hg a).1 (hf b).1).trans_lt (by decide))
    · rw [map_mul,map_mul]
      exact sub_eq_zero.mp hw
  have h₁ := product_columns (hf a).2.1 (hg b).2.1
  have h₂ := product_columns (hg a).2.1 (hf b).2.1
  rw [he] at h₁
  exact ⟨h₁.1.symm.trans h₂.1,h₁.2.1.symm.trans h₂.2.1,h₁.2.2.symm.trans h₂.2.2⟩

end PaleyClass.Cubic
end

/-!
# A row with independent coefficient vectors

Killing the four possible leading positions leaves the last coefficient
of both columns of degree at most six. Proportionality of its two pairs
would cover all 65 marks by two univariate polynomials of degree at most 31.
-/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph Module

variable {K ι W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {x : ι → K} {f g : W →ₗ[K] K[X][Y]}

lemma roots_le {P : K[X]} {s : Finset ι} (hx : Function.Injective x)
    (hp : P ≠ 0) (hs : ∀ i ∈ s, P.eval (x i) = 0) : s.card ≤ P.natDegree := by
  by_contra! h
  have hi : Set.InjOn x ↑s := hx.injOn
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi.injective
    (fun i => hs i i.property) (by simpa using h))

lemma transfer_degree {f g : W →ₗ[K] K[X]} (hw : ∀ a b, f a*g b = g a*f b)
    {a : W} (ha : (g a).natDegree < (f a).natDegree) (b : W) :
    (g b).natDegree ≤ (f b).natDegree := by
  have hf : f a ≠ 0 := by intro h; simp [h] at ha
  by_cases hb : g b = 0
  · simp [hb]
  have he := hw a b
  have hn : g a * f b ≠ 0 := he ▸ mul_ne_zero hf hb
  have hd := congrArg natDegree he
  rw [natDegree_mul hf hb, natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  omega

variable [Module.Finite K W]

lemma narrow_six (hm : 5 ≤ finrank K W) (hf : narrow f) :
    ∃ a, a ≠ 0 ∧ (column f 1 a).natDegree ≤ 6 := by
  let j : Fin 4 → ℕ := ![7,10,11,12]
  let u : W →ₗ[K] (Fin 4 → K) := LinearMap.pi (fun i => (lcoeff K (j i)).comp (column f 1))
  have hk : LinearMap.ker u ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨a,hne,?_⟩
  by_contra! hd
  have hn : column f 1 a ≠ 0 := by intro h; simp [h] at hd
  have hb := column_degree hf 1 a
  have hs : (column f 1 a).natDegree % 5 ≤ 2 :=
    (hf a).2.2 1 _ (natDegree_mem_support_of_ne_zero hn)
  have hex : ∃ i, j i = (column f 1 a).natDegree := by
    by_cases he : (column f 1 a).natDegree = 7
    · exact ⟨0,he.symm⟩
    by_cases he' : (column f 1 a).natDegree = 10
    · exact ⟨1,he'.symm⟩
    by_cases he'' : (column f 1 a).natDegree = 11
    · exact ⟨2,he''.symm⟩
    exact ⟨3,show 12 = _ by omega⟩
  obtain ⟨i,hi⟩ := hex
  apply leadingCoeff_ne_zero.mpr hn
  change (column f 1 a).coeff (column f 1 a).natDegree = 0
  rw [← hi]
  exact congrFun (LinearMap.mem_ker.mp ha) i

lemma low_pair (hm : 5 ≤ finrank K W) (hf : narrow f) (hg : narrow g)
    (hw : ∀ a b, column f 1 a * column g 1 b = column g 1 a * column f 1 b) :
    ∃ a, a ≠ 0 ∧ (column f 1 a).natDegree ≤ 6 ∧ (column g 1 a).natDegree ≤ 6 := by
  by_cases h : ∀ a, (column f 1 a).natDegree ≤ (column g 1 a).natDegree
  · obtain ⟨a,ha,hd⟩ := narrow_six hm hg
    exact ⟨a,ha,(h a).trans hd,hd⟩
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha,hd⟩ := narrow_six hm hf
  exact ⟨a,ha,hd,(transfer_degree hw hb a).trans hd⟩

omit [Module.Finite K W] in
lemma short_column (hf : narrow f) {a : W} (ha : (column f 1 a).natDegree ≤ 6) :
    (collapse 25 (f a)).natDegree ≤ 31 := by
  rw [collapse_affine (hf a).2.1]
  apply (natDegree_add_le _ _).trans
  apply max_le ((column_degree hf 0 a).trans (by decide))
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact Nat.add_le_add_left ha 25

lemma reference [Fintype ι] [CharP K 5] (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    (hm : 5 ≤ finrank K W) (hf : narrow f) (hg : narrow g)
    (hinj : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
      x i * (collapse 25 (g a)).eval (x i ^ 5) = 0)
    (hw : ∀ a b, column f 1 a * column g 1 b = column g 1 a * column f 1 b) :
    ∃ a, column f 0 a * column g 1 a ≠ column g 0 a * column f 1 a := by
  classical
  obtain ⟨a,ha,hd,he⟩ := low_pair hm hf hg hw
  set U := collapse 25 (f a)
  set V := collapse 25 (g a)
  have hu : U = column f 0 a + X^25 * column f 1 a := collapse_affine (hf a).2.1
  have hv : V = column g 0 a + X^25 * column g 1 a := collapse_affine (hg a).2.1
  let A := spread (column f 1 a) (column g 1 a)
  have hA : A ≠ 0 := by
    intro h
    obtain ⟨h1,h2⟩ := spread_zero h
    rw [h1,mul_zero,add_zero] at hu
    rw [h2,mul_zero,add_zero] at hv
    have hz : spread U V = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      · intro i
        rw [spread_eval]
        exact hmark a i
      rw [hu,hv,hN]
      exact (spread_degree (column_degree hf 0 a) (column_degree hg 0 a)).trans_lt (by decide)
    exact ha (hinj a (spread_zero hz).1 (spread_zero hz).2)
  refine ⟨a,?_⟩
  intro hc
  have hcross : column g 1 a * U = column f 1 a * V := by
    rw [hu,hv]
    linear_combination hc
  let t := univ.filter fun i => A.eval (x i) = 0
  let s := univ.filter fun i => ¬ A.eval (x i) = 0
  have ht : t.card ≤ 31 := (roots_le hx hA
    (fun _ hi => (mem_filter.mp hi).2)).trans (spread_degree hd he)
  have hvan (i : ι) (hi : i ∈ s) : U.eval (x i^5) = 0 ∧ V.eval (x i^5) = 0 := by
    have hr : A.eval (x i) ≠ 0 := (mem_filter.mp hi).2
    rw [show A = spread _ _ from rfl,spread_eval] at hr
    have h₁ := congrArg (eval (x i^5)) hcross
    rw [eval_mul,eval_mul] at h₁
    have h₂ : U.eval (x i^5) + x i*V.eval (x i^5) = 0 := hmark a i
    constructor
    · apply mul_left_cancel₀ hr
      linear_combination x i * h₁ + (column f 1 a).eval (x i^5) * h₂
    · apply mul_left_cancel₀ hr
      linear_combination -h₁ + (column g 1 a).eval (x i^5) * h₂
  have hxi : Function.Injective (fun i => x i^5) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (iterateFrobenius_inj K 5 1).comp hx
  have hs : s.card ≤ 31 := by
    by_cases h : U = 0
    · have hn : V ≠ 0 := fun e => ha (hinj _ h e)
      exact (roots_le hxi hn (fun i hi => (hvan i hi).2)).trans (short_column hg he)
    · exact (roots_le hxi h (fun i hi => (hvan i hi).1)).trans (short_column hf hd)
  have : t.card + s.card = 65 := by
    simpa only [card_univ,hN] using card_filter_add_card_filter_not (s := univ)
      (fun i => A.eval (x i) = 0)
  omega

end PaleyClass.Cubic
end

/-! Reintroducing the fifth power as a new variable preserves proportionality. -/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {f g : W →ₗ[K] K[X][Y]}

def digits (p : K[X]) : K[X][Y] :=
  ∑ i ∈ p.support, C (C (p.coeff i) * X^(i % 5)) * Y^(i/5)

lemma digits_value (p : K[X]) : collapse 5 (digits p) = p := by
  rw [digits,map_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  apply sum_congr rfl
  intro i _
  rw [map_mul,collapse_C,map_pow,collapse_X,← pow_mul,mul_assoc,← pow_add,Nat.mod_add_div]

lemma digits_degree (hf : narrow f) (a : W) (j : ℕ) :
    xdeg (digits (column f j a)) ≤ 2 ∧ (digits (column f j a)).natDegree ≤ 2 := by
  constructor
  · rw [xdeg,digits,map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [map_mul,map_pow,swap_Y,swap_C]
    apply natDegree_mul_le.trans
    rw [natDegree_map_eq_of_injective C_injective,natDegree_pow,natDegree_C,mul_zero,add_zero]
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact (hf a).2.2 j i hi
  · rw [digits]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X_pow]
    have := (le_natDegree_of_mem_supp i hi).trans (column_degree hf j a)
    omega

lemma collapse_smul (n : ℕ) (c : K) (P : K[X][Y]) :
    collapse n (c • P) = c • collapse n P := by
  rw [Algebra.smul_def,Algebra.smul_def]
  change collapse n (C (C c) * P) = C c * collapse n P
  rw [map_mul,collapse_C]

def raised (hf : narrow f) (j : ℕ) : W →ₗ[K] K[X][Y] where
  toFun a := digits (column f j a)
  map_add' a b := by
    apply collapse_inj (n := 5)
    · exact (digits_degree hf (a+b) j).1.trans_lt (by decide)
    · exact (xdeg_add_le _ _).trans_lt
        (max_lt ((digits_degree hf a j).1.trans_lt (by decide))
          ((digits_degree hf b j).1.trans_lt (by decide)))
    simp only [map_add,digits_value]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    apply collapse_inj (n := 5)
    · exact (digits_degree hf _ j).1.trans_lt (by decide)
    · rw [xdeg,map_smul]
      exact (natDegree_smul_le _ _).trans_lt ((digits_degree hf a j).1.trans_lt (by decide))
    rw [collapse_smul,digits_value,digits_value,map_smul]

abbrev Four := Bool × Bool

def entry (f g : W →ₗ[K] K[X][Y]) (j : Four) : W →ₗ[K] K[X] :=
  column (if j.1 then g else f) (if j.2 then 1 else 0)

def lifted (hf : narrow f) (hg : narrow g) (j : Four) : W →ₗ[K] K[X][Y] :=
  if j.1 then raised hg (if j.2 then 1 else 0) else raised hf (if j.2 then 1 else 0)

lemma lifted_value (hf : narrow f) (hg : narrow g) (j : Four) (a : W) :
    collapse 5 (lifted hf hg j a) = entry f g j a := by
  rcases j with ⟨_|_,b⟩ <;> exact digits_value _

lemma lifted_degree (hf : narrow f) (hg : narrow g) (j : Four) (a : W) :
    xdeg (lifted hf hg j a) ≤ 2 ∧ (lifted hf hg j a).natDegree ≤ 2 := by
  rcases j with ⟨_|_,b⟩
  · exact digits_degree hf _ _
  · exact digits_degree hg _ _

lemma lift_inj (hf : narrow f) (hg : narrow g)
    (hinj : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (w : W) (hw : ∀ j, lifted hf hg j w = 0) : w = 0 := by
  have he (j : Four) : entry f g j w = 0 := by rw [← lifted_value hf hg,hw,map_zero]
  apply hinj
  · rw [collapse_affine (hf w).2.1,show (f w).coeff 0 = 0 from he (false,false),
      show (f w).coeff 1 = 0 from he (false,true),mul_zero,zero_add]
  · rw [collapse_affine (hg w).2.1,show (g w).coeff 0 = 0 from he (true,false),
      show (g w).coeff 1 = 0 from he (true,true),mul_zero,zero_add]

lemma proportional (hf : narrow f) (hg : narrow g) {a : W}
    (ha : column f 0 a * column g 1 a ≠ column g 0 a * column f 1 a)
    (hw : ∀ b, wedge (collapse 25 (f a)) (collapse 25 (g a))
      (collapse 25 (f b)) (collapse 25 (g b)) = 0)
    (b : W) (i j : Four) :
    lifted hf hg i a * lifted hf hg j b = lifted hf hg j a * lifted hf hg i b := by
  have l (r s : Four) : xdeg (lifted hf hg r a * lifted hf hg s b) < 5 :=
    (xdeg_mul_le _ _).trans_lt
      ((Nat.add_le_add (lifted_degree hf hg r a).1 (lifted_degree hf hg s b).1).trans_lt (by decide))
  apply collapse_inj (l i j) (l j i)
  simp only [map_mul,lifted_value]
  let D := column f 0 a * column g 1 a - column g 0 a * column f 1 a
  let E := column f 0 a * column g 1 b - column g 0 a * column f 1 b
  have hs (k : Four) : D * entry f g k b = E * entry f g k a := by
    obtain ⟨h1,h2,h3⟩ := three_equalities hf hg a b (hw b)
    rcases k with ⟨_|_,_|_⟩ <;> simp only [D,E,entry,Bool.false_eq_true,↓reduceIte]
    · linear_combination -(column f 0 a) * h2 + (column f 1 a) * h1
    · linear_combination -(column f 0 a) * h3
    · linear_combination -(column g 0 a) * h2 + (column g 1 a) * h1
    · linear_combination -(column g 0 a) * h3
  apply mul_left_cancel₀ (show D ≠ 0 from sub_ne_zero.mpr ha)
  rw [mul_left_comm D,hs,mul_left_comm D,hs]
  ring

end PaleyClass.Cubic
end

/-! A common polynomial direction and a dimension bound for its multipliers. -/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph Module

variable {K W J R : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Divide a nonzero row by its gcd. Proportionality then implies that every
row is a polynomial multiple of this direction. -/
theorem common_direction [Fintype J] [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Algebra K R] (u : J → W →ₗ[K] R)
    (hi : ∀ w, (∀ i, u i w = 0) → w = 0)
    {a : W} (ha : ∃ i, u i a ≠ 0)
    (hp : ∀ w i j, u i a * u j w = u j a * u i w) :
    ∃ (H : J → R) (c : W →ₗ[K] R), Function.Injective c ∧ (∃ j, H j ≠ 0) ∧
      ∀ i w, u i w = H i * c w := by
  classical
  obtain ⟨j,hj⟩ := ha
  let G := univ.gcd (fun i => u i a)
  have hd (i) : G ∣ u i a := Finset.gcd_dvd (mem_univ _)
  choose H hH using hd
  have hn := mul_ne_zero_iff.mp (show G * H j ≠ 0 by rwa [← hH])
  have hdiv (w : W) : H j ∣ u j w := by
    have hall : u j a ∣ univ.gcd (fun i => u i a * u j w) := by
      apply Finset.dvd_gcd
      intro i _
      rw [hp]
      exact dvd_mul_right _ _
    have h : u j a ∣ G * u j w :=
      (Finset.gcd_mul_right' _ _ (u j w)).dvd_iff_dvd_right.mp hall
    rwa [hH,mul_dvd_mul_iff_left hn.1] at h
  choose m hm using hdiv
  let c : W →ₗ[K] R :=
    { toFun := m
      map_add' := by
        intro x y
        apply mul_left_cancel₀ hn.2
        rw [← hm,mul_add,← hm,← hm,map_add]
      map_smul' := by
        intro r w
        apply mul_left_cancel₀ hn.2
        rw [← hm,mul_smul_comm,← hm,map_smul]
        rfl }
  have he (i : J) (w : W) : u i w = H i * c w := by
    apply mul_left_cancel₀ hj
    rw [hp,hm]
    change u i a * (H j * m w) = u j a * (H i * m w)
    rw [hH i,hH j]
    ring
  refine ⟨H,c,?_,⟨j,hn.2⟩,he⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  exact hi w (fun i => by rw [he,hw,mul_zero])

/-- Count the coefficients in a rectangle. -/
theorem count_box {a b : ℕ} (c : W →ₗ[K] K[X][Y]) (hi : Function.Injective c)
    (h₁ : ∀ w, xdeg (c w) ≤ a) (h₂ : ∀ w, (c w).natDegree ≤ b) :
    finrank K W ≤ (a+1)*(b+1) := by
  let F : W →ₗ[K] (Fin (a+1) × Fin (b+1) → K) :=
    { toFun := fun w i => ((c w).coeff i.2.val).coeff i.1.val
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro r w; funext i; simp }
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply hi
    rw [map_zero]
    ext j i
    rw [coeff_zero,coeff_zero]
    by_cases hj : j < b+1
    · by_cases hh : i < a+1
      · exact congrFun hw (⟨i,hh⟩,⟨j,hj⟩)
      · exact coeff_eq_zero_of_natDegree_lt
          (((coeff_bound _ _).trans (h₁ w)).trans_lt (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt ((h₂ w).trans_lt (by omega : b < j)),coeff_zero]
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rwa [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h

lemma product_bounds {H : J → K[X][Y]} {c : W →ₗ[K] K[X][Y]}
    (hn : ∃ i, H i ≠ 0)
    (hd : ∀ i w, xdeg (H i*c w) ≤ 2 ∧ (H i*c w).natDegree ≤ 2) (i : J) (w : W) :
    xdeg (c w) ≤ 2 - xdeg (H i) ∧ (c w).natDegree ≤ 2 - (H i).natDegree := by
  by_cases he : c w = 0
  · simp [he,xdeg]
  have hh (j : J) (hj : H j ≠ 0) :
      xdeg (H j) + xdeg (c w) ≤ 2 ∧ (H j).natDegree + (c w).natDegree ≤ 2 := by
    have := hd j w
    rwa [xdeg,map_mul,natDegree_mul ((map_ne_zero_iff _ swap.injective).mpr hj)
      ((map_ne_zero_iff _ swap.injective).mpr he),natDegree_mul hj he] at this
  by_cases hi : H i = 0
  · obtain ⟨j,hj⟩ := hn
    have := hh j hj
    simp only [hi,xdeg,map_zero,natDegree_zero,Nat.sub_zero] at this ⊢
    omega
  have := hh i hi
  omega

lemma direction_cases {H : J → K[X][Y]} {c : W →ₗ[K] K[X][Y]}
    (hm : 5 ≤ finrank K W) (hc : Function.Injective c)
    (hn : ∃ i, H i ≠ 0)
    (hd : ∀ i w, xdeg (H i*c w) ≤ 2 ∧ (H i*c w).natDegree ≤ 2) :
    ((∀ i, xdeg (H i) ≤ 1 ∧ (H i).natDegree = 0) ∧
      ∀ w, xdeg (c w) ≤ 2 ∧ (c w).natDegree ≤ 2) ∨
    ((∀ i, xdeg (H i) = 0 ∧ (H i).natDegree ≤ 1) ∧
      ∀ w, xdeg (c w) ≤ 2 ∧ (c w).natDegree ≤ 1) := by
  have bounds (i j : J) : xdeg (H i) + (H j).natDegree ≤ 1 := by
    have hs := hm.trans (count_box c hc (fun w => (product_bounds hn hd i w).1)
      (fun w => (product_bounds hn hd j w).2))
    have h₁ : 2 - xdeg (H i) ≤ 2 := Nat.sub_le _ _
    have h₂ : 2 - (H j).natDegree ≤ 2 := Nat.sub_le _ _
    by_contra! h
    by_cases hi : 2 ≤ xdeg (H i)
    · rw [Nat.sub_eq_zero_of_le hi] at hs; omega
    by_cases hj : 2 ≤ (H j).natDegree
    · rw [Nat.sub_eq_zero_of_le hj,Nat.zero_add,mul_one] at hs; omega
    rw [show xdeg (H i) = 1 by omega, show (H j).natDegree = 1 by omega] at hs
    contradiction
  by_cases h : ∀ i, (H i).natDegree = 0
  · left
    refine ⟨fun i => ⟨by have := bounds i i; omega,h i⟩,?_⟩
    let i := hn.choose
    intro w
    have := product_bounds hn hd i w
    omega
  push Not at h
  obtain ⟨j,hj⟩ := h
  right
  refine ⟨fun i => ⟨by have := bounds i j; omega,by have := bounds i i; omega⟩,?_⟩
  intro w
  have := product_bounds hn hd j w
  omega

end PaleyClass.Cubic
end

/-! Evaluation of the primitive direction at the marked points. -/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph Module

variable {K ι W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {f g : W →ₗ[K] K[X][Y]} {H : Four → K[X][Y]} {c : W →ₗ[K] K[X][Y]}

def core (H : Four → K[X][Y]) (z : K) : K :=
  let h j := (H j).evalEval (z^5) (z^25)
  h (false,false) + z^125*h (false,true) + z*(h (true,false) + z^125*h (true,true))

lemma as_column (hf : narrow f) (w : W) (z : K) :
    (collapse 25 (f w)).eval (z^5) =
      (column f 0 w).eval (z^5) + z^125 * (column f 1 w).eval (z^5) := by
  rw [collapse_affine (hf w).2.1,eval_add,eval_mul,eval_X_pow,← pow_mul]
  rfl

lemma core_eval (hf : narrow f) (hg : narrow g)
    (he : ∀ i w, lifted hf hg i w = H i * c w) (w : W) (z : K) :
    (collapse 25 (f w)).eval (z^5) + z*(collapse 25 (g w)).eval (z^5) =
      (collapse 5 (c w)).eval (z^5) * core H z := by
  have hh (i : Four) : (entry f g i w).eval (z^5) =
      (H i).evalEval (z^5) (z^25) * (collapse 5 (c w)).eval (z^5) := by
    rw [← lifted_value hf hg,he,map_mul,eval_mul,collapse_eval,← pow_mul]
  rw [as_column hf,as_column hg]
  have h₀ : (column f 0 w).eval (z^5) = _ := hh (false,false)
  have h₁ : (column f 1 w).eval (z^5) = _ := hh (false,true)
  have h₂ : (column g 0 w).eval (z^5) = _ := hh (true,false)
  have h₃ : (column g 1 w).eval (z^5) = _ := hh (true,true)
  rw [h₀,h₁,h₂,h₃]
  unfold core
  ring

lemma core_not_zero [Infinite K] (hf : narrow f) (hg : narrow g)
    (hinj : ∀ a, collapse 25 (f a) = 0 → collapse 25 (g a) = 0 → a = 0)
    (he : ∀ i w, lifted hf hg i w = H i * c w) {a : W} (ha : a ≠ 0) :
    ∃ z, core H z ≠ 0 := by
  by_contra! h
  have hz : spread (collapse 25 (f a)) (collapse 25 (g a)) = 0 := by
    apply Polynomial.funext
    intro z
    rw [spread_eval,core_eval hf hg he,h,mul_zero,eval_zero]
  exact ha (hinj a (spread_zero hz).1 (spread_zero hz).2)

lemma short_power (p q : K[X]) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (p+X^5*q).natDegree ≤ 6 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (hp.trans (by decide))
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

lemma as_graph25 (hh : ∀ j, xdeg (H j) = 0 ∧ (H j).natDegree ≤ 1) :
    ∃ P : K[X][Y], xdeg P ≤ 6 ∧ P.natDegree ≤ 1 ∧
      ∀ z, P.evalEval (z^25) z = core H z := by
  let p j := (swap (H j)).coeff 0
  have hp (j) : (p j).natDegree ≤ 1 :=
    (coeff_bound _ 0).trans (by rw [xdeg,swap_swap_apply]; exact (hh j).2)
  let pair (b : Bool) := p (b,false) + X^5*p (b,true)
  have hb (b) : (pair b).natDegree ≤ 6 := short_power _ _ (hp _) (hp _)
  refine ⟨affineForm (pair false) (pair true),affine_x (hb _) (hb _),affine_y _ _,?_⟩
  intro z
  have he (j) : (H j).evalEval (z^5) (z^25) = (p j).eval (z^25) := by
    rw [← switch,eq_C_of_natDegree_eq_zero (show (swap (H j)).natDegree = 0 from (hh j).1),
      evalEval_C]
  simp only [affine_eval,pair,eval_add,eval_mul,eval_X_pow,← pow_mul,core,he]

lemma as_graph125 (hh : ∀ j, xdeg (H j) ≤ 1 ∧ (H j).natDegree = 0) :
    ∃ P : K[X][Y], xdeg P ≤ 6 ∧ P.natDegree ≤ 1 ∧
      ∀ z, P.evalEval z (z^125) = core H z := by
  let p j := (H j).coeff 0
  have hp (j) : (p j).natDegree ≤ 1 := (coeff_bound _ 0).trans (hh j).1
  let pair (b : Bool) := spread (p (false,b)) (p (true,b))
  have hb (b) : (pair b).natDegree ≤ 6 := spread_degree (hp _) (hp _)
  refine ⟨affineForm (pair false) (pair true),affine_x (hb _) (hb _),affine_y _ _,?_⟩
  intro z
  have he (j) : (H j).evalEval (z^5) (z^25) = (p j).eval (z^5) := by
    rw [eq_C_of_natDegree_eq_zero (hh j).2,evalEval_C]
  simp only [affine_eval,pair,spread_eval,core,he]
  ring

def compress (c : W →ₗ[K] K[X][Y]) : W →ₗ[K] K[X] where
  toFun w := collapse 5 (c w)
  map_add' := by intro a b; rw [map_add,map_add]
  map_smul' := by intro r a; rw [map_smul,collapse_smul]; rfl

lemma many_core [Module.Finite K W] [CharP K 5] [Fintype ι]
    {x : ι → K} (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    (hm : 5 ≤ finrank K W) (hf : narrow f) (hg : narrow g)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
      x i * (collapse 25 (g a)).eval (x i ^ 5) = 0)
    (he : ∀ i w, lifted hf hg i w = H i * c w)
    (hi : Function.Injective c) {a : W} (ha : a ≠ 0) {b : ℕ}
    (hb : ∀ w, xdeg (c w) ≤ 2 ∧ (c w).natDegree ≤ b) :
    ∃ s : Finset ι, 67 ≤ s.card + 5*b ∧ ∀ i ∈ s, core H (x i) = 0 := by
  classical
  have hi' : Function.Injective (compress c) := by
    intro w v h
    apply hi
    exact collapse_inj ((hb w).1.trans_lt (by decide : 2 < 5))
      ((hb v).1.trans_lt (by decide)) h
  have hdeg (w) : (compress c w).natDegree ≤ 2+5*b :=
    (collapse_degree _ _).trans (Nat.add_le_add (hb w).1 (Nat.mul_le_mul_left 5 (hb w).2))
  obtain ⟨w,hw,hd⟩ := low_degree (compress c) hi' ⟨a,(map_ne_zero_iff _ hi').mpr ha⟩ hdeg
  have hx' : Function.Injective (fun i => x i ^ 5) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (iterateFrobenius_inj K 5 1).comp hx
  let ok i := core H (x i) = 0
  have ht : (univ.filter (fun i => ¬ok i)).card ≤ (compress c w).natDegree := by
    apply roots_le hx' hw
    intro i h
    exact (mul_eq_zero.mp ((core_eval hf hg he w _).symm.trans (hmark w i))).resolve_right
      (mem_filter.mp h).2
  refine ⟨univ.filter ok,?_,fun _ h => (mem_filter.mp h).2⟩
  have := card_filter_add_card_filter_not (s := univ) ok
  rw [card_univ,hN] at this
  omega

end PaleyClass.Cubic
end

/-! The two-column determinant cannot vanish identically in the cubic case. -/

noncomputable section
namespace PaleyClass.Cubic
open Polynomial Polynomial.Bivariate PaleyCurve Finset FieldGraph

theorem not_rank_one {K ι W : Type*} [Field K] [IsAlgClosed K] [CharP K 5] [Fintype ι]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {x : ι → K} (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    (hfix : ∀ i, x i ^ 15625 = x i)
    (hcap : ∀ P : K[X][Y], P ≠ 0 → xdeg P ≤ 1 → P.natDegree ≤ 1 →
      ∀ s : Finset ι, (∀ i ∈ s, P.evalEval (x i) (x i ^ 125) = 0) → s.card ≤ 20)
    (f g : W →ₗ[K] K[X][Y]) (hm : 5 ≤ Module.finrank K W)
    (hf : ∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1 ∧
      ∀ n i, i ∈ ((f w).coeff n).support → i % 5 ≤ 2)
    (hg : ∀ w, xdeg (g w) ≤ 12 ∧ (g w).natDegree ≤ 1 ∧
      ∀ n i, i ∈ ((g w).coeff n).support → i % 5 ≤ 2)
    (hinj : ∀ a b, collapse 25 (f a) + X^2 * collapse 25 (f b) = 0 →
        collapse 25 (g a) + X^2 * collapse 25 (g b) = 0 → a = 0 ∧ b = 0)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
        x i * (collapse 25 (g a)).eval (x i ^ 5) = 0) :
    ∃ a b, wedge (collapse 25 (f a)) (collapse 25 (g a))
      (collapse 25 (f b)) (collapse 25 (g b)) ≠ 0 := by
  classical
  by_contra! hw
  have hi (a : W) (h₁ : collapse 25 (f a) = 0) (h₂ : collapse 25 (g a) = 0) : a = 0 :=
    (hinj a 0 (by simp [h₁]) (by simp [h₂])).1
  have hf' : narrow f := hf
  have hg' : narrow g := hg
  obtain ⟨a,ha⟩ := reference hx hN hm hf' hg' hi hmark
    (fun r s => (three_equalities hf' hg' r s (hw r s)).2.2)
  have hn : a ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  have hl : ∃ i, lifted hf' hg' i a ≠ 0 := by
    by_contra! h
    exact hn (lift_inj hf' hg' hi a h)
  obtain ⟨H,c,hc,hh,he⟩ := common_direction (lifted hf' hg') (lift_inj hf' hg' hi)
    hl (proportional hf' hg' ha (hw a))
  obtain ⟨z,hz⟩ := core_not_zero hf' hg' hi he hn
  have hd (i : Four) (w : W) : xdeg (H i*c w) ≤ 2 ∧ (H i*c w).natDegree ≤ 2 := by
    rw [← he]
    exact lifted_degree hf' hg' i w
  rcases direction_cases hm hc hh hd with ⟨hH,hb⟩|⟨hH,hb⟩
  · obtain ⟨P,h₁,h₂,hp⟩ := as_graph125 hH
    have hne : P ≠ 0 := fun h => hz (by rw [← hp,h,evalEval_zero])
    obtain ⟨s,hs,ht⟩ := many_core hx hN hm hf' hg' hmark he hc hn hb
    have hlim := graph125 hx hfix hcap P hne h₁ h₂ s (fun i hit => (hp _).trans (ht i hit))
    omega
  · obtain ⟨P,h₁,h₂,hp⟩ := as_graph25 hH
    have hne : P ≠ 0 := fun h => hz (by rw [← hp,h,evalEval_zero])
    obtain ⟨s,hs,ht⟩ := many_core hx hN hm hf' hg' hmark he hc hn hb
    have hlim := graph25 hx hfix hcap P hne h₁ h₂ s (fun i hit => (hp _).trans (ht i hit))
    omega

end PaleyClass.Cubic
end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

abbrev Twin (K : Type*) [Field K] := K[X][Y] × K[X][Y]

structure Tall (p : Twin K) (d : ℕ) : Prop where
  x₁ : xdeg p.1 ≤ d
  x₂ : xdeg p.2 ≤ d
  y₁ : p.1.natDegree ≤ 1
  y₂ : p.2.natDegree ≤ 1

def det2 (p q : Twin K) : K[X][Y] := wedge p.1 p.2 q.1 q.2

def folded (p q : Twin K) : K[X] := collapse 25 (det2 p q)

def satisfies {ι : Type*} (x : ι → K) (p : Twin K) : Prop :=
  ∀ i, (collapse 25 p.1).eval (x i ^ 5) + x i * (collapse 25 p.2).eval (x i ^ 5) = 0

variable {p q r s : Twin K} {a b : ℕ}

lemma folded_eq (p q : Twin K) :
    folded p q = wedge (collapse 25 p.1) (collapse 25 p.2)
      (collapse 25 q.1) (collapse 25 q.2) := by
  rw [folded, det2, wedge, map_sub, map_mul, map_mul]
  rfl

lemma det2_x (hp : Tall p a) (hq : Tall q b) : xdeg (det2 p q) ≤ a+b := by
  apply (xdeg_sub_le _ _).trans
  exact max_le ((xdeg_mul_le _ _).trans (Nat.add_le_add hp.x₁ hq.x₂))
    ((xdeg_mul_le _ _).trans (Nat.add_le_add hp.x₂ hq.x₁))

lemma det2_y (hp : Tall p a) (hq : Tall q b) : (det2 p q).natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add hp.y₁ hq.y₂))
    (natDegree_mul_le.trans (Nat.add_le_add hp.y₂ hq.y₁))

lemma folded_degree (hp : Tall p a) (hq : Tall q b) :
    (folded p q).natDegree ≤ a+b+50 := by
  exact (collapse_degree 25 _).trans (Nat.add_le_add (det2_x hp hq) (Nat.mul_le_mul_left _ (det2_y hp hq)))

lemma folded_nonzero (h : folded p q ≠ 0) : det2 p q ≠ 0 := by
  intro hz
  exact h (by rw [folded, hz, map_zero])

lemma quotient_degree {N : K[X]} (hn : N.natDegree = 65) {D : ℕ} {P g : K[X]}
    (hp : P.natDegree ≤ D) (hg : P = N*g) : g.natDegree ≤ D-65 := by
  have hnz : N ≠ 0 := by intro h; simp [h] at hn
  by_cases hz : g = 0
  · simp [hz]
  rw [hg, natDegree_mul hnz hz, hn] at hp
  omega

private lemma lift_coordinate {a b c : K[X][Y]} {N f g h : K[X]}
    (hn : N.natDegree = 65)
    (ha : xdeg a ≤ 14) (hb : xdeg b ≤ 12) (hc : xdeg c ≤ 12)
    (hf : f.natDegree ≤ 9) (hg : g.natDegree ≤ 11) (hh : h.natDegree ≤ 11)
    (he : N*f*collapse 25 a = N*g*collapse 25 b + N*h*collapse 25 c) :
    C (N*f) * a = C (N*g) * b + C (N*h) * c := by
  have hnz : N ≠ 0 := by intro h; simp [h] at hn
  have h1 : xdeg (C f * a) ≤ 23 := by
    apply (xdeg_mul_le _ _).trans
    rw [xdeg_C]
    omega
  have h2 : xdeg (C g * b + C h * c) ≤ 23 := by
    apply (xdeg_add_le _ _).trans
    apply max_le <;> apply (xdeg_mul_le _ _).trans <;> rw [xdeg_C] <;> omega
  have he' : C f * a = C g * b + C h * c := by
    apply collapse_inj (n := 25) (by omega) (by omega)
    rw [map_add, map_mul, map_mul, map_mul, collapse_C, collapse_C, collapse_C]
    exact mul_left_cancel₀ hnz (by simpa only [mul_add, mul_assoc] using he)
  simpa only [map_mul, mul_add, mul_assoc] using congrArg (C N * ·) he'

lemma lift_three {N : K[X]} (hn : N.natDegree = 65)
    (hp : Tall p 12) (hq : Tall q 12) (hr : Tall r 14)
    (hpq : N ∣ folded p q) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r) :
    C (folded p q) * r.1 = C (folded r q) * p.1 + C (folded p r) * q.1 ∧
    C (folded p q) * r.2 = C (folded r q) * p.2 + C (folded p r) * q.2 := by
  obtain ⟨f, hf⟩ := hpq
  obtain ⟨g, hg⟩ := hrq
  obtain ⟨h, hh⟩ := hpr
  have hf' : f.natDegree ≤ 9 := quotient_degree hn (folded_degree hp hq) hf
  have hg' : g.natDegree ≤ 11 := quotient_degree hn (folded_degree hr hq) hg
  have hh' : h.natDegree ≤ 11 := quotient_degree hn (folded_degree hp hr) hh
  rw [hf, hg, hh]
  constructor
  · apply lift_coordinate hn hr.x₁ hp.x₁ hq.x₁ hf' hg' hh'
    rw [← hf, ← hg, ← hh, folded_eq, folded_eq, folded_eq]
    unfold wedge
    ring
  · apply lift_coordinate hn hr.x₂ hp.x₂ hq.x₂ hf' hg' hh'
    rw [← hf, ← hg, ← hh, folded_eq, folded_eq, folded_eq]
    unfold wedge
    ring

lemma lift_cross {N : K[X]} (hn : N.natDegree = 65)
    (hp : Tall p 12) (hq : Tall q 12) (hpq : N ∣ folded p q) (hnz : folded p q ≠ 0)
    (hr : Tall r 14) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r)
    (hs : Tall s 14) (hsq : N ∣ folded s q) (hps : N ∣ folded p s) :
    C (folded p q) * det2 r s = C (folded r s) * det2 p q := by
  obtain ⟨hr₁, hr₂⟩ := lift_three hn hp hq hr hpq hrq hpr
  obtain ⟨hs₁, hs₂⟩ := lift_three hn hp hq hs hpq hsq hps
  have he : folded r q * folded p s - folded p r * folded s q =
      folded p q * folded r s := by
    simp only [folded_eq, wedge]
    ring
  apply mul_left_cancel₀ (C_ne_zero.mpr hnz)
  calc
    _ = wedge (C (folded p q) * r.1) (C (folded p q) * r.2)
          (C (folded p q) * s.1) (C (folded p q) * s.2) := by unfold det2 wedge; ring
    _ = (C (folded r q) * C (folded p s) - C (folded p r) * C (folded s q)) *
          det2 p q := by
        rw [hr₁, hr₂, hs₁, hs₂]
        unfold det2 wedge
        ring
    _ = _ := by rw [← map_mul, ← map_mul, ← map_sub, he, map_mul, mul_assoc]

lemma lift_degrees {N : K[X]} (hn : N.natDegree = 65)
    (hp : Tall p 12) (hq : Tall q 12) (hpq : N ∣ folded p q) (hnz : folded p q ≠ 0)
    (hr : Tall r 14) (hrq : N ∣ folded r q) (hpr : N ∣ folded p r)
    (hs : Tall s 14) (hsq : N ∣ folded s q) (hps : N ∣ folded p s)
    (hrs : folded r s ≠ 0) :
    (folded p q).natDegree + xdeg (det2 r s) =
      (folded r s).natDegree + xdeg (det2 p q) := by
  have hmul (a b : K[X][Y]) (ha : a ≠ 0) (hb : b ≠ 0) :
      xdeg (a*b) = xdeg a + xdeg b := by
    rw [xdeg, map_mul, natDegree_mul (by simpa using ha) (by simpa using hb)]
    rfl
  have ht := congrArg xdeg (lift_cross hn hp hq hpq hnz hr hrq hpr hs hsq hps)
  rwa [hmul _ _ (C_ne_zero.mpr hnz) (folded_nonzero hrs),
      hmul _ _ (C_ne_zero.mpr hrs) (folded_nonzero hnz), xdeg_C, xdeg_C] at ht

section Nodes

variable {ι : Type*} [Fintype ι] {x : ι → K}

def nodes (x : ι → K) : K[X] := ∏ i, (X - C (x i ^ 5))

lemma nodes_degree (hN : Fintype.card ι = 65) : (nodes x).natDegree = 65 := by
  rw [nodes, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_univ, smul_eq_mul, mul_one, hN]

omit [Fintype ι] in
lemma folded_vanish (hp : satisfies x p) (hq : satisfies x q) (i : ι) :
    (folded p q).eval (x i ^ 5) = 0 := by
  rw [folded_eq, wedge, eval_sub, eval_mul, eval_mul]
  linear_combination (collapse 25 q.2).eval (x i ^ 5) * hp i -
    (collapse 25 p.2).eval (x i ^ 5) * hq i

lemma nodes_dvd [CharP K 5] (hx : Function.Injective x)
    (hp : satisfies x p) (hq : satisfies x q) : nodes x ∣ folded p q := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : Function.Injective (fun i => x i ^ 5) := (frobenius_inj K 5).comp hx
  apply Finset.prod_dvd_of_coprime (fun i _ j _ h => pairwise_coprime_X_sub_C h5 h)
  intro i _
  exact dvd_iff_isRoot.mpr (folded_vanish hp hq i)

end Nodes

end PaleyClass.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

open Module

variable {ι V : Type*} [Fintype ι] {x : ι → K}
  [AddCommGroup V] [Module K V] [Module.Finite K V]

def line (n : ℕ) : K[X][Y] →ₗ[K] K[X] where
  toFun := collapse n
  map_add' := map_add _
  map_smul' r P := by
    change eval (X ^ n) (r • P) = r • eval (X ^ n) P
    rw [eval_smul]

lemma compact_relation [CharP K 5] (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    (f g : V →ₗ[K] K[X][Y]) (hbound : ∀ r, Tall (f r, g r) 14)
    (hmark : ∀ r, satisfies x (f r, g r))
    (hinj : ∀ r, collapse 25 (f r) = 0 → collapse 25 (g r) = 0 → r = 0)
    {a b : V} (ha : Tall (f a, g a) 12) (hb : Tall (f b, g b) 12)
    (hne : folded (f a, g a) (f b, g b) ≠ 0) :
    finrank K V ≤ 15 ∧
    ∃ P : K[X][Y], P ≠ 0 ∧ xdeg P + finrank K V ≤ 30 ∧ P.natDegree ≤ 2 ∧
      ∀ i, P.evalEval (x i ^ 5) ((x i ^ 5) ^ 25) = 0 := by
  let L (r : V) : Twin K := (f r, g r)
  have hn : (nodes x).natDegree = 65 := nodes_degree hN
  have hd (u v : V) : nodes x ∣ folded (L u) (L v) := nodes_dvd hx (hmark u) (hmark v)
  have he (r s : V) (h : folded (L r) (L s) ≠ 0) :
      (folded (L a) (L b)).natDegree + xdeg (det2 (L r) (L s)) =
      (folded (L r) (L s)).natDegree + xdeg (det2 (L a) (L b)) :=
    lift_degrees hn ha hb (hd a b) hne (hbound r) (hd r b) (hd a r)
      (hbound s) (hd s b) (hd a s) h
  let D := (folded (L a) (L b)).natDegree + 28 - xdeg (det2 (L a) (L b))
  have hD (r s : V) : (folded (L r) (L s)).natDegree ≤ D := by
    by_cases h : folded (L r) (L s) = 0
    · simp [h]
    have h₁ := he r s h
    have h₂ : xdeg (det2 (L r) (L s)) ≤ 14+14 := det2_x (hbound r) (hbound s)
    unfold D
    omega
  let A := (line 25).comp f
  let B := (line 25).comp g
  have hdeg (r : V) : (A r).natDegree ≤ 39 := by
    have hu := (hbound r).x₁
    have hv := (hbound r).y₁
    apply (collapse_degree 25 (f r)).trans
    exact Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)
  have hw (u v : V) : wedge (A u) (B u) (A v) (B v) = folded (L u) (L v) :=
    (folded_eq (L u) (L v)).symm
  obtain ⟨r, s, hrs, hsmall⟩ := small_wedge A B hinj ⟨a,b, by rw [hw]; exact hne⟩
    hdeg (D := D) (by intro u v; rw [hw]; exact hD u v)
  rw [hw] at hrs hsmall
  have hmin := natDegree_le_of_dvd (hd r s) hrs
  have hmax : (folded (L a) (L b)).natDegree ≤ xdeg (det2 (L a) (L b)) + 50 :=
    (collapse_degree 25 (det2 (L a) (L b))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 25 (det2_y ha hb)) _)
  have hprime := he r s hrs
  have hbound₀ : xdeg (det2 (L a) (L b)) ≤ 12 + 12 := det2_x ha hb
  unfold D at hsmall
  refine ⟨by omega, det2 (L r) (L s), folded_nonzero hrs, by omega,
    det2_y (hbound r) (hbound s), fun i => ?_⟩
  rw [← collapse_eval]
  exact folded_vanish (hmark r) (hmark s) i

def wide (f : V →ₗ[K] K[X][Y]) : V × V →ₗ[K] K[X][Y] where
  toFun z := f z.1 + C (X^2) * f z.2
  map_add' := by intro u v; simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; ring
  map_smul' := by intro t u; simp [smul_add]

omit [Module.Finite K V] in
lemma wide_eq (f : V →ₗ[K] K[X][Y]) (v : V × V) :
    wide f v = f v.1 + C (X^2) * f v.2 := rfl

omit [Module.Finite K V] in
lemma wide_collapse (f : V →ₗ[K] K[X][Y]) (v : V × V) :
    collapse 25 (wide f v) = collapse 25 (f v.1) + X^2 * collapse 25 (f v.2) := by
  rw [wide_eq, map_add, map_mul, collapse_C]

omit [Module.Finite K V] in
lemma wide_zero (f : V →ₗ[K] K[X][Y]) (v : V) : wide f (v,0) = f v := by
  change f v + C (X^2) * f 0 = _
  rw [map_zero, mul_zero, add_zero]

omit [Module.Finite K V] in
lemma wide_bounds (f : V →ₗ[K] K[X][Y])
    (hf : ∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1) (v : V × V) :
    xdeg (wide f v) ≤ 14 ∧ (wide f v).natDegree ≤ 1 := by
  rw [wide_eq]
  constructor
  · apply (xdeg_add_le _ _).trans
    apply max_le ((hf v.1).1.trans (by decide))
    apply (xdeg_mul_le _ _).trans
    rw [xdeg_C, natDegree_X_pow]
    exact Nat.add_le_add le_rfl (hf v.2).1
  · apply (natDegree_add_le _ _).trans
    apply max_le (hf v.1).2
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact (hf v.2).2

theorem rank_two_stage [CharP K 5] (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    (f g : V →ₗ[K] K[X][Y])
    (hf : ∀ w, xdeg (f w) ≤ 12 ∧ (f w).natDegree ≤ 1)
    (hg : ∀ w, xdeg (g w) ≤ 12 ∧ (g w).natDegree ≤ 1)
    (hinj : ∀ a b, collapse 25 (f a) + X^2 * collapse 25 (f b) = 0 →
        collapse 25 (g a) + X^2 * collapse 25 (g b) = 0 → a = 0 ∧ b = 0)
    (hmark : ∀ a i, (collapse 25 (f a)).eval (x i ^ 5) +
        x i * (collapse 25 (g a)).eval (x i ^ 5) = 0)
    (hpair : ∃ a b, wedge (collapse 25 (f a)) (collapse 25 (g a))
      (collapse 25 (f b)) (collapse 25 (g b)) ≠ 0) :
    2 * finrank K V ≤ 15 ∧
    ∃ P : K[X][Y], P ≠ 0 ∧ xdeg P + 2 * finrank K V ≤ 30 ∧ P.natDegree ≤ 2 ∧
      ∀ i, P.evalEval (x i ^ 5) ((x i ^ 5) ^ 25) = 0 := by
  obtain ⟨a,b,hab⟩ := hpair
  have hbound (v : V × V) : Tall (wide f v, wide g v) 14 :=
    ⟨(wide_bounds f hf v).1, (wide_bounds g hg v).1,
      (wide_bounds f hf v).2, (wide_bounds g hg v).2⟩
  have hz (v : V × V) : satisfies x (wide f v, wide g v) := by
    intro i
    simp only [wide_collapse, eval_add, eval_mul]
    linear_combination hmark v.1 i + (X^2 : K[X]).eval (x i ^ 5) * hmark v.2 i
  have hsep (v : V × V) (ha : collapse 25 (wide f v) = 0)
      (hb : collapse 25 (wide g v) = 0) : v = 0 := by
    rw [wide_collapse] at ha hb
    obtain ⟨hu,hv⟩ := hinj _ _ ha hb
    exact Prod.ext hu hv
  have hlow (v : V) : Tall (wide f (v,0), wide g (v,0)) 12 := by
    rw [wide_zero, wide_zero]
    exact ⟨(hf v).1, (hg v).1, (hf v).2, (hg v).2⟩
  have hne : folded (wide f (a,0), wide g (a,0)) (wide f (b,0), wide g (b,0)) ≠ 0 := by
    simp only [wide_zero, folded_eq]
    exact hab
  have he := compact_relation hx hN (wide f) (wide g) hbound hz hsep (hlow a) (hlow b) hne
  rwa [Module.finrank_prod, ← two_mul] at he

omit [Fintype ι] in
lemma fifth_pullback [IsAlgClosed K] [CharP K 5] {P : K[X][Y]} (hP : P ≠ 0)
    (hmark : ∀ i, P.evalEval (x i ^ 5) ((x i ^ 5) ^ 25) = 0) :
    ∃ Q : K[X][Y], Q ≠ 0 ∧ xdeg Q = xdeg P ∧ Q.natDegree = P.natDegree ∧
      ∀ i, Q.evalEval (x i) ((x i)^25) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ := (frobeniusEquiv K 5).symm.toRingHom
  have hi : Function.Injective φ := φ.injective
  have hp (a : K) : φ (a ^ 5) = a := (frobeniusEquiv K 5).symm_apply_apply a
  let Q := P.map (mapRingHom φ)
  have he : Q ≠ 0 := (map_ne_zero_iff _ (mapPoly_injective (mapPoly_injective hi))).mpr hP
  refine ⟨Q, he, ?_, natDegree_map_eq_of_injective (mapPoly_injective hi) _, fun i => ?_⟩
  · unfold Q
    rw [xdeg, swap_mapHom, natDegree_map_eq_of_injective (mapPoly_injective hi)]
    rfl
  · have h := liftEval φ P (x i ^ 5) ((x i ^ 5) ^ 25)
    rw [hmark, map_zero, hp, ← pow_mul, mul_comm 5, pow_mul, hp] at h
    exact h


end PaleyClass.Cubic

end
