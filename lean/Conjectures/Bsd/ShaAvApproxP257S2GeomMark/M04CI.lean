import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M03Bertini

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Interpolation ====
section
/-!
# Separators yield interpolation

Over the common zeros assume given bounded-degree separators in the strong
sense: the separator evaluates to one at its point, and its product by any
form vanishing there is in the ideal.

This implies interpolation in high degree. To control the kernel too,
suppose the separators and the original equations together generate in that
degree. (This will be a base point free application.)
-/

section

namespace SAV.CI

variable (X : PV) (d : ℕ) {ι : Type*} (f : ι → X → ℂ)

/-- Where the equations should span the kernel, via multiples. -/
def multiples (m : ℕ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i}

lemma multiples_vanish {m : ℕ} {g : X → ℂ} (hg : g ∈ multiples X d f m)
    (x : X) (hx : x ∈ zeros f) : g x = 0 := by
  induction hg using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,q,-,rfl⟩ := h
    rw [Pi.mul_apply, hx i, mul_zero]
  | zero => rfl
  | add _ _ _ _ a b => rw [Pi.add_apply, a, b, add_zero]
  | smul _ _ _ a => rw [Pi.smul_apply, a, smul_zero]

structure Separators (e : ℕ) where
  b : zeros f → X → ℂ
  mem (x) : b x ∈ X.forms e
  value (x) : b x x = 1
  annihilate (x : zeros f) {n g} : g ∈ X.forms n → g x = 0 → g * b x ∈ multiples X d f (n + e)

namespace Separators

variable {X d f} {e : ℕ} (s : Separators X d f e)

lemma off {x y : zeros f} (hne : x ≠ y) : s.b x y = 0 := by
  by_contra hy
  refine hne (Subtype.ext (X.ext fun i j => ?_))
  let g := X.coord x i • X.var j - X.coord x j • X.var i
  have hg : g ∈ X.forms 1 :=
    sub_mem (Submodule.smul_mem _ _ (X.var_mem _)) (Submodule.smul_mem _ _ (X.var_mem _))
  have he (z) : g z = 0 ↔ X.coord x i * X.coord z j = X.coord x j * X.coord z i :=
    sub_eq_zero
  have hz := multiples_vanish X d f (s.annihilate x hg ((he _).mpr (mul_comm ..))) y y.property
  exact (he _).mp ((mul_eq_zero.mp hz).resolve_right hy)

include s in
lemma finite : (zeros f).Finite := by
  have h : LinearIndependent ℂ (fun x => (⟨s.b x, s.mem x⟩ : X.forms e)) := by
    refine linearIndependent_iff'.mpr fun t c hc x hx => ?_
    replace hc := congrArg (X.forms e).subtype hc
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype] at hc
    replace hc := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single_of_mem x hx, s.value, mul_one] at hc
    · exact hc
    · exact fun y _ hne => mul_eq_zero_of_right _ (s.off hne)
  exact h.finite

include s in
lemma surj {m : ℕ} (hm : e ≤ m) (a : zeros f → ℂ) :
    ∃ g ∈ X.forms m, ∀ x : zeros f, g x = a x := by
  letI := s.finite.fintype
  refine ⟨∑ x, a x • (X.var (X.lead x) ^ (m-e) * s.b x), sum_mem (fun x _ => ?_), fun x => ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    simpa only [one_mul, Nat.sub_add_cancel hm] using
      X.mul_mem (X.pow_mem (X.var_mem (X.lead x)) (m-e)) (s.mem x)
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.var, SAV.PV.coord_lead, s.value]
    · intro y _ hne
      simp [s.off hne]
    · simp

lemma free (x : X) : ∃ i, Sum.elim f s.b i x ≠ 0 := by
  by_cases hx : x ∈ zeros f
  · exact ⟨.inr ⟨x,hx⟩, (s.value ⟨x,hx⟩).trans_ne one_ne_zero⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    exact ⟨.inl i, hi⟩

/-- Interpolation follows if augmenting the equations by separators gives
generation. -/
lemma interp {m : ℕ} (hm : e ≤ m)
    (h : X.forms m ≤ Submodule.span ℂ
      {p | ∃ i, ∃ q ∈ X.forms (m - Sum.elim (fun _ => d) (fun _ => e) i),
        p = q * Sum.elim f s.b i}) :
    Conjectures.Bsd.ShaAvApproxBaseV1.CI.Interp X d f m := by
  refine ⟨s.finite, s.surj hm, fun {g} hg hv => ?_⟩
  letI := s.finite.fintype
  let L (x : zeros f) := X.var (X.lead x) ^ (m-e)
  suffices g - ∑ x : zeros f, g x • (L x * s.b x) ∈ multiples X d f m by
    simpa [multiples, show ∀ x : zeros f, g x = 0 from fun x => hv x x.property] using this
  replace hg := h hg
  clear hv
  induction hg using Submodule.span_induction with
  | zero => simp
  | add g k _ _ a b =>
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem a b
  | smul c g _ a =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ _ a
  | mem p hp =>
    obtain ⟨i,q,hq,rfl⟩ := hp
    cases i with
    | inl i =>
      simp [show ∀ x : zeros f, f i x = 0 from fun x => x.property i]
      exact Submodule.subset_span ⟨i, q, hq, rfl⟩
    | inr x =>
      rw [Sum.elim_inr] at hq
      simp only [Sum.elim_inr, Pi.mul_apply]
      rw [Finset.sum_eq_single x]
      · rw [s.value, mul_one, ← smul_mul_assoc, ← sub_mul]
        have hL : L x ∈ X.forms (m-e) := by
          simpa using X.pow_mem (X.var_mem (X.lead x)) (m-e)
        have hh := sub_mem hq (Submodule.smul_mem _ (q x) hL)
        have ha := s.annihilate x hh (by simp [L, Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.var, SAV.PV.coord_lead])
        rwa [Nat.sub_add_cancel hm] at ha
      · intro y _ hne
        simp [s.off (Ne.symm hne)]
      · simp

end Separators
end SAV.CI
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Separator ====
section
/-!
# Matrix trick for a separator

Consider an ideal with a transverse zero `x`, where transversality can be
tested on elements of degree at most `d+1`. We construct a homogeneous
separator of degree (number of variables) times `d`, which takes value one
at `x` but annihilates (modulo the ideal) any homogeneous polynomial vanishing
at `x`. It's a determinant whose entries come from expanding the equations
in terms of the coordinate differences from `x`.
-/

section
noncomputable section

namespace SAV.CI

open MvPolynomial

variable {σ : Type*} {x : σ → ℂ} {s : σ}

def diff (x : σ → ℂ) (s j : σ) : MvPolynomial σ ℂ := X j - C (x j) * X s

lemma homogeneous_diff (x : σ → ℂ) (s j : σ) :
    (diff x s j).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)

lemma mem_span_diff (s : σ) {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous d) (he : eval x p = 0) :
    p ∈ Ideal.span (Set.range (diff x s)) := by
  let q := Ideal.Quotient.mk (Ideal.span (Set.range (diff x s)))
  let g := q.comp C
  have h : q = (eval (q (X s) • (g ∘ x))).comp (map g) := by
    ext j
    · simp [g]
    · rw [RingHom.comp_apply, map_X, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]
      change _ = q (C (x j)) * _
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [h, RingHom.comp_apply, (hp.map g).eval_smul, ← map_eval, he, map_zero, mul_zero]

variable [Fintype σ]

lemma expand_diff (s : σ) {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous (d + 1)) (he : eval x p = 0) :
    ∃ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) ∧ w ⬝ᵥ diff x s = p := by
  classical
  refine hom_induction (P := fun p => ∃ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) ∧ w ⬝ᵥ diff x s = p) (homogeneous_diff x s) hp (mem_span_diff s hp he)
    ⟨0, fun _ => isHomogeneous_zero .., zero_dotProduct _⟩ ?_ ?_
  · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v+w, fun i => (hv i).add (hw i), add_dotProduct ..⟩
  · intro i n q hn hq
    obtain rfl : n = d := by omega
    refine ⟨Pi.single i q, fun j => ?_, by simp⟩
    rw [Pi.single_apply]
    split
    · exact hq
    · exact isHomogeneous_zero ..

private lemma top_of_dual (S : Submodule ℂ (σ → ℂ))
    (h : ∀ v, (∀ w ∈ S, w ⬝ᵥ v = 0) → v = 0) : S = ⊤ := by
  classical
  by_contra hs
  obtain ⟨f, hf, hS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
  let v (i : σ) := f (Pi.single i 1)
  have he (w : σ → ℂ) : f w = w ⬝ᵥ v := by
    have he : w = ∑ i, w i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [he, map_sum]
    simp [dotProduct, v]
  have hv : v = 0 := h v fun w hw => (he w).symm.trans (hS hw)
  exact hf (LinearMap.ext fun w => by simp [he, hv])

variable {J : Ideal (MvPolynomial σ ℂ)} {d : ℕ}

lemma separator_of_dual
    (h : ∀ v : σ → ℂ, (∀ w : σ → MvPolynomial σ ℂ,
      (∀ j, (w j).IsHomogeneous d) → w ⬝ᵥ diff x s ∈ J →
      (eval x ∘ w) ⬝ᵥ v = 0) → v = 0) :
    ∃ b : MvPolynomial σ ℂ,
      b.IsHomogeneous (Fintype.card σ * d) ∧ eval x b = 1 ∧
      ∀ {n} {p : MvPolynomial σ ℂ}, p.IsHomogeneous n → eval x p = 0 → p * b ∈ J := by
  classical
  let S : Submodule ℂ (σ → ℂ) := {
    carrier := {u | ∃ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) ∧
      w ⬝ᵥ diff x s ∈ J ∧ eval x ∘ w = u}
    zero_mem' := ⟨0, fun _ => isHomogeneous_zero .., by simp, by ext; simp⟩ , add_mem' := by
      rintro _ _ ⟨v,hv,hv',rfl⟩ ⟨w,hw,hw',rfl⟩
      refine ⟨v+w, fun i => (hv i).add (hw i), ?_, by ext; simp⟩
      rw [add_dotProduct]
      exact add_mem hv' hw'
    smul_mem' := by
      rintro c _ ⟨w,hw,hw',rfl⟩
      refine ⟨(C c : MvPolynomial σ ℂ) • w, fun i => (hw i).C_mul c, ?_, by ext; simp⟩
      rw [smul_dotProduct]
      exact J.smul_mem _ hw' }
  have hS : S = ⊤ := top_of_dual S fun v hv =>
    h v fun w hw hJ => hv _ ⟨w, hw, hJ, rfl⟩
  have hr (i : σ) := show (1 : Matrix σ σ ℂ) i ∈ S from hS.symm ▸ Submodule.mem_top
  change ∀ i, ∃ w, _ at hr
  choose W hW hJ he using hr
  let M := Matrix.of W
  refine ⟨M.det, ?_, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun π _ => ?_
    rw [← map_intCast (C (R := ℂ) (σ := σ))]
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ (fun i => M (π i) i) (fun _ => d)
      (fun i _ => hW _ i)
  · have he' : (eval x).mapMatrix M = 1 := Matrix.ext fun i j => congrFun (he i) j
    rw [RingHom.map_det, he', Matrix.det_one]
  · intro n p hp he
    have hmem := mem_span_diff s hp he
    clear hp he
    induction hmem using Submodule.span_induction with
    | mem p h =>
      obtain ⟨i,rfl⟩ := h
      rw [adj_mul_expand]
      exact sum_mem fun j _ => J.mul_mem_right _ (hJ j)
    | zero => simp
    | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
    | smul _ _ _ a => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left _ a

private lemma dPol_sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (v : σ → ℂ) :
    dPol (∑ i ∈ t, f i) x v = ∑ i ∈ t, dPol (f i) x v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dPol_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, dPol_add, ih, Finset.sum_insert hi]

lemma dPol_expansion (hx : x s = 1) (w : σ → MvPolynomial σ ℂ)
    {v : σ → ℂ} (hv : v s = 0) :
    dPol (w ⬝ᵥ diff x s) x v = (eval x ∘ w) ⬝ᵥ v := by
  rw [dotProduct, dotProduct, dPol_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dPol_mul, diff, dPol_sub, dPol_X, dPol_C, hv, hx]

/-- Existence of a strong separator given a finite-degree tangent test. -/
lemma separator (hx : x s = 1)
    (ht : ∀ v : σ → ℂ, v s = 0 →
      (∀ {n} {p : MvPolynomial σ ℂ}, n ≤ d + 1 → p.IsHomogeneous n →
        p ∈ J → eval x p = 0 → dPol p x v = 0) → v = 0) :
    ∃ b : MvPolynomial σ ℂ,
      b.IsHomogeneous (Fintype.card σ * d) ∧ eval x b = 1 ∧
      ∀ {n} {p : MvPolynomial σ ℂ}, p.IsHomogeneous n → eval x p = 0 → p * b ∈ J := by
  classical
  refine separator_of_dual (s := s) fun v hv => ?_
  have vs : v s = 0 := by
    let w : σ → MvPolynomial σ ℂ := Pi.single s (X s ^ d)
    have hz : diff x s s = 0 := by simp [diff, hx]
    have he : eval x ∘ w = Pi.single s 1 := by
      funext j
      by_cases h : j = s <;> simp [w, h, hx]
    have wh (j) : (w j).IsHomogeneous d := by
      unfold w
      rw [Pi.single_apply]
      split
      · exact isHomogeneous_X_pow ..
      · exact isHomogeneous_zero ..
    have hw := hv w wh (by simp [w, hz])
    rwa [he, single_dotProduct, one_mul] at hw
  refine ht v vs fun {n p} hn hp hJ he => ?_
  let q : MvPolynomial σ ℂ := X s ^ (d + 1 - n)
  have qe : eval x q = 1 := by simp [q, hx]
  have hh : (q * p).IsHomogeneous (d + 1) := by
    simpa only [Nat.sub_add_cancel hn] using (isHomogeneous_X_pow s (d + 1 - n)).mul hp
  obtain ⟨w, hw, hw'⟩ := expand_diff (x := x) s hh (by rw [map_mul, he, mul_zero])
  have hz := hv w hw (hw'.symm ▸ J.mul_mem_left q hJ)
  rwa [← dPol_expansion hx w vs, hw', dPol_mul, qe, he, one_mul, zero_mul, add_zero] at hz

end SAV.CI
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Triangular ====
section
/-!
# Triangular test independence
-/

section

namespace SAV.CI

lemma triangular {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (step : ι → ℕ) (test : ι → V →ₗ[K] K) (w : ι → V)
    (diag : ∀ i, test i (w i) = 1)
    (off : ∀ i j, step i ≤ step j → i ≠ j → test i (w j) = 0) :
    LinearIndependent K w := by
  classical
  refine linearIndependent_iff'.mpr fun s c he => ?_
  suffices ∀ n i, step i = n → i ∈ s → c i = 0 from fun i => this (step i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi hs
    have h := congrArg (test i) he
    rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hs] at h
    · rwa [map_smul, diag, smul_eq_mul, mul_one] at h
    · intro j hj hne
      rcases lt_or_ge (step j) (step i) with hlt | hle
      · rw [ih (step j) (hi ▸ hlt) j rfl hj, zero_smul, map_zero]
      · rw [map_smul, off i j hle hne.symm, smul_zero]

open MvPowerSeries

variable {σ K : Type*} [Field K]

def Initial (p : MvPowerSeries σ K) (a : σ →₀ ℕ) (r : K) : Prop :=
  (a.degree : ℕ∞) ≤ p.order ∧ homogeneousComponent a.degree p = monomial a r

namespace Initial

variable {p q : MvPowerSeries σ K} {a : σ →₀ ℕ} {r : K}

lemma of_constant (h : constantCoeff p = r) : Initial p 0 r := by
  classical
  refine ⟨by simp, ?_⟩
  ext b
  by_cases hb : b = 0 <;>
    simp [coeff_homogeneousComponent, coeff_C, Finsupp.degree_eq_zero_iff, hb, h]

variable [DecidableEq σ]

lemma coeff_eq (h : Initial p a r) (b : σ →₀ ℕ) (hb : b.degree ≤ a.degree) :
    coeff b p = if b = a then r else 0 := by
  rcases eq_or_lt_of_le hb with hb | hb
  · rw [← coeff_monomial, ← h.2, coeff_homogeneousComponent, if_pos hb]
  · rw [if_neg (show b ≠ a from by rintro rfl; exact lt_irrefl _ hb)]
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hb) h.1)

lemma mul_linear (h : Initial p a r) (hq : constantCoeff q = 0)
    (i : σ) (hi : r ≠ 0 → ∀ j, coeff (Finsupp.single j 1) q = if j = i then 1 else 0) :
    Initial (p * q) (a + Finsupp.single i 1) r := by
  have k : ((1 : ℕ) : ℕ∞) ≤ q.order := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mpr hq
  rw [Initial, map_add, Finsupp.degree_single, Nat.cast_add]
  refine ⟨(add_le_add h.1 k).trans le_order_mul, ?_⟩
  rw [homogeneousComponent_mul_of_le_order h.1 k, h.2]
  by_cases hr : r = 0
  · simp [hr]
  have he : homogeneousComponent 1 q = monomial (Finsupp.single i 1) 1 := by
    ext b
    rw [coeff_homogeneousComponent, coeff_monomial]
    split
    · rename_i hb
      obtain ⟨j,rfl⟩ : b ∈ Set.range (fun j => Finsupp.single j 1) := by
        rw [Finsupp.range_single_one]
        exact hb
      simp only [hi hr, (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
    · rename_i hb
      rw [if_neg (show b ≠ Finsupp.single i 1 from by
        rintro rfl; exact hb (Finsupp.degree_single ..))]
  rw [he, monomial_mul_monomial, mul_one]

end Initial
end SAV.CI
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Fraction ====
section
/-!
# Homogeneous fractions on infinitesimal points

Evaluation rules with polynomial input only. The key point is that identities between
homogeneous polynomials on closed points transfer to the infinitesimal point, even if
its ring of values is not reduced. In particular any homogeneous representation of a
regular function gives a true identity after evaluation; one doesn't need to verify
regularity of a chosen rational expression along the infinitesimal.

-/

section
noncomputable section

namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

open MvPolynomial hiding X eval
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R)
variable {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f g : X → ℂ}

/-- Homogeneous identities transfer. -/
lemma aeval_coord_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev P = X.ev Q) : aeval p.coord P = aeval p.coord Q := by
  rw [← sub_eq_zero, ← map_sub]
  exact p.vanish (hp.sub hq) (fun x => by
    rw [map_sub, sub_eq_zero]
    have h' : aeval (X.coord x) P = aeval (X.coord x) Q := congrFun h x
    simpa using h')

lemma res_aeval_coord (Q : MvPolynomial X.ι ℂ) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (aeval p.coord Q) = X.ev Q p.base := by
  rw [comp_aeval_apply]
  simp only [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.reduce]
  rfl

lemma unit_aeval_coord (h : X.ev Q p.base ≠ 0) : IsUnit (aeval p.coord Q) :=
  Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [res_aeval_coord])

private lemma mem_forms_aux : f ∈ X.forms d ↔
    ∃ P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f := Iff.rfl

lemma regAt_iff_exists_fraction {x : X} :
    X.RegAt x f ↔ ∃ pq, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.IsFraction X x f pq := by
  simp only [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.RegAt, mem_forms_aux]
  constructor
  · rintro ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he⟩
    exact ⟨(P, Q), ⟨d, hp, hq⟩, hx, he.symm⟩
  · rintro ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩
    exact ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he.symm⟩

lemma exists_fraction {x : X} (hf : X.RegAt x f) :
    ∃ (d : ℕ) (P Q : MvPolynomial X.ι ℂ),
      P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ X.ev Q x ≠ 0 ∧ X.ev Q * f = X.ev P := by
  obtain ⟨⟨P,Q⟩, ⟨d, hp, hq⟩, hx, h⟩ := regAt_iff_exists_fraction.mp hf
  exact ⟨d, P, Q, hp, hq, hx, h⟩

/-- Cross-multiplied identities with any denominator, even vanishing. -/
lemma mul_eval_eq (hf : X.RegAt p.base f)
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.eval, dif_pos (regAt_iff_exists_fraction.mp hf)]
  generalize he : (regAt_iff_exists_fraction.mp hf).choose = r
  rcases r with ⟨A,B⟩
  have h' := (regAt_iff_exists_fraction.mp hf).choose_spec
  rw [he] at h'
  change (∃ e, A.IsHomogeneous e ∧ B.IsHomogeneous e) ∧
    X.ev B p.base ≠ 0 ∧ X.ev B * f = X.ev A at h'
  rcases h' with ⟨⟨e, ha, hb⟩, hx, h'⟩
  have hab := SAV.PV.Inf.aeval_coord_eq p (hq.mul ha) (hp.mul hb) (by
    rw [map_mul, map_mul, ← h, ← h']
    ac_rfl)
  rw [map_mul, map_mul] at hab
  change _ * (aeval p.coord A * Ring.inverse (aeval p.coord B)) = _
  rw [← mul_assoc, hab, Ring.mul_inverse_cancel_right _ _ (SAV.PV.Inf.unit_aeval_coord p hx)]

lemma mul_eval_eq' (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P :=
  SAV.PV.Inf.mul_eval_eq p (regAt_iff_exists_fraction.mpr ⟨(P,Q), ⟨d,hp,hq⟩, hx, h⟩) hp hq h

lemma eval_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    p.eval f = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  rw [← SAV.PV.Inf.mul_eval_eq' p hp hq hx h, mul_comm _ (p.eval f),
    Ring.mul_inverse_cancel_right _ _ (SAV.PV.Inf.unit_aeval_coord p hx)]

lemma eval_of_not_regAt (hf : ¬X.RegAt p.base f) :
    p.eval f = algebraMap ℂ R (f p.base) := by
  rw [eval, dif_neg (mt regAt_iff_exists_fraction.mpr hf)]

lemma res_eval (f : X → ℂ) : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (p.eval f) = f p.base := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,h⟩ := exists_fraction hf
    apply mul_left_cancel₀ hx
    calc
      _ = Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (aeval p.coord Q * p.eval f) := by rw [map_mul, res_aeval_coord]
      _ = _ := by rw [SAV.PV.Inf.mul_eval_eq p hf hp hq h, res_aeval_coord, ← h]; rfl
  · simp [eval_of_not_regAt _ hf]

lemma unit_eval : IsUnit (p.eval f) ↔ f p.base ≠ 0 := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Aug.isUnit_iff, res_eval]

lemma map_eval (h : R →ₐ[ℂ] S) (f : X → ℂ) :
    (p.map h).eval f = h (p.eval f) := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
    rw [SAV.PV.Inf.eval_eq (p.map h) hp hq hx he, SAV.PV.Inf.eval_eq p hp hq hx he, map_mul,
      Conjectures.Bsd.ShaAvApproxBaseV1.Aug.map_inverse, comp_aeval_apply, comp_aeval_apply]
    rfl
  · rw [SAV.PV.Inf.eval_of_not_regAt (p.map h) hf, SAV.PV.Inf.eval_of_not_regAt p hf, h.commutes]; rfl

lemma lift_eval (x : X) (f : X → ℂ) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R).eval f = algebraMap ℂ R (f x) := by
  by_cases hf : X.RegAt x f
  · obtain ⟨d, P, Q, hp, hq, hx, he⟩ := exists_fraction hf
    have e := SAV.PV.Inf.eval_eq (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) hp hq hx he
    rw [e]
    have hc : aeval (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R).coord = (Algebra.ofId ℂ R).comp (aeval (X.coord x)) := by
      ext i; simp [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift]
    rw [hc, AlgHom.comp_apply, AlgHom.comp_apply]
    have hq0 : (aeval (X.coord x)) Q ≠ 0 := by rwa [aeval_eq_eval, ← SAV.PV.ev_apply]
    have hinv : Ring.inverse (algebraMap ℂ R (aeval (X.coord x) Q)) = algebraMap ℂ R (aeval (X.coord x) Q)⁻¹ := by
      have h1 : algebraMap ℂ R (aeval (X.coord x) Q) * algebraMap ℂ R (aeval (X.coord x) Q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq0, map_one]
      have h2 := Ring.inverse_mul_cancel (algebraMap ℂ R (aeval (X.coord x) Q)) (IsUnit.of_mul_eq_one _ h1)
      calc Ring.inverse (algebraMap ℂ R (aeval (X.coord x) Q)) = Ring.inverse (algebraMap ℂ R (aeval (X.coord x) Q)) * (algebraMap ℂ R (aeval (X.coord x) Q) * algebraMap ℂ R (aeval (X.coord x) Q)⁻¹) := by rw [h1, mul_one]
        _ = algebraMap ℂ R (aeval (X.coord x) Q)⁻¹ := by rw [← mul_assoc, h2, one_mul]
    rw [Algebra.ofId_apply, Algebra.ofId_apply, hinv]; rw [show algebraMap ℂ R ((aeval (X.coord x)) P) * algebraMap ℂ R ((aeval (X.coord x)) Q)⁻¹ = algebraMap ℂ R ((aeval (X.coord x)) P * ((aeval (X.coord x)) Q)⁻¹) from (map_mul ..).symm]
    congr 1; simp only [aeval_eq_eval]
    have hmul : MvPolynomial.eval (X.coord x) Q * f x = MvPolynomial.eval (X.coord x) P := by
      simpa [SAV.PV.ev_apply] using congrFun he x
    have hx' : MvPolynomial.eval (X.coord x) Q ≠ 0 := by
      simpa [SAV.PV.ev_apply] using hx
    rw [← hmul]
    field_simp [hx']
  · exact SAV.PV.Inf.eval_of_not_regAt (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) hf

private lemma lead_aux (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

lemma res_form (d : ℕ) (f : X → ℂ) : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (p.form d f) = f p.base := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form, res_eval, lead_aux, one_pow, div_one]

lemma unit_form : IsUnit (p.form d f) ↔ f p.base ≠ 0 := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Aug.isUnit_iff, res_form]

lemma map_form (h : R →ₐ[ℂ] S) (d : ℕ) (f : X → ℂ) :
    (p.map h).form d f = h (p.form d f) := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form, map_eval]; rfl

lemma lift_form (x : X) (d : ℕ) (f : X → ℂ) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R).form d f = algebraMap ℂ R (f x) := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form, lift_eval]; change algebraMap ℂ R (f x / X.coord x (X.lead x) ^ d) = _; rw [lead_aux, one_pow, div_one]

lemma eval_const (c : ℂ) :
    p.eval (fun _ => c) = algebraMap ℂ R c := by
  have he := SAV.PV.Inf.eval_eq p (f := fun _ => c) (isHomogeneous_C _ c)
    (isHomogeneous_one _ _) (by simp) (by
      rw [map_one, one_mul]
      funext x
      change c = aeval (X.coord x) _
      simp)
  simpa using he

lemma eval_zero : p.eval 0 = 0 := (SAV.PV.Inf.eval_const p 0).trans (map_zero _)
lemma eval_one : p.eval 1 = 1 := (SAV.PV.Inf.eval_const p 1).trans (map_one _)

lemma eval_add (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f + g) = p.eval f + p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (SAV.PV.Inf.unit_aeval_coord p hu).mul_left_cancel
  rw [SAV.PV.Inf.mul_eval_eq' p ((hp.mul hb).add (hq.mul ha)) (hq.mul hb) hu (by
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_add, map_mul, map_mul, map_mul, ← SAV.PV.Inf.mul_eval_eq p hf hp hq h,
    ← SAV.PV.Inf.mul_eval_eq p hg ha hb h']
  ring

lemma eval_mul (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f * g) = p.eval f * p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (SAV.PV.Inf.unit_aeval_coord p hu).mul_left_cancel
  rw [SAV.PV.Inf.mul_eval_eq' p (hp.mul ha) (hq.mul hb) hu (by
    rw [map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_mul, map_mul, ← SAV.PV.Inf.mul_eval_eq p hf hp hq h,
    ← SAV.PV.Inf.mul_eval_eq p hg ha hb h']
  ring

lemma eval_mul_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x * g x) = p.eval f * p.eval g := SAV.PV.Inf.eval_mul p hf hg

lemma eval_add_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x + g x) = p.eval f + p.eval g := SAV.PV.Inf.eval_add p hf hg

lemma eval_polynomial_ratio (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) :
    p.eval (X.ev P / X.ev Q) = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  apply ((SAV.PV.Inf.unit_aeval_coord p hx).mul (SAV.PV.Inf.unit_aeval_coord p hx)).mul_left_cancel
  rw [← map_mul]

  have hu : X.ev (Q * Q) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hx hx
  rw [SAV.PV.Inf.mul_eval_eq' p (hq.mul hp) (hq.mul hq) hu (by
    rw [map_mul,map_mul]
    funext x
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h : X.ev Q x = 0
    · simp [h]
    · rw [mul_assoc, mul_div_cancel₀ _ h])]
  rw [map_mul, map_mul, mul_assoc, mul_comm _ (Ring.inverse _),
    Ring.mul_inverse_cancel_left _ _ (SAV.PV.Inf.unit_aeval_coord p hx)]

lemma form_ev (hp : P.IsHomogeneous d) : p.form d (X.ev P) = aeval p.coord P := by
  let Q : MvPolynomial X.ι ℂ := MvPolynomial.X (X.lead p.base) ^ d
  have hq : Q.IsHomogeneous d := by
    simpa using (isHomogeneous_X (R := ℂ) (X.lead p.base)).pow d
  have he (x : X) : X.ev Q x = X.coord x (X.lead p.base) ^ d := by
    change aeval (X.coord x) Q = _
    simp [Q]
  have hu : X.ev Q p.base ≠ 0 := by simp [he, lead_aux]
  have hn : aeval p.coord Q = 1 := by simp [Q, p.norm]
  dsimp only [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form]; rw [show (fun x => X.ev P x / X.coord x (X.lead p.base) ^ d) = X.ev P / X.ev Q from
    funext fun x => by rw [Pi.div_apply, he], SAV.PV.Inf.eval_polynomial_ratio p hp hq hu, hn]
  simp

lemma eval_ratio (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.form d f * Ring.inverse (p.form d g) := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [SAV.PV.Inf.eval_polynomial_ratio p hp hq hx, SAV.PV.Inf.form_ev p hp, SAV.PV.Inf.form_ev p hq]

lemma form_zero (d : ℕ) : p.form d 0 = 0 := by
  rw [← map_zero X.ev, SAV.PV.Inf.form_ev p (isHomogeneous_zero ..), map_zero]

lemma form_deg_zero (f : X → ℂ) : p.form 0 f = p.eval f := by
  dsimp only [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form]; simp only [pow_zero, div_one]

lemma form_add (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f + g) = p.form d f + p.form d g := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [← map_add, SAV.PV.Inf.form_ev p (hp.add hq), SAV.PV.Inf.form_ev p hp, SAV.PV.Inf.form_ev p hq, map_add]

lemma form_smul (c : ℂ) (hf : f ∈ X.forms d) :
    p.form d (c • f) = c • p.form d f := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  rw [← map_smul, SAV.PV.Inf.form_ev p _, SAV.PV.Inf.form_ev p hp, map_smul]
  exact (homogeneousSubmodule X.ι ℂ d).smul_mem c hp

/-- Evaluation on the form space as a linear map. -/
def formLinear (d : ℕ) : X.forms d →ₗ[ℂ] R where
  toFun f := p.form d f
  map_add' f g := SAV.PV.Inf.form_add p f.property g.property
  map_smul' c f := SAV.PV.Inf.form_smul p c f.property

lemma formLinear_apply (f : X.forms d) : SAV.PV.Inf.formLinear p d f = p.form d f := rfl

lemma form_sub (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f - g) = p.form d f - p.form d g :=
  by rw [sub_eq_add_neg, SAV.PV.Inf.form_add p hf (Submodule.neg_mem _ hg), ← neg_one_smul ℂ g, SAV.PV.Inf.form_smul p (-1) hg, neg_one_smul, ← sub_eq_add_neg]

lemma form_neg (hf : f ∈ X.forms d) :
    p.form d (-f) = -p.form d f :=
  by rw [← neg_one_smul ℂ f, SAV.PV.Inf.form_smul p (-1) hf, neg_one_smul]

lemma form_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, f i ∈ X.forms d) :
    p.form d (∑ i ∈ s, f i) = ∑ i ∈ s, p.form d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [show (0 : X → ℂ) = X.ev 0 from (map_zero _).symm, SAV.PV.Inf.form_ev p (isHomogeneous_zero ..), map_zero]
  | @insert i s hi ih =>
    have hf₁ := hf i (Finset.mem_insert_self ..)
    have hf₂ : ∀ j ∈ s, f j ∈ X.forms d :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      SAV.PV.Inf.form_add p hf₁ (Submodule.sum_mem _ hf₂), ih hf₂]

lemma form_mul {e : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    p.form (d+e) (f * g) = p.form d f * p.form e g := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [← map_mul, SAV.PV.Inf.form_ev p (hp.mul hq), SAV.PV.Inf.form_ev p hp, SAV.PV.Inf.form_ev p hq, map_mul]

lemma form_pow (hf : f ∈ X.forms d) (n : ℕ) :
    p.form (n*d) (f^n) = p.form d f ^ n := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  rw [← map_pow, SAV.PV.Inf.form_ev p _, SAV.PV.Inf.form_ev p hp, map_pow]
  simpa [Nat.mul_comm] using hp.pow n

lemma form_var (i : X.ι) : p.form 1 (X.var i) = p.coord i := by
  have h : X.var i = X.ev (MvPolynomial.X i) :=
    funext fun x => (aeval_X (X.coord x) i).symm
  rw [h, SAV.PV.Inf.form_ev p (isHomogeneous_X ℂ i), aeval_X]

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.NN.Growth ====
section
/-!
# Growth from sandwiching by shifted binomial coefficients
-/

section


namespace SAV.NN

open Filter Asymptotics
open scoped Topology

/-- Asymptotic ratio of a shifted binomial coefficient to a shifted power. -/
theorem tendsto_shift_choose (a b g : ℕ) :
    Tendsto (fun n : ℕ => ((n + a).choose g : ℝ) / (↑(n + b) : ℝ) ^ g) atTop
      (𝓝 (1 / (g.factorial : ℝ))) := by
  apply (((isEquivalent_choose g).comp_tendsto (tendsto_add_atTop_nat a)).div
    (IsEquivalent.refl (u := fun n => (↑(n + b) : ℝ) ^ g))).symm.tendsto_nhds
  have h : Tendsto (fun n : ℕ => (↑(n + a) : ℝ) / (↑(n + b) : ℝ)) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds
      (a : ℝ) (b : ℝ) 1 one_ne_zero
  rw [← one_pow g (M := ℝ)]
  refine ((h.pow g).div_const _).congr (fun n => ?_)
  simp only [div_pow, Pi.div_apply, Function.comp_apply]
  exact div_right_comm _ _ _

/-- Asymptotics of a sequence trapped between multiples of binomial coefficients
up to shifts. -/
theorem tendsto_of_choose_bounds (f : ℕ → ℕ) (e g c : ℕ)
    (hl : ∀ n, e * (n + g).choose g ≤ f (n + c))
    (hu : ∀ n, f n ≤ e * (n + c + g).choose g)
    (a b : ℕ) :
    Tendsto (fun n : ℕ => (f (n + a) : ℝ) / (↑(n + b) : ℝ) ^ g) atTop
      (𝓝 ((e : ℝ) / g.factorial)) := by
  rw [← mul_one_div (e : ℝ) (g.factorial : ℝ)]
  apply (tendsto_add_atTop_iff_nat c).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_shift_choose (a + g) (c + b) g).const_mul _)
    ((tendsto_shift_choose (c + a + c + g) (c + b) g).const_mul _) ?_ ?_
  · intro n
    dsimp only
    rw [← mul_div_assoc, ← Nat.add_assoc n c b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Nat.add_assoc, Nat.add_right_comm n c a]
    exact_mod_cast hl (n + a)
  · intro n
    dsimp only
    rw [← mul_div_assoc, ← Nat.add_assoc n c b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [← Nat.add_assoc]
    exact_mod_cast hu (n + c + a)

end SAV.NN
end
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
