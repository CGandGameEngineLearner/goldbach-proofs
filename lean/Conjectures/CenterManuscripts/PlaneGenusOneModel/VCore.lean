import Mathlib
import Conjectures.CenterManuscripts.ModelRationalTransport

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/ModelPaddedExistence/Core.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

noncomputable section

namespace Conjectures.CenterManuscripts.MpeCoreV1

abbrev L := List (ℤ × ℕ × ℕ)
abbrev M := L × L × L
abbrev K := AlgebraicClosure ℚ
abbrev R := MvPolynomial (Fin 2) K
abbrev QP := MvPolynomial (Fin 2) ℚ

def poly (l : L) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def Z (l : L) : Set (ℚ × ℚ) := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}
def absq (l : L) : Prop := Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l))

def high (l : L) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l)) ∧
    ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

def par (l : L) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

def one (l : L) : Prop := absq l ∧ ¬ high l ∧ ¬ par l

def bad (l : L) (u : ℚ × ℚ) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

def Cpred (l : L) : Prop := one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u

def Dset (l : L) : Set (Option ℚ) :=
  {v : Option ℚ |
    let x : ℚ := if v.isSome then 1 else 0
    let y : ℚ := v.getD 1
    ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map
      (fun t => (t.1 : ℚ) * x ^ t.2.1 * y ^ t.2.2)).sum = 0}

def ev (l : L) (u : K × K) : K := MvPolynomial.aeval ![u.1, u.2] (poly l)
def U (l : L) (p : M) : Set (K × K) := {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}
def act (p : M) (u : K × K) : K × K := (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u)

def iso (l w : L) (p q : M) : Prop :=
  (U l p).Nonempty ∧ (U w q).Nonempty ∧
    (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧
    (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u)

def X (l : L) (p : M) : Set (ℚ × ℚ) := Z l ∩ Z p.1

def balanced (l w : L) (p q : M) (B : List (ℚ × ℚ)) : Prop :=
  (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard

def ok (l : L) (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) (w : L) (p q : M) : Prop :=
  one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧
    (e = true → balanced l w p q B)

def rat (l : L) : QP := MvPolynomial.map (Int.castRingHom ℚ) (poly l)
def extK (l : L) : R := MvPolynomial.map (Int.castRingHom K) (poly l)
def evQ (l : L) (u : ℚ × ℚ) : ℚ := MvPolynomial.aeval ![u.1, u.2] (poly l)
def UQ (l : L) (p : M) : Set (ℚ × ℚ) := {u : ℚ × ℚ | evQ l u = 0 ∧ evQ p.1 u ≠ 0}
def actQ (p : M) (u : ℚ × ℚ) : ℚ × ℚ := (evQ p.2.1 u / evQ p.1 u, evQ p.2.2 u / evQ p.1 u)
def liftQ (u : ℚ × ℚ) : K × K := (algebraMap ℚ K u.1, algebraMap ℚ K u.2)

lemma poly_append (a b : L) : poly (a ++ b) = poly a + poly b := by
  simp [poly, List.map_append, List.sum_append]

lemma poly_const (c : ℤ) : poly [(c, 0, 0)] = MvPolynomial.C c := by
  simp [poly]

lemma poly_X0 : poly [(1, 1, 0)] = MvPolynomial.X 0 := by
  simp [poly]

lemma poly_X1 : poly [(1, 0, 1)] = MvPolynomial.X 1 := by
  simp [poly]

lemma fin2_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma fin2_finsupp_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 :=
  fin2_finsupp_sum d

lemma fin2_finsupp_weight_one (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype]
  · rw [Fin.sum_univ_two]; simp
  · intro _; simp

lemma ncard_eq_of_bijOn {α β : Type*} {s : Set α} {t : Set β} {f : α → β}
    (hs : s.Finite) (ht : t.Finite) (hb : Set.BijOn f s t) : s.ncard = t.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card t ht]
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha; exact ht.mem_toFinset.mpr (hb.mapsTo (hs.mem_toFinset.mp ha))
  · intro a1 ha1 a2 ha2 h; exact hb.injOn (hs.mem_toFinset.mp ha1) (hs.mem_toFinset.mp ha2) h
  · intro b hb'
    obtain ⟨a, ha, rfl⟩ := hb.surjOn (ht.mem_toFinset.mp hb')
    exact ⟨a, hs.mem_toFinset.mpr ha, rfl⟩

def toList (f : MvPolynomial (Fin 2) ℤ) : L :=
  f.support.toList.map (fun d => (f.coeff d, d 0, d 1))

lemma poly_toList (f : MvPolynomial (Fin 2) ℤ) : poly (toList f) = f := by
  unfold poly toList
  rw [List.map_map]
  have hfn :
      (fun t : ℤ × ℕ × ℕ => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ) ∘
      (fun d : Fin 2 →₀ ℕ => (f.coeff d, d 0, d 1)) =
      fun d : Fin 2 →₀ ℕ => MvPolynomial.monomial d (f.coeff d) := by
    funext d
    simp only [Function.comp_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [← fin2_finsupp_eq d]
  rw [hfn, ← List.sum_toFinset _ f.support.nodup_toList, Finset.toList_toFinset]
  exact f.as_sum.symm

lemma clear_denom_mv (f : QP) :
    ∃ (n : ℕ) (g : MvPolynomial (Fin 2) ℤ), 0 < n ∧
      MvPolynomial.map (Int.castRingHom ℚ) g = MvPolynomial.C (n : ℚ) * f := by
  let N : ℕ := ∏ d ∈ f.support, (f.coeff d).den
  have hNpos : 0 < N := Finset.prod_pos (fun d _ => (f.coeff d).pos)
  let g : MvPolynomial (Fin 2) ℤ :=
    ∑ d ∈ f.support, MvPolynomial.monomial d ((f.coeff d).num * ((N / (f.coeff d).den : ℕ) : ℤ))
  refine ⟨N, g, hNpos, ?_⟩
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hd : d ∈ f.support
  · have hdvd : (f.coeff d).den ∣ N := Finset.dvd_prod_of_mem _ hd
    have hcoeff : g.coeff d = (f.coeff d).num * ((N / (f.coeff d).den : ℕ) : ℤ) := by
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' f.support d]
      simp [hd]
    rw [hcoeff]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hden_ne : ((f.coeff d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff d).pos.ne'
    have hmul : ((N / (f.coeff d).den : ℕ) : ℚ) * ((f.coeff d).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hdiv : ((N / (f.coeff d).den : ℕ) : ℚ) = (N : ℚ) / ((f.coeff d).den : ℚ) :=
      (eq_div_iff hden_ne).mpr hmul
    calc
      ((f.coeff d).num : ℚ) * ((N / (f.coeff d).den : ℕ) : ℚ)
          = ((f.coeff d).num : ℚ) * ((N : ℚ) / ((f.coeff d).den : ℚ)) := by rw [hdiv]
      _ = (N : ℚ) * (((f.coeff d).num : ℚ) / ((f.coeff d).den : ℚ)) := by ring
      _ = (N : ℚ) * f.coeff d := by rw [Rat.num_div_den]
  · have hzero : f.coeff d = 0 := by
      by_contra hne
      exact hd (MvPolynomial.mem_support_iff.mpr hne)
    have hcoeff : g.coeff d = 0 := by
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' f.support d]
      simp [hd]
    rw [hcoeff, hzero, map_zero, mul_zero]

lemma totalDegree_map_intCast {F : Type*} [Field F] [CharZero F] (g : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.map (Int.castRingHom F) g).totalDegree = g.totalDegree := by
  have hsupp : (MvPolynomial.map (Int.castRingHom F) g).support = g.support := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  unfold MvPolynomial.totalDegree
  rw [hsupp]

lemma integral_rep (f : QP) :
    ∃ (l : L) (n : ℚ), 0 < n ∧ rat l = MvPolynomial.C n * f ∧
      (poly l).totalDegree = f.totalDegree := by
  obtain ⟨N, g, hN, hg⟩ := clear_denom_mv f
  refine ⟨toList g, (N : ℚ), by positivity, ?_, ?_⟩
  · rw [rat, poly_toList, hg]
  · have hNne : (N : ℚ) ≠ 0 := by positivity
    rw [poly_toList, ← totalDegree_map_intCast (F := ℚ) g, hg]
    by_cases hf : f = 0
    · simp [hf]
    · rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hNne) hf,
        MvPolynomial.totalDegree_C, zero_add]

lemma rat_eval {F : Type*} [Field F] [Algebra ℚ F] (l : L) (x y : F) :
    MvPolynomial.aeval ![x, y] (rat l) = MvPolynomial.aeval ![x, y] (poly l) := by
  rw [rat, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
    MvPolynomial.aeval_eq_eval₂Hom,
    show (algebraMap ℚ F).comp (Int.castRingHom ℚ) = algebraMap ℤ F from Subsingleton.elim _ _]

lemma ev_eq_eval_extK (l : L) (u : K × K) :
    ev l u = MvPolynomial.eval ![u.1, u.2] (extK l) := by
  rw [ev, extK, MvPolynomial.eval_map]
  rfl

lemma lift_ev (l : L) (u : ℚ × ℚ) : algebraMap ℚ K (evQ l u) = ev l (liftQ u) :=
  ModelMove.lift_ev l u

lemma lift_aeval_int (P : MvPolynomial (Fin 2) ℤ) (u : ℚ × ℚ) :
    algebraMap ℚ K (MvPolynomial.aeval ![u.1, u.2] P) =
      MvPolynomial.eval ![(liftQ u).1, (liftQ u).2] (MvPolynomial.map (Int.castRingHom K) P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  have hring : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = Int.castRingHom K := Subsingleton.elim _ _
  rw [hring]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma lift_act (p : M) (u : ℚ × ℚ) : liftQ (actQ p u) = act p (liftQ u) :=
  ModelMove.lift_act p u

lemma lift_inj : Function.Injective liftQ := ModelMove.lift_inj

lemma exc_fin {l : L} {p : M} (hl : absq l) (hu : (U l p).Nonempty) : (X l p).Finite :=
  ModelMove.exc_fin hl hu

lemma totalDegree_extK (l : L) : (extK l).totalDegree = (poly l).totalDegree :=
  totalDegree_map_intCast (F := K) (poly l)

lemma rat_totalDegree (l : L) : (rat l).totalDegree = (poly l).totalDegree :=
  totalDegree_map_intCast (F := ℚ) (poly l)

lemma aeval_eq_of_fn {F : Type*} [Field F] (f : Fin 2 → F)
    (g : MvPolynomial (Fin 2) ℤ → F)
    (hg_zero : g 0 = 0) (hg_one : g 1 = 1)
    (hg_add : ∀ a b, g (a + b) = g a + g b)
    (hg_mul : ∀ a b, g (a * b) = g a * g b)
    (hg_X : ∀ i, g (MvPolynomial.X i) = f i)
    (p : MvPolynomial (Fin 2) ℤ) :
    g p = MvPolynomial.aeval f p := by
  have hnat : ∀ n : ℕ,
      g (MvPolynomial.C (n : ℤ)) = MvPolynomial.aeval f (MvPolynomial.C (n : ℤ)) := by
    intro n
    induction n with
    | zero => simp [hg_zero]
    | succ n ih =>
      rw [Nat.cast_succ, map_add, map_one, hg_add, hg_one, ih, map_add, map_one]
  have hint : ∀ n : ℤ, g (MvPolynomial.C n) = MvPolynomial.aeval f (MvPolynomial.C n) := by
    intro n
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      have h0z : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      have hsum : g (MvPolynomial.C (Int.negSucc k)) +
          g (MvPolynomial.C ((k + 1 : ℕ) : ℤ)) = 0 := by
        rw [← hg_add, ← map_add, h0z, map_zero, hg_zero]
      have hsumF : MvPolynomial.aeval f (MvPolynomial.C (Int.negSucc k)) +
          MvPolynomial.aeval f (MvPolynomial.C ((k + 1 : ℕ) : ℤ)) = 0 := by
        rw [← map_add, ← map_add, h0z, map_zero, map_zero]
      rw [hnat (k + 1)] at hsum
      linear_combination hsum - hsumF
  induction p using MvPolynomial.induction_on with
  | C n => exact hint n
  | add p q ihp ihq => rw [hg_add, map_add, ihp, ihq]
  | mul_X p i ih => rw [hg_mul, map_mul, hg_X, MvPolynomial.aeval_X, ih]

lemma aeval_map_one_raw {F : Type*} (s : CommSemiring F) (alg : @Algebra ℤ F _ s.toSemiring)
    (f : Fin 2 → F) :
    @MvPolynomial.aeval ℤ F (Fin 2) _ s alg f 1 = @One.one F s.toOne := by
  let _ : CommSemiring F := s
  let _ : Algebra ℤ F := alg
  exact map_one (MvPolynomial.aeval f)

lemma aeval_eq_of_commSemiring_ops {F : Type*} [instF : Field F]
    {s : CommSemiring F} {alg : @Algebra ℤ F _ s.toSemiring}
    (f : Fin 2 → F) (p : MvPolynomial (Fin 2) ℤ)
    (h0 : @Zero.zero F s.toZero = @Zero.zero F instF.toZero)
    (h1 : @One.one F s.toOne = @One.one F instF.toOne)
    (hadd : ∀ a b : F, @Add.add F s.toAdd a b = @Add.add F instF.toAdd a b)
    (hmul : ∀ a b : F, @Mul.mul F s.toMul a b = @Mul.mul F instF.toMul a b) :
    @MvPolynomial.aeval ℤ F (Fin 2) _ s alg f p =
      @MvPolynomial.aeval ℤ F (Fin 2) _ instF.toSemifield.toCommSemiring
        (Ring.toIntAlgebra F) f p :=
  @aeval_eq_of_fn F instF f (fun q => @MvPolynomial.aeval ℤ F (Fin 2) _ s alg f q)
    (Eq.trans (@MvPolynomial.aeval ℤ F (Fin 2) _ s alg f).map_zero' h0)
    (Eq.trans (aeval_map_one_raw s alg f) h1)
    (fun a b => Eq.trans ((@MvPolynomial.aeval ℤ F (Fin 2) _ s alg f).map_add' a b) (hadd _ _))
    (fun a b => Eq.trans ((@MvPolynomial.aeval ℤ F (Fin 2) _ s alg f).map_mul' a b) (hmul _ _))
    (fun i => @MvPolynomial.aeval_X ℤ F (Fin 2) _ s alg f i)
    p

-- Section: Bivariate algebra over K for iso_preserves_one and iso_comp.

abbrev bvK := Polynomial.Bivariate.equivMvPolynomial K

lemma bvK_aeval {F : Type*} [Field F] [Algebra K F] (p : Polynomial (Polynomial K)) (x y : F) :
    MvPolynomial.aeval ![x, y] (bvK p) =
      Polynomial.aeval y (p.map (Polynomial.aeval x).toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add (Polynomial.monomial n), map_add, map_add, Polynomial.map_add, map_add, ha, hb]
    | monomial m r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.aeval_C, Polynomial.aeval_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.algebraMap_self, RingHom.id_apply]

lemma bvK_eval (p : Polynomial (Polynomial K)) (a b : K) :
    MvPolynomial.eval ![a, b] (bvK p) = (p.map (Polynomial.evalRingHom a)).eval b := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h1, h2]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 =>
      rw [map_add (Polynomial.monomial n), map_add, map_add, Polynomial.map_add,
        Polynomial.eval_add, h1, h2]
    | monomial m r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.coe_evalRingHom]

lemma bvK_aeval_at_algebraMap {F : Type*} [Field F] [Algebra K F]
    (p : Polynomial (Polynomial K)) (a : K) (y : F) :
    MvPolynomial.aeval ![algebraMap K F a, y] (bvK p) =
      Polynomial.aeval y (p.map (Polynomial.evalRingHom a)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => simp only [map_add, Polynomial.map_add, h1, h2]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 =>
      rw [map_add (Polynomial.monomial n), map_add, map_add, Polynomial.map_add, map_add, h1, h2]
    | monomial m r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]

lemma bezout_in_KXY {f g : R} (hf : Irreducible f) (hnd : ¬ f ∣ g)
    (hdegY : 0 < (bvK.symm f).natDegree) :
    ∃ (r : Polynomial K) (A B : R), r ≠ 0 ∧
      A * f + B * g = bvK (Polynomial.C r) := by
  let fp : Polynomial (Polynomial K) := bvK.symm f
  let gp : Polynomial (Polynomial K) := bvK.symm g
  have hfp_irr : Irreducible fp := hf.map bvK.symm.toMulEquiv
  have hfp_nd : ¬ fp ∣ gp := fun h => hnd (by simpa [fp, gp] using map_dvd bvK.toRingHom h)
  have hfp_prim : fp.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨q, hq⟩
    rcases hfp_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hqdeg : q.natDegree = 0 := by
        rw [Polynomial.isUnit_iff] at hu
        rcases hu with ⟨c, _, rfl⟩
        exact Polynomial.natDegree_C c
      have hCdeg : (Polynomial.C r * q).natDegree ≤ 0 := by
        calc
          (Polynomial.C r * q).natDegree ≤ (Polynomial.C r).natDegree + q.natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 := by simp [hqdeg]
      rw [← hq] at hCdeg
      change 0 < fp.natDegree at hdegY
      omega
  let frac := algebraMap (Polynomial K) (RatFunc K)
  have hfrac_inj : Function.Injective frac := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hfp_K_irr : Irreducible (fp.map frac) :=
    (hfp_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hfp_irr
  have hfp_K_nd : ¬ (fp.map frac) ∣ (gp.map frac) := by
    intro hdvd
    have := (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc K)
      hfp_prim).mpr hdvd
    exact hfp_nd this
  have hcop : IsCoprime (fp.map frac) (gp.map frac) :=
    hfp_K_irr.coprime_iff_not_dvd.mpr hfp_K_nd
  rcases hcop with ⟨u, v, huv⟩
  have clearPoly : ∀ P : Polynomial (RatFunc K),
      ∃ (d : Polynomial K) (p0 : Polynomial (Polynomial K)),
        d ≠ 0 ∧ p0.map frac = Polynomial.C (frac d) * P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 =>
      rcases ih1 with ⟨d1, p1, hd1, hp1⟩
      rcases ih2 with ⟨d2, p2, hd2, hp2⟩
      refine ⟨d1 * d2, Polynomial.C d2 * p1 + Polynomial.C d1 * p2, mul_ne_zero hd1 hd2, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp1, hp2, map_mul]
      ring
    | monomial n c =>
      rcases IsLocalization.surj (nonZeroDivisors (Polynomial K)) c with ⟨⟨num, den⟩, hden⟩
      have hden_ne : (den : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero den.2
      refine ⟨den, Polynomial.monomial n num, hden_ne, ?_⟩
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
      congr 2
      have hden' : c * frac den = frac num := hden
      rw [mul_comm, hden']
  rcases clearPoly u with ⟨du, u0, hdu, hu0⟩
  rcases clearPoly v with ⟨dv, v0, hdv, hv0⟩
  refine ⟨du * dv, bvK (Polynomial.C dv * u0), bvK (Polynomial.C du * v0),
    mul_ne_zero hdu hdv, ?_⟩
  have hmap_eq :
      (Polynomial.C dv * u0 * fp + Polynomial.C du * v0 * gp).map frac =
        (Polynomial.C (du * dv)).map frac := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu0, hv0, map_mul]
    calc
      Polynomial.C (frac dv) * (Polynomial.C (frac du) * u) * fp.map frac +
          Polynomial.C (frac du) * (Polynomial.C (frac dv) * v) * gp.map frac
          = Polynomial.C (frac du * frac dv) * (u * fp.map frac + v * gp.map frac) := by
              rw [map_mul Polynomial.C]; ring
      _ = Polynomial.C (frac du * frac dv) := by rw [huv, mul_one]
      _ = Polynomial.C (frac du) * Polynomial.C (frac dv) := map_mul Polynomial.C _ _
  have hpoly_eq :
      Polynomial.C dv * u0 * fp + Polynomial.C du * v0 * gp = Polynomial.C (du * dv) :=
    Polynomial.map_injective frac hfrac_inj hmap_eq
  have hbv := congrArg bvK hpoly_eq
  rw [map_add, map_mul bvK (Polynomial.C dv * u0) fp, map_mul bvK (Polynomial.C du * v0) gp,
    show bvK fp = f from bvK.apply_symm_apply f,
    show bvK gp = g from bvK.apply_symm_apply g] at hbv
  exact hbv

lemma isAlgebraic_K_eq_algebraMap {F : Type*} [Field F] [Algebra K F] {x : F}
    (hx : IsAlgebraic K x) : ∃ a : K, algebraMap K F a = x := by
  have hx' := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hx'
  exact IntermediateField.mem_bot.mp hx'

lemma exists_K_point_avoiding {f g : R} (hf : Irreducible f) (hnd : ¬ f ∣ g) :
    ∃ a b : K, MvPolynomial.eval ![a, b] f = 0 ∧ MvPolynomial.eval ![a, b] g ≠ 0 := by
  let fp := bvK.symm f
  by_cases hdegY : 0 < fp.natDegree
  · obtain ⟨r, A, B, hr, hAB⟩ := bezout_in_KXY hf hnd hdegY
    have hlc_ne : fp.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegY; exact lt_irrefl 0 hdegY)
    have hprod_ne : r * fp.leadingCoeff ≠ 0 := mul_ne_zero hr hlc_ne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hfin : {a : K | (r * fp.leadingCoeff).eval a = 0}.Finite :=
      Polynomial.finite_setOf_isRoot hprod_ne
    obtain ⟨a, _, ha⟩ := (hinf.diff hfin).nonempty
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, mul_eq_zero, not_or] at ha
    have hfa_deg : (fp.map (Polynomial.evalRingHom a)).natDegree = fp.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.leadingCoeff]
      exact ha.2
    have hfa_pos : 0 < (fp.map (Polynomial.evalRingHom a)).degree := by
      rw [Polynomial.degree_eq_natDegree (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hfa_deg; omega)]
      exact_mod_cast (hfa_deg.symm ▸ hdegY)
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root _ (ne_of_gt hfa_pos)
    refine ⟨a, b, ?_, ?_⟩
    · rw [show f = bvK fp from (bvK.apply_symm_apply f).symm, bvK_eval]
      exact hb
    · intro hg0
      have hev := congrArg (MvPolynomial.eval ![a, b]) hAB
      simp only [map_add, map_mul, bvK_eval, Polynomial.map_C, Polynomial.eval_C,
        Polynomial.coe_evalRingHom] at hev
      have hf0 : MvPolynomial.eval ![a, b] f = 0 := by
        rw [show f = bvK fp from (bvK.apply_symm_apply f).symm, bvK_eval]; exact hb
      rw [hf0, hg0, mul_zero, mul_zero, add_zero] at hev
      exact ha.1 hev.symm
  · have hdeg0 : fp.natDegree = 0 := Nat.eq_zero_of_not_pos hdegY
    have hfp_eq : fp = Polynomial.C (fp.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg0.le
    have hc_irr : Irreducible (fp.coeff 0) := by
      have hfp_irr : Irreducible fp := hf.map bvK.symm.toMulEquiv
      rw [hfp_eq] at hfp_irr
      refine ⟨fun hu => hfp_irr.not_isUnit (hu.map Polynomial.C), fun u v huv => ?_⟩
      rcases hfp_irr.isUnit_or_isUnit (by rw [huv, map_mul]) with h1 | h1
      · exact Or.inl (Polynomial.isUnit_C.mp h1)
      · exact Or.inr (Polynomial.isUnit_C.mp h1)
    have hcd : (fp.coeff 0).degree ≠ 0 := by
      intro h0
      have hnat : (fp.coeff 0).natDegree = 0 := by
        rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero]; exact le_of_eq h0
      have hne : fp.coeff 0 ≠ 0 := hc_irr.ne_zero
      have hceq : fp.coeff 0 = Polynomial.C ((fp.coeff 0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hnat
      have hu : IsUnit (fp.coeff 0) := by
        rw [hceq]
        exact (isUnit_iff_ne_zero.mpr (fun h => hne (by rw [hceq, h, map_zero]))).map Polynomial.C
      exact hc_irr.not_isUnit hu
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (fp.coeff 0) hcd
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hu_unit : IsUnit u :=
      (hc_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C a).not_isUnit
    rcases hu_unit.exists_right_inv with ⟨uinv, huinv⟩
    have hf_eq : f = bvK (Polynomial.C (Polynomial.X - Polynomial.C a)) * bvK (Polynomial.C u) := by
      rw [show f = bvK fp from (bvK.apply_symm_apply f).symm, hfp_eq, hu, map_mul, map_mul]
    have hgp_ne : (bvK.symm g).map (Polynomial.evalRingHom a) ≠ 0 := by
      intro h0
      apply hnd
      have hX : Polynomial.C (Polynomial.X - Polynomial.C a) ∣ bvK.symm g := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro n
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have := congrArg (fun q : Polynomial K => q.coeff n) h0
        simpa using this
      rcases hX with ⟨q, hq⟩
      refine ⟨bvK (Polynomial.C uinv) * bvK q, ?_⟩
      rw [hf_eq]
      calc
        g = bvK (bvK.symm g) := (bvK.apply_symm_apply g).symm
        _ = bvK (Polynomial.C (Polynomial.X - Polynomial.C a) * q) := by rw [hq]
        _ = bvK (Polynomial.C (Polynomial.X - Polynomial.C a)) * bvK (Polynomial.C u) *
            (bvK (Polynomial.C uinv) * bvK q) := by
          rw [mul_assoc, ← mul_assoc (bvK (Polynomial.C u)), ← map_mul, ← Polynomial.C_mul,
            huinv, map_one, map_one, one_mul, map_mul]
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hfin : {b : K | ((bvK.symm g).map (Polynomial.evalRingHom a)).eval b = 0}.Finite :=
      Polynomial.finite_setOf_isRoot hgp_ne
    obtain ⟨b, _, hb⟩ := (hinf.diff hfin).nonempty
    refine ⟨a, b, ?_, ?_⟩
    · rw [show f = bvK fp from (bvK.apply_symm_apply f).symm, bvK_eval, hfp_eq]
      simpa using ha
    · rw [show g = bvK (bvK.symm g) from (bvK.apply_symm_apply g).symm, bvK_eval]
      exact hb

lemma dvd_of_vanish_on_open {f h g : R} (hf : Irreducible f) (hnd : ¬ f ∣ h)
    (hvan : ∀ a b : K, MvPolynomial.eval ![a, b] f = 0 → MvPolynomial.eval ![a, b] h ≠ 0 →
      MvPolynomial.eval ![a, b] g = 0) : f ∣ g := by
  by_contra hng
  have hnd_prod : ¬ f ∣ h * g := fun hdvd =>
    (hf.prime.dvd_or_dvd hdvd).elim hnd hng
  obtain ⟨a, b, hfa, hhg⟩ := exists_K_point_avoiding hf hnd_prod
  rw [map_mul] at hhg
  have hh0 : MvPolynomial.eval ![a, b] h ≠ 0 := left_ne_zero_of_mul hhg
  have hg0 : MvPolynomial.eval ![a, b] g ≠ 0 := right_ne_zero_of_mul hhg
  exact hg0 (hvan a b hfa hh0)

lemma aeval_ne_zero_of_not_dvd {F : Type*} [Field F] [Algebra K F]
    {f g : R} (hf : Irreducible f) (hnd : ¬ f ∣ g)
    {x y : F} (hfx : MvPolynomial.aeval ![x, y] f = 0)
    (hnotalg : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    MvPolynomial.aeval ![x, y] g ≠ 0 := by
  let fp := bvK.symm f
  by_cases hdegY : 0 < fp.natDegree
  · have hx_not_alg : ¬ IsAlgebraic K x := by
      intro hx
      obtain ⟨a, rfl⟩ := isAlgebraic_K_eq_algebraMap hx
      have hy_not_alg : ¬ IsAlgebraic K y := fun hy => hnotalg ⟨isAlgebraic_algebraMap a, hy⟩
      have hfa0 : fp.map (Polynomial.evalRingHom a) = 0 := by
        by_contra hne
        apply hy_not_alg
        refine ⟨fp.map (Polynomial.evalRingHom a), hne, ?_⟩
        have heq := bvK_aeval_at_algebraMap fp a y
        rw [bvK.apply_symm_apply f, hfx] at heq
        exact heq.symm
      have hdvd : Polynomial.C (Polynomial.X - Polynomial.C a) ∣ fp := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro n
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have := congrArg (fun q : Polynomial K => q.coeff n) hfa0
        simpa using this
      rcases hdvd with ⟨q, hq⟩
      have hfp_irr : Irreducible fp := hf.map bvK.symm.toMulEquiv
      have hnotu : ¬ IsUnit (Polynomial.C (Polynomial.X - Polynomial.C a)) := by
        intro hu
        exact (Polynomial.irreducible_X_sub_C a).not_isUnit (Polynomial.isUnit_C.mp hu)
      have hqu : IsUnit q := (hfp_irr.isUnit_or_isUnit hq).resolve_left hnotu
      rw [Polynomial.isUnit_iff] at hqu
      rcases hqu with ⟨c, _, rfl⟩
      have h0 : fp.natDegree = 0 := by
        rw [hq, ← Polynomial.C_mul, Polynomial.natDegree_C]
      omega
    obtain ⟨r, A, B, hr, hAB⟩ := bezout_in_KXY hf hnd hdegY
    intro hgx
    apply hx_not_alg
    refine ⟨r, hr, ?_⟩
    have hev := congrArg (MvPolynomial.aeval ![x, y]) hAB
    simp only [map_add, map_mul, hfx, hgx, mul_zero, add_zero, bvK_aeval,
      Polynomial.map_C, Polynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.algebraMap_self, RingHom.id_apply] at hev
    exact hev.symm
  · have hdeg0 : fp.natDegree = 0 := Nat.eq_zero_of_not_pos hdegY
    have hfp_eq : fp = Polynomial.C (fp.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg0.le
    have hc_irr : Irreducible (fp.coeff 0) := by
      have hfp_irr : Irreducible fp := hf.map bvK.symm.toMulEquiv
      rw [hfp_eq] at hfp_irr
      refine ⟨fun hu => hfp_irr.not_isUnit (hu.map Polynomial.C), fun u v huv => ?_⟩
      rcases hfp_irr.isUnit_or_isUnit (by rw [huv, map_mul]) with h1 | h1
      · exact Or.inl (Polynomial.isUnit_C.mp h1)
      · exact Or.inr (Polynomial.isUnit_C.mp h1)
    have hcd : (fp.coeff 0).degree ≠ 0 := by
      intro h0
      have hnat : (fp.coeff 0).natDegree = 0 := by
        rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero]; exact le_of_eq h0
      have hne : fp.coeff 0 ≠ 0 := hc_irr.ne_zero
      have hceq : fp.coeff 0 = Polynomial.C ((fp.coeff 0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hnat
      apply hc_irr.not_isUnit
      rw [hceq]
      exact (isUnit_iff_ne_zero.mpr (fun h => hne (by rw [hceq, h, map_zero]))).map Polynomial.C
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (fp.coeff 0) hcd
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hu_unit : IsUnit u :=
      (hc_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C a).not_isUnit
    rcases hu_unit.exists_right_inv with ⟨uinv, huinv⟩
    have hx_eq : x = algebraMap K F a := by
      have hev := bvK_aeval fp x y
      rw [bvK.apply_symm_apply f, hfx, hfp_eq, Polynomial.map_C, Polynomial.aeval_C] at hev
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.algebraMap_self,
        RingHom.id_apply] at hev
      rw [hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      have hu_ne : Polynomial.aeval x u ≠ 0 := by
        rw [Polynomial.isUnit_iff] at hu_unit
        rcases hu_unit with ⟨c, hc, rfl⟩
        simpa using (map_ne_zero (algebraMap K F)).mpr hc.ne_zero
      have hxa : x - algebraMap K F a = 0 := (mul_eq_zero.mp hev.symm).resolve_right hu_ne
      exact sub_eq_zero.mp hxa
    have hy_not_alg : ¬ IsAlgebraic K y := by
      intro hy
      exact hnotalg ⟨hx_eq ▸ isAlgebraic_algebraMap a, hy⟩
    have hgp_ne : (bvK.symm g).map (Polynomial.evalRingHom a) ≠ 0 := by
      intro h0
      apply hnd
      have hX : Polynomial.C (Polynomial.X - Polynomial.C a) ∣ bvK.symm g := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro n
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have := congrArg (fun q : Polynomial K => q.coeff n) h0
        simpa using this
      rcases hX with ⟨q, hq⟩
      refine ⟨bvK (Polynomial.C uinv) * bvK q, ?_⟩
      have hf_eq : f = bvK (Polynomial.C (Polynomial.X - Polynomial.C a)) * bvK (Polynomial.C u) := by
        rw [show f = bvK fp from (bvK.apply_symm_apply f).symm, hfp_eq, hu, map_mul, map_mul]
      rw [hf_eq]
      calc
        g = bvK (bvK.symm g) := (bvK.apply_symm_apply g).symm
        _ = bvK (Polynomial.C (Polynomial.X - Polynomial.C a) * q) := by rw [hq]
        _ = bvK (Polynomial.C (Polynomial.X - Polynomial.C a)) * bvK (Polynomial.C u) *
            (bvK (Polynomial.C uinv) * bvK q) := by
          rw [mul_assoc, ← mul_assoc (bvK (Polynomial.C u)), ← map_mul, ← Polynomial.C_mul,
            huinv, map_one, map_one, one_mul, map_mul]
    intro hgx
    apply hy_not_alg
    refine ⟨(bvK.symm g).map (Polynomial.evalRingHom a), hgp_ne, ?_⟩
    have heq := bvK_aeval_at_algebraMap (bvK.symm g) a y
    rw [bvK.apply_symm_apply g, ← hx_eq, hgx] at heq
    exact heq.symm

def homogPull (q : L) (p : M) : MvPolynomial (Fin 2) ℤ :=
  let d := (poly q).totalDegree
  let g0 := poly p.1
  let g1 := poly p.2.1
  let g2 := poly p.2.2
  ∑ m ∈ (poly q).support,
    MvPolynomial.C ((poly q).coeff m) * g1 ^ (m 0) * g2 ^ (m 1) * g0 ^ (d - (m 0 + m 1))

lemma aeval_homogPull {F : Type*} [Field F] [Algebra ℤ F] (q : L) (p : M) (x y : F)
    (hp1 : MvPolynomial.aeval ![x, y] (poly p.1) ≠ 0) :
    MvPolynomial.aeval ![x, y] (homogPull q p) =
      (MvPolynomial.aeval ![x, y] (poly p.1)) ^ (poly q).totalDegree *
        MvPolynomial.aeval
          ![MvPolynomial.aeval ![x, y] (poly p.2.1) / MvPolynomial.aeval ![x, y] (poly p.1),
            MvPolynomial.aeval ![x, y] (poly p.2.2) / MvPolynomial.aeval ![x, y] (poly p.1)]
          (poly q) := by
  let u : F := MvPolynomial.aeval ![x, y] (poly p.1)
  let x' : F := MvPolynomial.aeval ![x, y] (poly p.2.1)
  let y' : F := MvPolynomial.aeval ![x, y] (poly p.2.2)
  change MvPolynomial.aeval ![x, y] (homogPull q p) =
    u ^ (poly q).totalDegree * MvPolynomial.aeval ![x' / u, y' / u] (poly q)
  have hsum : MvPolynomial.aeval ![x' / u, y' / u] (poly q) =
      ∑ m ∈ (poly q).support, MvPolynomial.aeval ![x' / u, y' / u]
        (MvPolynomial.monomial m ((poly q).coeff m)) := by
    conv_lhs => rw [(poly q).as_sum]
    rw [map_sum]
  rw [hsum]
  unfold homogPull
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hle : m 0 + m 1 ≤ (poly q).totalDegree := by
    rw [← fin2_finsupp_sum]
    exact MvPolynomial.le_totalDegree hm
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change algebraMap ℤ F ((poly q).coeff m) * x' ^ (m 0) * y' ^ (m 1) *
      u ^ ((poly q).totalDegree - (m 0 + m 1)) =
    u ^ (poly q).totalDegree *
      (algebraMap ℤ F ((poly q).coeff m) * ((x' / u) ^ (m 0) * (y' / u) ^ (m 1)))
  have hu1 : u ^ (m 0) ≠ 0 := pow_ne_zero _ hp1
  have hu2 : u ^ (m 1) ≠ 0 := pow_ne_zero _ hp1
  have hexp : u ^ ((poly q).totalDegree - (m 0 + m 1)) * u ^ (m 0) * u ^ (m 1) =
      u ^ (poly q).totalDegree := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [div_pow, div_pow]
  apply mul_right_cancel₀ (mul_ne_zero hu1 hu2)
  calc
    algebraMap ℤ F ((poly q).coeff m) * x' ^ (m 0) * y' ^ (m 1) *
        u ^ ((poly q).totalDegree - (m 0 + m 1)) * (u ^ (m 0) * u ^ (m 1))
        = algebraMap ℤ F ((poly q).coeff m) * x' ^ (m 0) * y' ^ (m 1) *
            (u ^ ((poly q).totalDegree - (m 0 + m 1)) * u ^ (m 0) * u ^ (m 1)) := by ring
    _ = algebraMap ℤ F ((poly q).coeff m) * x' ^ (m 0) * y' ^ (m 1) * u ^ (poly q).totalDegree := by rw [hexp]
    _ = u ^ (poly q).totalDegree *
          (algebraMap ℤ F ((poly q).coeff m) * (x' ^ (m 0) / u ^ (m 0) * (y' ^ (m 1) / u ^ (m 1)))) *
          (u ^ (m 0) * u ^ (m 1)) := by
        field_simp [hu1, hu2]

lemma iso_transport_field {F : Type*} [Field F] [Algebra K F]
    {l w : L} {p q : M} (hl : absq l) (hiso : iso l w p q)
    {x y : F} (hxy : MvPolynomial.aeval ![x, y] (poly l) = 0)
    (hnotalg : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    ∃ x' y' : F, MvPolynomial.aeval ![x', y'] (poly w) = 0 ∧
      ¬ (IsAlgebraic K x' ∧ IsAlgebraic K y') := by
  have hnd_p1 : ¬ extK l ∣ extK p.1 := by
    rcases hiso.1 with ⟨u, hu1, hu2⟩
    rintro ⟨r, hr⟩
    apply hu2
    rw [ev_eq_eval_extK, hr, map_mul, ← ev_eq_eval_extK, hu1, zero_mul]
  have hfl : MvPolynomial.aeval ![x, y] (extK l) = 0 := by
    change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) (poly l)) = 0
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hxy
  have hp1_ne : MvPolynomial.aeval ![x, y] (poly p.1) ≠ 0 := by
    have hne := aeval_ne_zero_of_not_dvd hl hnd_p1 hfl hnotalg
    change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) (poly p.1)) ≠ 0 at hne
    rwa [MvPolynomial.aeval_map_algebraMap] at hne
  let x' : F := MvPolynomial.aeval ![x, y] (poly p.2.1) / MvPolynomial.aeval ![x, y] (poly p.1)
  let y' : F := MvPolynomial.aeval ![x, y] (poly p.2.2) / MvPolynomial.aeval ![x, y] (poly p.1)
  have hpull_w : extK l ∣ MvPolynomial.map (Int.castRingHom K) (homogPull w p) := by
    apply dvd_of_vanish_on_open hl hnd_p1
    intro a b hfa hp1a
    have hmem : (a, b) ∈ U l p := ⟨by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
    have hw_act := (hiso.2.2.1 (a, b) hmem).1.1
    rw [MvPolynomial.eval_map]
    change MvPolynomial.aeval ![a, b] (homogPull w p) = 0
    rw [aeval_homogPull w p a b hmem.2]
    change (ev p.1 (a, b)) ^ (poly w).totalDegree * ev w (act p (a, b)) = 0
    rw [hw_act, mul_zero]
  have hw_xy' : MvPolynomial.aeval ![x', y'] (poly w) = 0 := by
    rcases hpull_w with ⟨r, hr⟩
    have h0 : MvPolynomial.aeval ![x, y] (homogPull w p) = 0 := by
      have := congrArg (MvPolynomial.aeval ![x, y]) hr
      change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) (homogPull w p)) = _ at this
      rw [MvPolynomial.aeval_map_algebraMap, map_mul, hfl, zero_mul] at this
      exact this
    rw [aeval_homogPull w p x y hp1_ne] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hp1_ne)
  have hnd_q1 : ¬ extK l ∣ MvPolynomial.map (Int.castRingHom K) (homogPull q.1 p) := by
    rcases hiso.1 with ⟨u, hu1, hu2⟩
    rintro ⟨r, hr⟩
    have hq1_act := (hiso.2.2.1 u ⟨hu1, hu2⟩).1.2
    have h0 : MvPolynomial.aeval ![u.1, u.2] (homogPull q.1 p) = 0 := by
      have := congrArg (MvPolynomial.eval ![u.1, u.2]) hr
      rw [MvPolynomial.eval_map, map_mul, ← ev_eq_eval_extK, hu1, zero_mul] at this
      exact this
    rw [aeval_homogPull q.1 p u.1 u.2 hu2] at h0
    have hq0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hu2)
    exact hq1_act hq0
  have hq1_ne : MvPolynomial.aeval ![x', y'] (poly q.1) ≠ 0 := by
    have hne := aeval_ne_zero_of_not_dvd hl hnd_q1 hfl hnotalg
    change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) (homogPull q.1 p)) ≠ 0 at hne
    rw [MvPolynomial.aeval_map_algebraMap, aeval_homogPull q.1 p x y hp1_ne] at hne
    exact right_ne_zero_of_mul hne
  let idX : MvPolynomial (Fin 2) ℤ :=
    homogPull q.2.1 p * poly p.1 ^ (poly q.1).totalDegree -
      MvPolynomial.X 0 * homogPull q.1 p * poly p.1 ^ (poly q.2.1).totalDegree
  let idY : MvPolynomial (Fin 2) ℤ :=
    homogPull q.2.2 p * poly p.1 ^ (poly q.1).totalDegree -
      MvPolynomial.X 1 * homogPull q.1 p * poly p.1 ^ (poly q.2.2).totalDegree
  have hidX_dvd : extK l ∣ MvPolynomial.map (Int.castRingHom K) idX := by
    apply dvd_of_vanish_on_open hl hnd_p1
    intro a b hfa hp1a
    have hmem : (a, b) ∈ U l p := ⟨by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
    have hinv := (hiso.2.2.1 (a, b) hmem).2
    have hq1a := (hiso.2.2.1 (a, b) hmem).1.2
    have hfst : ev q.2.1 (act p (a, b)) / ev q.1 (act p (a, b)) = a := congrArg Prod.fst hinv
    rw [MvPolynomial.eval_map]
    change MvPolynomial.aeval ![a, b] idX = 0
    simp only [idX, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      aeval_homogPull _ p a b hmem.2]
    have hmul : ev q.2.1 (act p (a, b)) = a * ev q.1 (act p (a, b)) :=
      (div_eq_iff hq1a).mp hfst
    change (ev p.1 (a, b) ^ (poly q.2.1).totalDegree * ev q.2.1 (act p (a, b))) *
        ev p.1 (a, b) ^ (poly q.1).totalDegree -
      a * (ev p.1 (a, b) ^ (poly q.1).totalDegree * ev q.1 (act p (a, b))) *
        ev p.1 (a, b) ^ (poly q.2.1).totalDegree = 0
    rw [hmul]
    ring
  have hidY_dvd : extK l ∣ MvPolynomial.map (Int.castRingHom K) idY := by
    apply dvd_of_vanish_on_open hl hnd_p1
    intro a b hfa hp1a
    have hmem : (a, b) ∈ U l p := ⟨by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
    have hinv := (hiso.2.2.1 (a, b) hmem).2
    have hq1a := (hiso.2.2.1 (a, b) hmem).1.2
    have hsnd : ev q.2.2 (act p (a, b)) / ev q.1 (act p (a, b)) = b := congrArg Prod.snd hinv
    rw [MvPolynomial.eval_map]
    change MvPolynomial.aeval ![a, b] idY = 0
    simp only [idY, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, aeval_homogPull _ p a b hmem.2]
    have hmul : ev q.2.2 (act p (a, b)) = b * ev q.1 (act p (a, b)) :=
      (div_eq_iff hq1a).mp hsnd
    change (ev p.1 (a, b) ^ (poly q.2.2).totalDegree * ev q.2.2 (act p (a, b))) *
        ev p.1 (a, b) ^ (poly q.1).totalDegree -
      b * (ev p.1 (a, b) ^ (poly q.1).totalDegree * ev q.1 (act p (a, b))) *
        ev p.1 (a, b) ^ (poly q.2.2).totalDegree = 0
    rw [hmul]
    ring
  have hx_rec : x = MvPolynomial.aeval ![x', y'] (poly q.2.1) /
      MvPolynomial.aeval ![x', y'] (poly q.1) := by
    rcases hidX_dvd with ⟨r, hr⟩
    have h0 : MvPolynomial.aeval ![x, y] idX = 0 := by
      have := congrArg (MvPolynomial.aeval ![x, y]) hr
      change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) idX) = _ at this
      rw [MvPolynomial.aeval_map_algebraMap, map_mul, hfl, zero_mul] at this
      exact this
    simp only [idX, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      aeval_homogPull _ p x y hp1_ne] at h0
    have hpow : MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.2.1).totalDegree *
        MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.1).totalDegree ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp1_ne) (pow_ne_zero _ hp1_ne)
    have hfac : (MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.2.1).totalDegree *
        MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.1).totalDegree) *
        (MvPolynomial.aeval ![x', y'] (poly q.2.1) -
          x * MvPolynomial.aeval ![x', y'] (poly q.1)) = 0 := by
      dsimp only [x', y']
      linear_combination h0
    have hsub := (mul_eq_zero.mp hfac).resolve_left hpow
    exact ((eq_div_iff hq1_ne).mpr (sub_eq_zero.mp hsub).symm)
  have hy_rec : y = MvPolynomial.aeval ![x', y'] (poly q.2.2) /
      MvPolynomial.aeval ![x', y'] (poly q.1) := by
    rcases hidY_dvd with ⟨r, hr⟩
    have h0 : MvPolynomial.aeval ![x, y] idY = 0 := by
      have := congrArg (MvPolynomial.aeval ![x, y]) hr
      change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) idY) = _ at this
      rw [MvPolynomial.aeval_map_algebraMap, map_mul, hfl, zero_mul] at this
      exact this
    simp only [idY, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, aeval_homogPull _ p x y hp1_ne] at h0
    have hpow : MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.2.2).totalDegree *
        MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.1).totalDegree ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp1_ne) (pow_ne_zero _ hp1_ne)
    have hfac : (MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.2.2).totalDegree *
        MvPolynomial.aeval ![x, y] (poly p.1) ^ (poly q.1).totalDegree) *
        (MvPolynomial.aeval ![x', y'] (poly q.2.2) -
          y * MvPolynomial.aeval ![x', y'] (poly q.1)) = 0 := by
      dsimp only [x', y']
      linear_combination h0
    have hsub := (mul_eq_zero.mp hfac).resolve_left hpow
    exact ((eq_div_iff hq1_ne).mpr (sub_eq_zero.mp hsub).symm)
  have halg_mv : ∀ (P : MvPolynomial (Fin 2) ℤ), IsAlgebraic K x' → IsAlgebraic K y' →
      IsAlgebraic K (MvPolynomial.aeval ![x', y'] P) := by
    intro P hx' hy'
    induction P using MvPolynomial.induction_on with
    | C c =>
      simpa [MvPolynomial.aeval_C] using isAlgebraic_algebraMap (R := K) (A := F) (c : K)
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | mul_X a i ha =>
      rw [map_mul, MvPolynomial.aeval_X]
      fin_cases i
      · exact ha.mul hx'
      · exact ha.mul hy'
  refine ⟨x', y', hw_xy', ?_⟩
  rintro ⟨hx', hy'⟩
  apply hnotalg
  have hq1_alg : IsAlgebraic K (MvPolynomial.aeval ![x', y'] (poly q.1))⁻¹ :=
    (halg_mv (poly q.1) hx' hy').inv
  refine ⟨?_, ?_⟩
  · rw [hx_rec, div_eq_mul_inv]
    exact (halg_mv (poly q.2.1) hx' hy').mul hq1_alg
  · rw [hy_rec, div_eq_mul_inv]
    exact (halg_mv (poly q.2.2) hx' hy').mul hq1_alg

lemma iso_symm {l w : L} {p q : M} (h : iso l w p q) : iso w l q p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma iso_preserves_one {l w : L} {p q : M} (hl : one l) (hw : absq w) (hiso : iso l w p q) :
    one w := by
  refine ⟨hw, ?_, ?_⟩
  · intro hhigh_w
    apply hl.2.1
    refine ⟨hl.1, ?_⟩
    intro E hE x y hxy
    by_contra hnotalg
    have hxy_std : @MvPolynomial.aeval ℤ E.toAffine.FunctionField (Fin 2) _
        Field.toSemifield.toCommSemiring (Ring.toIntAlgebra E.toAffine.FunctionField)
        ![x, y] (poly l) = 0 := by
      rw [← aeval_eq_of_commSemiring_ops ![x, y] (poly l) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      exact hxy
    obtain ⟨x', y', hw', hnot'⟩ := iso_transport_field hl.1 hiso hxy_std hnotalg
    have hw_ore : MvPolynomial.aeval ![x', y'] (poly w) = 0 := by
      rw [aeval_eq_of_commSemiring_ops ![x', y'] (poly w) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      exact hw'
    exact hnot' (hhigh_w.2 E x' y' hw_ore)
  · rintro ⟨x, y, hxy, hnotalg⟩
    have hxy_std : @MvPolynomial.aeval ℤ (RatFunc K) (Fin 2) _
        Field.toSemifield.toCommSemiring (Ring.toIntAlgebra (RatFunc K))
        ![x, y] (poly w) = 0 := by
      rw [← aeval_eq_of_commSemiring_ops ![x, y] (poly w) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      exact hxy
    obtain ⟨x', y', hl', hnot'⟩ := iso_transport_field hw (iso_symm hiso) hxy_std hnotalg
    have hl_ore : MvPolynomial.aeval ![x', y'] (poly l) = 0 := by
      rw [aeval_eq_of_commSemiring_ops ![x', y'] (poly l) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      exact hl'
    exact hl.2.2 ⟨x', y', hl_ore, hnot'⟩

-- Section: Reflexivity, composition, additivity of |X|, and punch_balanced.

def idMap : M := ([(1, 0, 0)], [(1, 1, 0)], [(1, 0, 1)])

lemma iso_refl {l : L} (hl : absq l) : iso l l idMap idMap := by
  have hnd : ¬ extK l ∣ extK idMap.1 := by
    intro hdvd
    apply hl.not_isUnit
    have h1 : extK idMap.1 = 1 := by simp [idMap, extK, poly]
    rw [h1] at hdvd
    exact isUnit_of_dvd_one hdvd
  obtain ⟨a, b, hfa, h1a⟩ := exists_K_point_avoiding hl hnd
  have hmem : (a, b) ∈ U l idMap := ⟨by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hact : ∀ u : K × K, act idMap u = u := by
    intro u
    simp [act, idMap, ev, poly]
  refine ⟨⟨(a, b), hmem⟩, ⟨(a, b), hmem⟩, ?_, ?_⟩
  · intro u hu; rw [hact u, hact u]; exact ⟨hu, rfl⟩
  · intro u hu; rw [hact u, hact u]; exact ⟨hu, rfl⟩

lemma X_idMap (l : L) : X l idMap = ∅ := by
  ext u
  simp [X, Z, idMap, poly]

def compMap (p2 p1 : M) : M :=
  let d := max (poly p2.1).totalDegree (max (poly p2.2.1).totalDegree (poly p2.2.2).totalDegree)
  let g0 := poly p1.1
  let pull (q : L) : MvPolynomial (Fin 2) ℤ :=
    g0 ^ (d - (poly q).totalDegree + 1) * homogPull q p1
  (toList (pull p2.1), toList (pull p2.2.1), toList (pull p2.2.2))

lemma ev_compMap_fst (p2 p1 : M) (u : K × K) :
    ev (compMap p2 p1).1 u ≠ 0 ↔ ev p1.1 u ≠ 0 ∧ ev p2.1 (act p1 u) ≠ 0 := by
  let d := max (poly p2.1).totalDegree (max (poly p2.2.1).totalDegree (poly p2.2.2).totalDegree)
  unfold compMap ev
  rw [poly_toList, map_mul, map_pow]
  by_cases h1 : MvPolynomial.aeval ![u.1, u.2] (poly p1.1) = 0
  · simp [h1, ev]
  · rw [aeval_homogPull p2.1 p1 u.1 u.2 h1]
    have hpow : MvPolynomial.aeval ![u.1, u.2] (poly p1.1) ^
        (max (poly p2.1).totalDegree (max (poly p2.2.1).totalDegree (poly p2.2.2).totalDegree) -
          (poly p2.1).totalDegree + 1) ≠ 0 :=
      pow_ne_zero _ h1
    have hpow2 : MvPolynomial.aeval ![u.1, u.2] (poly p1.1) ^ (poly p2.1).totalDegree ≠ 0 :=
      pow_ne_zero _ h1
    simp only [ne_eq, mul_eq_zero, not_or, h1, hpow, hpow2, not_false_eq_true, true_and]
    rfl

lemma act_compMap (p2 p1 : M) (u : K × K) (h1 : ev p1.1 u ≠ 0) :
    act (compMap p2 p1) u = act p2 (act p1 u) := by
  let d := max (poly p2.1).totalDegree (max (poly p2.2.1).totalDegree (poly p2.2.2).totalDegree)
  have hd0 : (poly p2.1).totalDegree ≤ d := le_max_left _ _
  have hd1 : (poly p2.2.1).totalDegree ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd2 : (poly p2.2.2).totalDegree ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep : ∀ q : L, (poly q).totalDegree ≤ d →
      ev (toList (poly p1.1 ^ (d - (poly q).totalDegree + 1) * homogPull q p1)) u =
        (ev p1.1 u) ^ (d + 1) * ev q (act p1 u) := by
    intro q hq
    unfold ev
    rw [poly_toList, map_mul, map_pow, aeval_homogPull q p1 u.1 u.2 h1, ← mul_assoc, ← pow_add]
    have hexp : d - (poly q).totalDegree + 1 + (poly q).totalDegree = d + 1 := by omega
    rw [hexp]
    rfl
  unfold act compMap
  dsimp only
  rw [hstep p2.1 hd0, hstep p2.2.1 hd1, hstep p2.2.2 hd2]
  have hpow : (ev p1.1 u) ^ (d + 1) ≠ 0 := pow_ne_zero _ h1
  ext <;> exact mul_div_mul_left _ _ hpow

lemma iso_comp {l l' w : L} {p1 q1 p2 q2 : M}
    (hl : absq l) (hl' : absq l') (hw : absq w) (h1 : iso l l' p1 q1) (h2 : iso l' w p2 q2) :
    iso l w (compMap p2 p1) (compMap q1 q2) ∧
    (X l (compMap p2 p1)).ncard + (X l' q1).ncard + (X w q2).ncard =
      (X w (compMap q1 q2)).ncard + (X l p1).ncard + (X l' p2).ncard := by
  have hU_l : ∀ u, u ∈ U l (compMap p2 p1) ↔ u ∈ U l p1 ∧ act p1 u ∈ U l' p2 := by
    intro u
    simp only [U, Set.mem_ofPred_eq, ev_compMap_fst]
    constructor
    · rintro ⟨hl0, hp1, hp2⟩
      exact ⟨⟨hl0, hp1⟩, (h1.2.2.1 u ⟨hl0, hp1⟩).1.1, hp2⟩
    · rintro ⟨⟨hl0, hp1⟩, _, hp2⟩
      exact ⟨hl0, hp1, hp2⟩
  have hU_w : ∀ v, v ∈ U w (compMap q1 q2) ↔ v ∈ U w q2 ∧ act q2 v ∈ U l' q1 := by
    intro v
    simp only [U, Set.mem_ofPred_eq, ev_compMap_fst]
    constructor
    · rintro ⟨hw0, hq2, hq1⟩
      exact ⟨⟨hw0, hq2⟩, (h2.2.2.2 v ⟨hw0, hq2⟩).1.1, hq1⟩
    · rintro ⟨⟨hw0, hq2⟩, _, hq1⟩
      exact ⟨hw0, hq2, hq1⟩
  have hnonempty_l : (U l (compMap p2 p1)).Nonempty := by
    have hnd : ¬ extK l ∣ extK (compMap p2 p1).1 := by
      intro hdvd
      have hnd_p2 : ¬ extK l' ∣ extK p2.1 := by
        rcases h2.1 with ⟨u, hu1, hu2⟩
        rintro ⟨r, hr⟩; apply hu2; rw [ev_eq_eval_extK, hr, map_mul, ← ev_eq_eval_extK, hu1, zero_mul]
      have hnd_q1 : ¬ extK l' ∣ extK q1.1 := by
        rcases h1.2.1 with ⟨u, hu1, hu2⟩
        rintro ⟨r, hr⟩; apply hu2; rw [ev_eq_eval_extK, hr, map_mul, ← ev_eq_eval_extK, hu1, zero_mul]
      have hnd_prod : ¬ extK l' ∣ extK q1.1 * extK p2.1 := fun h =>
        (hl'.prime.dvd_or_dvd h).elim hnd_q1 hnd_p2
      obtain ⟨a, b, hla, hqp⟩ := exists_K_point_avoiding hl' hnd_prod
      rw [map_mul] at hqp
      have hu_q1 : (a, b) ∈ U l' q1 := ⟨by rwa [ev_eq_eval_extK], by rw [ev_eq_eval_extK]; exact left_ne_zero_of_mul hqp⟩
      have hu_p2 : (a, b) ∈ U l' p2 := ⟨by rwa [ev_eq_eval_extK], by rw [ev_eq_eval_extK]; exact right_ne_zero_of_mul hqp⟩
      let u0 := act q1 (a, b)
      have hu0_p1 : u0 ∈ U l p1 := (h1.2.2.2 (a, b) hu_q1).1
      have hact0 : act p1 u0 = (a, b) := (h1.2.2.2 (a, b) hu_q1).2
      have hcomp_ne : ev (compMap p2 p1).1 u0 ≠ 0 :=
        (ev_compMap_fst p2 p1 u0).mpr ⟨hu0_p1.2, hact0.symm ▸ hu_p2.2⟩
      rcases hdvd with ⟨r, hr⟩
      apply hcomp_ne
      rw [ev_eq_eval_extK, hr, map_mul, ← ev_eq_eval_extK, hu0_p1.1, zero_mul]
    obtain ⟨a, b, hfa, hca⟩ := exists_K_point_avoiding hl hnd
    exact ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hmaps_lr : ∀ u ∈ U l (compMap p2 p1),
      act (compMap p2 p1) u ∈ U w (compMap q1 q2) ∧
        act (compMap q1 q2) (act (compMap p2 p1) u) = u := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := (hU_l u).mp hu
    have hact1 := act_compMap p2 p1 u hu1.2
    rw [hact1]
    have hv2 := (h2.2.2.1 (act p1 u) hu2).1
    have hq2v := (h2.2.2.1 (act p1 u) hu2).2
    have hv1 := (h1.2.2.1 u hu1).1
    have hq1u := (h1.2.2.1 u hu1).2
    have hmem_w : act p2 (act p1 u) ∈ U w (compMap q1 q2) :=
      (hU_w _).mpr ⟨hv2, hq2v.symm ▸ hv1⟩
    refine ⟨hmem_w, ?_⟩
    rw [act_compMap q1 q2 _ hv2.2, hq2v, hq1u]
  have hmaps_rl : ∀ v ∈ U w (compMap q1 q2),
      act (compMap q1 q2) v ∈ U l (compMap p2 p1) ∧
        act (compMap p2 p1) (act (compMap q1 q2) v) = v := by
    intro v hv
    obtain ⟨hv2, hv1⟩ := (hU_w v).mp hv
    have hact2 := act_compMap q1 q2 v hv2.2
    rw [hact2]
    have hu1 := (h1.2.2.2 (act q2 v) hv1).1
    have hp1u := (h1.2.2.2 (act q2 v) hv1).2
    have hu2 := (h2.2.2.2 v hv2).1
    have hp2v := (h2.2.2.2 v hv2).2
    have hmem_l : act q1 (act q2 v) ∈ U l (compMap p2 p1) :=
      (hU_l _).mpr ⟨hu1, hp1u.symm ▸ hu2⟩
    refine ⟨hmem_l, ?_⟩
    rw [act_compMap p2 p1 _ hu1.2, hp1u, hp2v]
  have hnonempty_w : (U w (compMap q1 q2)).Nonempty := by
    rcases hnonempty_l with ⟨u, hu⟩
    exact ⟨act (compMap p2 p1) u, (hmaps_lr u hu).1⟩
  have hiso_c : iso l w (compMap p2 p1) (compMap q1 q2) :=
    ⟨hnonempty_l, hnonempty_w, hmaps_lr, hmaps_rl⟩
  refine ⟨hiso_c, ?_⟩
  have hfin_Xp1 : (X l p1).Finite := exc_fin hl h1.1
  have hfin_Xq1 : (X l' q1).Finite := exc_fin hl' h1.2.1
  have hfin_Xp2 : (X l' p2).Finite := exc_fin hl' h2.1
  have hfin_Xq2 : (X w q2).Finite := exc_fin hw h2.2.1
  have hlift_ev0 : ∀ (q : L) (u : ℚ × ℚ), ev q (liftQ u) = 0 ↔ evQ q u = 0 := by
    intro q u
    rw [← lift_ev, map_eq_zero_iff _ (algebraMap ℚ K).injective]
  have hlift_U : ∀ (q : L) (r : M) (u : ℚ × ℚ), liftQ u ∈ U q r ↔ u ∈ UQ q r := by
    intro q r u
    simp only [U, UQ, Set.mem_ofPred_eq, hlift_ev0, ne_eq]
  have hdesc1 : ∀ u ∈ UQ l p1, actQ p1 u ∈ UQ l' q1 ∧ actQ q1 (actQ p1 u) = u := by
    intro u hu
    obtain ⟨hm, he⟩ := h1.2.2.1 (liftQ u) ((hlift_U l p1 u).mpr hu)
    exact ⟨(hlift_U l' q1 _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  have hdesc1' : ∀ v ∈ UQ l' q1, actQ q1 v ∈ UQ l p1 ∧ actQ p1 (actQ q1 v) = v := by
    intro v hv
    obtain ⟨hm, he⟩ := h1.2.2.2 (liftQ v) ((hlift_U l' q1 v).mpr hv)
    exact ⟨(hlift_U l p1 _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  have hdesc2 : ∀ v ∈ UQ l' p2, actQ p2 v ∈ UQ w q2 ∧ actQ q2 (actQ p2 v) = v := by
    intro v hv
    obtain ⟨hm, he⟩ := h2.2.2.1 (liftQ v) ((hlift_U l' p2 v).mpr hv)
    exact ⟨(hlift_U w q2 _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  have hdesc2' : ∀ v ∈ UQ w q2, actQ q2 v ∈ UQ l' p2 ∧ actQ p2 (actQ q2 v) = v := by
    intro v hv
    obtain ⟨hm, he⟩ := h2.2.2.2 (liftQ v) ((hlift_U w q2 v).mpr hv)
    exact ⟨(hlift_U l' p2 _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  let A1 : Set (ℚ × ℚ) := {u | u ∈ UQ l p1 ∧ actQ p1 u ∈ X l' p2}
  let B1 : Set (ℚ × ℚ) := {v | v ∈ UQ l' q1 ∧ v ∈ X l' p2}
  let A2 : Set (ℚ × ℚ) := {v | v ∈ UQ w q2 ∧ actQ q2 v ∈ X l' q1}
  let B2 : Set (ℚ × ℚ) := {v | v ∈ UQ l' p2 ∧ v ∈ X l' q1}
  let I : Set (ℚ × ℚ) := X l' p2 ∩ X l' q1
  have hB1_fin : B1.Finite := hfin_Xp2.subset (fun _ h => h.2)
  have hB2_fin : B2.Finite := hfin_Xq1.subset (fun _ h => h.2)
  have hI_fin : I.Finite := hfin_Xp2.subset Set.inter_subset_left
  have hbij1 : Set.BijOn (actQ p1) A1 B1 := by
    refine ⟨fun u hu => ⟨(hdesc1 u hu.1).1, hu.2⟩,
      fun u1 hu1 u2 hu2 heq => by
        have := congrArg (actQ q1) heq
        rwa [(hdesc1 u1 hu1.1).2, (hdesc1 u2 hu2.1).2] at this,
      fun v hv => ⟨actQ q1 v, ⟨(hdesc1' v hv.1).1, by rw [(hdesc1' v hv.1).2]; exact hv.2⟩,
        (hdesc1' v hv.1).2⟩⟩
  have hbij2 : Set.BijOn (actQ q2) A2 B2 := by
    refine ⟨fun v hv => ⟨(hdesc2' v hv.1).1, hv.2⟩,
      fun v1 hv1 v2 hv2 heq => by
        have := congrArg (actQ p2) heq
        rwa [(hdesc2' v1 hv1.1).2, (hdesc2' v2 hv2.1).2] at this,
      fun u hu => ⟨actQ p2 u, ⟨(hdesc2 u hu.1).1, by rw [(hdesc2 u hu.1).2]; exact hu.2⟩,
        (hdesc2 u hu.1).2⟩⟩
  have hA1_fin : A1.Finite := Set.Finite.of_injOn hbij1.mapsTo hbij1.injOn hB1_fin
  have hA2_fin : A2.Finite := Set.Finite.of_injOn hbij2.mapsTo hbij2.injOn hB2_fin
  have hA1_eq : A1.ncard = B1.ncard := ncard_eq_of_bijOn hA1_fin hB1_fin hbij1
  have hA2_eq : A2.ncard = B2.ncard := ncard_eq_of_bijOn hA2_fin hB2_fin hbij2
  have hXc_l : X l (compMap p2 p1) = X l p1 ∪ A1 := by
    ext u
    simp only [X, Z, A1, UQ, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    have hcomp_iff : evQ (compMap p2 p1).1 u = 0 ↔
        evQ p1.1 u = 0 ∨ (evQ p1.1 u ≠ 0 ∧ evQ p2.1 (actQ p1 u) = 0) := by
      simp only [ne_eq, ← hlift_ev0, lift_act]
      by_cases h0 : ev p1.1 (liftQ u) = 0
      · have hne := (ev_compMap_fst p2 p1 (liftQ u)).not
        simp only [h0, ne_eq, not_true_eq_false, false_and, iff_false, not_not] at hne
        simp [h0, hne]
      · have hne := (ev_compMap_fst p2 p1 (liftQ u)).not
        simp only [h0, ne_eq, not_false_eq_true, true_and, not_not] at hne
        simp only [h0, ne_eq, not_false_eq_true, true_and, false_or]
        exact hne
    constructor
    · rintro ⟨hu, hc⟩
      rcases hcomp_iff.mp hc with h0 | ⟨hne, h20⟩
      · exact Or.inl ⟨hu, h0⟩
      · exact Or.inr ⟨⟨hu, hne⟩, (hdesc1 u ⟨hu, hne⟩).1.1, h20⟩
    · rintro (⟨hu, h0⟩ | ⟨⟨hu, hne⟩, _, h20⟩)
      · exact ⟨hu, hcomp_iff.mpr (Or.inl h0)⟩
      · exact ⟨hu, hcomp_iff.mpr (Or.inr ⟨hne, h20⟩)⟩
  have hXc_w : X w (compMap q1 q2) = X w q2 ∪ A2 := by
    ext v
    simp only [X, Z, A2, UQ, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    have hcomp_iff : evQ (compMap q1 q2).1 v = 0 ↔
        evQ q2.1 v = 0 ∨ (evQ q2.1 v ≠ 0 ∧ evQ q1.1 (actQ q2 v) = 0) := by
      simp only [ne_eq, ← hlift_ev0, lift_act]
      by_cases h0 : ev q2.1 (liftQ v) = 0
      · have hne := (ev_compMap_fst q1 q2 (liftQ v)).not
        simp only [h0, ne_eq, not_true_eq_false, false_and, iff_false, not_not] at hne
        simp [h0, hne]
      · have hne := (ev_compMap_fst q1 q2 (liftQ v)).not
        simp only [h0, ne_eq, not_false_eq_true, true_and, not_not] at hne
        simp only [h0, ne_eq, not_false_eq_true, true_and, false_or]
        exact hne
    constructor
    · rintro ⟨hv, hc⟩
      rcases hcomp_iff.mp hc with h0 | ⟨hne, h10⟩
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨⟨hv, hne⟩, (hdesc2' v ⟨hv, hne⟩).1.1, h10⟩
    · rintro (⟨hv, h0⟩ | ⟨⟨hv, hne⟩, _, h10⟩)
      · exact ⟨hv, hcomp_iff.mpr (Or.inl h0)⟩
      · exact ⟨hv, hcomp_iff.mpr (Or.inr ⟨hne, h10⟩)⟩
  have hdisj_l : Disjoint (X l p1) A1 := Set.disjoint_left.mpr fun _ h1 h2 => h2.1.2 h1.2
  have hdisj_w : Disjoint (X w q2) A2 := Set.disjoint_left.mpr fun _ h1 h2 => h2.1.2 h1.2
  have hXp2_eq : X l' p2 = B1 ∪ I := by
    ext v
    simp only [B1, I, UQ, X, Z, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases h : evQ q1.1 v = 0 <;> tauto
  have hXq1_eq : X l' q1 = B2 ∪ I := by
    ext v
    simp only [B2, I, UQ, X, Z, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases h : evQ p2.1 v = 0 <;> tauto
  have hdisj_B1 : Disjoint B1 I := Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2 h2.2.2
  have hdisj_B2 : Disjoint B2 I := Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2 h2.1.2
  have hc_l : (X l (compMap p2 p1)).ncard = (X l p1).ncard + B1.ncard := by
    rw [hXc_l, Set.ncard_union_eq hdisj_l hfin_Xp1 hA1_fin, hA1_eq]
  have hc_w : (X w (compMap q1 q2)).ncard = (X w q2).ncard + B2.ncard := by
    rw [hXc_w, Set.ncard_union_eq hdisj_w hfin_Xq2 hA2_fin, hA2_eq]
  have hc_p2 : (X l' p2).ncard = B1.ncard + I.ncard := by
    rw [hXp2_eq, Set.ncard_union_eq hdisj_B1 hB1_fin hI_fin]
  have hc_q1 : (X l' q1).ncard = B2.ncard + I.ncard := by
    rw [hXq1_eq, Set.ncard_union_eq hdisj_B2 hB2_fin hI_fin]
  omega

lemma punch_balanced {l w : L} {p q : M} {B : List (ℚ × ℚ)}
    (hl : absq l) (hw : absq w) (hdeg : 3 ≤ (poly l).totalDegree)
    (hiso : iso l w p q) (hB_nodup : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    (hcard : (X l p).ncard = (X w q).ncard + B.length) :
    ∃ p' q' : M, iso l w p' q' ∧ balanced l w p' q' B := by
  classical
  let B_in : List (ℚ × ℚ) := B.filter (fun u => decide (evQ p.1 u ≠ 0))
  let gQ : QP :=
    (B_in.map (fun u => (MvPolynomial.X 0 - MvPolynomial.C u.1) ^ 2 +
      (MvPolynomial.X 1 - MvPolynomial.C u.2) ^ 2)).prod
  obtain ⟨gL, c, hcpos, hrat_g, _⟩ := integral_rep gQ
  have hc_ne : c ≠ 0 := hcpos.ne'
  have hgQ_eval : ∀ u : ℚ × ℚ, evQ gL u = 0 ↔ u ∈ B_in := by
    intro u
    unfold evQ
    rw [← rat_eval, hrat_g, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, mul_eq_zero, or_iff_right hc_ne]
    simp only [gQ, map_list_prod, List.map_map, List.prod_eq_zero_iff, List.mem_map]
    constructor
    · rintro ⟨v, hv, hzero⟩
      simp only [Function.comp_apply, map_add, map_pow, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self,
        RingHom.id_apply] at hzero
      have hsq1 : (u.1 - v.1) ^ 2 ≥ 0 := sq_nonneg _
      have hsq2 : (u.2 - v.2) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : u.1 - v.1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have h2 : u.2 - v.2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have heq : u = v := Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      rwa [heq]
    · intro hu
      exact ⟨u, hu, by simp⟩
  have hnd_gL : ¬ extK l ∣ extK gL := by
    have hext_g : extK gL = MvPolynomial.C (algebraMap ℚ K c) *
        (B_in.map (fun u => (MvPolynomial.X 0 - MvPolynomial.C (algebraMap ℚ K u.1)) ^ 2 +
          (MvPolynomial.X 1 - MvPolynomial.C (algebraMap ℚ K u.2)) ^ 2 : ℚ × ℚ → R)).prod := by
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
        Subsingleton.elim _ _
      calc
        extK gL = MvPolynomial.map (algebraMap ℚ K) (rat gL) := by
          unfold extK rat; rw [MvPolynomial.map_map, hcomp]
        _ = MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.C c * gQ) := by rw [hrat_g]
        _ = _ := by
          simp [gQ, map_mul, map_list_prod, List.map_map, Function.comp_def]
    rw [hext_g]
    intro hdvd
    rcases hl.prime.dvd_or_dvd hdvd with hC | hprod
    · apply hl.not_isUnit
      exact isUnit_of_dvd_unit hC ((isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hc_ne)).map MvPolynomial.C)
    · have hex : ∀ (B_list : List (ℚ × ℚ)),
          extK l ∣ (B_list.map (fun u => (MvPolynomial.X 0 - MvPolynomial.C (algebraMap ℚ K u.1)) ^ 2 +
            (MvPolynomial.X 1 - MvPolynomial.C (algebraMap ℚ K u.2)) ^ 2 : ℚ × ℚ → R)).prod →
          ∃ u ∈ B_list,
            extK l ∣ ((MvPolynomial.X 0 - MvPolynomial.C (algebraMap ℚ K u.1)) ^ 2 +
              (MvPolynomial.X 1 - MvPolynomial.C (algebraMap ℚ K u.2)) ^ 2 : R) := by
        intro B_list hbl
        induction B_list with
        | nil =>
          simp only [List.map_nil, List.prod_nil] at hbl
          exact (hl.not_isUnit (isUnit_of_dvd_one hbl)).elim
        | cons u us ih =>
          simp only [List.map_cons, List.prod_cons] at hbl
          rcases hl.prime.dvd_or_dvd hbl with h1 | h2
          · exact ⟨u, List.mem_cons_self, h1⟩
          · obtain ⟨v, hv, hdv⟩ := ih h2
            exact ⟨v, List.mem_cons_of_mem u hv, hdv⟩
      obtain ⟨u, _, hdu⟩ := hex B_in hprod
      let F_u : R := (MvPolynomial.X 0 - MvPolynomial.C (algebraMap ℚ K u.1)) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (algebraMap ℚ K u.2)) ^ 2
      have hFu_ne : F_u ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![algebraMap ℚ K u.1 + 1, algebraMap ℚ K u.2]) h0
        simp only [F_u, map_add, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, sub_self, one_pow,
          zero_pow two_ne_zero, add_zero, map_zero] at hev
        exact one_ne_zero hev
      have hFu_deg : F_u.totalDegree ≤ 2 := by
        have hlin : ∀ (i : Fin 2) (r : K), (MvPolynomial.X i - MvPolynomial.C r : R).totalDegree ≤ 1 := by
          intro i r
          exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        have hsq : ∀ (i : Fin 2) (r : K), ((MvPolynomial.X i - MvPolynomial.C r : R) ^ 2).totalDegree ≤ 2 := by
          intro i r
          rw [pow_two]
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hlin i r) (hlin i r))
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hsq 0 _) (hsq 1 _))
      rcases hdu with ⟨r, hr⟩
      have hr' : F_u = extK l * r := hr
      have hr_ne : r ≠ 0 := fun h0 => hFu_ne (by rw [hr', h0, mul_zero])
      have hl_ne : extK l ≠ 0 := hl.ne_zero
      have hdeg_le : (extK l).totalDegree ≤ F_u.totalDegree := by
        rw [hr', MvPolynomial.totalDegree_mul_of_isDomain hl_ne hr_ne]
        omega
      rw [totalDegree_extK] at hdeg_le
      omega
  let hL : L := toList (homogPull gL q)
  let p' : M := (toList (poly p.1 * poly gL), toList (poly p.2.1 * poly gL), toList (poly p.2.2 * poly gL))
  let q' : M := (toList (poly q.1 * poly hL), toList (poly q.2.1 * poly hL), toList (poly q.2.2 * poly hL))
  have hUp' : ∀ u, u ∈ U l p' ↔ u ∈ U l p ∧ ev gL u ≠ 0 := by
    intro u
    simp only [U, p', ev, poly_toList, map_mul, Set.mem_ofPred_eq, ne_eq, mul_eq_zero, not_or]
    tauto
  have hUq' : ∀ v, v ∈ U w q' ↔ v ∈ U w q ∧ ev gL (act q v) ≠ 0 := by
    intro v
    simp only [U, q', hL, ev, poly_toList, map_mul, Set.mem_ofPred_eq, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨hw0, hq1, hh⟩
      rw [aeval_homogPull gL q v.1 v.2 hq1] at hh
      exact ⟨⟨hw0, hq1⟩, right_ne_zero_of_mul hh⟩
    · rintro ⟨⟨hw0, hq1⟩, hg⟩
      refine ⟨hw0, hq1, ?_⟩
      rw [aeval_homogPull gL q v.1 v.2 hq1]
      exact mul_ne_zero (pow_ne_zero _ hq1) hg
  have hact_p' : ∀ u, ev gL u ≠ 0 → act p' u = act p u := by
    intro u hg
    unfold act p' ev
    simp only [poly_toList, map_mul]
    ext <;> exact mul_div_mul_right _ _ hg
  have hact_q' : ∀ v, ev hL v ≠ 0 → act q' v = act q v := by
    intro v hh
    unfold act q' ev
    simp only [poly_toList, map_mul]
    ext <;> exact mul_div_mul_right _ _ hh
  have hnonempty_p' : (U l p').Nonempty := by
    have hnd_p1 : ¬ extK l ∣ extK p.1 := by
      rcases hiso.1 with ⟨u, hu1, hu2⟩
      rintro ⟨r, hr⟩; apply hu2; rw [ev_eq_eval_extK, hr, map_mul, ← ev_eq_eval_extK, hu1, zero_mul]
    have hnd_prod : ¬ extK l ∣ extK p.1 * extK gL := fun h =>
      (hl.prime.dvd_or_dvd h).elim hnd_p1 hnd_gL
    obtain ⟨a, b, hfa, hpg⟩ := exists_K_point_avoiding hl hnd_prod
    rw [map_mul] at hpg
    refine ⟨(a, b), (hUp' (a, b)).mpr ⟨⟨by rwa [ev_eq_eval_extK],
      by rw [ev_eq_eval_extK]; exact left_ne_zero_of_mul hpg⟩,
      by rw [ev_eq_eval_extK]; exact right_ne_zero_of_mul hpg⟩⟩
  have hlr : ∀ u ∈ U l p', act p' u ∈ U w q' ∧ act q' (act p' u) = u := by
    intro u hu
    obtain ⟨hu1, hg⟩ := (hUp' u).mp hu
    rw [hact_p' u hg]
    obtain ⟨hv, hinv⟩ := hiso.2.2.1 u hu1
    have hv' : act p u ∈ U w q' := (hUq' _).mpr ⟨hv, by rwa [hinv]⟩
    have hh_ne : ev hL (act p u) ≠ 0 := by
      unfold hL ev
      rw [poly_toList, aeval_homogPull gL q (act p u).1 (act p u).2 hv.2]
      refine mul_ne_zero (pow_ne_zero _ hv.2) ?_
      change ev gL (act q (act p u)) ≠ 0
      rwa [hinv]
    exact ⟨hv', by rw [hact_q' _ hh_ne, hinv]⟩
  have hrl : ∀ v ∈ U w q', act q' v ∈ U l p' ∧ act p' (act q' v) = v := by
    intro v hv
    obtain ⟨hv1, hg⟩ := (hUq' v).mp hv
    have hh_ne : ev hL v ≠ 0 := by
      unfold hL ev
      rw [poly_toList, aeval_homogPull gL q v.1 v.2 hv1.2]
      exact mul_ne_zero (pow_ne_zero _ hv1.2) hg
    rw [hact_q' v hh_ne]
    obtain ⟨hu, hinv⟩ := hiso.2.2.2 v hv1
    exact ⟨(hUp' _).mpr ⟨hu, hg⟩, by rw [hact_p' _ hg, hinv]⟩
  have hnonempty_q' : (U w q').Nonempty := by
    rcases hnonempty_p' with ⟨u, hu⟩
    exact ⟨act p' u, (hlr u hu).1⟩
  have hiso' : iso l w p' q' := ⟨hnonempty_p', hnonempty_q', hlr, hrl⟩
  have hp'1_eval : ∀ u : ℚ × ℚ, evQ p'.1 u = 0 ↔ evQ p.1 u = 0 ∨ u ∈ B_in := by
    intro u
    unfold evQ p'
    rw [poly_toList, map_mul, mul_eq_zero]
    change evQ p.1 u = 0 ∨ evQ gL u = 0 ↔ evQ p.1 u = 0 ∨ u ∈ B_in
    rw [hgQ_eval]
  have hB_in_Xp' : ∀ u ∈ B, u ∈ X l p' := by
    intro u hu
    refine ⟨hB_mem u hu, ?_⟩
    change evQ p'.1 u = 0
    rw [hp'1_eval]
    by_cases hp1 : evQ p.1 u = 0
    · exact Or.inl hp1
    · exact Or.inr (List.mem_filter.mpr ⟨hu, decide_eq_true hp1⟩)
  refine ⟨p', q', hiso', hB_in_Xp', ?_⟩
  have hfin_Xp : (X l p).Finite := exc_fin hl hiso.1
  have hfin_Xq : (X w q).Finite := exc_fin hw hiso.2.1
  have hfin_Xp' : (X l p').Finite := exc_fin hl hiso'.1
  have hlift_ev0 : ∀ (r : L) (u : ℚ × ℚ), ev r (liftQ u) = 0 ↔ evQ r u = 0 := by
    intro r u; rw [← lift_ev, map_eq_zero_iff _ (algebraMap ℚ K).injective]
  have hlift_U : ∀ (r : L) (m : M) (u : ℚ × ℚ), liftQ u ∈ U r m ↔ u ∈ UQ r m := by
    intro r m u; simp only [U, UQ, Set.mem_ofPred_eq, hlift_ev0, ne_eq]
  have hdesc : ∀ u ∈ UQ l p, actQ p u ∈ UQ w q ∧ actQ q (actQ p u) = u := by
    intro u hu
    obtain ⟨hm, he⟩ := hiso.2.2.1 (liftQ u) ((hlift_U l p u).mpr hu)
    exact ⟨(hlift_U w q _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  have hdesc' : ∀ v ∈ UQ w q, actQ q v ∈ UQ l p ∧ actQ p (actQ q v) = v := by
    intro v hv
    obtain ⟨hm, he⟩ := hiso.2.2.2 (liftQ v) ((hlift_U w q v).mpr hv)
    exact ⟨(hlift_U l p _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  let S_l : Set (ℚ × ℚ) := {u | u ∈ B_in}
  let S_w : Set (ℚ × ℚ) := {v | v ∈ UQ w q ∧ actQ q v ∈ B_in}
  have hSl_sub : S_l ⊆ UQ l p := by
    intro u hu
    have hf := List.mem_filter.mp hu
    exact ⟨hB_mem u hf.1, of_decide_eq_true hf.2⟩
  have hSl_fin : S_l.Finite := B_in.finite_toSet
  have hXp'_eq : X l p' = X l p ∪ S_l := by
    ext u
    simp only [X, Z, S_l, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    change (evQ l u = 0 ∧ evQ p'.1 u = 0) ↔ (evQ l u = 0 ∧ evQ p.1 u = 0) ∨ u ∈ B_in
    rw [hp'1_eval]
    constructor
    · rintro ⟨hu, h1 | h2⟩
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr h2
    · rintro (⟨hu, h1⟩ | h2)
      · exact ⟨hu, Or.inl h1⟩
      · exact ⟨(hSl_sub h2).1, Or.inr h2⟩
  have hXq'_eq : X w q' = X w q ∪ S_w := by
    ext v
    simp only [X, Z, S_w, UQ, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    have hq'0 : evQ q'.1 v = 0 ↔ evQ q.1 v = 0 ∨ (evQ q.1 v ≠ 0 ∧ actQ q v ∈ B_in) := by
      unfold evQ q' hL
      rw [poly_toList, map_mul, mul_eq_zero]
      by_cases hq1 : MvPolynomial.aeval ![v.1, v.2] (poly q.1) = 0
      · simp [hq1]
      · rw [poly_toList, aeval_homogPull gL q v.1 v.2 hq1, mul_eq_zero,
          or_iff_right (pow_ne_zero _ hq1)]
        have hact_eq : MvPolynomial.aeval
            ![MvPolynomial.aeval ![v.1, v.2] (poly q.2.1) / MvPolynomial.aeval ![v.1, v.2] (poly q.1),
              MvPolynomial.aeval ![v.1, v.2] (poly q.2.2) / MvPolynomial.aeval ![v.1, v.2] (poly q.1)]
            (poly gL) = evQ gL (actQ q v) := rfl
        rw [hact_eq, hgQ_eval]
        simp [hq1]
    change (evQ w v = 0 ∧ evQ q'.1 v = 0) ↔ _
    rw [hq'0]
    tauto
  have hdisj_l : Disjoint (X l p) S_l := Set.disjoint_left.mpr fun _ h1 h2 => (hSl_sub h2).2 h1.2
  have hdisj_w : Disjoint (X w q) S_w := Set.disjoint_left.mpr fun _ h1 h2 => h2.1.2 h1.2
  have hbij : Set.BijOn (actQ p) S_l S_w := by
    refine ⟨fun u hu => ⟨(hdesc u (hSl_sub hu)).1, by rw [(hdesc u (hSl_sub hu)).2]; exact hu⟩,
      fun u1 hu1 u2 hu2 heq => by
        have := congrArg (actQ q) heq
        rwa [(hdesc u1 (hSl_sub hu1)).2, (hdesc u2 (hSl_sub hu2)).2] at this,
      fun v hv => ⟨actQ q v, hv.2, (hdesc' v hv.1).2⟩⟩
  have hSw_fin : S_w.Finite := hbij.image_eq ▸ hSl_fin.image (actQ p)
  have hS_eq : S_l.ncard = S_w.ncard := ncard_eq_of_bijOn hSl_fin hSw_fin hbij
  have hcard' : (X l p').ncard = (X w q').ncard + B.length := by
    rw [hXp'_eq, Set.ncard_union_eq hdisj_l hfin_Xp hSl_fin,
        hXq'_eq, Set.ncard_union_eq hdisj_w hfin_Xq hSw_fin, hS_eq, hcard]
    omega
  have hsplit : X l p' = {u | u ∈ X l p' ∧ u ∉ B} ∪ {u | u ∈ B} := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : u ∈ B
    · exact ⟨fun _ => Or.inr h, fun _ => hB_in_Xp' u h⟩
    · tauto
  have hdisj_B : Disjoint {u | u ∈ X l p' ∧ u ∉ B} {u | u ∈ B} :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2
  have hB_ncard : ({u : ℚ × ℚ | u ∈ B}).ncard = B.length := by
    have hset : {u : ℚ × ℚ | u ∈ B} = (B.toFinset : Set (ℚ × ℚ)) := by
      ext u; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hB_nodup]
  have htot := Set.ncard_union_eq hdisj_B (hfin_Xp'.subset fun _ h => h.1) B.finite_toSet
  rw [← hsplit, hB_ncard] at htot
  omega

-- Smoothness of any degree-3 curve satisfying `one l` over K (and hence over Q).

lemma ratFunc_X_not_isAlgebraic : ¬ IsAlgebraic K (RatFunc.X : RatFunc K) := by
  have h2 : ∀ p : Polynomial K,
      Polynomial.aeval (RatFunc.X : RatFunc K) p = algebraMap (Polynomial K) (RatFunc K) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
  rintro ⟨p, hp, hev⟩
  rw [h2 p] at hev
  exact hp (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using hev))

lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

lemma totalDegree_aeval_le_of_deg_le_one (g : Fin 2 → R)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : R) :
    (MvPolynomial.aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply (totalDegree_finset_sum_le _ _).trans
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hpow : ∀ (q : R) (k : ℕ), q.totalDegree ≤ 1 → (q ^ k).totalDegree ≤ k := by
    intro q k hq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1 : (g 0 ^ m 0).totalDegree ≤ m 0 := hpow (g 0) (m 0) (hg 0)
  have h2 : (g 1 ^ m 1).totalDegree ≤ m 1 := hpow (g 1) (m 1) (hg 1)
  have h3 : (MvPolynomial.C (P.coeff m) * (g 0 ^ m 0 * g 1 ^ m 1)).totalDegree ≤ m 0 + m 1 := by
    calc
      (MvPolynomial.C (P.coeff m) * (g 0 ^ m 0 * g 1 ^ m 1)).totalDegree
          ≤ (MvPolynomial.C (P.coeff m) : R).totalDegree + (g 0 ^ m 0 * g 1 ^ m 1).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ((g 0 ^ m 0).totalDegree + (g 1 ^ m 1).totalDegree) := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
      _ ≤ m 0 + m 1 := by omega
  have h4 : m 0 + m 1 ≤ P.totalDegree := by
    rw [← fin2_finsupp_sum]
    exact MvPolynomial.le_totalDegree hm
  exact h3.trans h4

lemma smooth_cubic_of_one {l : L} (hl : one l) (hdeg : (poly l).totalDegree = 3) :
    ∀ x0 y0 : K, MvPolynomial.eval ![x0, y0] (extK l) = 0 →
      ∃ i : Fin 2, MvPolynomial.eval ![x0, y0] (MvPolynomial.pderiv i (extK l)) ≠ 0 := by
  intro x0 y0 h0
  by_contra hsing
  push Not at hsing
  have hl1 : Irreducible (extK l) := hl.1
  let shift : R →ₐ[K] R := MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C x0,
    MvPolynomial.X 1 + MvPolynomial.C y0]
  let unshift : R →ₐ[K] R := MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C x0,
    MvPolynomial.X 1 - MvPolynomial.C y0]
  have hush : ∀ P, unshift (shift P) = P := by
    intro P
    change (unshift.comp shift) P = AlgHom.id K R P
    congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift, unshift]
  have hshu : ∀ P, shift (unshift P) = P := by
    intro P
    change (shift.comp unshift) P = AlgHom.id K R P
    congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift, unshift]
  let G : R := shift (extK l)
  have hGirr : Irreducible G := by
    refine ⟨fun hu => hl1.not_isUnit (by rw [← hush (extK l)]; exact hu.map unshift.toRingHom),
      fun u v huv => ?_⟩
    have hmul : extK l = unshift u * unshift v := by rw [← hush (extK l), ← map_mul, ← huv]
    rcases hl1.isUnit_or_isUnit hmul with hu | hv
    · exact Or.inl (by rw [← hshu u]; exact hu.map shift.toRingHom)
    · exact Or.inr (by rw [← hshu v]; exact hv.map shift.toRingHom)
  have hGdeg : G.totalDegree = 3 := by
    have h1 : G.totalDegree ≤ (extK l).totalDegree :=
      totalDegree_aeval_le_of_deg_le_one _ (fun i => by
        fin_cases i <;> exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))) _
    have h2 : (extK l).totalDegree ≤ G.totalDegree := by
      rw [← hush (extK l)]
      exact totalDegree_aeval_le_of_deg_le_one _ (fun i => by
        fin_cases i <;> exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))) _
    rw [totalDegree_extK, hdeg] at h1 h2
    omega
  have hpderiv_shift : ∀ (i : Fin 2) (P : R),
      MvPolynomial.pderiv i (shift P) = shift (MvPolynomial.pderiv i P) := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r => simp [shift]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha =>
      simp only [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.pderiv_X]
      fin_cases i <;> fin_cases j <;> simp [shift, MvPolynomial.pderiv_X]
  have heval_shift : ∀ (P : R) (u v : K),
      MvPolynomial.eval ![u, v] (shift P) = MvPolynomial.eval ![u + x0, v + y0] P := by
    intro P u v
    induction P using MvPolynomial.induction_on with
    | C r => simp [shift]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha =>
      simp only [map_mul, ha]
      fin_cases j <;> simp [shift]
  have heval0_eq : ∀ P : R, MvPolynomial.eval ![(0 : K), 0] P = P.coeff 0 := by
    intro P
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    have hterm : ∀ m ∈ P.support,
        MvPolynomial.eval ![(0 : K), 0] (MvPolynomial.monomial m (P.coeff m)) =
          if m = 0 then P.coeff 0 else 0 := by
      intro m _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hm
          ext j; fin_cases j <;> simp [hall]
        rcases hne with h | h <;> simp [hm, zero_pow h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support 0]
    split_ifs with hmem
    · rfl
    · by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
  have hG0 : G.coeff 0 = 0 := by
    rw [← heval0_eq, heval_shift, zero_add, zero_add]
    exact h0
  have hG1 : ∀ i : Fin 2, G.coeff (Finsupp.single i 1) = 0 := by
    intro i
    have hpi : (MvPolynomial.pderiv i G).coeff 0 = G.coeff (Finsupp.single i 1) := by
      rw [MvPolynomial.coeff_pderiv]
      simp
    rw [← hpi, ← heval0_eq, hpderiv_shift, heval_shift, zero_add, zero_add]
    exact hsing i
  let G2 : R := MvPolynomial.homogeneousComponent 2 G
  let G3 : R := MvPolynomial.homogeneousComponent 3 G
  have hG_split : G = G2 + G3 := by
    have hsum := MvPolynomial.sum_homogeneousComponent G
    rw [hGdeg] at hsum
    rw [← hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hhc0 : MvPolynomial.homogeneousComponent 0 G = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hm
      · have hm0 : m = 0 := by
          rw [fin2_finsupp_degree] at hm
          ext j; fin_cases j <;> simp <;> omega
        rw [hm0, hG0]; simp
      · simp
    have hhc1 : MvPolynomial.homogeneousComponent 1 G = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hm
      · rw [fin2_finsupp_degree] at hm
        have hcases : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
          by_cases hm0 : m 0 = 1
          · left; ext j; fin_cases j <;> simp [hm0] <;> omega
          · right; ext j; fin_cases j <;> simp <;> omega
        rcases hcases with rfl | rfl
        · rw [hG1 0]; simp
        · rw [hG1 1]; simp
      · simp
    rw [hhc0, hhc1, zero_add, zero_add]
  have hG3_ne : G3 ≠ 0 := by
    intro h3
    rw [h3, add_zero] at hG_split
    have hle : G.totalDegree ≤ 2 := by
      rw [hG_split]
      exact (MvPolynomial.homogeneousComponent_isHomogeneous 2 G).totalDegree_le
    omega
  have hG2_ne : G2 ≠ 0 := by
    intro h2
    rw [h2, zero_add] at hG_split
    have hhom : G.IsHomogeneous 3 := hG_split ▸ MvPolynomial.homogeneousComponent_isHomogeneous 3 G
    let a : K := G.coeff (Finsupp.single 0 3)
    let b : K := G.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    let c : K := G.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
    let d : K := G.coeff (Finsupp.single 1 3)
    have hG_expand : G = MvPolynomial.C a * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C b * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C d * MvPolynomial.X 1 ^ 3 := by
      ext m
      have hterm : ∀ (r : K) (i j : ℕ),
          (MvPolynomial.C r * (MvPolynomial.X 0 : R) ^ i * MvPolynomial.X 1 ^ j).coeff m =
            if m = Finsupp.single 0 i + Finsupp.single 1 j then r else 0 := by
        intro r i j
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases h : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = m
        · subst h; simp
        · simp [h, Ne.symm h]
      have h30 : (MvPolynomial.C a * (MvPolynomial.X 0 : R) ^ 3).coeff m =
          if m = Finsupp.single 0 3 then a else 0 := by
        simpa using hterm a 3 0
      have h03 : (MvPolynomial.C d * (MvPolynomial.X 1 : R) ^ 3).coeff m =
          if m = Finsupp.single 1 3 then d else 0 := by
        simpa using hterm d 0 3
      have h21 : (MvPolynomial.C b * (MvPolynomial.X 0 : R) ^ 2 * MvPolynomial.X 1).coeff m =
          if m = Finsupp.single 0 2 + Finsupp.single 1 1 then b else 0 := by
        simpa using hterm b 2 1
      have h12 : (MvPolynomial.C c * (MvPolynomial.X 0 : R) * MvPolynomial.X 1 ^ 2).coeff m =
          if m = Finsupp.single 0 1 + Finsupp.single 1 2 then c else 0 := by
        simpa using hterm c 1 2
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h30, h21, h12, h03]
      by_cases hm : m.degree = 3
      · rw [fin2_finsupp_degree] at hm
        have h0le : m 0 ≤ 3 := by omega
        interval_cases hm0 : m 0
        · have hm_eq : m = Finsupp.single 1 3 := by ext j; fin_cases j <;> simp <;> omega
          subst hm_eq
          have hne1 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne2 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne3 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 1 + Finsupp.single 1 2 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          simp [d, hne1, hne2, hne3]
        · have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 1 2 := by
            ext j; fin_cases j <;> simp <;> omega
          subst hm_eq
          have hne1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠ Finsupp.single 0 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠
              Finsupp.single 0 2 + Finsupp.single 1 1 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne3 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠ Finsupp.single 1 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          simp [c, hne1, hne2, hne3]
        · have hm_eq : m = Finsupp.single 0 2 + Finsupp.single 1 1 := by
            ext j; fin_cases j <;> simp <;> omega
          subst hm_eq
          have hne1 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠ Finsupp.single 0 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne2 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠
              Finsupp.single 0 1 + Finsupp.single 1 2 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne3 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠ Finsupp.single 1 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          simp [b, hne1, hne2, hne3]
        · have hm_eq : m = Finsupp.single 0 3 := by ext j; fin_cases j <;> simp <;> omega
          subst hm_eq
          have hne1 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne2 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 0 1 + Finsupp.single 1 2 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have hne3 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 1 3 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          simp [a, hne1, hne2, hne3]
      · have hmc : G.coeff m = 0 := by
          by_contra hne
          have hw := hhom hne
          rw [fin2_finsupp_weight_one] at hw
          rw [fin2_finsupp_degree] at hm
          exact hm hw
        have hne0 : m ≠ Finsupp.single 0 3 := fun h => hm (by rw [h, fin2_finsupp_degree]; simp)
        have hne1 : m ≠ Finsupp.single 0 2 + Finsupp.single 1 1 :=
          fun h => hm (by rw [h, fin2_finsupp_degree]; simp)
        have hne2 : m ≠ Finsupp.single 0 1 + Finsupp.single 1 2 :=
          fun h => hm (by rw [h, fin2_finsupp_degree]; simp)
        have hne3 : m ≠ Finsupp.single 1 3 := fun h => hm (by rw [h, fin2_finsupp_degree]; simp)
        simp [hmc, hne0, hne1, hne2, hne3]
    have hnot_unit_of_deg_pos : ∀ P : R, 0 < P.totalDegree → ¬ IsUnit P := by
      intro P hP hu
      have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
      omega
    by_cases ha : a = 0
    · let Q : R := MvPolynomial.C b * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C d * MvPolynomial.X 1 ^ 2
      have hfac : G = MvPolynomial.X 1 * Q := by rw [hG_expand, ha, map_zero, zero_mul, zero_add]; ring
      have hQne : Q ≠ 0 := fun hQ => by rw [hQ, mul_zero] at hfac; rw [hfac] at hGdeg; simp at hGdeg
      have hQdeg : 0 < Q.totalDegree := by
        have := MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero (1 : Fin 2)) hQne
        rw [← hfac, hGdeg, MvPolynomial.totalDegree_X] at this
        omega
      rcases hGirr.isUnit_or_isUnit hfac with hU | hU
      · exact hnot_unit_of_deg_pos _ (by simp) hU
      · exact hnot_unit_of_deg_pos _ hQdeg hU
    · let q : Polynomial K := Polynomial.C a * Polynomial.X ^ 3 +
        Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d
      have hq_deg : q.natDegree = 3 := Polynomial.natDegree_cubic ha
      have hq_d : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hq_deg; omega)]
        rw [hq_deg]
        decide
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hq_d
      have hreval : a * r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
        simpa [q] using hr
      let L1 : R := MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1
      let Q : R := MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (a * r + b) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (a * r ^ 2 + b * r + c) * MvPolynomial.X 1 ^ 2
      have hfac : G = L1 * Q := by
        rw [hG_expand]
        have hd_eq : (MvPolynomial.C d : R) = MvPolynomial.C (-(a * r ^ 3 + b * r ^ 2 + c * r)) := by
          congr 1; linear_combination hreval
        rw [hd_eq]
        simp only [L1, Q, map_add, map_mul, map_pow, map_neg]
        ring
      have hL1_deg : L1.totalDegree = 1 := by
        have hle : L1.totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
            ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
        have hcoeff : L1.coeff (Finsupp.single 0 1) = 1 := by
          have h1 : (MvPolynomial.C r * (MvPolynomial.X 1 : R)).coeff (Finsupp.single 0 1) = 0 := by
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
            have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            simp [hne]
          simp [L1, h1]
        have hge : 1 ≤ L1.totalDegree := by
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
          rw [fin2_finsupp_sum] at this
          simpa using this
        omega
      have hL1_ne : L1 ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hL1_deg; omega
      have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfac; rw [hfac] at hGdeg; simp at hGdeg
      have hQ_deg : 0 < Q.totalDegree := by
        have := MvPolynomial.totalDegree_mul_of_isDomain hL1_ne hQ_ne
        rw [← hfac, hGdeg, hL1_deg] at this
        omega
      rcases hGirr.isUnit_or_isUnit hfac with hU | hU
      · exact hnot_unit_of_deg_pos _ (by omega) hU
      · exact hnot_unit_of_deg_pos _ hQ_deg hU
  let p2 : Polynomial K := MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] G2
  let p3 : Polynomial K := MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] G3
  have hhom_coeff : ∀ (k : ℕ) (P : R), P.IsHomogeneous k → P ≠ 0 →
      MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] P ≠ 0 := by
    intro k P hhom hPne hp0
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
    rcases hsupp with ⟨m, hm⟩
    have hm_sum : m 0 + m 1 = k := by
      rw [← fin2_finsupp_weight_one]; exact hhom (MvPolynomial.mem_support_iff.mp hm)
    have hcoeff_eq : (MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] P).coeff (m 1) = P.coeff m := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      have hsum_coeff : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → Polynomial K),
          (∑ i ∈ s, f i).coeff (m 1) = ∑ i ∈ s, (f i).coeff (m 1) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hsum_coeff]
      have hterm : ∀ n ∈ P.support,
          (MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] (MvPolynomial.monomial n (P.coeff n))).coeff (m 1) =
            if n = m then P.coeff m else 0 := by
        intro n hn
        have hn_sum : n 0 + n 1 = k := by
          rw [← fin2_finsupp_weight_one]; exact hhom (MvPolynomial.mem_support_iff.mp hn)
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
          Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        by_cases hnm : n = m
        · subst hnm; simp
        · have hne : n 1 ≠ m 1 := by
            intro h1
            apply hnm
            ext j; fin_cases j <;> dsimp <;> omega
          simp [hnm, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support m]
      simp [hm]
    rw [hp0, Polynomial.coeff_zero] at hcoeff_eq
    exact MvPolynomial.mem_support_iff.mp hm hcoeff_eq.symm
  have hp2_ne : p2 ≠ 0 := hhom_coeff 2 G2 (MvPolynomial.homogeneousComponent_isHomogeneous 2 G) hG2_ne
  have hp3_ne : p3 ≠ 0 := hhom_coeff 3 G3 (MvPolynomial.homogeneousComponent_isHomogeneous 3 G) hG3_ne
  let iK : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hiK_inj : Function.Injective iK := IsFractionRing.injective (Polynomial K) (RatFunc K)
  let t : RatFunc K := RatFunc.X
  let u : RatFunc K := -(iK p2) / (iK p3)
  let v : RatFunc K := t * u
  have hu_ne : u ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr ((map_ne_zero_iff iK hiK_inj).mpr hp2_ne))
      ((map_ne_zero_iff iK hiK_inj).mpr hp3_ne)
  have hhom_eval : ∀ (k : ℕ) (P : R), P.IsHomogeneous k →
      MvPolynomial.aeval ![u, t * u] P = u ^ k * iK (MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X] P) := by
    intro k P hhom
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_sum : m 0 + m 1 = k := by
      rw [← fin2_finsupp_weight_one]; exact hhom (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq, map_mul, map_pow]
    have hiKC : ∀ c : K, iK (Polynomial.C c) = algebraMap K (RatFunc K) c := fun _ => rfl
    have hiKX : iK Polynomial.X = t := rfl
    rw [hiKC, hiKX, mul_pow, ← hm_sum, pow_add]
    ring
  have hG_uv : MvPolynomial.aeval ![u, v] G = 0 := by
    rw [hG_split, map_add, hhom_eval 2 G2 (MvPolynomial.homogeneousComponent_isHomogeneous 2 G),
      hhom_eval 3 G3 (MvPolynomial.homogeneousComponent_isHomogeneous 3 G)]
    have hp3_ne' : iK p3 ≠ 0 := (map_ne_zero_iff iK hiK_inj).mpr hp3_ne
    change u ^ 2 * iK p2 + u ^ 3 * iK p3 = 0
    have hmul : u * iK p3 = -iK p2 := div_mul_cancel₀ _ hp3_ne'
    calc
      u ^ 2 * iK p2 + u ^ 3 * iK p3 = u ^ 2 * (iK p2 + u * iK p3) := by ring
      _ = 0 := by rw [hmul, add_neg_cancel, mul_zero]
  let x : RatFunc K := algebraMap K (RatFunc K) x0 + u
  let y : RatFunc K := algebraMap K (RatFunc K) y0 + v
  have hl_xy : MvPolynomial.aeval ![x, y] (extK l) = 0 := by
    have hcomp : MvPolynomial.aeval ![u, v] (shift (extK l)) = MvPolynomial.aeval ![x, y] (extK l) := by
      change ((MvPolynomial.aeval ![u, v]).comp shift) (extK l) = MvPolynomial.aeval ![x, y] (extK l)
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · dsimp; simp [shift, x]; ring
      · dsimp; simp [shift, y]; ring
    rw [← hcomp]
    exact hG_uv
  have hl_poly : MvPolynomial.aeval ![x, y] (poly l) = 0 := by
    rw [aeval_eq_of_commSemiring_ops ![x, y] (poly l) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
    change MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℤ K) (poly l)) = 0 at hl_xy
    rw [MvPolynomial.aeval_map_algebraMap] at hl_xy
    rw [aeval_eq_of_commSemiring_ops ![x, y] (poly l) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)] at hl_xy
    exact hl_xy
  apply hl.2.2
  refine ⟨x, y, hl_poly, ?_⟩
  rintro ⟨hx, hy⟩
  have hu_alg : IsAlgebraic K u := by
    have : u = x - algebraMap K (RatFunc K) x0 := by simp [x]
    rw [this]; exact hx.sub (isAlgebraic_algebraMap x0)
  have hv_alg : IsAlgebraic K v := by
    have : v = y - algebraMap K (RatFunc K) y0 := by simp [y]
    rw [this]; exact hy.sub (isAlgebraic_algebraMap y0)
  have ht_alg : IsAlgebraic K t := by
    have : t = v * u⁻¹ := by simp [v, mul_inv_cancel_right₀ hu_ne]
    rw [this]; exact hv_alg.mul hu_alg.inv
  exact ratFunc_X_not_isAlgebraic ht_alg

lemma not_bad_of_one_deg3 {l : L} (hl : one l) (hdeg : (poly l).totalDegree = 3) :
    ∀ u : ℚ × ℚ, ¬ bad l u := by
  intro u hu
  have hK0 : MvPolynomial.eval ![(liftQ u).1, (liftQ u).2] (extK l) = 0 := by
    rw [← ev_eq_eval_extK, ← lift_ev]
    have h0 : evQ l u = 0 := hu.1
    rw [h0, map_zero]
  obtain ⟨i, hi⟩ := smooth_cubic_of_one hl hdeg (liftQ u).1 (liftQ u).2 hK0
  apply hi
  have hpi : MvPolynomial.eval ![(liftQ u).1, (liftQ u).2] (MvPolynomial.pderiv i (extK l)) =
      algebraMap ℚ K (MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l))) := by
    rw [extK, MvPolynomial.pderiv_map]
    exact (lift_aeval_int (MvPolynomial.pderiv i (poly l)) u).symm
  rw [hpi, hu.2 i, map_zero]

lemma Dset_card_le_three {l : L} (hdeg : (poly l).totalDegree = 3)
    {T : List (Option ℚ)} (hT_nodup : T.Nodup) (hT_iff : ∀ t, t ∈ T ↔ t ∈ Dset l) :
    T.length ≤ 3 := by
  classical
  let l3 : L := l.filter (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 == 3)
  let F3 : Polynomial ℚ := (l3.map (fun t : ℤ × ℕ × ℕ => Polynomial.C (t.1 : ℚ) * Polynomial.X ^ t.2.2)).sum
  have hcoeff_F3 : ∀ k : ℕ, F3.coeff k =
      if k ≤ 3 then ((poly l).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) : ℚ) else 0 := by
    intro k
    have hsum_aux : ∀ (ls : L),
        ((ls.filter (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 == 3)).map
          (fun t : ℤ × ℕ × ℕ => Polynomial.C (t.1 : ℚ) * Polynomial.X ^ t.2.2)).sum.coeff k =
        if k ≤ 3 then ((poly ls).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) : ℚ) else 0 := by
      intro ls
      induction ls with
      | nil => simp [poly]
      | cons t ts ih =>
        by_cases ht : (t.2.1 + t.2.2 == 3) = true
        · have h3 : t.2.1 + t.2.2 = 3 := beq_iff_eq.mp ht
          rw [List.filter_cons, ht]
          simp only [↓reduceIte, List.map_cons, List.sum_cons, Polynomial.coeff_add,
            Polynomial.coeff_C_mul_X_pow]
          rw [ih]
          simp only [poly, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Int.cast_add]
          have hterm :
              (MvPolynomial.C t.1 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ t.2.1 *
                MvPolynomial.X 1 ^ t.2.2).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) =
              if k = t.2.2 then t.1 else 0 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
              MvPolynomial.coeff_monomial]
            by_cases hk : k = t.2.2
            · subst hk
              have h1 : 3 - t.2.2 = t.2.1 := by omega
              rw [h1]; simp
            · have hne : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2 ≠
                  Finsupp.single 0 (3 - k) + Finsupp.single 1 k := by
                intro h; have := DFunLike.congr_fun h 1; simp at this; exact hk this.symm
              rw [if_neg hne, if_neg hk]
          by_cases hkle : k ≤ 3
          · simp only [hkle, ↓reduceIte, hterm]
            split_ifs <;> simp
          · have hne : k ≠ t.2.2 := by omega
            simp [hkle, hne]
        · have h3 : t.2.1 + t.2.2 ≠ 3 := fun heq => ht (beq_iff_eq.mpr heq)
          have hpt : (t.2.1 + t.2.2 == 3) = false := Bool.eq_false_iff.mpr ht
          rw [List.filter_cons, hpt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          simp only [poly, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Int.cast_add]
          by_cases hkle : k ≤ 3
          · have hterm :
                (MvPolynomial.C t.1 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ t.2.1 *
                  MvPolynomial.X 1 ^ t.2.2).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) = 0 := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
                MvPolynomial.coeff_monomial]
              have hne : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2 ≠
                  Finsupp.single 0 (3 - k) + Finsupp.single 1 k := by
                intro h
                have h0 := DFunLike.congr_fun h 0
                have h1 := DFunLike.congr_fun h 1
                simp at h0 h1
                omega
              rw [if_neg hne]
            simp only [hkle, ↓reduceIte, hterm, Int.cast_zero, zero_add]
          · simp [hkle]
    exact hsum_aux l
  have hF3_ne : F3 ≠ 0 := by
    have hex : ∃ m ∈ (poly l).support, m.sum (fun _ e => e) = 3 := by
      have hne : (poly l).support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have : (poly l).totalDegree = 0 := by unfold MvPolynomial.totalDegree; rw [h0]; simp
        omega
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (poly l).support hne (fun s => s.sum fun _ e => e)
      exact ⟨m, hm, hmax.symm.trans hdeg⟩
    obtain ⟨m, hm, hsum⟩ := hex
    rw [fin2_finsupp_sum] at hsum
    intro h0
    have hc := hcoeff_F3 (m 1)
    rw [h0, Polynomial.coeff_zero] at hc
    simp only [show m 1 ≤ 3 by omega, ↓reduceIte] at hc
    have hmeq : Finsupp.single (0 : Fin 2) (3 - m 1) + Finsupp.single 1 (m 1) = m := by
      ext j; fin_cases j <;> simp <;> omega
    rw [hmeq] at hc
    have hcz : (poly l).coeff m = 0 := Int.cast_eq_zero.mp hc.symm
    exact MvPolynomial.mem_support_iff.mp hm hcz
  have hF3_deg : F3.natDegree ≤ 3 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by rw [hcoeff_F3 k]; simp [show ¬ k ≤ 3 by omega])
  have hsome_iff : ∀ s : ℚ, some s ∈ Dset l ↔ F3.eval s = 0 := by
    intro s
    have hev : ∀ (ls : L),
        ((ls.map (fun t : ℤ × ℕ × ℕ => (t.1 : ℚ) * (1 : ℚ) ^ t.2.1 * s ^ t.2.2)).sum) =
          (ls.map (fun t : ℤ × ℕ × ℕ => Polynomial.C (t.1 : ℚ) * Polynomial.X ^ t.2.2)).sum.eval s := by
      intro ls
      induction ls with
      | nil => simp
      | cons t ts ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Polynomial.eval_add, ih]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          one_pow, mul_one]
    simp only [Dset, Set.mem_ofPred_eq, Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [hev l3]
  have hnone_iff : none ∈ Dset l ↔ F3.coeff 3 = 0 := by
    have h01 : ∀ (ls : L),
        ((ls.filter (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 == 3)).map
          (fun t : ℤ × ℕ × ℕ => (t.1 : ℚ) * (0 : ℚ) ^ t.2.1 * (1 : ℚ) ^ t.2.2)).sum =
        ((ls.filter (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 == 3)).map
          (fun t : ℤ × ℕ × ℕ => Polynomial.C (t.1 : ℚ) * Polynomial.X ^ t.2.2)).sum.coeff 3 := by
      intro ls
      induction ls with
      | nil => simp
      | cons t ts ih =>
        by_cases ht : (t.2.1 + t.2.2 == 3) = true
        · have h3 : t.2.1 + t.2.2 = 3 := beq_iff_eq.mp ht
          rw [List.filter_cons, ht]
          simp only [↓reduceIte, List.map_cons, List.sum_cons, Polynomial.coeff_add]
          rw [ih]
          simp only [Polynomial.coeff_C_mul_X_pow, one_pow, mul_one]
          by_cases h0 : t.2.1 = 0
          · have h2 : t.2.2 = 3 := by omega
            simp [h0, h2]
          · have h2 : 3 ≠ t.2.2 := by omega
            simp [zero_pow h0, h2]
        · have hpt : (t.2.1 + t.2.2 == 3) = false := Bool.eq_false_iff.mpr ht
          rw [List.filter_cons, hpt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
    simp only [Dset, Set.mem_ofPred_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    rw [h01 l]
  let S_some : Finset ℚ := T.toFinset.filterMap id (fun _ _ _ h1 h2 => by
    simp only [id_eq, Option.mem_def] at h1 h2; rw [h1, h2])
  have hS_sub : S_some ⊆ F3.roots.toFinset := by
    intro s hs
    simp only [S_some, Finset.mem_filterMap, List.mem_toFinset, id_eq, Option.mem_def] at hs
    rcases hs with ⟨o, ho, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF3_ne]
    exact (hsome_iff s).mp ((hT_iff (some s)).mp ho)
  have hS_card : S_some.card ≤ F3.natDegree := by
    calc
      S_some.card ≤ F3.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ F3.roots.card := Multiset.toFinset_card_le _
      _ ≤ F3.natDegree := Polynomial.card_roots' F3
  have hT_card : T.length = S_some.card + (if none ∈ T then 1 else 0) := by
    rw [← List.toFinset_card_of_nodup hT_nodup]
    have hpart : T.toFinset = S_some.image some ∪ (if none ∈ T then {none} else ∅) := by
      ext o
      cases o with
      | none =>
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, reduceCtorEq,
          and_false, exists_false, false_or]
        split_ifs with h <;> simp [h]
      | some s =>
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, Option.some.injEq,
          exists_eq_right, S_some, Finset.mem_filterMap, id_eq]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · split_ifs at h <;> simp at h
    have hdisj : Disjoint (S_some.image some) (if none ∈ T then {none} else ∅) := by
      split_ifs <;> simp [Finset.disjoint_left]
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Option.some_injective ℚ)]
    split_ifs <;> simp
  by_cases hnone : none ∈ T
  · have hc3 : F3.coeff 3 = 0 := hnone_iff.mp ((hT_iff none).mp hnone)
    have hF3_deg2 : F3.natDegree ≤ 2 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
        by_cases hk3 : k = 3
        · rw [hk3]; exact hc3
        · rw [hcoeff_F3 k]; simp [show ¬ k ≤ 3 by omega])
    rw [hT_card]
    simp only [hnone, ↓reduceIte]
    omega
  · rw [hT_card]
    simp only [hnone, ↓reduceIte]
    omega

lemma exists_distinct_points_of_iso {l w : L} {p q : M}
    (hl : absq l) (hw : absq w) (hiso : iso l w p q)
    {B : List (ℚ × ℚ)} (hB_nodup : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    {k : ℕ} (hk : k + (X l p).ncard ≤ B.length + (X w q).ncard) :
    ∃ S : List (ℚ × ℚ), S.Nodup ∧ S.length = k ∧ ∀ v ∈ S, v ∈ Z w := by
  classical
  have hfin_Xl : (X l p).Finite := exc_fin hl hiso.1
  have hfin_Xw : (X w q).Finite := exc_fin hw hiso.2.1
  let B_in : Finset (ℚ × ℚ) := B.toFinset.filter (fun u => evQ p.1 u ≠ 0)
  let B_ex : Finset (ℚ × ℚ) := B.toFinset.filter (fun u => evQ p.1 u = 0)
  have hB_card : B_in.card + B_ex.card = B.length := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : B_in ∪ B_ex = B.toFinset := by
        ext u; simp only [B_in, B_ex, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hu, List.toFinset_card_of_nodup hB_nodup]
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hBex_le : B_ex.card ≤ (X l p).ncard := by
    rw [Set.ncard_eq_toFinset_card (X l p) hfin_Xl]
    apply Finset.card_le_card
    intro u hu
    rw [hfin_Xl.mem_toFinset]
    have hf := Finset.mem_filter.mp hu
    exact ⟨hB_mem u (List.mem_toFinset.mp hf.1), hf.2⟩
  have hlift_ev0 : ∀ (r : L) (u : ℚ × ℚ), ev r (liftQ u) = 0 ↔ evQ r u = 0 := by
    intro r u; rw [← lift_ev, map_eq_zero_iff _ (algebraMap ℚ K).injective]
  have hlift_U : ∀ (r : L) (m : M) (u : ℚ × ℚ), liftQ u ∈ U r m ↔ u ∈ UQ r m := by
    intro r m u; simp only [U, UQ, Set.mem_ofPred_eq, hlift_ev0, ne_eq]
  have hdesc : ∀ u ∈ UQ l p, actQ p u ∈ UQ w q ∧ actQ q (actQ p u) = u := by
    intro u hu
    obtain ⟨hm, he⟩ := hiso.2.2.1 (liftQ u) ((hlift_U l p u).mpr hu)
    exact ⟨(hlift_U w q _).mp (by rwa [lift_act]), lift_inj (by rw [lift_act, lift_act]; exact he)⟩
  have hBin_sub : ∀ u ∈ B_in, u ∈ UQ l p := by
    intro u hu
    have hf := Finset.mem_filter.mp hu
    exact ⟨hB_mem u (List.mem_toFinset.mp hf.1), hf.2⟩
  have hinj : Set.InjOn (actQ p) (B_in : Set (ℚ × ℚ)) := by
    intro u1 hu1 u2 hu2 heq
    have := congrArg (actQ q) heq
    rwa [(hdesc u1 (hBin_sub u1 hu1)).2, (hdesc u2 (hBin_sub u2 hu2)).2] at this
  let W : Finset (ℚ × ℚ) := B_in.image (actQ p) ∪ hfin_Xw.toFinset
  have hdisj_W : Disjoint (B_in.image (actQ p)) hfin_Xw.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_image] at hv1
    rcases hv1 with ⟨u, hu, rfl⟩
    rw [hfin_Xw.mem_toFinset] at hv2
    exact (hdesc u (hBin_sub u hu)).1.2 hv2.2
  have hW_card : k ≤ W.card := by
    rw [Finset.card_union_of_disjoint hdisj_W, Finset.card_image_of_injOn hinj,
      ← Set.ncard_eq_toFinset_card (X w q) hfin_Xw]
    omega
  have hW_sub : ∀ v ∈ W, v ∈ Z w := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨u, hu, rfl⟩
      exact (hdesc u (hBin_sub u hu)).1.1
    · exact (hfin_Xw.mem_toFinset.mp hv2).1
  refine ⟨W.toList.take k, (W.nodup_toList).take, ?_, ?_⟩
  · rw [List.length_take, Finset.length_toList]
    omega
  · intro v hv
    exact hW_sub v (Finset.mem_toList.mp (List.mem_of_mem_take hv))

end Conjectures.CenterManuscripts.MpeCoreV1
