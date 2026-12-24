import Mathlib

noncomputable section

namespace Conjectures.CenterManuscripts.ModelPaddedExistenceCore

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

lemma lift_aeval_int (P : MvPolynomial (Fin 2) ℤ) (u : ℚ × ℚ) :
    algebraMap ℚ K (MvPolynomial.aeval ![u.1, u.2] P) =
      MvPolynomial.eval ![(liftQ u).1, (liftQ u).2] (MvPolynomial.map (Int.castRingHom K) P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  have hring : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = Int.castRingHom K := Subsingleton.elim _ _
  rw [hring]
  congr 1
  funext j
  fin_cases j <;> rfl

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
    iso l w (compMap p2 p1) (compMap q1 q2) := by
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
  exact hiso_c

end Conjectures.CenterManuscripts.ModelPaddedExistenceCore

namespace Conjectures.CenterManuscripts.ModelPaddedExistenceCore

def marked (l : L) := ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u
def clean (l : L) (n : ℕ) :=
  ∃ w p q, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q

theorem reduceMarked
    (localModel : ∀ v, one v → ∀ u ∈ Z v, ¬ bad v u →
      ∀ n : ℕ, 3 ≤ n → ∃ w p q, absq w ∧ (∀ z, ¬ bad w z) ∧
        (poly w).totalDegree = n ∧ iso v w p q) :
    ∀ l, one l → marked l → ∀ n : ℕ, 3 ≤ n → clean l n := by
  rintro l hl ⟨v,p,q,hv,i,u,hu,hs⟩ n hn
  obtain ⟨w,r,s,hw,hreg,hd,j⟩ := localModel v (iso_preserves_one hl hv i) u hu hs n hn
  have k := iso_comp hl.1 hv hw i j
  exact ⟨w,_,_,iso_preserves_one hl hw k,hreg,hd,k⟩

end Conjectures.CenterManuscripts.ModelPaddedExistenceCore
