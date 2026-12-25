import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Loc
import Conjectures.CenterManuscripts.SexticNormObstruction
import Conjectures.CenterManuscripts.SexticCompleteFamily.Defs
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrFinal
import Conjectures.CenterManuscripts.QuinticUniformConductor

/- Taoyu Zhu, Plane quintics over a fixed ring of functions,
https://hexagonmath.org/2612.06963v1 §2 provides the two-branch strategy.
Here the stationary factor has constant 16, and all moving factors
use one common degree and two distinct prescribed tangent multipliers.
The proof imports the normal parameter theorem, norm obstruction,
primitive polynomial descent, the integer DPRM bridge and the
quadratic wire test via the approved declarations above. -/

noncomputable section
namespace SexticDescent
open Polynomial NumberField
open QFE (dd dd_pos)

structure Param extends SCF.Cfg where
  p : ℕ
  hp : p.Prime

lemma Param.sep (P : Param) : IsCoprime 210 P.d := by
  rw [show (210:ℤ)=2*3*5*7 by decide]
  exact (((SCF.d_coprime_two P.hN.one_le).mul_left
    (SCF.d_coprime_3 P.hN P.h5)).mul_left (SCF.d_coprime_5 P.hN P.h5)).mul_left
    P.toCfg.cop_7_d

variable (P : Param)
variable {R : Type} [CommRing R]

def V (u : R) := (u-1)*(u-2)
def first (e : ℕ) (x : R) : R[X] :=
  V X ^ 2 * (X^2 + C ((P.d:R)*e)*X+1) - C (P.a+P.d*x)*X
def second (y : R) : R[X] := V X ^ 3 - C (P.b+P.d*y)*X

def curve (e : ℕ) (x y : R) := (first P e x).resultant (second P y) = 0

def Rel (e : ℕ) (u x y : R) :=
  V u ^ 2 * (u^2 + P.d*e*u+1) = (P.a+P.d*x)*u ∧ V u ^ 3 = (P.b+P.d*y)*u

lemma evals (e : ℕ) (u x y : R) :
    Rel P e u x y ↔ eval u (first P e x) = 0 ∧ eval u (second P y) = 0 := by
  simp only [Rel,first,second,V,eval_sub,eval_mul,eval_add,eval_pow,eval_C,
    eval_X,eval_one,eval_ofNat,sub_eq_zero]

lemma monic [Nontrivial R] (e : ℕ) (x : R) : (first P e x).Monic := by
  unfold first V
  monicity!

lemma circle {E : Type} [Field E] {e : ℕ} {u x y : E} (h : Rel P e u x y) : curve P e x y := by
  obtain ⟨a,b⟩ := (evals P e u x y).mp h
  refine resultant_eq_zero_iff.mpr ⟨Or.inl (monic P e x).ne_zero,fun hd => ?_⟩
  have t := hd.map (evalRingHom u)
  rw [coe_evalRingHom,a,b] at t
  exact not_isCoprime_zero_zero t

lemma f_map {S : Type} [CommRing S] (φ : R →+* S) (e : ℕ) (x : R) :
    (first P e x).map φ = first P e (φ x) := by
  simp only [first,V,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_C,
    Polynomial.map_one,Polynomial.map_ofNat,map_X,Polynomial.map_add]
  simp only [φ.map_add,φ.map_mul,map_natCast,map_intCast]

lemma g_map {S : Type} [CommRing S] (φ : R →+* S) (y : R) :
    (second P y).map φ = second P (φ y) := by
  simp only [second,V,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_C,
    Polynomial.map_one,Polynomial.map_ofNat,map_X]
  simp only [φ.map_add,φ.map_mul,map_intCast]

theorem down {S : Type} [CommRing S] (φ : R →+* S) (inj : Function.Injective φ)
    (e : ℕ) (x y : R) : curve P e (φ x) (φ y) ↔ curve P e x y := by
  unfold curve
  rw [← f_map P φ,← g_map P φ,natDegree_map_eq_of_injective inj,
    natDegree_map_eq_of_injective inj,resultant_map_map,← map_zero φ,inj.eq_iff]


lemma parameter [IsDomain R] [CharZero R] [IsIntegrallyClosed R]
    (hn : ¬IsUnit (P.d:R)) (e : ℕ) (x y : R) (h : curve P e x y) :
    ∃ u : R, u ∣ 8 ∧ (P.d:R) ∣ u-7 ∧ Rel P e u x y := by
  obtain ⟨u,⟨hy,hx,h8,hd⟩,_⟩ := SCF.sexticNormalParameter P.hN P.h5 P.h11 P.h53
    P.ha P.hb hn e x y h
  exact ⟨u,h8,hd,(evals P e u x y).mpr ⟨hx,hy⟩⟩

/- A reciprocal Eisenstein criterion. This form also handles
a nonunit constant term such as 16, using primitivity. -/
lemma reciprocal (p : ℕ) [Fact p.Prime] {f : ℤ[X]}
    (ho : f.IsPrimitive) (hd : 0 < f.natDegree)
    (hu : f.map (Int.castRingHom (ZMod p)) = 1)
    (hp : ¬ (p:ℤ)^2 ∣ f.leadingCoeff) : Irreducible f := by
  let j := Int.castRingHom (ZMod p)
  have step (a : ℤ[X]) (ha : a ∣ f) (hn : ¬ IsUnit a) : (p:ℤ) ∣ a.leadingCoeff := by
    have he : a.natDegree ≠ 0 := by
      intro hz
      rw [eq_C_of_natDegree_eq_zero hz] at ha
      apply hn
      rw [eq_C_of_natDegree_eq_zero hz,isUnit_C]
      exact (isPrimitive_iff_isUnit_of_C_dvd.mp ho) _ ha
    have hm : IsUnit (a.map j) := isUnit_of_dvd_one (hu ▸ Polynomial.map_dvd j ha)
    have hc : (a.map j).coeff a.natDegree = 0 := by
      apply coeff_eq_zero_of_degree_lt
      rw [degree_eq_zero_of_isUnit hm]
      exact_mod_cast Nat.pos_of_ne_zero he
    rw [coeff_map] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  constructor
  · intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  · intro a b hab
    by_contra! h
    apply hp
    rw [hab, leadingCoeff_mul, sq]
    exact mul_dvd_mul (step a (hab ▸ dvd_mul_right _ _) h.1)
      (step b (hab ▸ dvd_mul_left _ _) h.2)

lemma no_factor {a b : ℤ} (h : IsCoprime a b) (hn : ¬IsUnit a) : ¬ a ∣ b :=
  fun hd => hn (h.isUnit_of_dvd' dvd_rfl hd)

lemma special (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : (a : ZMod p) = 1)
    (f : ℤ[X]) (hd : 0 < f.natDegree) (hz : f.eval 0 = 0)
    (hc : IsCoprime a ((p:ℤ) * f.leadingCoeff)) (hl : IsCoprime (p:ℤ) f.leadingCoeff) :
    Prime (C a + C (p:ℤ) * f) ∧ (C a + C (p:ℤ) * f).IsPrimitive := by
  have np : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p:=p.Prime))
  have lt : (C a).natDegree < (C (p:ℤ) * f).natDegree := by
    rw [natDegree_C,natDegree_C_mul np.ne_zero]
    exact hd
  have lc : (C a + C (p:ℤ) * f).leadingCoeff = (p:ℤ)*f.leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree lt),leadingCoeff_mul,leadingCoeff_C]
  have prim : (C a + C (p:ℤ) * f).IsPrimitive := by
    apply QFE.prim_of_coprime
    rw [lc,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,eval_C,hz,mul_zero,add_zero]
    exact hc
  refine ⟨Irreducible.prime (reciprocal p prim ?_ ?_ ?_),prim⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt lt]
    exact (Nat.zero_le _).trans_lt lt
  · simp only [Polynomial.map_add,Polynomial.map_mul,map_C,Int.coe_castRingHom,
      ha,Int.cast_natCast,ZMod.natCast_self,C_1,C_0,zero_mul,add_zero]
  · rw [lc,sq,mul_dvd_mul_iff_left np.ne_zero]
    exact no_factor hl np.not_isUnit



variable (k : ℕ)
def M := P.p ^ dd k
def big := P.p ^ (dd k + 3)
def shift := big P k - 6*M P k

lemma roomy : dd k ≤ M P k :=
  (Nat.lt_two_pow_self (n:=dd k)).le.trans (Nat.pow_le_pow_left P.hp.two_le _)
lemma Mpos : 0 < M P k := (dd_pos _).trans_le (roomy P k)
lemma large : 7*M P k < big P k := by
  rw [big,pow_add,mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide : 7 < 2^3)
    (Nat.pow_le_pow_left P.hp.two_le _)) (Mpos P k)
lemma shiftpos : 0 < shift P k := by unfold shift;have := large P k;omega

def Z : ℤ[X] := C P.d * X
def J (a : ℤ) : ℤ[X] := C a + Z P ^ M P k
def G := J P k 7
def W := J P k 6 * J P k 5

def topTerm := Z P ^ shift P k * W P k ^ 3
def lowTerm (i : Fin k) := Z P ^ (3 ^ i.val) * J P k 8 * W P k
def H := C 16 + C 3 * topTerm P k
def F (i : Fin k) := C 1 + C 2 * (lowTerm P k i + topTerm P k)
def D := G P k * H P k * ∏ i : Fin k, F P k i

lemma Zdeg : (Z P).natDegree = 1 := natDegree_C_mul_X _ P.toCfg.d_pos.ne'
lemma Zlc : (Z P).leadingCoeff = P.d := by rw [Z,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
lemma Z0 : eval 0 (Z P) = 0 := by simp [Z]
lemma Zpow : (Z P ^ M P k).natDegree = M P k := by rw [natDegree_pow,Zdeg,mul_one]

lemma jlt (a : ℤ) : (C a).natDegree < (Z P ^ M P k).natDegree := by
  rw [natDegree_C,Zpow]; exact Mpos P k
lemma Jdeg (a : ℤ) : (J P k a).natDegree = M P k :=
  (natDegree_add_eq_right_of_natDegree_lt (jlt P k a)).trans (Zpow P k)
lemma Jlc (a : ℤ) : (J P k a).leadingCoeff = P.d ^ M P k := by
  rw [J,leadingCoeff_add_of_degree_lt (degree_lt_degree (jlt P k a)),leadingCoeff_pow,Zlc]

lemma Gprime : Prime (G P k) ∧ (G P k).IsPrimitive := by
  have hd := Mpos P k
  have hc : IsCoprime 7 (P.d ^ M P k) :=
    (P.sep.of_isCoprime_of_dvd_left (show (7:ℤ) ∣ 210 by decide)).pow_right
  have eq (n : ℕ) : (G P k).coeff n =
      (if n = 0 then 7 else 0) + (if n = M P k then P.d ^ M P k else 0) := by
    rw [G,J,Z,mul_pow,← map_pow,coeff_add,coeff_C,coeff_C_mul_X_pow]
  have he : (G P k).IsEisensteinAt (Ideal.span {(7:ℤ)}) := by
    refine ⟨?_,?_,?_⟩
    · rw [G,Jlc,Ideal.mem_span_singleton]
      exact no_factor hc (by rw [Int.isUnit_iff];decide)
    · intro n hn
      rw [G,Jdeg] at hn
      rw [Ideal.mem_span_singleton,eq,ite_eq_right hn.ne,add_zero]
      split <;> norm_num
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,eq,ite_eq_left rfl,
        ite_eq_right hd.ne,add_zero]
      decide
  have pr : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have prim : (G P k).IsPrimitive := by
    apply QFE.prim_of_coprime
    rw [eq,ite_eq_left rfl,ite_eq_right hd.ne,add_zero,G,Jlc]
    exact hc
  have pos : 0 < (G P k).natDegree := by rw [G,Jdeg];exact hd
  exact ⟨(he.irreducible ((Ideal.span_singleton_prime (by decide)).mpr pr) prim pos).prime,prim⟩


lemma Jne (a : ℤ) : J P k a ≠ 0 := ne_zero_of_natDegree_gt (by rw [Jdeg];exact Mpos P k)
lemma Wne : W P k ≠ 0 := mul_ne_zero (Jne P k _) (Jne P k _)
lemma Zne : Z P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < _ by rw [Zdeg];decide)


lemma Wdeg : (W P k).natDegree = M P k + M P k := by
  rw [W,natDegree_mul (Jne P k _) (Jne P k _),Jdeg,Jdeg]

lemma topDeg : (topTerm P k).natDegree = big P k := by
  rw [topTerm,natDegree_mul (pow_ne_zero _ (Zne P)) (pow_ne_zero _ (Wne P k)),
    natDegree_pow,natDegree_pow,Zdeg,Wdeg,shift]
  have := large P k
  omega

lemma topLc : (topTerm P k).leadingCoeff = P.d ^ big P k := by
  rw [topTerm,W,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,Zlc,
    leadingCoeff_mul,Jlc,Jlc,← pow_add,← pow_mul,← pow_add]
  congr 1
  unfold shift
  have := large P k
  omega

lemma lowDeg (i : Fin k) : (lowTerm P k i).natDegree < (topTerm P k).natDegree := by
  have h1 : 3 ^ i.val < M P k := lt_of_lt_of_le (by
    unfold dd
    have := Nat.pow_le_pow_right (by decide : 0 < 3) i.isLt.le
    omega) (roomy P k)
  have hn := pow_ne_zero (3^i.val) (Zne P)
  rw [lowTerm,natDegree_mul (mul_ne_zero hn (Jne P k _)) (Wne P k),
    natDegree_mul hn (Jne P k _),natDegree_pow,Zdeg,Jdeg,Wdeg,topDeg]
  have := large P k
  omega

lemma topZero : eval 0 (topTerm P k) = 0 := by
  rw [topTerm,eval_mul,eval_pow,Z0,zero_pow (shiftpos P k).ne',zero_mul]

lemma bigPos : 0 < big P k := lt_trans (by have := Mpos P k;omega) (large P k)

lemma Hprime : Prime (H P k) ∧ (H P k).IsPrimitive := by
  have cp : IsCoprime 16 P.d :=
    (show IsCoprime (2:ℤ) P.d from SCF.d_coprime_two P.hN.one_le).pow_left (m:=4)
  have cq : IsCoprime 3 P.d := SCF.d_coprime_3 P.hN P.h5
  apply special 3 16 (by decide) _ (by rw [topDeg];exact bigPos _ _) (topZero P k)
  · rw [topLc]
    exact (show IsCoprime (16:ℤ) 3 by rw [Int.isCoprime_iff_gcd_eq_one];decide).mul_right
      cp.pow_right
  · rw [topLc];exact cq.pow_right

lemma Fprime (i : Fin k) : Prime (F P k i) ∧ (F P k i).IsPrimitive := by
  apply special 2 1 (by decide)
  · rw [natDegree_add_eq_right_of_natDegree_lt (lowDeg P k i),topDeg];exact bigPos _ _
  · rw [eval_add,topZero,lowTerm,eval_mul,eval_mul,eval_pow,Z0,zero_pow (by positivity),
      zero_mul,zero_mul,add_zero]
  · exact isCoprime_one_left
  · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (lowDeg P k i)),topLc]
    exact (SCF.d_coprime_two P.hN.one_le).pow_right

lemma Hdeg : (H P k).natDegree = big P k := by
  have he : (C 3 * topTerm P k).natDegree = big P k := by
    rw [natDegree_C_mul (by decide),topDeg]
  rw [H,natDegree_add_eq_right_of_natDegree_lt,he]
  rw [natDegree_C,he];exact bigPos _ _

lemma Fdeg (i : Fin k) : (F P k i).natDegree = big P k := by
  have he : (C 2 * (lowTerm P k i + topTerm P k)).natDegree = big P k := by
    rw [natDegree_C_mul (by decide),natDegree_add_eq_right_of_natDegree_lt (lowDeg P k i),topDeg]
  rw [F,natDegree_add_eq_right_of_natDegree_lt,he]
  rw [natDegree_C,he];exact bigPos _ _

lemma primitive : (D P k).IsPrimitive := by
  apply ((Gprime P k).2.mul (Hprime P k).2).mul
  exact Finset.prod_induction _ _ (fun a b ha hb => ha.mul hb) isPrimitive_one
    fun i _ => (Fprime P k i).2


/- Adapt the tower-law argument of COF.odd_descent to arbitrary
coprime degrees. Any irreducible factor has the full degree. -/
open Module
variable (K : Type) [Field K] [NumberField K]

lemma does_not_split (f : ℚ[X]) (hi : Irreducible f) (hd : 0 < f.natDegree)
    (hc : f.natDegree.Coprime (finrank ℚ K)) :
    Irreducible (f.map (algebraMap ℚ K)) := by
  let g := f.map (algebraMap ℚ K)
  have eq : g.natDegree = f.natDegree := natDegree_map _
  have hn := ne_zero_of_natDegree_gt (hd.trans_eq eq.symm)
  have nu : ¬ IsUnit g := fun h => hd.ne' (eq.symm.trans (natDegree_eq_zero_of_isUnit h))
  obtain ⟨q,hq,d⟩ := WfDvdMonoid.exists_irreducible_factor nu hn
  let _ : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hq.ne_zero).finite
  let _ : FiniteDimensional ℚ L := Module.Finite.trans K L
  let a : L := AdjoinRoot.root q
  have h : aeval a f = 0 := by
    rw [← aeval_map_algebraMap K,AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr d
  have hin : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hv := minpoly.degree_dvd hin
  have dn : finrank K L = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  rw [← minpoly.eq_of_irreducible hi h,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
      ← finrank_mul_finrank ℚ K L,dn] at hv
  have hle := Nat.le_of_dvd (show 0 < q.natDegree from dn ▸ finrank_pos)
    (hc.dvd_of_dvd_mul_left hv)
  exact (associated_of_dvd_of_natDegree_le d hn (eq.trans_le hle)).irreducible_iff.mp hq

lemma stays (hK : ¬P.p ∣ finrank ℚ K) (f : ℤ[X]) (hf : Prime f ∧ f.IsPrimitive)
    (n : ℕ) (hd : f.natDegree = P.p ^ n) : Prime (f.map (Int.castRingHom K)) := by
  have q := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.2).mp hf.1.irreducible
  have deg : (f.map (Int.castRingHom ℚ)).natDegree = P.p ^ n := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),hd]
  have ih := does_not_split K _ q (by rw [deg];exact pow_pos P.hp.pos _)
    (by rw [deg];exact Nat.Coprime.pow_left _ (P.hp.coprime_iff_not_dvd.mpr hK))
  rw [Polynomial.map_map] at ih
  have eq : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by ext; simp
  rw [eq] at ih
  exact ih.prime


open COF (toKX toRF toRF_injective toKX_injective toKX_intPoly)

def baseO : ℤ[X] →+* (𝓞 K)[X] := Polynomial.mapRingHom (Int.castRingHom _)
def F₀ := baseO K (D P k)
abbrev B := Localization.Away (F₀ P k K)
abbrev ι : (𝓞 K)[X] →+* B P k K := algebraMap (𝓞 K)[X] _
def j : ℤ[X] →+* B P k K := (ι P k K).comp (baseO K)
def κ : 𝓞 K →+* B P k K := (ι P k K).comp C
def T : B P k K := j P k K X

lemma dne : F₀ P k K ≠ 0 := by
  have hin : Function.Injective (baseO K) := Polynomial.map_injective _ (RingHom.injective_int _)
  exact fun h => (primitive P k).ne_zero (hin (h.trans (map_zero _).symm))

lemma ιin : Function.Injective (ι P k K) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (dne P k K))

lemma kin : Function.Injective (κ P k K) := (ιin P k K).comp C_injective

local instance dom : IsDomain (B P k K) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (dne P k K))
local instance cz : CharZero (B P k K) := charZero_of_injective_ringHom (ιin P k K)
local instance ic : IsIntegrallyClosed (B P k K) :=
  isIntegrallyClosed_of_isLocalization (R := (𝓞 K)[X]) (S := B P k K)
    (Submonoid.powers (F₀ P k K)) (powers_le_nonZeroDivisors_of_noZeroDivisors (dne P k K))

lemma iunit : IsUnit (toRF K (F₀ P k K)) := isUnit_iff_ne_zero.mpr
  (fun h => dne P k K (toRF_injective K (h.trans (map_zero _).symm)))

def io : B P k K →+* RatFunc K := IsLocalization.Away.lift (F₀ P k K) (iunit P k K)
lemma ioι (p : (𝓞 K)[X]) : io P k K (ι P k K p) = toRF K p :=
  IsLocalization.Away.lift_eq _ _ _

lemma κio (c : 𝓞 K) : io P k K (κ P k K c) = algebraMap K (RatFunc K) c := by
  rw [κ,RingHom.comp_apply,ioι,toRF,RingHom.comp_apply,toKX,coe_mapRingHom,map_C,
    RatFunc.algebraMap_C]
  rfl

omit [NumberField K] in
lemma oX : baseO K X = X := map_X _
lemma ioT : io P k K (T P k K) = RatFunc.X := by
  rw [T,j,RingHom.comp_apply,oX,ioι,toRF,RingHom.comp_apply,toKX,coe_mapRingHom,
    map_X,RatFunc.algebraMap_X]

lemma ioin : Function.Injective (io P k K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (F₀ P k K) x
  have h := congrArg (io P k K) ha
  rw [map_mul,hx,zero_mul,ioι] at h
  rw [← toRF_injective K ((map_zero _).trans h),map_zero] at ha
  exact (IsUnit.mul_left_eq_zero ((IsLocalization.Away.algebraMap_isUnit _).pow _)).mp ha


lemma ioJ (p : ℤ[X]) : io P k K (j P k K p) = aeval (RatFunc.X : RatFunc K) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    have t : io P k K (j P k K X) = RatFunc.X := ioT P k K
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,t,map_mul,map_pow,aeval_X]
    simp

lemma const_integral (x : B P k K) (a : K) (hx : io P k K x = algebraMap K (RatFunc K) a) :
    IsIntegral ℤ a := by
  obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj (F₀ P k K) x
  rw [← map_pow] at hr
  have h := congrArg (io P k K) hr
  rw [map_mul,hx,ioι,ioι,toRF,RingHom.comp_apply,RingHom.comp_apply,
    IsScalarTower.algebraMap_apply K K[X] (RatFunc K),Polynomial.algebraMap_eq,← map_mul] at h
  apply COF.integral_of_scaled K a r _ (COF.pow_primitive _ (primitive P k) n)
  rw [← IsFractionRing.injective K[X] (RatFunc K) h,F₀,← map_pow]
  rw [← COF.toKX_intPoly K (D P k ^ n)]
  rfl

lemma κ_dvd (a b : 𝓞 K) (ha : a ≠ 0) (hd : κ P k K a ∣ κ P k K b) : a ∣ b := by
  obtain ⟨x,hx⟩ := hd
  have h := congrArg (io P k K) hx
  rw [map_mul,κio,κio] at h
  have nz : (a:K) ≠ 0 := by exact_mod_cast ha
  have eq : io P k K x = algebraMap K (RatFunc K) ((b:K)/a) := by
    rw [map_div₀,eq_div_iff (fun hc => nz ((algebraMap K (RatFunc K)).injective
      (hc.trans (map_zero _).symm))),mul_comm,h]
  let q : 𝓞 K := ⟨_,const_integral P k K x _ eq⟩
  refine ⟨q,?_⟩
  apply Subtype.ext
  change (b:K) = (a:K)*((b:K)/a)
  rw [mul_div_cancel₀ _ nz]


lemma int_down {a b : ℤ} (h : (a:𝓞 K) ∣ (b:𝓞 K)) : a ∣ b := by
  have hv := map_dvd (Algebra.norm ℤ) (show algebraMap ℤ (𝓞 K) a ∣ algebraMap ℤ (𝓞 K) b by
    simpa using h)
  rw [Algebra.norm_algebraMap,
    Algebra.norm_algebraMap,RingOfIntegers.rank,Int.pow_dvd_pow_iff (finrank_pos.ne')] at hv
  exact hv

lemma notO : ¬ IsUnit (P.d:𝓞 K) := by
  intro h
  have hd : P.d ∣ (1:ℤ) := int_down K (by rw [Int.cast_one];exact h.dvd)
  exact absurd (P.toCfg.dvd17_d.trans hd) (by decide)

lemma notB : ¬ IsUnit (P.d:B P k K) := by
  intro h
  apply notO P K
  apply isUnit_of_dvd_one
  exact κ_dvd P k K _ _ (by exact_mod_cast P.toCfg.d_pos.ne')
    (by rw [map_intCast];exact h.dvd)

def modulus := 17*(2^P.N-1 : ℕ)
lemma modulus_eq : (modulus P:ℤ) = P.d := by
  unfold modulus SCF.Cfg.d
  rw [Nat.cast_mul,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
  push_cast
  rfl

def sizeOK := Odd (finrank ℚ K) ∨ 7 ^ (finrank ℚ K) < 2 ^ (P.N-1)

/- Norms respect scalar congruences, by the determinant identity,
as in COF's norm test for the cusp. -/
lemma norm_mod (m : ℕ) (x y : 𝓞 K) (h : (m:𝓞 K) ∣ x-y) :
    (Algebra.norm ℤ x : ℤ) ≡ (Algebra.norm ℤ y : ℤ) [ZMOD m] := by
  classical
  obtain ⟨w,hw⟩ := h
  rw [Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff_dvd_sub]
  let b := RingOfIntegers.basis K
  rw [Algebra.norm_eq_matrix_det b,Algebra.norm_eq_matrix_det b,
    ← eq_intCast (Int.castRingHom (ZMod m)),← eq_intCast (Int.castRingHom (ZMod m)),
    RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  have q : x = y + algebraMap ℤ (𝓞 K) m * w := by simp [← hw]
  rw [q,map_add,map_mul,AlgHom.commutes]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply]
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply]
  simp only [smul_eq_mul,map_add,map_mul,eq_intCast,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,add_zero]


lemma norm_num' (a : ℕ) : Algebra.norm ℤ (a:𝓞 K) = (a:ℤ)^finrank ℚ K := by
  rw [Algebra.norm_natCast,RingOfIntegers.rank]

lemma forbidden (hs : sizeOK P K) (c : 𝓞 K) (m : ℕ)
    (h : c ∣ (2:𝓞 K)^m) (he : (P.d:𝓞 K) ∣ c-7) : False := by
  have h2 := map_dvd (Algebra.norm ℤ) h
  rw [map_pow,show (2:𝓞 K)=↑(2:ℕ) from rfl,norm_num',Nat.cast_ofNat,← pow_mul] at h2
  have h3 := Int.natAbs_dvd_natAbs.mpr h2
  rw [Int.natAbs_pow] at h3
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h3
  have hc := norm_mod K (modulus P) c 7 (by
    rw [← Int.cast_natCast,modulus_eq];exact he)
  rw [show (7:𝓞 K)=↑(7:ℕ) from rfl,norm_num',← Nat.cast_pow] at hc
  obtain ⟨a,b⟩ := Conjectures.CenterManuscripts.SexticNormObstruction P.N (finrank ℚ K)
    P.hN P.h5 finrank_pos hs i
  rcases Int.natAbs_eq_iff.mp hi with e|e
  · rw [e] at hc
    exact a (Int.natCast_modEq_iff.mp hc.symm)
  · rw [e] at hc
    apply b
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_add,Nat.cast_zero]
    simpa only [modulus,neg_add_cancel] using hc.symm.add_right (↑(2^i:ℕ))

def inc : 𝓞 K →+* RatFunc K := (algebraMap K (RatFunc K)).comp (algebraMap (𝓞 K) K)

lemma no_constant (hs : sizeOK P K) (e : ℕ) (x y : 𝓞 K) :
    ¬curve P e (inc K x) (inc K y) := by
  rw [down P (inc K) ((algebraMap K (RatFunc K)).injective.comp
    (IsFractionRing.injective (𝓞 K) K))]
  intro h
  obtain ⟨u,hu,hd,_⟩ := parameter P (notO P K) e x y h
  exact forbidden P K hs u 3 (by norm_num;exact hu) hd

section
omit [NumberField K]

def piece {p : ℤ[X]} (h : p ∣ D P k) : (B P k K)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S:=B P k K) (F₀ P k K) (map_dvd (baseO K) h)).unit
def g := piece P k K (p:=G P k) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
def h := piece P k K (p:=H P k) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
def f (i : Fin k) := piece P k K (p:=F P k i)
  (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (F P k) (Finset.mem_univ i)) _)

lemma gj : (g P k K:B P k K) = j P k K (G P k) := rfl
lemma hj : (h P k K:B P k K) = j P k K (H P k) := rfl
lemma fj (i : Fin k) : (f P k K i:B P k K) = j P k K (F P k i) := rfl
lemma jC (z : ℤ) : j P k K (C z) = z := by simp

lemma peel {M : Type} [CommMonoidWithZero M] [IsCancelMulZero M]
    {a b p : M} (hp : Prime p) {n : ℕ} (ha : a ∣ p^n * b) :
    ∃ k : ℕ, ∃ c : M, c ∣ b ∧ a = p^k * c := by
  induction n generalizing a with
  | zero => exact ⟨0,a,by simpa using ha,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ha
    rw [pow_succ',mul_assoc] at hw
    rcases hp.dvd_mul.mp (show p ∣ a*w by rw [← hw]; exact dvd_mul_right _ _) with hd|hd
    · obtain ⟨a',rfl⟩ := hd
      rw [mul_assoc p a'] at hw
      obtain ⟨k,c,hc,hk⟩ := ih (show a' ∣ p^n*b from ⟨w,mul_left_cancel₀ hp.ne_zero hw⟩)
      exact ⟨k+1,c,hc,by rw [hk,pow_succ',mul_assoc]⟩
    · obtain ⟨w',rfl⟩ := hd
      rw [mul_left_comm a p] at hw
      exact ih ⟨w',mul_left_cancel₀ hp.ne_zero hw⟩

lemma peel_prod {M ι : Type} [CommMonoidWithZero M] [IsCancelMulZero M]
    [DecidableEq ι] (p : ι → M) (hp : ∀ i, Prime (p i))
    (s : Finset ι) (N : ℕ) {a b : M} (ha : a ∣ (∏ i ∈ s, p i^N) * b) :
    ∃ r : ι → ℕ, ∃ c : M, c ∣ b ∧ a = (∏ i ∈ s, p i ^ r i) * c := by
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨0,a,by simpa using ha,by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc] at ha
    obtain ⟨l,d,hd,rfl⟩ := peel (hp i) ha
    obtain ⟨r,c,hc,rfl⟩ := ih hd
    refine ⟨Function.update r i l,c,hc,?_⟩
    rw [Finset.prod_insert hi,Function.update_self,mul_assoc]
    have ht : ∏ m ∈ s, p m ^ Function.update r i l m = ∏ m ∈ s, p m ^ r m := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
    rw [ht]

def chart (r l : ℤ) (n : Fin k → ℤ) : (B P k K)ˣ :=
  g P k K ^ r * h P k K ^ l * ∏ i, f P k K i ^ n i

lemma chart_add (r l : ℤ) (n : Fin k → ℤ) (r' l' : ℤ) (n' : Fin k → ℤ) :
    chart P k K (r+r') (l+l') (n+n') = chart P k K r l n * chart P k K r' l' n' := by
  simp only [chart,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]
  ac_rfl

lemma chart_clear (n : ℕ) :
    (chart P k K n n (fun _ => n) : B P k K) = j P k K (D P k) ^ n := by
  simp only [chart,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_prod,
    gj,hj,fj,D,map_mul,map_prod,mul_pow,Finset.prod_pow]


end

lemma const_factor (a : (𝓞 K)[X]) (p : ℤ[X]) (hp : p.IsPrimitive)
    (c : K) (he : toKX K a = C c * p.map (Int.castRingHom K)) :
    ∃ w : 𝓞 K, a = C w * baseO K p := by
  let w : 𝓞 K := ⟨c,COF.integral_of_scaled K c a p hp he⟩
  refine ⟨w,toKX_injective K ?_⟩
  rw [he,map_mul]
  have ht : toKX K (baseO K p) = _ := toKX_intPoly K p
  rw [ht,toKX,coe_mapRingHom,map_C]
  rfl

lemma polynomial_factor (hK : ¬P.p ∣ finrank ℚ K)
    (a b : (𝓞 K)[X]) (N : ℕ) (hab : a*b = 8 * F₀ P k K ^ N) :
    ∃ (w : 𝓞 K) (r l : ℕ) (n : Fin k → ℕ),
      a = C w * baseO K (G P k ^ r * H P k ^ l * ∏ i, F P k i ^ n i) := by
  let u := Polynomial.mapRingHom (Int.castRingHom K)
  have hd : toKX K a ∣ u (G P k) ^ N * (u (H P k) ^ N *
      ((∏ i, u (F P k i)^N) * C 8)) := by
    refine ⟨toKX K b,?_⟩
    rw [← map_mul,hab,map_mul,map_ofNat,map_pow]
    have ht : toKX K (F₀ P k K) = u (D P k) := toKX_intPoly K _
    rw [ht,D,map_mul,map_mul,map_prod,map_ofNat]
    simp only [mul_pow,Finset.prod_pow]
    ring
  have gp : Prime (u (G P k)) := stays P K hK _ (Gprime P k) _ (Jdeg P k 7)
  have hp : Prime (u (H P k)) := stays P K hK _ (Hprime P k) _ (Hdeg P k)
  have fp (i : Fin k) : Prime (u (F P k i)) := stays P K hK _ (Fprime P k i) _ (Fdeg P k i)
  obtain ⟨r,d,da,er⟩ := peel gp hd
  obtain ⟨l,e,ea,el⟩ := peel hp da
  obtain ⟨n,v,hv,en⟩ := peel_prod _ fp Finset.univ N ea
  have ev : v.natDegree = 0 := Nat.eq_zero_of_le_zero
    (by simpa only [natDegree_C] using natDegree_le_of_dvd hv (C_ne_zero.mpr (by norm_num)))
  let p := G P k ^ r * H P k ^ l * ∏ i, F P k i ^ n i
  have prim : p.IsPrimitive := by
    apply ((COF.pow_primitive _ (Gprime P k).2 r).mul (COF.pow_primitive _ (Hprime P k).2 l)).mul
    exact Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) isPrimitive_one
      fun i _ => COF.pow_primitive _ (Fprime P k i).2 _
  have ce : toKX K a = C (v.coeff 0) * u p := by
    rw [er,el,en,eq_C_of_natDegree_eq_zero ev]
    simp only [p,map_mul,map_prod,map_pow,coeff_C,ite_true]
    ring
  obtain ⟨w,hw⟩ := const_factor K a p prim _ ce
  exact ⟨w,r,l,n,hw⟩


theorem factor (hK : ¬P.p ∣ finrank ℚ K) {u : B P k K} (hu : u ∣ 8) :
    ∃ c : 𝓞 K, c ∣ 8 ∧ ∃ (r l : ℤ) (n : Fin k → ℤ),
      u = κ P k K c * (chart P k K r l n : B P k K) := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨i,a,ha⟩ := IsLocalization.Away.surj (F₀ P k K) u
  obtain ⟨q,b,hb⟩ := IsLocalization.Away.surj (F₀ P k K) v
  change u * j P k K (D P k) ^ i = ι P k K a at ha
  change v * j P k K (D P k) ^ q = ι P k K b at hb
  have hab : a*b = 8 * F₀ P k K ^ (i+q) := by
    apply ιin P k K
    rw [map_mul,← ha,← hb,map_mul,map_pow,map_ofNat,pow_add,hv]
    change _ = u*v * (j P k K (D P k)^i * j P k K (D P k)^q)
    ring
  obtain ⟨w,r,l,n,hw⟩ := polynomial_factor P k K hK a b (i+q) hab
  let t := chart P k K (r-(i:ℤ)) (l-(i:ℤ)) ((fun j => (n j:ℤ))-(fun _ : Fin k => (i:ℤ)))
  have ht : u = κ P k K w * (t:B P k K) := by
    have hu : IsUnit (j P k K (D P k)) := IsLocalization.Away.algebraMap_isUnit (F₀ P k K)
    apply (hu.pow i).mul_left_inj.mp
    rw [ha,← chart_clear,mul_assoc,← Units.val_mul]
    unfold t
    rw [← chart_add,sub_add_cancel,sub_add_cancel,sub_add_cancel,hw,map_mul]
    change _ * j P k K _ = _
    simp only [map_mul,map_prod,map_pow,chart,zpow_natCast,Units.val_mul,
      Units.val_pow_eq_pow_val,Units.coe_prod,gj,fj,hj]
    rfl
  refine ⟨w,?_,_,_,_,ht⟩
  have hd : κ P k K w ∣ 8 := ⟨(t:B P k K)*v,by rw [hv,ht,mul_assoc]⟩
  have hn : w ≠ 0 := by rintro rfl;norm_num at hd
  exact κ_dvd P k K _ _ hn (by rw [map_ofNat];exact hd)

lemma Rel.map {S : Type} [CommRing S] {e : ℕ} {u x y : R}
    (φ : R →+* S) (h : Rel P e u x y) : Rel P e (φ u) (φ x) (φ y) := by
  obtain ⟨a,b⟩ := h
  constructor
  · simpa only [V,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat,map_intCast,
      map_natCast] using congrArg φ a
  · simpa only [V,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat,map_intCast]
      using congrArg φ b

lemma unit_power {S : Type} [CommRing S] (ψ : R →+* S) (x : Rˣ)
    (h : ψ x = 1) (n : ℤ) : ψ ↑(x^n) = 1 := by
  have hx : Units.map ψ.toMonoidHom x = 1 := Units.ext h
  change ((Units.map ψ.toMonoidHom (x^n) : Sˣ) : S) = 1
  rw [map_zpow,hx,one_zpow,Units.val_one]


lemma power_mod {S : Type} [CommRing S] (ψ : R →+* S) (hd : (P.d:S) = 0)
    (w : Rˣ) (hw : ψ w = 16) (l : ℤ) : ∃ n : ℕ, ψ ↑(w^l) = 2^n := by
  have pos : 0 < modulus P := by exact_mod_cast
    (show (0:ℤ) < modulus P by rw [modulus_eq];exact P.toCfg.d_pos)
  let q := (modulus P).totient
  have hq : 0 < q := Nat.totient_pos.mpr pos
  have cop : Nat.Coprime 16 (modulus P) := by
    have h : IsCoprime (16:ℤ) P.d := (SCF.d_coprime_two P.hN.one_le).pow_left (m:=4)
    rw [Int.isCoprime_iff_nat_coprime,← modulus_eq,Int.natAbs_natCast] at h
    exact h
  have h16 : (16:S)^q = 1 := by
    have hz := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient cop))
    rw [modulus_eq] at hz
    obtain ⟨x,hx⟩ := hz
    have he := congrArg (Int.castRingHom S) hx
    simp only [eq_intCast,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hd,zero_mul,sub_eq_zero] at he
    exact he.symm
  let v := Units.map ψ.toMonoidHom w
  have hv : v^(q:ℤ) = 1 := by
    rw [zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change ψ w ^ q = _
    rw [hw,h16]
  let n := (l % (q:ℤ)).toNat
  have en : l = (n:ℤ) + q*(l/q) := by
    rw [show (n:ℤ)= l % (q:ℤ) from Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨4*n,?_⟩
  change ((Units.map ψ.toMonoidHom (w^l) : Sˣ) : S) = _
  rw [map_zpow]
  change ((v^l : Sˣ) : S) = _
  rw [en,zpow_add,zpow_mul,hv,one_zpow,mul_one,zpow_natCast,
    Units.val_pow_eq_pow_val,pow_mul]
  change ψ w ^ n = _
  rw [hw];norm_num

section
omit [NumberField K]
def core (n : Fin k → ℤ) : (B P k K)ˣ := chart P k K 1 0 n

abbrev I := Ideal.span ({(P.d:B P k K)} : Set (B P k K))
abbrev red := Ideal.Quotient.mk (I P k K)
lemma mod_zero (v : B P k K) : (P.d:B P k K) ∣ v ↔ red P k K v = 0 :=
  Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
lemma rd : (P.d:B P k K ⧸ I P k K) = 0 := by rw [← map_intCast (red P k K),← mod_zero]
lemma rz : red P k K (j P k K (Z P)) = 0 := by rw [Z,map_mul,jC,map_mul,map_intCast,rd,zero_mul]
lemma rt : red P k K (j P k K (topTerm P k)) = 0 := by
  rw [topTerm,map_mul,map_pow,map_mul,map_pow,rz,zero_pow (shiftpos P k).ne',zero_mul]
lemma rg : red P k K (g P k K) = 7 := by
  rw [gj,G,J,map_add,map_pow,jC,map_add,map_pow,rz,zero_pow (Mpos P k).ne',map_intCast,
    Int.cast_ofNat,add_zero]
lemma rh : red P k K (h P k K) = 16 := by
  rw [hj,H,map_add,map_mul,jC,map_add,map_mul,rt,map_intCast,Int.cast_ofNat,mul_zero,add_zero]
lemma rf (i : Fin k) (n : ℤ) : red P k K ↑((f P k K i)^n) = 1 := by
  apply unit_power
  rw [fj,F,map_add,jC,map_mul,map_add,map_add,map_mul,map_add,rt,
    lowTerm,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,rz,zero_pow (by positivity)]
  simp

lemma core_mod (n : Fin k → ℤ) : red P k K (core P k K n) = 7 := by
  simp only [core,chart,zpow_zero,zpow_one,mul_one,Units.val_mul,Units.coe_prod,
    map_mul,map_prod,rg,rf,Finset.prod_const_one]
end

lemma pull_mod (c : 𝓞 K) (h : red P k K (κ P k K c) = 7) :
    (P.d:𝓞 K) ∣ c-7 := by
  apply κ_dvd P k K _ _ (by exact_mod_cast P.toCfg.d_pos.ne')
  rw [map_intCast,map_sub,map_ofNat,mod_zero,map_sub,map_ofNat,h,sub_self]

lemma slope (hs : sizeOK P K) (c : 𝓞 K) (hc : c ∣ 8) (r l : ℤ) (n : Fin k → ℤ)
    (he : (P.d:B P k K) ∣ κ P k K c * (chart P k K r l n:B P k K) - 7) : r ≠ 0 := by
  rintro rfl
  obtain ⟨m,hm⟩ := power_mod P (red P k K) (rd P k K) (h P k K) (rh P k K) l
  simp only [mod_zero,map_sub,map_mul,map_ofNat,sub_eq_zero,chart,zpow_zero,one_mul,
    Units.val_mul,Units.coe_prod,map_prod,rf,Finset.prod_const_one,mul_one,hm] at he
  apply forbidden P K hs (c*2^m) (3+m)
  · rw [pow_add]
    exact mul_dvd_mul (by norm_num;exact hc) dvd_rfl
  apply pull_mod P k K
  rw [map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat]
  exact he

lemma no_reverse (n : Fin k → ℤ)
    (h : (P.d:B P k K) ∣ κ P k K 2 * (chart P k K (-1) 0 n:B P k K) - 7) : False := by
  simp only [mod_zero,map_sub,map_mul,map_ofNat,sub_eq_zero,chart,zpow_zero,zpow_neg_one,
    Units.val_mul,Units.coe_prod,map_prod,rf,Finset.prod_const_one,mul_one] at h
  have he := congrArg (fun v => v * red P k K (g P k K)) h
  change 2 * red P k K ↑((g P k K)⁻¹) * red P k K (g P k K) = 7 * red P k K (g P k K) at he
  rw [mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one,rg] at he
  have hd : (P.d:𝓞 K) ∣ ((2-7*7:ℤ):𝓞 K) := by
    apply κ_dvd P k K _ _ (by exact_mod_cast P.toCfg.d_pos.ne')
    rw [map_intCast,map_intCast,mod_zero,map_intCast]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat,he,sub_self]
  exact absurd (P.toCfg.dvd17_d.trans (int_down K hd)) (by decide)

lemma solve_coord (d a : R) (u : Rˣ) (X : R)
    (h : d ∣ X - a*u) : ∃ x : R, X = (a + d*x)*u := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w*↑u⁻¹,?_⟩
  rw [add_mul,mul_assoc,mul_assoc,Units.inv_mul,mul_one,← hw]
  ring

omit [NumberField K] in
theorem exists_point (e : ℕ) (n : Fin k → ℤ) :
    ∃ x y : B P k K, Rel P e (core P k K n:B P k K) x y := by
  let u := core P k K n
  let I := Ideal.span ({(P.d:B P k K)} : Set (B P k K))
  let ψ := Ideal.Quotient.mk I
  have zero (v : B P k K) : (P.d:B P k K) ∣ v ↔ ψ v = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have h0 : (P.d:B P k K ⧸ I) = 0 := by rw [← map_intCast ψ,← zero]
  have ck (v : ℤ) (hv : P.d ∣ v) : (v:B P k K ⧸ I) = 0 := by
    obtain ⟨w,rfl⟩ := hv
    rw [Int.cast_mul,h0,zero_mul]
  have hx := ck _ P.ha
  have hy := ck _ P.hb
  push_cast at hx hy
  have hu : ψ (u:B P k K) = 7 := core_mod P k K n
  obtain ⟨x,hx'⟩ := solve_coord (P.d:B P k K) P.a u (V (u:B P k K)^2 *
    ((u:B P k K)^2 + P.d*e*(u:B P k K)+1)) (by
      rw [zero]
      simp only [V,map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,map_intCast,
        h0,hu,zero_mul,add_zero]
      linear_combination -hx)
  obtain ⟨y,hy'⟩ := solve_coord (P.d:B P k K) P.b u (V (u:B P k K)^3) (by
    rw [zero]
    simp only [V,map_sub,map_mul,map_one,map_ofNat,map_pow,map_intCast,hu]
    linear_combination -hy)
  exact ⟨x,y,hx',hy'⟩

section
omit [NumberField K]


/- Third order jets at the two branches. X on this side denotes
the scaled coordinate dT. The residue of the ring will be diagonal,
with no first order part. -/

def γ (t : Bool) : K := if t then 2 else 1
def L (t : Bool) : K[X] := C (7 - γ K t) + X ^ M P k

lemma Ldeg (t : Bool) : (L P k K t).natDegree = M P k := by
  rw [L,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_C,natDegree_X_pow]
  exact Mpos P k

lemma Lne (t : Bool) : L P k K t ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [Ldeg];exact Mpos P k)

abbrev E (t : Bool) := K[X] ⧸ Ideal.span {L P k K t ^ 3}
abbrev π (t : Bool) : K[X] →+* E P k K t := Ideal.Quotient.mk _
def σ (t : Bool) : K →+* E P k K t := (π P k K t).comp C
def ε (t : Bool) := π P k K t (L P k K t)
def z (t : Bool) := π P k K t X

variable (t : Bool)
lemma πC (a : K) : π P k K t (C a) = σ P k K t a := rfl
lemma πzero (a : K[X]) : π P k K t a = 0 ↔ L P k K t ^ 3 ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
lemma cube : ε P k K t ^ 3 = 0 := by rw [ε,← map_pow,πzero]

lemma digit {p : K[X]} (hp : p.natDegree < M P k)
    (h : ε P k K t ^ 2 * π P k K t p = 0) : p = 0 := by
  rw [ε,← map_pow,← map_mul,πzero,pow_succ] at h
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero 2 (Lne P k K t))).mp h
  by_contra ne
  have := natDegree_le_of_dvd hd ne
  rw [Ldeg] at this
  omega

lemma scalar {a : K} (h : ε P k K t ^ 2 * σ P k K t a = 0) : a = 0 :=
  C_injective ((digit P k K t (p:=C a) (by rw [natDegree_C];exact Mpos P k) h).trans C_0.symm)

def Tail (c : K) (p : K[X]) : E P k K t := σ P k K t c + ε P k K t ^ 2 * π P k K t p

lemma tail_unique {c d : K} {p q : K[X]} (hp : p.natDegree < M P k)
    (hq : q.natDegree < M P k) (h : Tail P k K t c p = Tail P k K t d q) : c = d ∧ p = q := by
  unfold Tail at h
  have hcd : c = d := by
    apply sub_eq_zero.mp
    apply scalar P k K t
    rw [map_sub]
    linear_combination (ε P k K t)^2*h - ε P k K t * (π P k K t p - π P k K t q) * cube P k K t
  rw [hcd,add_right_inj] at h
  refine ⟨hcd,sub_eq_zero.mp (digit P k K t (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq)) ?_)⟩
  rw [map_sub,mul_sub,h,sub_self]

def Head (x : E P k K t) (a : K) (p : K[X]) : Prop :=
  ∃ r, x = σ P k K t a + ε P k K t * π P k K t p + ε P k K t ^ 2 * r

variable {P k K t} {x y : E P k K t} {a b : K} {p q : K[X]}

lemma Head.zero (hp : p.natDegree < M P k) (h : Head P k K t 0 a p) : a = 0 ∧ p = 0 := by
  obtain ⟨r,hr⟩ := h
  have ha : a = 0 := by
    apply scalar P k K t
    linear_combination -(ε P k K t)^2 * hr - (π P k K t p + ε P k K t * r) * cube P k K t
  rw [ha,map_zero] at hr
  refine ⟨ha,digit P k K t hp ?_⟩
  linear_combination -ε P k K t * hr - r * cube P k K t

lemma Head.add (hx : Head P k K t x a p) (hy : Head P k K t y b q) :
    Head P k K t (x+y) (a+b) (p+q) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨v+w,by rw [map_add,map_add];ring⟩

lemma Head.sub (hx : Head P k K t x a p) (hy : Head P k K t y b q) :
    Head P k K t (x-y) (a-b) (p-q) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨v-w,by rw [map_sub,map_sub];ring⟩

lemma Head.mul (hx : Head P k K t x a p) (hy : Head P k K t y b q) :
    Head P k K t (x*y) (a*b) (C a*q + C b*p) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  refine ⟨σ P k K t a * w + σ P k K t b * v + π P k K t p * π P k K t q,?_⟩
  simp only [map_add,map_mul,πC]
  linear_combination (π P k K t p * w + π P k K t q * v + ε P k K t * v * w) * cube P k K t


lemma Head.unit (h : Head P k K t x a p) (ha : a ≠ 0) : IsUnit x := by
  obtain ⟨r,rfl⟩ := h
  let v := σ P k K t a⁻¹ * (π P k K t p + ε P k K t * r)
  have ne : IsNilpotent (ε P k K t * v) := ⟨3,by rw [mul_pow,cube,zero_mul]⟩
  have he : σ P k K t a * σ P k K t a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have hu := ((isUnit_iff_ne_zero.mpr ha).map (σ P k K t)).mul ne.isUnit_one_add
  convert hu using 1
  unfold v
  linear_combination -(ε P k K t * (π P k K t p + ε P k K t * r)) * he

lemma Head.residue (h : Head P k K t x a p) : ε P k K t ∣ x - σ P k K t a := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨π P k K t p + ε P k K t*v,by ring⟩


variable (P k K t)
lemma Tail.head (a : K) (p : K[X]) :
    Head P k K t (Tail P k K t a p) a 0 :=
  ⟨π P k K t p,by rw [Tail,map_zero,mul_zero,add_zero]⟩

lemma Head.constant (a : K) : Head P k K t (σ P k K t a) a 0 :=
  ⟨0,by rw [map_zero,mul_zero,mul_zero,add_zero,add_zero]⟩

def Log (x : E P k K t) (a : K) (p : K[X]) := Head P k K t x a (C a*p)

lemma Log.one : Log P k K t 1 1 0 := by
  simpa only [Log,map_one,mul_zero] using Head.constant P k K t 1

lemma Log.scalar (a : K) : Log P k K t (σ P k K t a) a 0 := by
  rw [Log,mul_zero];exact Head.constant P k K t a


variable {P k K t}
lemma Log.mul (hx : Log P k K t x a p) (hy : Log P k K t y b q) :
    Log P k K t (x*y) (a*b) (p+q) := by
  unfold Log at *
  rw [C_mul,show C a * C b * (p+q) = C a * (C b * q) + C b * (C a * p) by ring]
  exact hx.mul hy

lemma Log.inverse (hx : Log P k K t x a p) (ha : a ≠ 0) (he : x*y = 1) :
    Log P k K t y a⁻¹ (-p) := by
  let w := σ P k K t a⁻¹ + ε P k K t * π P k K t (C a⁻¹*(-p))
  have hw : Log P k K t w a⁻¹ (-p) := ⟨0,by simp [w]⟩
  have hm := hx.mul hw
  rw [mul_inv_cancel₀ ha,add_neg_cancel,Log,mul_zero] at hm
  obtain ⟨v,hv⟩ := hm
  rw [map_one,map_zero,mul_zero,add_zero] at hv
  refine ⟨-y*v,?_⟩
  change y = w + _
  linear_combination w * he - y * hv

lemma Log.power (φ : R →+* E P k K t) (u : Rˣ) (hx : Log P k K t (φ u) a p)
    (ha : a ≠ 0) (i : ℤ) : Log P k K t (φ ↑(u^i)) (a^i) (C (i:K)*p) := by
  induction i using Int.induction_on with
  | zero =>
    simp only [zpow_zero,Units.val_one,map_one,Int.cast_zero,C_0,zero_mul]
    exact Log.one _ _ _ _
  | succ i ih =>
    rw [zpow_add,zpow_one,Units.val_mul,map_mul,zpow_add₀ ha,zpow_one,Int.cast_add,
      Int.cast_one,C_add,C_1,add_mul,one_mul]
    exact ih.mul hx
  | pred i ih =>
    have hi : φ ↑u * φ ↑(u⁻¹) = 1 := by rw [← map_mul,Units.mul_inv,map_one]
    rw [zpow_sub,zpow_one,Units.val_mul,map_mul,zpow_sub₀ ha,zpow_one,
      div_eq_mul_inv,Int.cast_sub,Int.cast_one,C_sub,C_1,sub_mul,one_mul,sub_eq_add_neg]
    exact ih.mul (hx.inverse ha hi)


lemma Log.prod {ι : Type} (s : Finset ι) (u : ι → E P k K t) (v : ι → K[X])
    (h : ∀ i, Log P k K t (u i) 1 (v i)) :
    Log P k K t (∏ i ∈ s, u i) 1 (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty];exact Log.one _ _ _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    simpa only [one_mul] using (h i).mul ih


end

variable (t : Bool)

def atBranch : (𝓞 K)[X] →+* E P k K t :=
  eval₂RingHom ((σ P k K t).comp (algebraMap (𝓞 K) K)) (σ P k K t (1/(P.d:K)) * z P k K t)
def proj : ℤ[X] →+* E P k K t := (atBranch P k K t).comp (baseO K)

omit [NumberField K] in
lemma projC (n : ℤ) : proj P k K t (C n) = σ P k K t n := by
  simp

lemma pd : (P.d:K) ≠ 0 := by exact_mod_cast P.toCfg.d_pos.ne'

lemma projZ : proj P k K t (Z P) = z P k K t := by
  have ex : proj P k K t X = σ P k K t (1/(P.d:K)) * z P k K t := by
    rw [proj,RingHom.comp_apply,oX]; exact eval₂_X _ _
  rw [Z,map_mul,projC,ex,← mul_assoc,← map_mul,mul_one_div,div_self (pd P K),map_one,one_mul]

lemma projJ (a : ℤ) :
    proj P k K t (J P k a) = σ P k K t (a-7+γ K t) + ε P k K t := by
  have he : ε P k K t = π P k K t (C (7-γ K t) + X ^ M P k) := rfl
  rw [J,map_add,map_pow,projC,projZ,he,map_add (π P k K t),map_pow,πC,← add_assoc,← map_add]
  rw [show (a:K)-7+γ K t+(7-γ K t) = a by ring]
  rfl

lemma projG : proj P k K t (G P k) = σ P k K t (γ K t) + ε P k K t := by
  rw [G,projJ];norm_num

lemma projW : proj P k K t (W P k) = ε P k K t * (σ P k K t (2*γ K t-3) + ε P k K t) := by
  rw [W,map_mul,projJ,projJ]
  cases t <;> norm_num [γ]; ring


lemma projTop : proj P k K t (topTerm P k) = 0 := by
  rw [topTerm,map_mul,map_pow _ _ 3,projW,mul_pow,cube,zero_mul,mul_zero]
lemma projH : proj P k K t (H P k) = σ P k K t 16 := by
  rw [H,map_add,map_mul,projC,projTop]
  norm_num

def slopeF (i : Fin k) := C (2 * (γ K t+1) * (2*γ K t-3)) * X ^ (3^i.val)

lemma projF (i : Fin k) : Log P k K t (proj P k K t (F P k i)) 1 (slopeF k K t i) := by
  unfold Log
  rw [C_1,one_mul,F,map_add,projC,map_mul,projC,map_add,projTop,add_zero,lowTerm,
    map_mul,map_mul,map_pow,
    projZ,projJ,projW]
  refine ⟨2 * z P k K t ^ (3 ^ i.val) *
    (σ P k K t (γ K t+1) + σ P k K t (2*γ K t-3) + ε P k K t),?_⟩
  rw [slopeF,map_mul (π P k K t),πC,map_pow]
  unfold z
  push_cast
  simp only [map_mul,map_ofNat,map_add,map_one,map_sub]
  ring

lemma γne : γ K t ≠ 0 := by cases t <;> norm_num [γ]

lemma logG : Log P k K t (proj P k K t (G P k)) (γ K t) (C (γ K t)⁻¹) := by
  unfold Log
  rw [← C_mul,mul_inv_cancel₀ (γne K t),C_1,projG]
  unfold Head
  rw [map_one,mul_one]
  exact ⟨0,by ring⟩

lemma punit : IsUnit (proj P k K t (D P k)) := by
  rw [D,map_mul,map_mul,map_prod,projH]
  refine (((logG P k K t).unit (γne K t)).mul
    ((isUnit_iff_ne_zero.mpr (show (16:K) ≠ 0 by norm_num)).map _)).mul ?_
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun i _ => (projF P k K t i).unit one_ne_zero)


def ρ : B P k K →+* E P k K t := IsLocalization.Away.lift (F₀ P k K)
  (g:=atBranch P k K t) (punit P k K t)
lemma ρj (a : ℤ[X]) : ρ P k K t (j P k K a) = proj P k K t a :=
  IsLocalization.Away.lift_eq (F₀ P k K) (g:=atBranch P k K t) (punit P k K t) _
lemma ρκ (a : 𝓞 K) : ρ P k K t (κ P k K a) = σ P k K t a := by
  have r : ρ P k K t (κ P k K a) = atBranch P k K t (C a) :=
    IsLocalization.Away.lift_eq (F₀ P k K) (g:=atBranch P k K t) (punit P k K t) _
  rw [r,atBranch,coe_eval₂RingHom,eval₂_C]
  rfl

def reweight (n : Fin k → ℤ) (i : Fin k) : ℤ := if t then -3*n i else n i
def tangent (r : ℤ) (n : Fin k → ℤ) : K[X] :=
  C (-2) * (QFE.Lp k (-r) (reweight k t n)).map (algebraMap ℚ K)
def tilt (r : ℤ) (n : Fin k → ℤ) : K[X] :=
  C (r:K)*C (γ K t)⁻¹ + ∑ i, C (n i:K)*slopeF k K t i

lemma tangent_eq (r : ℤ) (n : Fin k → ℤ) :
    C (γ K t) * tilt k K t r n = tangent k K t r n := by
  unfold tilt tangent QFE.Lp
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C]
  simp only [map_div₀,(algebraMap ℚ K).map_mul,map_intCast (algebraMap ℚ K),
    map_ofNat (algebraMap ℚ K)]
  rw [mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · rw [← C_mul,← C_mul,← C_mul]
    congr 1
    cases t <;> norm_num [γ] <;> ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [slopeF,← mul_assoc,← mul_assoc,← mul_assoc,
      ← C_mul,← C_mul,← C_mul]
    congr 2
    cases t <;> norm_num [reweight,γ] <;> ring

lemma tang_deg (r : ℤ) (n : Fin k → ℤ) :
    (tangent k K t r n).natDegree < M P k :=
  lt_of_lt_of_le (lt_of_le_of_lt (natDegree_C_mul_le _ _)
    (lt_of_le_of_lt natDegree_map_le (QFE.Lp_natDeg _ _ _))) (roomy P k)
lemma tang_c (r : ℤ) (n : Fin k → ℤ) : (tangent k K t r n).coeff 0 = r := by
  rw [tangent,coeff_C_mul,coeff_map,QFE.Lp_coeff0,map_div₀,map_intCast,map_ofNat]
  push_cast;ring

def level (c : 𝓞 K) (r l : ℤ) : K := (c:K)*(γ K t^r*16^l)

lemma chart_log (c : 𝓞 K) (r l : ℤ) (n : Fin k → ℤ) :
    Log P k K t (ρ P k K t (κ P k K c*(chart P k K r l n:B P k K))) (level K t c r l) (tilt k K t r n) := by
  have hg : Log P k K t (ρ P k K t (g P k K)) (γ K t) (C (γ K t)⁻¹) := by
    rw [gj,ρj];exact logG P k K t
  have hh : Log P k K t (ρ P k K t (h P k K)) 16 0 := by
    rw [hj,ρj,projH];exact Log.scalar _ _ _ _ _
  have hf (i : Fin k) : Log P k K t (ρ P k K t (f P k K i)) 1 (slopeF k K t i) := by
    rw [fj,ρj];exact projF P k K t i
  have pro := Log.prod Finset.univ (fun i => ρ P k K t ↑((f P k K i)^(n i)))
    (fun i => C (n i:K)*slopeF k K t i) (by
      intro i
      simpa only [one_zpow] using Log.power (ρ P k K t) (f P k K i) (hf i) one_ne_zero (n i))
  have A := Log.power (ρ P k K t) (g P k K) hg (γne K t) r
  have B' := Log.power (ρ P k K t) (h P k K) hh (by norm_num) l
  simp only [chart,Units.val_mul,Units.coe_prod,map_mul,map_prod,ρκ]
  simpa only [level,tilt,mul_zero,mul_one,zero_add,add_zero] using
    (Log.scalar P k K t (c:K)).mul ((A.mul B').mul pro)


lemma chart_head (c : 𝓞 K) (r l : ℤ) (n : Fin k → ℤ) :
    Head P k K t (ρ P k K t (κ P k K c*(chart P k K r l n:B P k K))) (level K t c r l)
      (C (level K t c r l / γ K t) * tangent k K t r n) := by
  rw [← tangent_eq,← mul_assoc,← C_mul,div_mul_cancel₀ _ (γne K t)]
  exact chart_log P k K t c r l n

/- A first-order rigidity principle. A transverse intersection with
a constant Y-coordinate forces the parameter to be critical. -/
section
omit [NumberField K]
variable {P k K t} {x y : E P k K t} {a b : K} {p : K[X]}
lemma Head.applyV (hx : Head P k K t x a p) :
    Head P k K t (V x) (V a) (C (2*a-3) * p) := by
  have h1 : Head P k K t 1 1 0 := by simpa using Head.constant P k K t 1
  have h2 : Head P k K t 2 2 0 := by simpa only [map_ofNat] using Head.constant P k K t 2
  rw [SexticDescent.V,SexticDescent.V,show C (2*a-3)*p =
    C (a-1)*(p-0) + C (a-2)*(p-0) by simp only [map_sub,map_mul,map_ofNat,map_one];ring]
  exact (hx.sub h1).mul (hx.sub h2)

lemma Head.cubed (hx : Head P k K t x a p) :
    Head P k K t (x^3) (a^3) (C (3*a^2)*p) := by
  rw [pow_succ x 2,pow_succ a 2,sq x,sq a,show C (3*(a*a))*p =
    C (a*a)*p + C a*(C a*p+C a*p) by simp only [map_mul,map_ofNat]; ring]
  exact (hx.mul hx).mul hx

lemma critical (hx : Head P k K t x a p) (hy : Head P k K t y b 0)
    (hp : p.natDegree < M P k) (hn : p ≠ 0) (he : V x ^ 3 = y*x) :
    V a ^ 3 = b*a ∧ V a ^ 2 * (5*a^2-6*a-2) = 0 := by
  have hm := hx.applyV.cubed.sub (hy.mul hx)
  rw [he,sub_self,mul_zero,add_zero,← mul_assoc,← C_mul,← sub_mul,← C_sub] at hm
  obtain ⟨v,w⟩ := hm.zero (lt_of_le_of_lt (natDegree_C_mul_le _ _) hp)
  have hd := C_injective ((mul_eq_zero.mp w).resolve_right hn |>.trans C_0.symm)
  have hv : V a ^ 2 * (5*a^2-6*a-2) = 0 := by
    unfold V at *
    linear_combination a*hd - v

  exact ⟨sub_eq_zero.mp v,hv⟩

lemma Head.flat (hx : Head P k K t x a p) :
    ε P k K t ^ 2 * x = ε P k K t ^ 2 * σ P k K t a := by
  obtain ⟨v,rfl⟩ := hx
  linear_combination (π P k K t p + ε P k K t * v) * cube P k K t

lemma Head.at_zero (hx : Head P k K t x 0 p) :
    x^2 = ε P k K t ^ 2 * π P k K t (p^2) ∧ x^3 = 0 := by
  obtain ⟨v,rfl⟩ := hx
  rw [map_zero,zero_add,map_pow]
  have h : (ε P k K t * π P k K t p + ε P k K t ^ 2 * v)^2 = ε P k K t ^ 2 * (π P k K t p)^2 := by
    linear_combination (2 * π P k K t p * v + ε P k K t * v^2) * cube P k K t
  refine ⟨h,?_⟩
  rw [pow_succ _ 2,h]
  linear_combination ((π P k K t p)^3 + ε P k K t*(π P k K t p)^2*v) * cube P k K t

lemma Head.branch (hx : Head P k K t x (γ K t) p) :
    V x ^ 2 = ε P k K t ^ 2 * π P k K t (p^2) ∧ V x ^ 3 = 0 := by
  have hv : V (γ K t) = 0 := by cases t <;> norm_num [V,γ]
  have h := hx.applyV
  rw [hv] at h
  have e : (2 * γ K t - 3)^2 = 1 := by cases t <;> norm_num [γ]
  have ha := h.at_zero
  rw [mul_pow,← C_pow,e,C_1,one_mul] at ha
  exact ha


end

/- One must not discard the extra critical values over K. Their
ratio cannot be a positive rational different from one. -/
lemma incompatible {a b : K} {q : ℚ} (hp : 0 < q) (hne : a ≠ b)
    (hr : b = a * algebraMap ℚ K q) (ha : 5*a^2-6*a-2=0) (hb : 5*b^2-6*b-2=0) : False := by
  have h : (a-b) * (5*(a+b)-6) = 0 := by linear_combination ha - hb
  have s := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have u : 5*a*b + 2 = 0 := by linear_combination a*s - ha
  have v : (algebraMap ℚ K) (36*q+10*(1+q)^2) = 0 := by
    simp only [map_add,map_mul,map_pow,map_one,map_ofNat]
    rw [hr] at s u
    let t := algebraMap ℚ K q
    linear_combination -(5*(a+a*t)+6)*t*s + 5*(1+t)^2*u
  have eq := (algebraMap ℚ K).injective (v.trans (map_zero _).symm)
  exact (show (0:ℚ) < 36*q+10*(1+q)^2 by positivity).ne' eq

lemma critical_pair (v : Bool → K) (b : K) (q : ℚ) (hq : 0 < q) (hn : q ≠ 1)
    (hr : v true = v false * algebraMap ℚ K q) (hne : ∀ t, v t ≠ 0)
    (hc : ∀ t, V (v t)^3 = b*v t ∧ V (v t)^2 * (5*v t^2-6*v t-2) = 0) :
    ∀ t, v t = 1 ∨ v t = 2 := by
  have hb : b = 0 := by
    by_contra nz
    have sep : v false ≠ v true := by
      rw [hr]
      intro he
      have h1 : algebraMap ℚ K q = 1 := mul_left_cancel₀ (hne false)
        (he.symm.trans (mul_one _).symm)
      exact hn ((algebraMap ℚ K).injective (h1.trans (map_one _).symm))
    have eq (t) := (mul_eq_zero.mp (hc t).2).resolve_left (by
      apply pow_ne_zero
      intro hz
      have := (hc t).1
      rw [hz,zero_pow (by decide)] at this
      exact mul_ne_zero nz (hne t) this.symm)
    exact incompatible K hq sep hr (eq false) (eq true)
  intro t
  have ht := (hc t).1
  rw [hb,zero_mul] at ht
  have hz : V (v t) = 0 := by by_contra ne;exact pow_ne_zero 3 ne ht
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

lemma eliminate16 {c l : ℤ} (hc : c ∣ 8)
    (hv : (c:ℚ)*16^l = 1 ∨ (c:ℚ)*16^l = 2) : l = 0 := by
  have lo : (1:ℚ) ≤ c*16^l := by rcases hv with h|h <;> rw [h]; norm_num
  have hi : (c:ℚ)*16^l ≤ 2 := by rcases hv with h|h <;> rw [h]; norm_num
  have cp : (0:ℚ) < c := pos_of_mul_pos_left (by linarith : (0:ℚ) < c*16^l) (by positivity)
  have cp' : (0:ℤ) < c := by exact_mod_cast cp
  have c1 : (1:ℚ) ≤ c := by exact_mod_cast (show (1:ℤ) ≤ c by omega)
  have c2 : (c:ℚ) ≤ 8 := by exact_mod_cast Int.le_of_dvd (by decide) hc
  have hm := (zpow_right_strictMono₀ (show (1:ℚ)<16 by norm_num)).monotone
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have lt := hm (show l ≤ -1 by omega)
    norm_num at lt
    nlinarith [show (0:ℚ)<16^l by positivity]
  · have lt := hm (show 1 ≤ l by omega)
    norm_num at lt
    nlinarith


lemma descend {c : 𝓞 K} {r l : ℤ} (hv : level K false c r l = 1 ∨ level K false c r l = 2) :
    ∃ z : ℤ, c = z := by
  obtain ⟨v,h⟩ : ∃ v : ℚ, level K false c r l = algebraMap ℚ K v := by
    rcases hv with h|h
    · exact ⟨1,by rw [h,map_one]⟩
    · exact ⟨2,by rw [h,map_ofNat]⟩
  have he : algebraMap ℚ K (v/16^l) = (c:K) := by
    rw [map_div₀,map_zpow₀,map_ofNat,← h,level]
    simp only [γ,Bool.false_eq_true,ite_false,one_zpow,one_mul]
    exact mul_div_cancel_right₀ _ (zpow_ne_zero _ (by norm_num))
  obtain ⟨z,hz⟩ := COF.rat_of_integral K (v/16^l) (he.symm ▸ c.property)
  rw [hz,map_intCast] at he
  refine ⟨z,?_⟩
  apply (IsFractionRing.injective (𝓞 K) K)
  rw [map_intCast]
  exact he.symm

lemma reflect {a : ℚ} (h : algebraMap ℚ K a = 1 ∨ algebraMap ℚ K a = 2) :
    a = 1 ∨ a = 2 := by
  rcases h with h|h
  · exact Or.inl ((algebraMap ℚ K).injective (h.trans (map_one _).symm))
  · exact Or.inr ((algebraMap ℚ K).injective (h.trans (map_ofNat _ _).symm))

lemma orient {c : 𝓞 K} {r l : ℤ} (n : Fin k → ℤ) (hc : c ∣ 8)
    (hφ : (P.d:B P k K) ∣ κ P k K c * (chart P k K r l n:B P k K) - 7) (hr : r ≠ 0)
    (v : ∀ t, level K t c r l = 1 ∨ level K t c r l = 2) : c = 1 ∧ r = 1 ∧ l = 0 := by
  obtain ⟨w,rfl⟩ := descend K (v false)
  have a : (w:ℚ)*16^l = 1 ∨ (w:ℚ)*16^l = 2 := by
    apply reflect K
    simpa only [level,γ,Bool.false_eq_true,ite_false,one_zpow,one_mul,map_mul,
      map_intCast,map_zpow₀,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using v false
  have el := eliminate16 (int_down K (a:=w) (b:=8) (by rw [Int.cast_ofNat];exact hc)) a
  subst l
  have b : (w:ℚ)*2^r = 1 ∨ (w:ℚ)*2^r = 2 := by
    apply reflect K
    simpa only [level,γ,ite_true,zpow_zero,mul_one,map_mul,map_intCast,
      map_zpow₀,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using v true
  simp only [zpow_zero,mul_one] at a
  have inj := (zpow_right_strictMono₀ (show (1:ℚ)<2 by norm_num)).injective
  have nr : (2:ℚ)^r ≠ 1 := fun h => hr (inj (by simpa using h : (2:ℚ)^r = 2^(0:ℤ)))
  rcases a with ha|ha
  · have e : w = 1 := by exact_mod_cast ha
    rw [ha,one_mul] at b
    exact ⟨by rw [e,Int.cast_one],inj (by rw [b.resolve_left nr,zpow_one] : (2:ℚ)^r = 2^(1:ℤ)),rfl⟩
  · have e : w = 2 := by exact_mod_cast ha
    rw [ha] at b
    have f : r = -1 := inj (show (2:ℚ)^r = 2^(-1:ℤ) by
      norm_num
      rcases b with hb|hb
      · linarith
      · exact (nr (by linarith)).elim)
    rw [e,Int.cast_ofNat,f] at hφ
    exact (no_reverse P k K n hφ).elim


theorem select (hK : ¬P.p ∣ finrank ℚ K) (hs : sizeOK P K) (e : ℕ) (x y : B P k K)
    (a : K) (hy : ∀ t, Head P k K t (ρ P k K t y) a 0)
    (h : curve P e x y) : ∃ n, Rel P e (core P k K n : B P k K) x y := by
  obtain ⟨u,hu,he,hrel⟩ := parameter P (notB P k K) e x y h
  obtain ⟨c,hc,r,l,n,rfl⟩ := factor P k K hK hu
  have hr := slope P k K hs c hc r l n he
  have hn : (c:K) ≠ 0 := by
    have hz : c ≠ 0 := by rintro rfl;norm_num at hc
    exact_mod_cast hz
  have lv (t) : level K t c r l ≠ 0 := mul_ne_zero hn
    (mul_ne_zero (zpow_ne_zero _ (γne K t)) (zpow_ne_zero _ (by norm_num)))
  have inj := (zpow_right_strictMono₀ (show (1:ℚ)<2 by norm_num)).injective
  have nr : (2:ℚ)^r ≠ 1 := fun h => hr (inj (by simpa using h : (2:ℚ)^r = 2^(0:ℤ)))
  have levels : ∀ t, level K t c r l = 1 ∨ level K t c r l = 2 := by
    apply critical_pair K (fun t => level K t c r l) (P.b+P.d*a) (2^r)
      (by positivity) nr _ lv
    · intro t
      have hm := (Head.constant P k K t P.b).add ((Head.constant P k K t P.d).mul (hy t))
      simp only [map_intCast,mul_zero,zero_add] at hm
      have ht : tangent k K t r n ≠ 0 := by
        intro heq
        have h0 := tang_c k K t r n
        rw [heq,coeff_zero] at h0
        exact hr (by exact_mod_cast h0.symm)
      exact critical (chart_head P k K t c r l n) hm
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) (tang_deg P k K t r n))
        (mul_ne_zero (C_ne_zero.mpr (div_ne_zero (lv t) (γne K t))) ht)
        (Rel.map P (ρ P k K t) hrel).2
    · simp only [level,γ,ite_true,Bool.false_eq_true,ite_false,one_zpow,
        one_mul,map_zpow₀,map_ofNat]
      ring
  obtain ⟨rfl,rfl,rfl⟩ := orient P k K n hc he hr levels
  rw [map_one,one_mul] at hrel
  exact ⟨n,hrel⟩

def amp (e : ℕ) := ((γ K t)^2 + P.d*e*γ K t + 1) / γ K t / P.d
def recordX (e : ℕ) (n : Fin k → ℤ) := C (amp P K t e) * tangent k K t 1 n ^ 2
def offset (a : ℤ) : K := -(a:K) / P.d

lemma core_head (n : Fin k → ℤ) :
    Head P k K t (ρ P k K t (core P k K n)) (γ K t) (tangent k K t 1 n) := by
  simpa only [core,level,map_one,RingOfIntegers.coe_eq_algebraMap,one_mul,zpow_one,zpow_zero,mul_one,div_self (γne K t),C_1]
    using chart_head P k K t 1 1 0 n

lemma normalize (a : ℤ) (u : K) (p : K[X]) :
    (a:E P k K t) + P.d * Tail P k K t (offset P K a) (C u * p) =
      ε P k K t ^ 2 * π P k K t p * σ P k K t (P.d*u) := by
  have hc : (a:E P k K t) + P.d * σ P k K t (offset P K a) = 0 := by
    rw [← map_intCast (σ P k K t) a,← map_intCast (σ P k K t) P.d,← map_mul,← map_add]
    rw [show (a:K)+P.d*offset P K a=0 by unfold offset;field_simp [pd P K];ring,map_zero]
  rw [Tail,map_mul (π P k K t),πC,map_mul (σ P k K t) (P.d:K),map_intCast]
  linear_combination hc

theorem coordinates (e : ℕ) (n : Fin k → ℤ) (x y : B P k K)
    (hr : Rel P e (core P k K n:B P k K) x y) :
    ρ P k K t x = Tail P k K t (offset P K P.a) (recordX P k K t e n) ∧
    ρ P k K t y = Tail P k K t (offset P K P.b) 0 := by
  let u := ρ P k K t (core P k K n)
  have hu : IsUnit u := (core P k K n).isUnit.map (ρ P k K t)
  have hd : IsUnit (P.d:E P k K t) := by
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr (pd P K)).map (σ P k K t)
  obtain ⟨a,b⟩ := Rel.map P (ρ P k K t) hr
  have h := core_head P k K t n
  obtain ⟨hv,hw⟩ := h.branch
  rw [hv] at a
  rw [hw] at b
  constructor
  · apply hd.mul_right_inj.mp
    apply add_right_inj (P.a:E P k K t) |>.mp
    apply hu.mul_left_inj.mp
    rw [← a,recordX,normalize]
    have he : P.d * amp P K t e * γ K t = (γ K t)^2 + P.d*e*γ K t + 1 := by
      unfold amp;field_simp [γne K t,pd P K]
    have ht := congrArg (σ P k K t) he
    simp only [map_mul,map_add,map_pow,map_one,map_intCast,map_natCast] at ht
    rw [map_mul,map_intCast]
    let v := π P k K t (tangent k K t 1 n ^ 2)
    change _ * v * (u^2 + P.d*e*u+1) = _ * v * _ * u
    have hc : ε P k K t^2 * u = ε P k K t^2 * σ P k K t (γ K t) := h.flat
    linear_combination v * (u + σ P k K t (γ K t) + P.d*e - P.d * σ P k K t (amp P K t e)) * hc -
      ε P k K t^2 * v * ht
  · apply hd.mul_right_inj.mp
    apply add_right_inj (P.b:E P k K t) |>.mp
    rw [hu.mul_left_eq_zero.mp b.symm]
    simpa only [map_zero,zero_mul,mul_zero] using (normalize P k K t P.b 0 0).symm


/- Scalar extension of the rational test by all linear functionals.
The existential witnesses avoid any choice of basis for K. -/
abbrev Rule := Submodule ℚ (Bool → ℚ[X])
variable (U : Rule)

def good (p : Bool → K[X]) : Prop :=
  ∀ f : K →ₗ[ℚ] ℚ, ∃ v ∈ U, ∀ t i, (v t).coeff i = f ((p t).coeff i)

lemma good_zero : good K U 0 := by
  intro f
  exact ⟨0,U.zero_mem,by simp⟩

lemma good_add {p q : Bool → K[X]} (hp : good K U p) (hq : good K U q) :
    good K U (p+q) := by
  intro f
  obtain ⟨v,hv,ev⟩ := hp f
  obtain ⟨w,hw,ew⟩ := hq f
  exact ⟨v+w,U.add_mem hv hw,by simp only [Pi.add_apply,coeff_add,map_add,ev,ew,implies_true]⟩

lemma good_mul (a : K) {p : Bool → K[X]} (hp : good K U p) :
    good K U (fun t => C a * p t) := by
  intro f
  obtain ⟨v,hv,ev⟩ := hp (f.comp (LinearMap.mulLeft ℚ a))
  exact ⟨v,hv,fun t i => by rw [coeff_C_mul];exact ev t i⟩

lemma good_iff (v : Bool → ℚ[X]) :
    good K U (fun t => (v t).map (algebraMap ℚ K)) ↔ v ∈ U := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ K)
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
    obtain ⟨w,hw,ew⟩ := h f
    have eq : w = v := by
      funext t
      ext i
      rw [ew,coeff_map]
      exact DFunLike.congr_fun hf _
    exact eq ▸ hw
  · intro h f
    refine ⟨f 1 • v,U.smul_mem _ h,fun t i => ?_⟩
    rw [Pi.smul_apply,smul_eq_C_mul,coeff_C_mul,coeff_map,Algebra.algebraMap_eq_smul_one,
      map_smul,smul_eq_mul,mul_comm]

lemma amp_cast (e : ℕ) : algebraMap ℚ K (amp P ℚ t e) = amp P K t e := by
  cases t <;> simp only [amp,γ,map_div₀,map_natCast,map_intCast,map_ofNat,map_pow,map_mul,
    map_one,map_add,ite_true,Bool.false_eq_true,ite_false]

lemma record_cast (e : ℕ) (n : Fin k → ℤ) :
    (recordX P k ℚ t e n).map (algebraMap ℚ K) = recordX P k K t e n := by
  rw [recordX,recordX,Polynomial.map_mul,Polynomial.map_pow,map_C,amp_cast,
    tangent,tangent,Polynomial.map_mul,map_C,map_neg,map_ofNat,Polynomial.map_map]
  have he : (algebraMap ℚ K).comp (algebraMap ℚ ℚ) = algebraMap ℚ K := by ext; simp
  rw [he]

lemma record_deg (e : ℕ) (n : Fin k → ℤ) :
    (recordX P k K t e n).natDegree < M P k := by
  rw [recordX,tangent,mul_pow,← C_pow,← Polynomial.map_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (natDegree_C_mul_le _ _)
    (lt_of_le_of_lt natDegree_map_le ((QFE.Lsq_natDeg _ _ _).trans_le (roomy P k))))


def admissible (x : B P k K) : Prop :=
  ∃ (a : K) (p : Bool → K[X]), good K U p ∧ (∀ t, (p t).natDegree < M P k) ∧
    ∀ t, ρ P k K t x = Tail P k K t a (p t)

lemma diagonal (x : B P k K) (a : K) (h : ∀ t, ρ P k K t x = σ P k K t a) :
    admissible P k K U x := by
  refine ⟨a,0,good_zero K U,fun t => ?_,fun t => ?_⟩
  · rw [Pi.zero_apply,natDegree_zero];exact Mpos P k
  · rw [h,Pi.zero_apply,Tail,map_zero,mul_zero,add_zero]

lemma admissible_add {x y : B P k K} (hx : admissible P k K U x) (hy : admissible P k K U y) :
    admissible P k K U (x+y) := by
  obtain ⟨a,p,hp,dp,ep⟩ := hx
  obtain ⟨b,q,hq,dq,eq⟩ := hy
  refine ⟨a+b,p+q,good_add K U hp hq,fun t => ?_,fun t => ?_⟩
  · exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (dp t) (dq t))
  · rw [map_add,ep,eq,Pi.add_apply]
    simp only [Tail,map_add]
    ring

lemma admissible_mul {x y : B P k K} (hx : admissible P k K U x) (hy : admissible P k K U y) :
    admissible P k K U (x*y) := by
  obtain ⟨a,p,hp,dp,ep⟩ := hx
  obtain ⟨b,q,hq,dq,eq⟩ := hy
  refine ⟨a*b,_,good_add K U (good_mul K U a hq) (good_mul K U b hp),fun t => ?_,fun t => ?_⟩
  · exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) (dq t))
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) (dp t)))
  · rw [map_mul,ep,eq,Pi.add_apply]
    simp only [Tail,map_add,map_mul,πC]
    linear_combination ε P k K t * π P k K t (p t) * π P k K t (q t) * cube P k K t

def A : Subalgebra ℤ (B P k K) :=
  { add_mem' := admissible_add P k K U
    carrier := {x | admissible P k K U x}
    algebraMap_mem' a := diagonal P k K U _ a (by simp)
    zero_mem' := diagonal P k K U _ 0 (by simp)
    one_mem' := diagonal P k K U _ 1 (by simp)
    mul_mem' := admissible_mul P k K U }

lemma const_mem (x : 𝓞 K) : κ P k K x ∈ A P k K U :=
  diagonal P k K U _ x (fun t => ρκ P k K t x)

lemma vanish (x : B P k K) (h : ∀ t, ρ P k K t x = 0) : x ∈ A P k K U :=
  diagonal P k K U _ 0 (by simp [h])

lemma recognize (e : ℕ) (n : Fin k → ℤ) (x y : B P k K)
    (hr : Rel P e (core P k K n:B P k K) x y) :
    (x ∈ A P k K U ∧ y ∈ A P k K U) ↔ (fun t => recordX P k ℚ t e n) ∈ U := by
  rw [← good_iff K U]
  simp only [record_cast]
  constructor
  · rintro ⟨⟨a,p,hp,dp,ep⟩,_⟩
    have h (t) := tail_unique P k K t (dp t) (record_deg P k K t e n)
      ((ep t).symm.trans (coordinates P k K t e n x y hr).1)
    exact (funext (fun t => (h t).2) : p = fun t => recordX P k K t e n) ▸ hp
  · intro hp
    refine ⟨⟨offset P K P.a,_,hp,fun t => record_deg P k K t e n,
      fun t => (coordinates P k K t e n x y hr).1⟩,?_⟩
    exact diagonal P k K U y (offset P K P.b) (fun t => by
      rw [(coordinates P k K t e n x y hr).2,Tail,map_zero,mul_zero,add_zero])


/- Every admissible order has the same nonzero conductor element,
and the same finite normalization. -/
def conductor := j P k K (W P k)^3

lemma cond_zero : ρ P k K t (conductor P k K) = 0 := by
  rw [conductor,map_pow,ρj,projW,mul_pow,cube,zero_mul]

lemma cond_mul (x : B P k K) : conductor P k K * x ∈ A P k K U :=
  vanish P k K U _ (by intro t;rw [map_mul,cond_zero,zero_mul])

lemma cond_inv : IsCoprime P.d 27000 := by
  have a : IsCoprime (2:ℤ) P.d := SCF.d_coprime_two P.hN.one_le
  have b : IsCoprime (3:ℤ) P.d := SCF.d_coprime_3 P.hN P.h5
  have c : IsCoprime (5:ℤ) P.d := SCF.d_coprime_5 P.hN P.h5
  rw [show (27000:ℤ) = (2*3*5)^3 by decide]
  exact ((a.mul_left b).mul_left c).symm.pow_right

omit [NumberField K] in
lemma cond_red : red P k K (conductor P k K) = 27000 := by
  have h (i : ℤ) : red P k K (j P k K (J P k i)) = i := by
    rw [J,map_add,map_pow,jC,map_add,map_pow,rz,zero_pow (Mpos P k).ne',map_intCast,add_zero]
  rw [conductor,map_pow,W,map_mul,map_mul,h,h]
  norm_num

lemma cond_ne : conductor P k K ≠ 0 := by
  have hin : Function.Injective (j P k K) := (ιin P k K).comp
    (Polynomial.map_injective _ (RingHom.injective_int _))
  exact pow_ne_zero _ (fun h => Wne P k (hin (h.trans (map_zero _).symm)))

lemma scale : ∃ u ∈ A P k K U, ∀ t, ρ P k K t u = σ P k K t (1/(P.d:K)) := by
  obtain ⟨s,b,hb⟩ := cond_inv P
  have hd : (P.d:B P k K) ∣ 1 - b*conductor P k K := by
    rw [mod_zero,map_sub,map_mul,map_one,map_intCast,cond_red]
    have hx := congrArg (Int.castRingHom (B P k K ⧸ I P k K)) hb
    simp only [eq_intCast,Int.cast_add,Int.cast_mul,rd,mul_zero,zero_add,
      Int.cast_ofNat,Int.cast_one] at hx
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨u,hu⟩ := hd
  have ht (t) : ρ P k K t u = σ P k K t (1/(P.d:K)) := by
    have h := congrArg (ρ P k K t) hu
    rw [map_sub,map_one,map_mul,cond_zero,mul_zero,sub_zero,map_mul,map_intCast] at h
    have hv : IsUnit (P.d:E P k K t) := by
      simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr (pd P K)).map (σ P k K t)
    apply hv.mul_right_inj.mp
    rw [← h,← map_intCast (σ P k K t) P.d,← map_mul,mul_one_div,div_self (pd P K),map_one]
  exact ⟨u,diagonal P k K U _ _ ht,ht⟩

lemma integral_pair (x a b : B P k K) (ha : a ∈ A P k K U) (hb : b ∈ A P k K U)
    (h0 : ε P k K false ∣ ρ P k K false (x-a))
    (h1 : ε P k K true ∣ ρ P k K true (x-b)) : IsIntegral (A P k K U) x := by
  have hv : ((x-a)*(x-b))^3 ∈ A P k K U := by
    apply vanish P k K U
    intro t
    rw [map_pow,map_mul,mul_pow]
    cases t
    · obtain ⟨w,hw⟩ := h0
      rw [hw,mul_pow,cube,zero_mul,zero_mul]
    · obtain ⟨w,hw⟩ := h1
      rw [hw,mul_pow,cube,zero_mul,mul_zero]
  let r : A P k K U := ⟨_,hv⟩
  let a' : A P k K U := ⟨a,ha⟩
  let b' : A P k K U := ⟨b,hb⟩
  refine ⟨((X-C a')*(X-C b'))^3 - C r,by monicity!,?_⟩
  simp only [eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C]
  exact sub_self _


lemma integral_T : IsIntegral (A P k K U) (T P k K) := by
  obtain ⟨u,hu,hρ⟩ := scale P k K U
  have he (t) : ρ P k K t (T P k K) = σ P k K t (1/(P.d:K)) * z P k K t := by
    rw [T,ρj,proj,RingHom.comp_apply,oX];exact eval₂_X _ _
  have hz (t) : z P k K t ^ M P k = ε P k K t - σ P k K t (7-γ K t) := by
    have e : ε P k K t = π P k K t (C (7-γ K t)+X ^ M P k) := rfl
    rw [e,map_add,πC,map_pow,add_sub_cancel_left]
    rfl
  have hum := (A P k K U).pow_mem hu (M P k)
  apply IsIntegral.of_pow (Mpos P k)
  apply integral_pair P k K U _ (-6*u^M P k) (-5*u^M P k)
  · exact (A P k K U).mul_mem ((A P k K U).neg_mem ((A P k K U).natCast_mem 6)) hum
  · exact (A P k K U).mul_mem ((A P k K U).neg_mem ((A P k K U).natCast_mem 5)) hum
  · refine ⟨σ P k K false (1/(P.d:K)) ^ M P k,?_⟩
    rw [map_sub,map_mul,map_pow,map_pow,hρ,he,mul_pow,hz]
    norm_num [γ,map_ofNat];ring
  · refine ⟨σ P k K true (1/(P.d:K)) ^ M P k,?_⟩
    rw [map_sub,map_mul,map_pow,map_pow,hρ,he,mul_pow,hz]
    norm_num [γ,map_ofNat];ring

def dinv : B P k K := ↑(chart P k K (-1) (-1) (fun _ => -1))
omit [NumberField K] in
lemma dinv_eq : dinv P k K * j P k K (D P k) = 1 := by
  have hc : j P k K (D P k) = (chart P k K 1 1 (fun _ => 1) : B P k K) := by
    simpa using (chart_clear P k K 1).symm
  rw [hc,dinv,← Units.val_mul,← chart_add]
  simp only [chart,neg_add_cancel,Pi.add_apply,zpow_zero,Finset.prod_const_one,mul_one,Units.val_one]

lemma div_head : ε P k K t ∣ ρ P k K t (dinv P k K) - σ P k K t ((γ K t)⁻¹*16⁻¹) := by
  have e := (chart_head P k K t 1 (-1) (-1) (fun _ => -1)).residue
  simpa only [level,dinv,map_one,RingOfIntegers.coe_eq_algebraMap,one_mul,zpow_neg_one] using e

lemma integral_inv : IsIntegral (A P k K U) (dinv P k K) := by
  let v : B P k K := ↑((h P k K)⁻¹)
  have he (t) : ρ P k K t v = σ P k K t (16:K)⁻¹ := by
    have hh : ρ P k K t (h P k K) = σ P k K t 16 := by rw [hj,ρj,projH]
    apply ((h P k K).isUnit.map (ρ P k K t)).mul_right_inj.mp
    rw [← map_mul,show (h P k K:B P k K)*v = 1 from Units.mul_inv _,map_one,hh,← map_mul,
      mul_inv_cancel₀ (by norm_num : (16:K) ≠ 0),map_one]
  have hv : v ∈ A P k K U := diagonal P k K U _ _ he
  apply integral_pair P k K U _ v (8*v^2) hv
  · exact (A P k K U).mul_mem ((A P k K U).natCast_mem 8) ((A P k K U).pow_mem hv 2)
  · rw [map_sub,he]
    simpa only [γ,Bool.false_eq_true,ite_false,inv_one,one_mul] using div_head P k K false
  · rw [map_sub,map_mul,map_pow,he,map_ofNat,← map_pow,← map_ofNat (σ P k K true) 8,← map_mul]
    have hc : (8:K)*(16⁻¹)^2 = (γ K true)⁻¹*16⁻¹ := by norm_num [γ]
    rw [hc]
    exact div_head P k K true


omit [NumberField K] in
lemma clear (x : B P k K) : ∃ (n : ℕ) (q : (𝓞 K)[X]), x = ι P k K q * dinv P k K ^ n := by
  obtain ⟨n,q,hq⟩ := IsLocalization.Away.surj (F₀ P k K) x
  refine ⟨n,q,?_⟩
  change x * j P k K (D P k)^n = ι P k K q at hq
  rw [← hq,mul_assoc,← mul_pow,mul_comm (j P k K _),dinv_eq,one_pow,mul_one]

lemma integral (x : B P k K) : IsIntegral (A P k K U) x := by
  obtain ⟨n,q,rfl⟩ := clear P k K x
  apply IsIntegral.mul _ ((integral_inv P k K U).pow n)
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,← oX]
    exact (isIntegral_algebraMap (A:=B P k K)
      (x:=(⟨_,const_mem P k K U c⟩:A P k K U))).mul ((integral_T P k K U).pow n)

lemma small_fg : (A P k K U).FG := by
  have ofg : Algebra.FiniteType ℤ (𝓞 K) := by infer_instance
  have pfg : Algebra.FiniteType ℤ (𝓞 K)[X] := ofg.trans (by infer_instance)
  have _ : Algebra.FiniteType ℤ (B P k K) := pfg.trans (by infer_instance)
  have _ : Algebra.FiniteType (A P k K U) (B P k K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (A P k K U) (B P k K)
  have _ : Algebra.IsIntegral (A P k K U) (B P k K) := ⟨integral P k K U⟩
  have fin : Module.Finite (A P k K U) (B P k K) := Algebra.IsIntegral.finite
  exact (A P k K U).fg_top.mp (fg_of_fg_of_fg ℤ (A P k K U) (B P k K)
    Algebra.FiniteType.out fin.fg_top Subtype.val_injective)


def embed : B P k K →ₐ[ℤ] RatFunc K :=
  { io P k K with commutes' := by intro r; simp }
def ambient := (embed P k K).range
def order := (A P k K U).map (embed P k K)

lemma order_mem (x : B P k K) : io P k K x ∈ order P k K U ↔ x ∈ A P k K U := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact ioin P k K (show io P k K y = io P k K x from h) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

lemma small_le : order P k K U ≤ ambient P k K := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

lemma small_constants (a : K) :
    algebraMap K (RatFunc K) a ∈ order P k K U ↔ IsIntegral ℤ a := by
  constructor
  · rintro ⟨x,_,h⟩
    exact const_integral P k K x a h
  · intro ha
    exact ⟨_,const_mem P k K U ⟨a,ha⟩,κio P k K _⟩

lemma fraction (S : Subalgebra ℤ (RatFunc K)) (hle : order P k K U ≤ S) :
    IsFractionRing S (RatFunc K) := by
  let F := Subfield.closure (S.toSubring : Set (RatFunc K))
  have sub {w} (hw : w ∈ order P k K U) : w ∈ F := Subfield.subset_closure (hle hw)
  have ic (a : K) : RatFunc.C a ∈ F := by
    obtain ⟨b,c,_,hbc⟩ := IsFractionRing.div_surjective (𝓞 K) a
    rw [← hbc,map_div₀]
    exact F.div_mem (sub ((small_constants P k K U b).mpr b.property))
      (sub ((small_constants P k K U c).mpr c.property))
  have ht : RatFunc.X ∈ F := by
    let d := conductor P k K
    have hn : io P k K d ≠ 0 := fun he => cond_ne P k K
      (ioin P k K (he.trans (map_zero _).symm))
    have hd (u : B P k K) := sub ((order_mem P k K U _).mpr (cond_mul P k K U u))
    have hh := F.div_mem (hd (T P k K)) (hd 1)
    rw [mul_one,map_mul,ioT,mul_div_cancel_left₀ _ hn] at hh
    exact hh
  have ip (p : K[X]) : algebraMap K[X] (RatFunc K) p ∈ F := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add];exact F.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      exact F.mul_mem (ic _) (F.pow_mem ht _)
  let _ : FaithfulSMul S (RatFunc K) := (faithfulSMul_iff_algebraMap_injective S
    (RatFunc K)).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ F := RatFunc.induction_on x fun p q _ => F.div_mem (ip p) (ip q)
  rw [Subfield.mem_closure_iff,Subring.closure_eq] at hx
  obtain ⟨a,ha,b,hb,h⟩ := hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h.symm⟩


def full :=
  Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
    (insert (aeval (RatFunc.X : RatFunc K) (D P k))⁻¹
      {a | ∃ z : K, IsIntegral ℤ z ∧ algebraMap K (RatFunc K) z = a}))

lemma ioInv : io P k K (dinv P k K) = (aeval (RatFunc.X : RatFunc K) (D P k))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ioJ,← map_mul,dinv_eq,map_one]

lemma full_eq : full P k K = ambient P k K := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (rfl|rfl|⟨a,ha,rfl⟩)
    · exact ⟨_,ioT P k K⟩
    · exact ⟨_,ioInv P k K⟩
    · exact ⟨_,κio P k K ⟨a,ha⟩⟩
  · rintro _ ⟨x,rfl⟩
    change io P k K x ∈ full P k K
    obtain ⟨n,q,rfl⟩ := clear P k K x
    rw [map_mul,map_pow,ioInv]
    apply (full P k K).mul_mem
    · induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,map_add];exact (full P k K).add_mem ha hb
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,← oX,map_mul,map_pow]
        change io P k K (κ P k K c) * io P k K (T P k K) ^ n ∈ full P k K
        rw [κio,ioT]
        exact (full P k K).mul_mem
          (Algebra.subset_adjoin (Or.inr (Or.inr ⟨_,c.property,rfl⟩)))
          ((full P k K).pow_mem (Algebra.subset_adjoin (Or.inl rfl)) _)
    · exact (full P k K).pow_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) _

lemma normalized (z : RatFunc K) :
    IsIntegral (order P k K U) z ↔ z ∈ ambient P k K := by
  let f := embed P k K
  have hf : Function.Injective f := ioin P k K
  have _ : IsFractionRing f.range (RatFunc K) := fraction P k K U _ (small_le P k K U)
  have _ : IsIntegrallyClosed f.range :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective f hf).toRingEquiv
  constructor
  · intro hz
    have h : IsIntegral f.range z :=
      IsIntegral.map_of_comp_eq (Subalgebra.inclusion (small_le P k K U)).toRingHom
        (RingHom.id _) (RingHom.ext fun _ => rfl) hz
    obtain ⟨v,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    exact v.property
  · rintro ⟨x,rfl⟩
    exact IsIntegral.map_of_comp_eq (f.subalgebraMap (A P k K U)).toRingHom f.toRingHom
      (RingHom.ext fun _ => rfl) (integral P k K U x)


/- Work with a subfield until the last step so that negative powers
and quotients stay transparent. -/
def rational (x : RatFunc K) := ∃ f g : ℤ[X], g ≠ 0 ∧
  x = aeval (RatFunc.X : RatFunc K) f / aeval (RatFunc.X : RatFunc K) g

def R₀ := Subfield.closure ((aeval (R:=ℤ) (RatFunc.X : RatFunc K)).toRingHom.range :
  Set (RatFunc K))

omit [NumberField K] in
lemma to_rational (x : RatFunc K) (hx : x ∈ R₀ K) : rational K x := by
  rw [R₀,Subfield.mem_closure_iff,Subring.closure_eq] at hx
  obtain ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,he⟩ := hx
  by_cases h : g = 0
  · subst g
    rw [map_zero,div_zero] at he
    exact ⟨0,1,one_ne_zero,by rw [← he,map_zero,zero_div]⟩
  exact ⟨f,g,h,he.symm⟩

lemma core_rat (n : Fin k → ℤ) : io P k K (core P k K n) ∈ R₀ K := by
  have h (q : ℤ[X]) : io P k K (j P k K q) ∈ R₀ K := by
    rw [ioJ]
    exact Subfield.subset_closure ⟨q,rfl⟩
  simp only [core,chart,zpow_one,zpow_zero,mul_one,Units.val_mul,Units.coe_prod,
    map_mul,map_prod,gj]
  refine (R₀ K).mul_mem (h _) ((R₀ K).prod_mem ?_)
  intro i _
  have eq : io P k K ↑(f P k K i ^ n i) = (io P k K (f P k K i)) ^ n i := by
    change ((Units.map (io P k K).toMonoidHom (f P k K i ^ n i) : (RatFunc K)ˣ) :
      RatFunc K) = _
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
    rfl
  rw [eq,fj]
  exact (R₀ K).zpow_mem (h _) _

lemma rat_coord (u x w : RatFunc K) (a : ℤ) (hu : u ∈ R₀ K) (hn : u ≠ 0)
    (hw : w ∈ R₀ K) (he : w = (a+P.d*x)*u) : rational K x := by
  have hd : (P.d:RatFunc K) ≠ 0 := by exact_mod_cast P.toCfg.d_pos.ne'
  have e : x = (w/u-a)/P.d := by
    rw [he,mul_div_cancel_right₀ _ hn,add_sub_cancel_left,mul_div_cancel_left₀ _ hd]
  rw [e]
  apply to_rational
  exact (R₀ K).div_mem ((R₀ K).sub_mem ((R₀ K).div_mem hw hu) ((R₀ K).intCast_mem _))
    ((R₀ K).intCast_mem _)

lemma rational_pair (e : ℕ) (x y : B P k K) (n : Fin k → ℤ)
    (h : Rel P e (core P k K n:B P k K) x y) :
    rational K (io P k K x) ∧ rational K (io P k K y) := by
  have hu := core_rat P k K n
  have hn := ((core P k K n).isUnit.map (io P k K)).ne_zero
  let S := R₀ K
  have hv : V (io P k K (core P k K n)) ∈ S :=
    S.mul_mem (S.sub_mem hu S.one_mem) (S.sub_mem hu (natCast_mem S 2))
  obtain ⟨hx,hy⟩ := Rel.map P (io P k K) h
  refine ⟨rat_coord P K _ _ _ _ hu hn ?_ hx,rat_coord P K _ _ _ _ hu hn (S.pow_mem hv _) hy⟩
  exact S.mul_mem (S.pow_mem hv _) (S.add_mem (S.add_mem (S.pow_mem hu _)
    (S.mul_mem (S.mul_mem (S.intCast_mem _) (natCast_mem S _)) hu)) S.one_mem)


lemma lift_curve (e : ℕ) (x y : B P k K) (n : Fin k → ℤ)
    (h : Rel P e (core P k K n:B P k K) x y) :
    curve P e (io P k K x) (io P k K y) := circle P (Rel.map P _ h)

lemma all_large (e : ℕ) : ∃ x ∈ ambient P k K, ∃ y ∈ ambient P k K, curve P e x y := by
  obtain ⟨x,y,h⟩ := exists_point P k K e 0
  exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,lift_curve P k K e _ _ _ h⟩

lemma lift_small (hK : ¬P.p ∣ finrank ℚ K) (hs : sizeOK P K)
    (e : ℕ) (x y : RatFunc K) (hx : x ∈ order P k K U) (hy : y ∈ order P k K U)
    (h : curve P e x y) :
    rational K x ∧ rational K y ∧ ∃ n, (fun t => recordX P k ℚ t e n) ∈ U := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  have h' := (down P (io P k K) (ioin P k K) e x y).mp h
  obtain ⟨c,p,_,_,a⟩ := (show admissible P k K U y from hy)
  obtain ⟨n,hn⟩ := select P k K hK hs e x y c (fun t => by
    rw [a];exact Tail.head _ _ _ _ _ _) h'
  have r := rational_pair P k K e x y n hn
  exact ⟨r.1,r.2,n,(recognize P k K U e n x y hn).mp ⟨hx,hy⟩⟩

theorem over_field (hK : ¬P.p ∣ finrank ℚ K) (hs : sizeOK P K) (e : ℕ) :
    (∃ n, (fun t => recordX P k ℚ t e n) ∈ U) ↔
      ∃ x ∈ order P k K U, ∃ y ∈ order P k K U, curve P e x y := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨x,y,h⟩ := exists_point P k K e n
    obtain ⟨hx,hy⟩ := (recognize P k K U e n x y h).mpr hn
    exact ⟨_,(order_mem P k K U _).mpr hx,_,(order_mem P k K U _).mpr hy,
      lift_curve P k K e _ _ _ h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact (lift_small P k K U hK hs e x y hx hy h).2.2

/- The linear pencil reads the distinguished exponent. -/
open QuinticUniformConductor

lemma record_closed (e : ℕ) (n : Fin k → ℤ) :
    recordX P k ℚ t e n =
      C (4*amp P ℚ t e) * QFE.Lp k (-1) (reweight k t n) ^ 2 := by
  rw [recordX,tangent,mul_pow,← C_pow,← mul_assoc,← C_mul]
  rw [show algebraMap ℚ ℚ = RingHom.id ℚ by ext; simp,Polynomial.map_id]
  rw [show amp P ℚ t e * (-2)^2 = 4*amp P ℚ t e by ring]

lemma constant_term (e : ℕ) (n : Fin k → ℤ) :
    (recordX P k ℚ t e n).coeff 0 = amp P ℚ t e := by
  rw [record_closed,coeff_C_mul,QFE.Lsq_c0];ring

lemma input_term (e : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    (recordX P k ℚ t e n).coeff (3 ^ i.val) =
      -8*amp P ℚ t e * reweight k t n i := by
  rw [record_closed,coeff_C_mul,QFE.Lsq_c1];ring


def reads (i : Fin k) (v : Bool → ℚ[X]) : Prop :=
  (P.d:ℚ)*((v true).coeff (3 ^ i.val) + 3*(v false).coeff (3 ^ i.val)) =
    12*(5*(v false).coeff 0 - 4*(v true).coeff 0)

lemma reads_iff (e : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    reads P k i (fun t => recordX P k ℚ t e n) ↔ n i = (e:ℤ) := by
  have h : (P.d:ℚ)*(-8*amp P ℚ true e * (reweight k true n i:ℚ)
      + 3*(-8 * amp P ℚ false e * (reweight k false n i:ℚ))) -
      12*(5*amp P ℚ false e - 4*amp P ℚ true e) = 12 * ((n i:ℚ)-e) := by
    simp only [amp,γ,reweight,ite_true,Bool.false_eq_true,ite_false]
    push_cast
    field_simp [pd P ℚ]
    ring
  rw [reads,input_term,input_term,constant_term,constant_term,← sub_eq_zero,h,
    mul_eq_zero,or_iff_right (by norm_num : (12:ℚ) ≠ 0),sub_eq_zero]
  exact_mod_cast Iff.rfl

variable (m : ℕ) (S : Finset (MvPolynomial (Fin (m+1)) ℤ))

def gate : Rule := by
  refine { add_mem' := ?_
           carrier := {v | linH (m+1) 2 S (v false) ∧
             reads P _ (varWire (m+1) 2 0) v}
           zero_mem' := ⟨linH_zero _ _ _,by simp [reads]⟩
           smul_mem' := ?_ }
  · rintro v w ⟨hv,rv⟩ ⟨hw,rw⟩
    refine ⟨linH_add _ _ _ _ _ hv hw,?_⟩
    unfold reads at *
    simp only [Pi.add_apply,coeff_add]
    linear_combination rv + rw
  · rintro c v ⟨hv,rv⟩
    constructor
    · rw [Pi.smul_apply,smul_eq_C_mul]
      exact linH_smul _ _ _ c _ hv
    · unfold reads at *
      simp only [Pi.smul_apply,smul_eq_C_mul,coeff_C_mul]
      linear_combination c * rv

lemma lin_scale (p : ℚ[X]) (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    linH (m+1) 2 S (C a * p) ↔ linH (m+1) 2 S (C b * p) := by
  constructor
  · intro h
    have := linH_smul _ _ _ (b/a) _ h
    rwa [← mul_assoc,← C_mul,div_mul_cancel₀ _ ha] at this
  · intro h
    have := linH_smul _ _ _ (a/b) _ h
    rwa [← mul_assoc,← C_mul,div_mul_cancel₀ _ hb] at this

abbrev arity := wireCount (m+1) 2

lemma gate_iff (hS : ∀ g ∈ S, g.totalDegree ≤ 2) (e : ℕ) :
    (∃ n, (fun t => recordX P (arity m) ℚ t e n) ∈ gate P m S) ↔
    ∃ x : Fin (m+1) → ℤ, x 0 = e ∧ ∀ g ∈ S, MvPolynomial.eval x g = 0 := by
  have h₀ : 4*amp P ℚ false e ≠ 0 := by
    have hd : (0:ℚ) < P.d := by exact_mod_cast P.toCfg.d_pos
    simp only [amp,γ,Bool.false_eq_true,ite_false]
    positivity
  have hh (n : Fin (arity m) → ℤ) :
      (fun t => recordX P (arity m) ℚ t e n) ∈ gate P m S ↔
        (∃ x, (∀ g ∈ S, MvPolynomial.eval x g = 0) ∧ n = liftSol (m+1) 2 x) ∧
        n (varWire (m+1) 2 0) = (e:ℤ) := by
    change linH _ _ S (recordX P (arity m) ℚ false e n) ∧
      reads P _ _ (fun t => recordX P (arity m) ℚ t e n) ↔ _
    rw [reads_iff,record_closed,lin_scale _ _ _ _ (-1/17) h₀ (by norm_num),
        show reweight (arity m) false n = n from rfl,linH_iff _ 2 S hS]
  simp_rw [hh]
  constructor
  · rintro ⟨n,⟨x,hx,rfl⟩,h⟩
    rw [liftSol_varWire] at h
    exact ⟨x,h,hx⟩
  · rintro ⟨x,h,hx⟩
    exact ⟨_,⟨x,hx,rfl⟩,(liftSol_varWire (m+1) 2 x 0).trans h⟩


theorem re_system (W : ℕ → Prop) (hW : REPred W) :
    ∃ m, ∃ S : Finset (MvPolynomial (Fin (m+1)) ℤ),
      (∀ g ∈ S, g.totalDegree ≤ 2) ∧
      ∀ e : ℕ, W e ↔ ∃ x : Fin (m+1) → ℤ, x 0 = e ∧ ∀ g ∈ S, MvPolynomial.eval x g = 0 := by
  classical
  obtain ⟨m,Q,hd,h⟩ := DprmCore.dprm_quad' 1 _ (DprmCore.rePred_fin1 hW)
  let φ : Fin 1 ⊕ Fin m → Fin (m+1) := Sum.elim (fun _ => 0) Fin.succ
  refine ⟨m,Q.toFinset.image (MvPolynomial.rename φ),?_,?_⟩
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hd q (List.mem_toFinset.mp hq))
  intro e
  let u := fun _ : Fin 1 => e
  refine (h u).trans ?_
  simp only [Finset.forall_mem_image,List.mem_toFinset,MvPolynomial.eval_rename]
  constructor
  · rintro ⟨v,hv⟩
    let x := Fin.cons (α:=fun _ => ℤ) (e:ℤ) v
    have he : x ∘ φ = Sum.elim (fun i => (u i:ℤ)) v := by
      funext i
      cases i <;> simp [x,φ,u]
    exact ⟨x,by simp [x],by rw [he];exact hv⟩
  · rintro ⟨x,h₀,hx⟩
    let v := fun j : Fin m => x j.succ
    have he : x ∘ φ = Sum.elim (fun i => (u i:ℤ)) v := by
      funext i
      cases i <;> simp [φ,u,v,h₀]
    rw [he] at hx
    exact ⟨v,hx⟩

/-- A uniform order even for arbitrary recursively enumerable inputs.
No completeness hypothesis is needed. -/
theorem realize (W : ℕ → Prop) (hW : REPred W) :
    ∃ k, ∃ U : Rule, ∀ (K : Type) [Field K] [NumberField K],
      ¬P.p ∣ finrank ℚ K → sizeOK P K → ∀ e,
        W e ↔ ∃ x ∈ order P k K U, ∃ y ∈ order P k K U, curve P e x y := by
  obtain ⟨m,S,hS,he⟩ := re_system W hW
  exact ⟨arity m,gate P m S,fun K _ _ hp hs e => (he e).trans
    ((gate_iff P m S hS e).symm.trans (over_field P _ K _ hp hs e))⟩

end SexticDescent
end

open SexticDescent


theorem Conjectures.CenterManuscripts.SexticFieldNormalization : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∀ N : ℕ, Nat.Prime N → 5 ≤ N → N ≠ 11 → N ≠ 53 → let d : ℤ := 17*(2^N-1); ∀ a b : ℤ, d ∣ 7*a-45000 → d ∣ 7*b-27000 → ∀ p : ℕ, Nat.Prime p → ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K], let h := Module.finrank ℚ K; ¬ p ∣ h → (Odd h ∨ 7^h < 2^(N-1)) → let T := (RatFunc.X : RatFunc K); let inc := algebraMap K (RatFunc K); let int := fun a : RatFunc K => ∃ k : K, IsIntegral ℤ k ∧ inc k = a; let rat := fun a : RatFunc K => ∃ f g : Polynomial ℤ, g ≠ 0 ∧ a = Polynomial.aeval T f / Polynomial.aeval T g; let B := Algebra.adjoin ℤ (insert T (insert (Polynomial.aeval T F)⁻¹ {a | int a})); let sol := fun (e : ℕ) (x y : RatFunc K) => (let U : Polynomial (RatFunc K) := Polynomial.X; let V := (U-1)*(U-2); Polynomial.resultant (V^2*(U^2+Polynomial.C ((d:RatFunc K)*e)*U+1)-Polynomial.C (a+d*x)*U) (V^3-Polynomial.C (b+d*y)*U) = 0); ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ k : K, inc k ∈ A ↔ IsIntegral ℤ k) ∧ IsFractionRing A (RatFunc K) ∧ A ≤ B ∧ (∀ z : RatFunc K, IsIntegral A z ↔ z ∈ B) ∧ (∀ e : ℕ, ∃ x ∈ B, ∃ y ∈ B, sol e x y) ∧ (∀ e : ℕ, ∀ x y, int x → int y → ¬ sol e x y) ∧ (∀ e : ℕ, ∀ x ∈ A, ∀ y ∈ A, sol e x y → rat x ∧ rat y) ∧ ∀ e : ℕ, (W e ↔ ∃ x ∈ A, ∃ y ∈ A, sol e x y)) := by
  intro W hW N hN h5 h11 h53 d a b ha hb p hp
  let P : SexticDescent.Param := ⟨⟨N,hN,h5,h11,h53,a,b,ha,hb⟩,p,hp⟩
  obtain ⟨k,U,h⟩ := realize P W hW.1
  refine ⟨D P k,(primitive P k).ne_zero,?_⟩
  intro K _ _ hK hn hs
  refine ⟨order P k K U,(small_fg P k K U).map (embed P k K),small_constants P k K U,
    fraction P k K U _ le_rfl,?_,?_,?_,?_,?_,h K hn hs⟩
  · exact (small_le P k K U).trans (full_eq P k K).ge
  · intro z
    exact (normalized P k K U z).trans (by rw [← full_eq];rfl)
  · intro e
    change ∃ x ∈ full P k K, ∃ y ∈ full P k K, curve P e x y
    rw [full_eq]
    exact all_large P k K e
  · rintro e _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact no_constant P K hs e ⟨x,hx⟩ ⟨y,hy⟩
  · intro e x hx y hy he
    have r := lift_small P k K U hn hs e x y hx hy he
    exact ⟨r.1,r.2.1⟩
