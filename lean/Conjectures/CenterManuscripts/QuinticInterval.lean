import Mathlib
import Conjectures.CenterManuscripts.QuinticNormalParameter

/- All intermediate rings and their points on the fixed quintic.
Motivated by the two branches in Section 4 of Taoyu Zhu's preprint
https://hexagonmath.org/2612.06963v1. We use a seventh-order
contact and a separated set of six coefficients to realize the
quadratic Veronese map. The subring construction also detects
submodules containing no point of the affine Veronese image. -/
namespace OrderIncidence
noncomputable section
open Polynomial

/- Reciprocal Eisenstein, followed by an affine change of variable. -/
lemma reciprocal (p : ℕ) [Fact p.Prime] {f : ℤ[X]}
    (ho : f.eval 0 = 1) (hd : 0 < f.natDegree)
    (hu : f.map (Int.castRingHom (ZMod p)) = 1)
    (hp : ¬ (p:ℤ)^2 ∣ f.leadingCoeff) : Irreducible f := by
  let j := Int.castRingHom (ZMod p)
  have step (a : ℤ[X]) (ha : a ∣ f) (hn : ¬ IsUnit a) : (p:ℤ) ∣ a.leadingCoeff := by
    have he : a.natDegree ≠ 0 := by
      intro hz
      have eu : IsUnit (a.eval 0) := by
        apply isUnit_of_dvd_one
        rw [← ho]
        exact map_dvd (evalRingHom (0:ℤ)) ha
      apply hn
      rw [eq_C_of_natDegree_eq_zero hz, isUnit_C, coeff_zero_eq_eval_zero]
      exact eu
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

def affine : ℤ[X] := 1 + C 34 * X

def changeVar (t : ℤ) (ht : t ≠ 0) : ℚ[X] ≃+* ℚ[X] := by
  let a : ℚ[X] := 1 + C (t:ℚ) * X
  let b : ℚ[X] := (X - 1) * C (1/(t:ℚ))
  have inv : a.comp b = X ∧ b.comp a = X := by
    simp only [a,b, add_comp, sub_comp, mul_comp, X_comp, C_comp, one_comp]
    have e : (C (t:ℚ) * C (1/(t:ℚ))) = 1 := by rw [← C_mul]; simp [ht]
    constructor
    · linear_combination (X - 1) * e
    · linear_combination X * e
  exact { (compRingHom a) with
    invFun := compRingHom b
    left_inv := fun f => by
      change (f.comp a).comp b = f
      rw [comp_assoc, inv.1, comp_X]
    right_inv := fun f => by
      change (f.comp b).comp a = f
      rw [comp_assoc, inv.2, comp_X] }

lemma affine_prime {f : ℤ[X]} {t : ℤ} (ht : t ≠ 0) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hs : (f.comp (1+C t*X)).IsPrimitive) :
    Prime (f.comp (1+C t*X)) := by
  apply Irreducible.prime
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hs).mpr
  rw [map_comp,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,map_X,map_C]
  exact Irreducible.map (changeVar _ ht)
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi)

lemma scaled {f : ℤ[X]} (ho : f.eval 0 = 1) (hi : Irreducible f)
    (hc : IsCoprime (f.eval 1) (f.leadingCoeff * 34 ^ f.natDegree)) :
    Prime (f.comp affine) := by
  have hp : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro n h
    apply isUnit_of_dvd_one
    simpa only [coeff_zero_eq_eval_zero,ho] using (C_dvd_iff_dvd_coeff _ _).mp h 0
  have hs : (f.comp affine).IsPrimitive := by
    have hlt : (1 : ℤ[X]).degree < (C 34 * X : ℤ[X]).degree := by
      apply degree_lt_degree
      rw [natDegree_one,natDegree_C_mul_X _ (by decide)]
      decide
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro n h
    apply hc.isUnit_of_dvd'
    · have := (C_dvd_iff_dvd_coeff _ _).mp h 0
      simpa [coeff_zero_eq_eval_zero, eval_comp, affine] using this
    · have ht : (affine.natDegree ≠ 0) := by
        unfold affine
        rw [natDegree_add_eq_right_of_degree_lt hlt, natDegree_C_mul_X _ (by decide)]
        decide
      have hm : n ∣ (f.comp affine).leadingCoeff := (C_dvd_iff_dvd_coeff _ _).mp h _
      rw [leadingCoeff_comp ht] at hm
      simpa only [affine,leadingCoeff_add_of_degree_lt hlt,leadingCoeff_mul,
        leadingCoeff_C,leadingCoeff_X,mul_one] using hm
  exact affine_prime (by decide : (34:ℤ) ≠ 0) hp hi hs

def P : ℤ[X] := 1+(1+X)^7*(1+C 3*X)
def G := P.comp (1+C 68 * X)
def F (n : ℕ) : ℤ[X] := (1 + (C 68 * X^(n+1) - C 34 * X^n) : ℤ[X]).comp affine
def D : ℤ[X] := G * F 8 * F 10

lemma helperP : ∃ a : ℤ[X], a.natDegree ≤ 7 ∧ P = C 3*X^8+C 2*a := by
  refine ⟨1+5*X+21*X^2+49*X^3+70*X^4+63*X^5+35*X^6+11*X^7,?_,?_⟩
  · compute_degree
  · rw [P,map_ofNat,map_ofNat];ring

lemma primeP : P.IsPrimitive ∧ Irreducible P := by
  obtain ⟨a,ha,e⟩ := helperP
  have d : (C 2 * a).natDegree < (C 3 * X^8 : ℤ[X]).natDegree := by
    rw [natDegree_C_mul_X_pow _ _ (by decide)]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have l : P.leadingCoeff = 3 := by
    rw [e,leadingCoeff_add_of_degree_lt' (degree_lt_degree d),leadingCoeff_C_mul_X_pow]
  have n : P.natDegree = 8 := by
    rw [e,natDegree_add_eq_left_of_natDegree_lt d,natDegree_C_mul_X_pow _ _ (by decide)]
  have o : P.coeff 0 = 2 := by rw [coeff_zero_eq_eval_zero,P]; norm_num
  have hp : P.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro m h
    have t := (C_dvd_iff_dvd_coeff _ _).mp h
    have hl : m ∣ P.leadingCoeff := t _
    rw [l] at hl
    exact (show IsCoprime (2:ℤ) 3 from Int.isCoprime_iff_nat_coprime.mpr (by decide)).isUnit_of_dvd'
      (o ▸ t 0) hl
  refine ⟨hp,IsEisensteinAt.irreducible (𝓟:=Ideal.span ({2}:Set ℤ)) ?_ ?_ hp (by omega)⟩
  · constructor
    · rw [l,Ideal.mem_span_singleton]; decide
    · intro i hi
      rw [e,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_add,coeff_C_mul,
        Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    · rw [o,Ideal.span_singleton_pow,Ideal.mem_span_singleton]; decide
  · exact (Ideal.span_singleton_prime (by decide)).mpr
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)

lemma primeG : Prime G := by
  apply affine_prime (by decide : (68:ℤ) ≠ 0) primeP.1 primeP.2
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro m h
  have ev (i : ℤ) : m ∣ eval i (P.comp (1+C 68*X)) := by
    simpa only [coe_evalRingHom,eval_C] using map_dvd (evalRingHom i) h
  apply IsCoprime.isUnit_of_dvd' _ (ev 0) (ev 1)
  rw [Int.isCoprime_iff_nat_coprime]
  norm_num [P,eval_comp]

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

lemma primeF (n : ℕ) (hn : n ≠ 0) : Prime (F n) := by
  have lt : (C 34 * X^n : ℤ[X]).natDegree < (C 68 * X^(n+1) : ℤ[X]).natDegree := by
    rw [natDegree_C_mul_X_pow _ _ (by decide),natDegree_C_mul_X_pow _ _ (by decide)]
    omega
  have lp : (1 : ℤ[X]).natDegree < (C 68 * X^(n+1) - C 34 * X^n : ℤ[X]).natDegree := by
    rw [natDegree_one,natDegree_sub_eq_left_of_natDegree_lt lt,
      natDegree_C_mul_X_pow _ _ (by decide)]
    omega
  have lc : (1+(C 68 * X^(n+1) - C 34 * X^n) : ℤ[X]).leadingCoeff = 68 := by
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree lp),
      leadingCoeff_sub_of_degree_lt (degree_lt_degree lt),leadingCoeff_C_mul_X_pow]
  unfold F
  apply scaled (by simp [hn])
  · apply reciprocal 17 (by simp [hn])
    · rw [natDegree_add_eq_right_of_natDegree_lt lp,natDegree_sub_eq_left_of_natDegree_lt lt,
        natDegree_C_mul_X_pow _ _ (by decide)]
      omega
    · have h : ((68 : ℤ) : ZMod 17) = 0 := by decide
      have k : ((34 : ℤ) : ZMod 17) = 0 := by decide
      simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_sub,
        map_C, Int.coe_castRingHom,h,k,C_0,zero_mul,sub_zero,add_zero]
    · rw [lc]
      decide
  · rw [lc]
    norm_num
    apply IsCoprime.mul_right _ (IsCoprime.pow_right _)
    all_goals rw [Int.isCoprime_iff_nat_coprime]; decide

lemma d_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero primeG.ne_zero
  (primeF 8 (by decide)).ne_zero) (primeF 10 (by decide)).ne_zero

abbrev K := RatFunc ℚ
def emb : ℤ[X] →+* K := (aeval (R:=ℤ) (RatFunc.X : K)).toRingHom
lemma emb_inj : Function.Injective emb := by
  let _ : Algebra ℚ K := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  exact transcendental_iff_injective.mp (RatFunc.transcendental_X.restrictScalars
    (FaithfulSMul.algebraMap_injective ℤ ℚ))
lemma nz : emb D ≠ 0 := fun h => d_ne (emb_inj (h.trans (map_zero emb).symm))

def B : Subalgebra ℤ K := Algebra.adjoin ℤ {RatFunc.X,(emb D)⁻¹}

lemma fg : B.FG :=
  Subalgebra.fg_def.mpr ⟨_,(Set.finite_singleton _).insert _,rfl⟩

def S : B := ⟨RatFunc.X,Algebra.subset_adjoin (Set.mem_insert _ _)⟩

local instance : Algebra ℤ[X] B := (aeval (R:=ℤ) S).toRingHom.toAlgebra

abbrev j : ℤ[X] →+* B := algebraMap ℤ[X] B

lemma j_val (a : ℤ[X]) : (j a : K) = emb a := by
  change B.val (aeval S a) = aeval RatFunc.X a
  rw [← aeval_algHom_apply]
  rfl

lemma j_inj : Function.Injective j := by
  intro a b h
  apply emb_inj
  rw [← j_val,← j_val,h]

lemma jC (a : ℤ) : j (C a) = a := by
  change aeval S (C a) = _
  rw [aeval_C]
  simp

lemma jX : j X = S := aeval_X _

lemma clear_power (x : K) (hx : x ∈ B) : ∃ n : ℕ, ∃ a : ℤ[X], x * emb D ^ n = emb a := by
  unfold B at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with rfl|h
    · exact ⟨0,X,by rw [pow_zero,mul_one]; exact (aeval_X _).symm⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨1,1, by rw [pow_one, inv_mul_cancel₀ nz, map_one]⟩
  | algebraMap z =>
    exact ⟨0,C z,by rw [pow_zero,mul_one];exact (aeval_C _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,a,ha⟩ := hx
    obtain ⟨m,b,hb⟩ := hy
    refine ⟨n+m,a*D^m+b*D^n,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n,a,ha⟩ := hx
    obtain ⟨m,b,hb⟩ := hy
    refine ⟨n+m,a*b,?_⟩
    rw [map_mul,← ha,← hb,pow_add]
    ring

local instance loc : IsLocalization.Away D B := by
  apply IsLocalization.Away.mk
  · let v : B := ⟨(emb D)⁻¹, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
    refine IsUnit.of_mul_eq_one v ?_
    apply Subtype.ext
    change (j D : K) * (emb D)⁻¹ = 1
    rw [j_val,mul_inv_cancel₀ nz]
  · intro x
    obtain ⟨n,a,h⟩ := clear_power x x.property
    refine ⟨n,a,Subtype.ext ?_⟩
    change (x:K) * (j D : K)^n = (j a : K)
    rw [j_val,j_val,h]
  · intro a b h
    exact ⟨0,congrArg (D^0 * ·) (j_inj h)⟩

local instance normal : IsIntegrallyClosed B :=
  isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors d_ne)

lemma fractions : IsFractionRing B K := by
  let L := Subfield.closure (B : Set K)
  have hX : RatFunc.X ∈ L := Subfield.subset_closure S.property
  have poly (p : ℚ[X]) : algebraMap ℚ[X] K p ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X]
      apply L.mul_mem _ (L.pow_mem hX n)
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] K]
      simp
  apply IsFractionRing.of_field
  intro w
  have h : w ∈ L := by
    induction w using RatFunc.induction_on with
    | f a b _ => exact L.div_mem (poly a) (poly b)
  obtain ⟨u,hu,v,hv,e⟩ := Subfield.mem_closure_iff.mp h
  have le : Subring.closure (B:Set K) ≤ B.toSubring := Subring.closure_le.mpr (fun _ t => t)
  exact ⟨⟨u,le hu⟩,⟨v,le hv⟩,e.symm⟩

def Z : B := 1 + 34 * S
def g : Bˣ := (IsLocalization.Away.isUnit_of_dvd (S:=B) D (r:=G)
  (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).unit
def f : Bˣ := (IsLocalization.Away.isUnit_of_dvd (S:=B) D (r:=F 8)
  (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).unit
def h : Bˣ := (IsLocalization.Away.isUnit_of_dvd (S:=B) D (r:=F 10)
  (dvd_mul_left _ _)).unit

lemma gj : (g:B) = j G := rfl
lemma fj : (f:B) = j (F 8) := rfl
lemma hj : (h:B) = j (F 10) := rfl

variable {R : Type} [CommRing R]


lemma evalG [Algebra ℤ R] (s : R) :
    aeval s G = 1+256*(1+34*s)^7*(3*(1+34*s)-1) := by
  simp [G,P,map_ofNat]
  ring

lemma evalF [Algebra ℤ R] (s : R) (n : ℕ) : aeval s (F n) = 1+34*(1+34*s)^n*(2*(1+34*s)-1) := by
  simp [F,affine,pow_add,map_ofNat]
  ring

lemma gval : (g:B) = 1 + 256 * Z^7 * (3*Z-1) := by
  rw [gj]
  change aeval S G = _
  exact evalG S
lemma fval : (f:B) = 1 + 34 * Z^8 * (2*Z-1) := by
  rw [fj]
  change aeval S (F 8) = _
  exact evalF S 8
lemma hval : (h:B) = 1 + 34 * Z^10 * (2*Z-1) := by
  rw [hj]
  change aeval S (F 10) = _
  exact evalF S 10

def liftAt (s : R) (hu : IsUnit (aeval s D)) : B →+* R :=
  IsLocalization.Away.lift D (g:=(aeval s).toRingHom) hu

lemma liftS (s : R) (hu : IsUnit (aeval s D)) : liftAt s hu S = s := by
  unfold liftAt
  rw [← jX]
  exact (IsLocalization.Away.lift_eq D (g:=(aeval s).toRingHom) hu X).trans (aeval_X s)
lemma reduce (p : ℕ) [Fact p.Prime] : Nonempty (B →+* ZMod p) := by
  by_cases he : (34 : ZMod p) = 0
  · refine ⟨liftAt 0 ?_⟩
    rw [D,map_mul,map_mul,evalG,evalF,evalF,he]
    simp only [zero_mul,add_zero,one_pow,one_add_mul]
    apply isUnit_iff_ne_zero.mpr
    intro a
    have : (1 : ZMod p) = 0 := by linear_combination 166 * he - 11 * a
    exact one_ne_zero this
  · let s := -(34:ZMod p)⁻¹
    have hz : 1 + 34*s = 0 := by simp [s,he]
    refine ⟨liftAt s ?_⟩
    rw [D,map_mul,map_mul,evalG,evalF,evalF,hz]
    simp

lemma no17 : ¬IsUnit (17:B) := by
  obtain ⟨e⟩ := reduce 17
  intro h17
  have ht := h17.map e
  rw [map_ofNat,show (17:ZMod 17) = 0 by decide] at ht
  exact ht.ne_zero rfl

lemma constants (q : ℚ) (ha : algebraMap ℚ K q ∈ B) : ∃ z : ℤ, q = z := by
  let v : B := ⟨_,ha⟩
  have hv : v * q.den = (q.num : B) := by
    apply Subtype.ext
    change algebraMap ℚ K q * (q.den : K) = (q.num : K)
    have he := congrArg (algebraMap ℚ K) (Rat.num_div_den q)
    rw [map_div₀,map_intCast,map_natCast] at he
    rw [← he,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  have hd : q.den = 1 := by
    by_contra hn
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd hn
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨e⟩ := reduce p
    have he := congrArg e hv
    rw [map_mul,map_natCast,map_intCast,(ZMod.natCast_eq_zero_iff _ _).mpr dp,mul_zero] at he
    have ht := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he.symm)
    exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ht dp)
  exact ⟨q.num,by simpa [hd] using (Rat.num_div_den q).symm⟩

/-- Strip the part supported on a prime without choosing a factorization. -/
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

def chart (k n m : ℤ) : Bˣ := g^k * f^n * h^m

lemma chart_add (k n m k' n' m' : ℤ) :
    chart (k+k') (n+n') (m+m') = chart k n m * chart k' n' m' := by
  unfold chart
  rw [zpow_add,zpow_add,zpow_add]
  ac_rfl

lemma chart_clear (n : ℕ) : (chart n n n : B) = j D ^ n := by
  simp only [chart,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,gj,fj,hj,D,map_mul,mul_pow]

theorem factor {u : B} (hd : u ∣ 4) :
    ∃ c : ℤ, c ∣ 4 ∧ ∃ k n m : ℤ, u = c * (chart k n m : B) := by
  obtain ⟨v,hv⟩ := hd
  obtain ⟨i,a,ha⟩ := IsLocalization.Away.surj D u
  obtain ⟨l,b,hb⟩ := IsLocalization.Away.surj D v
  change u * j D ^ i = j a at ha
  change v * j D ^ l = j b at hb
  let N := i+l
  have hab : a*b = G^N * (F 8^N * (F 10^N * C 4)) := by
    apply j_inj
    rw [map_mul,← ha,← hb]
    have er : G^N * (F 8^N * (F 10^N * C 4)) = C 4 * D^N := by
      rw [D,mul_pow,mul_pow]; ac_rfl
    rw [er,map_mul,jC,map_pow,show N=i+l from rfl,pow_add]
    norm_num
    rw [hv]; ring
  obtain ⟨k,d,hd,ek⟩ := peel primeG (show a ∣ _ from ⟨b,hab.symm⟩)
  obtain ⟨n,e,he,en⟩ := peel (primeF 8 (by decide)) hd
  obtain ⟨m,r,hr,em⟩ := peel (primeF 10 (by decide)) he
  have er : r.natDegree = 0 := Nat.eq_zero_of_le_zero
    (by simpa using natDegree_le_of_dvd hr (by simp))
  rw [eq_C_of_natDegree_eq_zero er] at hr em
  refine ⟨r.coeff 0,?_,k-(i:ℤ),n-(i:ℤ),m-(i:ℤ),?_⟩
  · simpa only [coe_evalRingHom,eval_C] using map_dvd (evalRingHom (0:ℤ)) hr
  · apply mul_right_cancel₀ (pow_ne_zero i (show j D ≠ 0 from
      fun h0 => d_ne (j_inj (h0.trans (map_zero j).symm))))
    rw [ha,← chart_clear,mul_assoc,← Units.val_mul,← chart_add,sub_add_cancel,
      sub_add_cancel,sub_add_cancel]
    rw [ek,en,em]
    simp only [map_mul,map_pow,jC,chart,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,gj,fj,hj]
    ac_rfl

/- Three evaluations on the normalization. The first two glue the branches
Z = 0 and 2 Z = 1. The last remembers the order-twenty jet at Z = 0. -/
def atZero : B →+* ℚ := liftAt (-(1/34)) (by
  rw [D,map_mul,map_mul,evalG,evalF,evalF]
  norm_num)

lemma atZero_Z : atZero Z = 0 := by
  unfold Z atZero
  rw [map_add,map_one,map_mul,map_ofNat,liftS]
  norm_num


def atTwo : B →+* ℝ := liftAt (-(1/68)) (by
  rw [D,map_mul,map_mul,evalG,evalF,evalF]
  norm_num)

lemma liftZ (s : R) (hu : IsUnit (aeval s D)) : liftAt s hu Z = 1+34*s := by
  rw [Z,map_add,map_one,map_mul,map_ofNat,liftS]

lemma atTwo_Z : atTwo Z = 1/2 := by
  unfold atTwo
  rw [liftZ]; norm_num

lemma images : atTwo g = 2 ∧ atTwo f = 1 ∧ atTwo h = 1 := by
  rw [gval,fval,hval]
  norm_num only [atTwo.map_mul,atTwo.map_add,atTwo.map_sub,atTwo.map_one,atTwo.map_pow,map_ofNat,atTwo_Z]
  norm_num

abbrev Jet := AdjoinRoot (X^21 : ℚ[X])
abbrev trunc : ℚ[X] →+* Jet := AdjoinRoot.mk _
def z : Jet := trunc X
abbrev scalar : ℚ →+* Jet := trunc.comp C

lemma z21 : z^21 = 0 := by
  unfold z
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma kill (n : ℕ) (hn : 21 ≤ n) : z^n = 0 := pow_eq_zero_of_le hn z21

lemma invert {a : Jet} (hd : z ∣ a) : IsUnit (1+a) := by
  obtain ⟨w,rfl⟩ := hd
  exact IsNilpotent.isUnit_one_add ⟨21,by rw [mul_pow,z21,zero_mul]⟩

lemma sc34 : (34:Jet) * scalar (1/34) = 1 := by
  rw [← map_ofNat scalar 34,← map_mul]
  norm_num

lemma sc17 : IsUnit (17:Jet) := by
  rw [← map_ofNat scalar 17]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (17:ℚ) ≠ 0)).map scalar

def center : Jet := (z-1) * scalar (1/34)
lemma center_eq : 1+34*center = z := by
  unfold center
  linear_combination (z-1) * sc34

def jet : B →+* Jet := liftAt center (by
  rw [D,map_mul,map_mul,evalG,evalF,evalF,center_eq]
  refine IsUnit.mul (IsUnit.mul (invert ?_) (invert ?_)) (invert ?_)
  all_goals exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self z (by decide)) _) _)

lemma jet_Z : jet Z = z := by
  unfold Z jet
  rw [map_add,map_one,map_mul,map_ofNat,liftS,center_eq]

lemma scalar_C (q : ℚ) : trunc (C q) = scalar q := rfl

abbrev V := Fin 6 → ℚ
/-- Only the primes two and seventeen are inverted in the coefficient ring. -/
def O : Subalgebra ℤ ℚ := Algebra.adjoin ℤ ({1/34} : Set ℚ)
abbrev Lattice := Fin 6 → O
abbrev Spaces := Submodule O Lattice
abbrev Space := Submodule O V

lemma scale_mem : (1/34:ℚ) ∈ O := Algebra.subset_adjoin (Set.mem_singleton _)

lemma half_scale : (1/17:ℚ) ∈ O := by
  rw [show (1/17:ℚ)=2*(1/34) by norm_num]
  exact O.mul_mem (by simp) scale_mem

lemma zeroPoly (p : ℤ[X]) : atZero (j p) ∈ O := by
  have h : atZero S = -(1/34) := liftS _ _
  induction p using Polynomial.induction_on' with
  | add x y hx hy => rw [map_add,map_add];exact O.add_mem hx hy
  | monomial n m =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,jC,jX,map_mul,map_pow,map_intCast,h]
    exact O.mul_mem (O.intCast_mem _) (O.pow_mem (O.neg_mem scale_mem) _)

lemma zeroLoc (b : B) : atZero b ∈ O := by
  obtain ⟨n,a,ha⟩ := clear_power _ b.property
  have hb : b * j D ^ n = j a := by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul,Subalgebra.coe_pow,j_val] using ha
  have hd : atZero (j D) = 1 := by
    rw [D,j.map_mul,j.map_mul,← gj,← fj,← hj,gval,fval,hval]
    norm_num [atZero_Z]
  have e := congrArg atZero hb
  rw [map_mul,map_pow,hd,one_pow,mul_one] at e
  exact e.symm ▸ zeroPoly a

lemma stable {L : Space} {v : V} (q : ℚ) (hq : q ∈ O) (h : v ∈ L) : q • v ∈ L :=
  L.smul_mem (⟨q,hq⟩ : O) h

def inc : Lattice →ₗ[O] V where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inc_inj : Function.Injective inc := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

def label (n m : ℤ) : Lattice :=
  ![1,(n:O),(m:O),(n:O)^2,(n:O)*m,(m:O)^2]


def coords (p : ℚ[X]) : V :=
  ![-p.coeff 0/65536,
    -(6*p.coeff 0+p.coeff 1)/17408,
    -(48*p.coeff 0+14*p.coeff 1+4*p.coeff 2+p.coeff 3)/17408,
    -(21*p.coeff 0+5*p.coeff 1+p.coeff 2)/1156,
    -(156*p.coeff 0+50*p.coeff 1+16*p.coeff 2+5*p.coeff 3+p.coeff 4)/2312,
    (624*p.coeff 0+200*p.coeff 1+64*p.coeff 2+20*p.coeff 3+4*p.coeff 4-p.coeff 6)/1156]

def quadratic (n m : ℤ) : V :=
  ![1,(n:ℚ),(m:ℚ),(n:ℚ)^2,(n:ℚ)*m,(m:ℚ)^2]

lemma coords_zero : coords 0 = 0 := by
  funext i
  fin_cases i <;> norm_num [coords]

lemma coords_add (p q : ℚ[X]) : coords (p+q) = coords p + coords q := by
  funext i
  fin_cases i <;> norm_num [coords,coeff_add] <;> ring

lemma coords_mul (a : ℚ) (p : ℚ[X]) : coords (C a * p) = a • coords p := by
  funext i
  fin_cases i <;> norm_num [coords,coeff_C_mul] <;> ring

lemma coords_unique {p q : ℚ[X]} (e : z^14 * trunc p = z^14 * trunc q) :
    coords p = coords q := by
  have h : trunc (X^14 * (p-q)) = 0 := by
    rw [map_mul,map_sub,map_pow,mul_sub]
    exact sub_eq_zero.mpr e
  have d : X^21 ∣ X^14 * (p-q) := AdjoinRoot.mk_eq_zero.mp h
  rw [show (21:ℕ) = 14+7 by decide,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero 14 X_ne_zero),X_pow_dvd_iff] at d
  have t (i : ℕ) (hi : i < 7) : p.coeff i = q.coeff i :=
    sub_eq_zero.mp (by simpa only [coeff_sub] using d i hi)
  unfold coords
  rw [t 0 (by decide),t 1 (by decide),t 2 (by decide),t 3 (by decide),t 4 (by decide),
    t 6 (by decide)]

variable (L : Space)

def Good (v : B) : Prop :=
  atTwo v = (atZero v : ℝ) ∧
    ∃ p : ℚ[X], coords p ∈ L ∧ jet v = scalar (atZero v) + z^14 * trunc p

lemma simple {v : B} {r : ℚ} (a : atZero v = r) (b : atTwo v = r)
    (c : jet v = scalar r) : Good L v := by
  refine ⟨by rw [a,b],0,by rw [coords_zero];exact L.zero_mem,?_⟩
  rw [a,c,map_zero,mul_zero,add_zero]

lemma good_add {v w : B} (hv : Good L v) (hw : Good L w) : Good L (v+w) := by
  obtain ⟨a,p,hp,ep⟩ := hv
  obtain ⟨b,q,hq,eq⟩ := hw
  refine ⟨?_,p+q,by rw [coords_add];exact L.add_mem hp hq,?_⟩
  · rw [atTwo.map_add,a,b,atZero.map_add,Rat.cast_add]
  · rw [jet.map_add,ep,eq,atZero.map_add,scalar.map_add,trunc.map_add]
    ring

lemma good_mul {v w : B} (hv : Good L v) (hw : Good L w) : Good L (v*w) := by
  obtain ⟨a,p,hp,ep⟩ := hv
  obtain ⟨b,q,hq,eq⟩ := hw
  refine ⟨?_,C (atZero v)*q + C (atZero w)*p,
    by rw [coords_add,coords_mul,coords_mul];exact L.add_mem (stable _ (zeroLoc v) hq) (stable _ (zeroLoc w) hp),?_⟩
  · rw [atTwo.map_mul,a,b,atZero.map_mul,Rat.cast_mul]
  · rw [jet.map_mul,ep,eq,atZero.map_mul,scalar.map_mul,trunc.map_add,trunc.map_mul,
      trunc.map_mul,scalar_C,scalar_C]
    linear_combination (trunc p * trunc q) * kill 28 (by decide)

def A : Subalgebra ℤ K := by
  refine { add_mem' := ?_
           carrier := {x | ∃ v : B, (v:K) = x ∧ Good L v}
           mul_mem' := ?_
           zero_mem' := ⟨0,rfl,simple L (r:=0) (by simp) (by simp) (by simp)⟩
           one_mem' := ⟨1,rfl,simple L (r:=1) (by simp) (by simp) (by simp)⟩
           algebraMap_mem' := ?_ }
  · rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact ⟨v*w,rfl,good_mul L hv hw⟩
  · rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact ⟨v+w,rfl,good_add L hv hw⟩
  · intro r
    exact ⟨r,by simp,simple L (r:=r) (by simp) (by simp) (by simp)⟩

lemma subring : A L ≤ B := by
  rintro _ ⟨v,rfl,_⟩
  exact v.property

lemma mem (v : B) : (v:K) ∈ A L ↔ Good L v := by
  constructor
  · rintro ⟨w,e,hw⟩
    rwa [← show w=v from Subtype.ext e]
  · exact fun h => ⟨v,rfl,h⟩

def conductor : B := Z^21 * (2*Z-1)

lemma gen : conductor ≠ 0 := by
  let e : B →+* ℚ := liftAt 0 (by
    rw [D,map_mul,map_mul,evalG,evalF,evalF]
    norm_num)
  have ee : e Z = 1 := by unfold e; rw [liftZ]; norm_num
  intro he
  have ht := congrArg e he
  rw [conductor,map_mul,map_pow,map_sub,map_mul,map_ofNat,map_one,map_zero,ee] at ht
  norm_num at ht

lemma branch_zero : atZero conductor = 0 ∧ atTwo conductor = 0 ∧ jet conductor = 0 := by
  unfold conductor
  refine ⟨?_,?_,?_⟩
  · rw [map_mul,map_pow,atZero_Z,zero_pow (by decide),zero_mul]
  · rw [atTwo.map_mul,atTwo.map_sub,atTwo.map_mul,atTwo_Z,map_ofNat,
      atTwo.map_one]; norm_num
  · rw [map_mul,map_pow,jet_Z,z21,zero_mul]

lemma cond_mem (v : K) (hv : v ∈ B) : (conductor:K)*v ∈ A L := by
  let w : B := ⟨v,hv⟩
  apply (mem L (conductor*w)).mpr
  obtain ⟨e₁,e₂,e₃⟩ := branch_zero
  apply simple L (r:=0)
  · rw [map_mul,e₁,zero_mul]
  · rw [atTwo.map_mul,e₂,zero_mul,Rat.cast_zero]
  · rw [map_mul,e₃,zero_mul,map_zero]

/-- All three images contain the same inverse of 34, lifted inside the order. -/
lemma inverseScale : ∃ u : B, atZero u = 1/34 ∧ atTwo u = 1/34 ∧ jet u = scalar (1/34) := by
  have dz : (34:B) ∣ Z-1 := ⟨S,by rw [Z,add_sub_cancel_left]⟩
  have dv (n : ℕ) : (34:B) ∣ Z^n-1 := by
    simpa only [one_pow] using dz.trans (sub_dvd_pow_sub_pow Z 1 n)
  have dh : (34:B) ∣ 1-conductor := by
    rw [show 1-conductor = (Z^21-1)-2*(Z^22-1) by unfold conductor;ring]
    exact dvd_sub (dv 21) (dvd_mul_of_dvd_right (dv 22) _)
  obtain ⟨u,eu⟩ := dh
  obtain ⟨e₁,e₂,e₃⟩ := branch_zero
  refine ⟨u,?_,?_,?_⟩
  · have t := congrArg atZero eu
    rw [map_sub,map_one,e₁,map_mul,map_ofNat] at t
    linarith
  · have t := congrArg atTwo eu
    rw [atTwo.map_sub,atTwo.map_one,e₂,atTwo.map_mul,map_ofNat] at t
    linarith
  · have t := congrArg jet eu
    rw [map_sub,map_one,e₃,map_mul,map_ofNat,sub_zero] at t
    exact (IsUnit.of_mul_eq_one _ sc34).mul_left_cancel (t.symm.trans sc34.symm)

lemma integral_binom {v a : K} {n d : ℕ} (hn : d < n)
    (ha : a ∈ A L) (hv : v^n - a*v^d ∈ A L) : IsIntegral (A L) v := by
  let r : A L := ⟨a,ha⟩
  let b : A L := ⟨v^n - a*v^d,hv⟩
  refine ⟨X^n - (C r * X^d + C b), (monic_X_pow n).sub_of_left ?_, ?_⟩
  · apply degree_lt_degree
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact hn)
    · rw [natDegree_C]; omega
  · rw [← aeval_def,map_sub,map_add,map_mul,map_pow,map_pow,aeval_X,aeval_C,aeval_C]
    change v^n - (a*v^d + (v^n - a*v^d)) = 0
    ring

lemma integral_at {v a : B} (hv : atZero v = 0) (hj : z ∣ jet v)
    (ha : (a:K) ∈ A L) {k : ℕ} (hk : 0 < k) (hy : atTwo v ^ k = atTwo a) :
    IsIntegral (A L) (v:K) := by
  apply integral_binom L (n:=k+21) (d:=21) (by omega) ha
  refine (mem L (v^(k+21)-a*v^21)).mpr ?_
  apply simple L (r:=0)
  · rw [map_sub,map_mul,map_pow,map_pow,hv,zero_pow (by omega),zero_pow (by decide)]
    simp
  · rw [atTwo.map_sub,atTwo.map_mul,atTwo.map_pow,atTwo.map_pow,pow_add,hy,sub_self,
      Rat.cast_zero]
  · obtain ⟨b,eb⟩ := hj
    rw [map_sub,map_mul,map_pow,map_pow,pow_add,eb,mul_pow z b 21,z21]
    simp

lemma known {x : K} (h : x ∈ A L) : IsIntegral (A L) x :=
  isIntegral_algebraMap (x:=(⟨x,h⟩ : A L)) (A:=K)

lemma coordinate : IsIntegral (A L) (S:K) := by
  obtain ⟨u,u₀,u₂,uj⟩ := inverseScale
  have hu : (u:K) ∈ A L := (mem L u).mpr
    (simple L u₀ (by rw [u₂]; norm_num) uj)
  have hv : IsIntegral (A L) ((S+u:B):K) := by
    apply integral_at L (a:=17*u^2) (k:=1)
    · rw [map_add,u₀]
      unfold atZero
      rw [liftS]; ring
    · rw [map_add,uj]
      unfold jet
      rw [liftS,center]
      exact ⟨scalar (1/34),by ring⟩
    · exact (A L).mul_mem ((A L).natCast_mem 17) ((A L).pow_mem hu 2)
    · decide
    · rw [atTwo.map_add,u₂,atTwo.map_mul,atTwo.map_pow,u₂,map_ofNat]
      have ht : atTwo S = -(1/68) := liftS _ _
      rw [ht]
      norm_num
  have hx := hv.sub (known L hu)
  simpa using hx

def dinv : B := ↑((g * f * h)⁻¹)
lemma inv_eq : dinv * ((g:B)*f*h) = 1 :=
  Units.inv_mul (g*f*h)

lemma inv_val : (dinv:K) = (emb D)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← j_val,D,map_mul,map_mul,← gj,← fj,← hj]
  exact congrArg Subtype.val inv_eq

lemma inv_specialize (e : B →+* R) (he : e Z = 0) : e dinv = 1 := by
  have hh := congrArg e inv_eq
  simpa only [gval,fval,hval,map_mul,map_add,map_pow,map_one,he,zero_pow (by decide : 7 ≠ 0),
    zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 10 ≠ 0),mul_zero,zero_mul,add_zero,mul_one]
    using hh

lemma denominator : IsIntegral (A L) (dinv:K) := by
  obtain ⟨u,u₀,u₂,uj⟩ := inverseScale
  have hu : (u:K) ∈ A L := (mem L u).mpr
    (simple L u₀ (by rw [u₂]; norm_num) uj)
  have hv : IsIntegral (A L) ((dinv-1:B):K) := by
    apply integral_at L (a:=-(17*u)) (k:=1)
    · rw [map_sub,inv_specialize atZero atZero_Z,map_one,sub_self]
    · let I := Ideal.span ({z} : Set Jet)
      let e := Ideal.Quotient.mk I
      have he : (e.comp jet) Z = 0 := by
        rw [RingHom.comp_apply,jet_Z]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_sub,map_one,← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
      change e (jet dinv - 1) = 0
      rw [e.map_sub,e.map_one]
      exact sub_eq_zero.mpr (inv_specialize (e.comp jet) he)
    · exact (A L).neg_mem ((A L).mul_mem ((A L).natCast_mem 17) hu)
    · decide
    · have e := congrArg atTwo inv_eq
      rw [atTwo.map_mul,atTwo.map_mul,atTwo.map_mul,images.1,images.2.1,images.2.2,
        atTwo.map_one] at e
      rw [pow_one,atTwo.map_sub,atTwo.map_one,map_neg,atTwo.map_mul,map_ofNat,u₂]
      linarith
  have hx := hv.add (known L (A L).one_mem)
  simpa using hx

lemma integral (v : K) (hv : v ∈ B) : IsIntegral (A L) v := by
  unfold B at hv
  induction hv using Algebra.adjoin_induction with
  | mem x e =>
    rcases e with rfl|ex
    · exact coordinate L
    · rw [Set.mem_singleton_iff.mp ex,← inv_val]
      exact denominator L
  | algebraMap r => exact known L ((A L).algebraMap_mem r)
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

/-- The monic lifting argument makes the order finitely generated by Artin–Tate. -/
lemma order_finite : (A L).FG := by
  let _ := (Subalgebra.inclusion (subring L)).toAlgebra
  have _ : IsScalarTower ℤ (A L) B := by infer_instance
  have _ : IsScalarTower (A L) B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.FiniteType ℤ B := B.fg_iff_finiteType.mp fg
  have _ : Algebra.FiniteType (A L) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (A L) B
  have _ : Algebra.IsIntegral (A L) B := by
    constructor
    intro v
    exact IsIntegral.tower_bot (A:=B) (B:=K) (show Function.Injective (algebraMap B K)
      from Subtype.val_injective) (integral L v v.property)
  have fin : Module.Finite (A L) B := Algebra.IsIntegral.finite
  exact (A L).fg_top.mp (fg_of_fg_of_fg ℤ (A L) B (B.fg_top.mpr fg) fin.fg_top
    (Subalgebra.inclusion_injective (subring L)))

lemma order_constants (q : ℚ) : algebraMap ℚ K q ∈ A L ↔ ∃ r : ℤ, q = r := by
  constructor
  · exact fun hq => constants q (subring L hq)
  · rintro ⟨r,rfl⟩
    rw [map_intCast]
    exact (A L).intCast_mem r

/- The two specializations pin down the global factor g exactly. -/
def Eqn (u x y : R) : Prop :=
  (7+17*x)*u = (u-1)^2*(u-2) ∧ (14+17*y)*u = (u-1)^3*(u-2)^2

lemma Eqn.map {u x y : B} (e : Eqn u x y) (φ : B →+* R) : Eqn (φ u) (φ x) (φ y) := by
  unfold Eqn at e ⊢
  exact ⟨by simpa only [map_add,map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg φ e.1,
    by simpa only [map_add,map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg φ e.2⟩

lemma double {u v x y : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (eu : Eqn u x y) (ev : Eqn v x y) : (u=1 ∧ v=2) ∨ (u=2 ∧ v=1) := by
  let a := 7+17*x
  let b := 14+17*y
  let w (t : ℝ) := (t-1)*(t-2)
  have lift {t : ℝ} (ht : t ≠ 0) (e : Eqn t x y) :
      b = a*w t ∧ w t = (w t-a)*t := by
    constructor
    · apply mul_right_cancel₀ ht
      unfold a b w
      linear_combination e.2 - ((t-1)*(t-2)) * e.1
    · unfold a w
      linear_combination e.1
  obtain ⟨b₁,c₁⟩ := lift hu eu
  obtain ⟨b₂,c₂⟩ := lift hv ev
  have ha : a = 0 := by
    by_contra ht
    have e := mul_left_cancel₀ ht (b₁.symm.trans b₂)
    rw [← e] at c₂
    have eq := sub_eq_zero.mp (show w u - a = 0 by
      by_contra hn
      exact hne (mul_left_cancel₀ hn (c₁.symm.trans c₂)))
    rw [eq,sub_self,zero_mul] at c₁
    exact ht c₁
  have root {t : ℝ} (e : Eqn t x y) : t = 1 ∨ t = 2 := by
    have q := e.1
    change a*t = _ at q
    rw [ha,zero_mul] at q
    rcases mul_eq_zero.mp q.symm with h|h
    · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
    · exact Or.inr (sub_eq_zero.mp h)
  rcases root eu with r|r <;> rcases root ev with t|t
  · exact (hne (r.trans t.symm)).elim
  · exact .inl ⟨r,t⟩
  · exact .inr ⟨r,t⟩
  · exact (hne (r.trans t.symm)).elim

lemma powerField {E : Type} [Field E] (φ : B →+* E) (a : Bˣ) (k : ℤ) :
    φ (a^k : Bˣ) = (φ a)^k := by
  change φ.toMonoidHom (a^k : Bˣ) = (φ.toMonoidHom a)^k
  rw [← Units.coe_map, map_zpow,Units.val_zpow_eq_zpow_val,Units.coe_map]

lemma field_chart {E : Type} [Field E] (φ : B →+* E) {s : E}
    (eg : φ g = s) (ef : φ f = 1) (eh : φ h = 1) (k n m : ℤ) :
    φ (chart k n m) = s^k := by
  rw [chart,Units.val_mul,Units.val_mul,map_mul,map_mul,powerField,powerField,powerField,
    eg,ef,eh,one_zpow,one_zpow,mul_one,mul_one]

lemma chart_zero (k n m : ℤ) : atZero (chart k n m) = 1 := by
  have ht := field_chart atZero (s:=1) (by simp [gval,atZero_Z]) (by simp [fval,atZero_Z])
    (by simp [hval,atZero_Z]) k n m
  rwa [one_zpow] at ht

lemma chart_two (k n m : ℤ) : atTwo (chart k n m) = 2^k := by
  exact field_chart atTwo images.1 images.2.1 images.2.2 k n m

lemma chart_red (e : B →+* ZMod 17) (k n m : ℤ) : e (chart k n m) = 3^k := by
  have hz : (34 : ZMod 17) = 0 := by decide
  have hz' : e Z = 1 := by rw [Z,map_add,map_mul,map_ofNat,hz,zero_mul,add_zero,map_one]
  apply field_chart
  · rw [gval,map_add,map_mul,map_mul,map_sub,map_pow,map_mul,map_one,map_ofNat,map_ofNat,hz']
    decide
  · rw [fval,map_add,map_mul,map_mul,map_ofNat,hz,zero_mul,zero_mul,add_zero,map_one]
  · rw [hval,map_add,map_mul,map_mul,map_ofNat,hz,zero_mul,zero_mul,add_zero,map_one]

lemma pin {c k : ℤ} (hc : c ∣ 4) (hm : (c:ZMod 17) * 3^k = 3) {x y : ℝ}
    (a : Eqn (c:ℝ) x y) (b : Eqn ((c:ℝ)*2^k) x y) : c=1 ∧ k=1 := by
  have cn : (c:ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (by norm_num : (4:ℤ) ≠ 0) hc
  have inj : Function.Injective (fun t : ℤ => (2:ℝ)^t) :=
    zpow_right_injective₀ (by norm_num) (by norm_num)
  have kn : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero,mul_one] at hm
    have ct : (17:ℤ) ∣ c-3 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (c-3) 17).mp
        (by rw [Int.cast_sub,Int.cast_ofNat,hm,sub_self])
      exact h
    have t := Int.natAbs_le_of_dvd_ne_zero hc (by decide)
    obtain ⟨w,hw⟩ := ct
    have eq : c = 3 := by omega
    rw [eq] at hc
    exact (by decide : ¬(3:ℤ) ∣ 4) hc
  have hn : (c:ℝ) ≠ c*2^k := fun eq =>
    kn (inj (mul_left_cancel₀ cn (show (c:ℝ)*2^k=c*2^(0:ℤ) by rw [zpow_zero,mul_one,← eq])))
  rcases double cn (mul_ne_zero cn (by positivity)) hn a b with ⟨h₀,h₂⟩|⟨h₀,h₂⟩
  · rw [h₀,one_mul] at h₂
    exact ⟨by exact_mod_cast h₀,inj (by dsimp;rw [h₂,zpow_one])⟩
  · rw [h₀] at h₂
    have eq : k = -1 := by
      apply inj
      dsimp
      rw [zpow_neg_one]
      exact eq_inv_of_mul_eq_one_right h₂
    rw [show c=2 by exact_mod_cast h₀,eq] at hm
    rw [Int.cast_ofNat,zpow_neg_one,← div_eq_mul_inv,
      div_eq_iff (by decide : (3:ZMod 17) ≠ 0)] at hm
    exact ((by decide : ¬((2:ZMod 17) = 3*3)) hm).elim

lemma parameter {u x y : B} (dx : Good L x) (dy : Good L y) (e : Eqn u x y)
    (d : u ∣ 4) (r : (17:B) ∣ u-3) : ∃ n m : ℤ, u = (chart 1 n m : B) := by
  obtain ⟨c,hc,k,n,m,hk⟩ := factor d
  obtain ⟨φ⟩ := reduce 17
  have hm : (c:ZMod 17)*3^k = 3 := by
    obtain ⟨w,hw⟩ := r
    have t := congrArg φ hw
    rw [map_sub,map_ofNat,map_mul,map_ofNat,show (17:ZMod 17) = 0 by decide,
      zero_mul,sub_eq_zero,hk,map_mul,map_intCast,chart_red] at t
    exact t
  have a := e.map ((Rat.castHom ℝ).comp atZero)
  have b := e.map atTwo
  rw [hk,RingHom.comp_apply,atZero.map_mul,map_intCast,chart_zero,mul_one,map_intCast] at a
  rw [hk,atTwo.map_mul,map_intCast,chart_two,dx.1,dy.1] at b
  obtain ⟨rfl,rfl⟩ := pin hc hm a b
  exact ⟨n,m,by rw [hk,Int.cast_one,one_mul]⟩

/- First-order expansion for any signed exponent, including in quotients
with zero divisors. -/
lemma jet_pow (φ : B →+* R) (a : Bˣ) (d : R) (ha : φ a = 1+d)
    (hd : d^2 = 0) (n : ℤ) : φ (a^n : Bˣ) = 1 + n*d := by
  have step (i : ℤ) : φ (a^(i+1) : Bˣ) = φ (a^i : Bˣ) * φ a := by
    rw [zpow_add,zpow_one,Units.val_mul,map_mul]
  have upd (i : ℤ) : (1+(i:R)*d)*φ a = 1+((i+1:ℤ):R)*d := by
    rw [ha,Int.cast_add,Int.cast_one]
    linear_combination (i:R) * hd
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step,ih,upd]
  | pred i ih =>
    apply (a.isUnit.map φ).mul_right_cancel
    rw [← step,upd,sub_add_cancel,ih]

lemma reduceChart (e : B →+* R) (h₂ : (34:R) = 0) (n m : ℤ) :
    e (chart 1 n m) = e 3 := by
  have hz : e Z = 1 := by rw [Z,map_add,map_one,map_mul,map_ofNat,h₂,zero_mul,add_zero]
  have hf : e f = 1+0 := by rw [fval,map_add,map_one,map_mul,map_mul,map_ofNat,h₂,zero_mul,zero_mul]
  have hh : e h = 1+0 := by rw [hval,map_add,map_one,map_mul,map_mul,map_ofNat,h₂,zero_mul,zero_mul]
  rw [chart,zpow_one,Units.val_mul,Units.val_mul,map_mul,map_mul,jet_pow e f 0 hf (by simp),
    jet_pow e h 0 hh (by simp),gval,map_add,map_one,map_mul,map_mul,map_sub,map_pow,map_mul,
    map_ofNat,map_ofNat,hz,map_one]
  linear_combination 15 * h₂

lemma at17 (n m : ℤ) : (17:B) ∣ (chart 1 n m : B) - 3 := by
  let e := Ideal.Quotient.mk (Ideal.span ({(17:B)} : Set B))
  have h₁ : (17: B ⧸ Ideal.span ({(17:B)} : Set B)) = 0 := by
    rw [← map_ofNat e 17]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h₂ : (34: B ⧸ Ideal.span ({(17:B)} : Set B)) = 0 := by
    linear_combination 2 * h₁
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change e (chart 1 n m) = e 3
  exact reduceChart e h₂ n m

def tangent (n m : ℤ) : ℚ[X] :=
  256*(3*X-1)+34*(n:ℚ[X])*X*(2*X-1)+34*(m:ℚ[X])*X^3*(2*X-1)

lemma expand (φ : B →+* R) (w : R) (hZ : φ Z = w) (hz : w^14 = 0) (n m : ℤ) :
    φ (chart 1 n m) = 1 + w^7*(256*(3*w-1)+34*(n:R)*w*(2*w-1)+34*(m:R)*w^3*(2*w-1)) := by
  have nil (b : R) : (w^7*b)^2 = 0 := by rw [mul_pow,← pow_mul,hz,zero_mul]
  have mul (a b : R) : (1+w^7*a)*(1+w^7*b) = 1+w^7*(a+b) := by
    linear_combination (a*b)*hz
  have e₀ : φ g = 1+w^7*(256*(3*w-1)) := by
    rw [gval,map_add,map_one,map_mul,map_mul,map_pow,map_sub,map_mul,map_ofNat,map_ofNat,map_one,hZ]
    ring
  have e₁ : φ f = 1+w^7*(34*w*(2*w-1)) := by
    rw [fval,map_add,map_mul,map_mul,map_pow,map_sub,map_mul,map_one,map_ofNat,map_ofNat,hZ]
    ring
  have e₂ : φ h = 1+w^7*(34*w^3*(2*w-1)) := by
    rw [hval,map_add,map_mul,map_mul,map_pow,map_sub,map_mul,map_one,map_ofNat,map_ofNat,hZ]
    ring
  rw [chart,zpow_one,Units.val_mul,Units.val_mul,map_mul,map_mul,jet_pow φ f _ e₁ (nil _),
    jet_pow φ h _ e₂ (nil _),e₀,mul_left_comm (n:R) (w^7),mul_left_comm (m:R) (w^7),
    mul,mul]
  ring

lemma expand_jet (n m : ℤ) : ∃ w : Jet,
    jet (chart 1 n m) = 1 + z^7 * trunc (tangent n m) + z^14 * w := by
  let I := Ideal.span ({z^14} : Set Jet)
  let e := Ideal.Quotient.mk I
  have hz : (e z)^14=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have ht : z^14 ∣ jet (chart 1 n m) - (1+z^7*trunc (tangent n m)) := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
    change (e.comp jet) (chart 1 n m) = e _
    rw [expand _ (e z) (by rw [RingHom.comp_apply,jet_Z]) hz]
    unfold tangent
    simp only [map_add,map_sub,map_mul,map_intCast,map_pow,map_one,map_ofNat]
    rfl
  obtain ⟨w,hw⟩ := ht
  exact ⟨w,by rw [add_comm _ (z^14*w)];exact sub_eq_iff_eq_add.mp hw⟩

/-- The selected coefficients form an invertible triangular transform of
the six quadratic monomials, in the order 1, n, n², m, nm, m². -/
def sectionPoly (v : V) : ℚ[X] :=
  C (-65536*v 0)*X^0 + C (393216*v 0 - 17408*v 1)*X^1 +
    C (-589824*v 0 + 87040*v 1 - 1156*v 3)*X^2 +
    C (-104448*v 1 + 4624*v 3 - 17408*v 2)*X^3 +
    C (87040*v 2 - 4624*v 3 - 2312*v 4)*X^4 +
    C (-9248*v 4 - 1156*v 5)*X^6

lemma section_eq (v : V) : coords (sectionPoly v) = v := by
  funext i
  fin_cases i <;> simp only [coords,sectionPoly,coeff_add,coeff_C_mul_X_pow] <;>
    norm_num <;> ring

def remainder (n m : ℤ) : ℚ[X] :=
  C (-104448*(m:ℚ)+9248*(n:ℚ)*m)*X^5 +
    C (4624*(m:ℚ)^2)*X^7 + C (-4624*(m:ℚ)^2)*X^8

lemma vanish (n m : ℤ) : coords (remainder n m) = 0 := by
  funext i
  fin_cases i <;> simp only [coords,remainder,coeff_add,coeff_C_mul_X_pow] <;> norm_num

def effect (n m : ℤ) : ℚ[X] := sectionPoly (quadratic n m) + remainder n m

lemma effect_eq (n m : ℤ) : effect n m = -(tangent n m)^2 := by
  simp [effect,sectionPoly,quadratic,remainder,tangent,map_ofNat]
  ring

lemma effect_coords (n m : ℤ) : coords (effect n m) = quadratic n m := by
  rw [effect,coords_add,section_eq,vanish,add_zero]

lemma squares (u t w : Jet) (hu : u = 1+z^7*t+z^14*w) :
    (u-1)^2 = z^14*t^2 ∧ (u-1)^3 = 0 := by
  have hb : u-1 = z^7*(t+z^7*w) := by rw [hu]; ring
  constructor
  · rw [hb,mul_pow,← pow_mul,show 7*2=14 from rfl]
    linear_combination (2*t*w+z^7*w^2) * z21
  · rw [hb,mul_pow,← pow_mul,show 7*3=21 from rfl,z21,zero_mul]

lemma jet_values {x y : B} {n m : ℤ} (e : Eqn (chart 1 n m : B) x y) :
    jet (7+17*x) = z^14*trunc (effect n m) ∧ jet (14+17*y) = 0 := by
  obtain ⟨w,hw⟩ := expand_jet n m
  obtain ⟨sq,cu⟩ := squares _ _ _ hw
  have ju := (chart 1 n m).isUnit.map jet
  have eq := e.map jet
  constructor
  · rw [map_add,map_mul,map_ofNat,map_ofNat,effect_eq,map_neg,map_pow,mul_neg,← sq]
    apply ju.mul_right_cancel
    rw [eq.1]
    linear_combination 2 * cu
  · rw [map_add,map_mul,map_ofNat,map_ofNat]
    apply ju.mul_right_cancel
    rw [eq.2,cu,zero_mul,zero_mul]

lemma endpoints {x y : B} {n m : ℤ} (e : Eqn (chart 1 n m : B) x y) :
    (atZero (7+17*x) = 0 ∧ atTwo (7+17*x) = 0) ∧
    (atZero (14+17*y) = 0 ∧ atTwo (14+17*y) = 0) := by
  have a := e.map atZero
  have b := e.map atTwo
  rw [chart_zero] at a
  rw [chart_two,zpow_one] at b
  unfold Eqn at a b
  norm_num at a b
  rw [atZero.map_add,atZero.map_add,atZero.map_mul,atZero.map_mul,atTwo.map_add,
    atTwo.map_add,atTwo.map_mul,atTwo.map_mul]
  simp only [map_ofNat]
  exact ⟨⟨a.1,by linarith [b.1]⟩,⟨a.2,by linarith [b.2]⟩⟩

lemma criterion (r : ℕ) {v : B} {p : ℚ[X]}
    (ep : atZero ((r:B)+17*v) = 0 ∧ atTwo ((r:B)+17*v) = 0)
    (e : jet ((r:B)+17*v) = z^14 * trunc p) : Good L v ↔ coords p ∈ L := by
  obtain ⟨a,b⟩ := ep
  rw [atZero.map_add,atZero.map_mul,map_natCast,map_ofNat] at a
  rw [atTwo.map_add,atTwo.map_mul,map_natCast,map_ofNat] at b
  rw [map_add,map_mul,map_natCast,map_ofNat] at e
  have aa := congrArg scalar a
  rw [map_add,map_mul,map_natCast,map_ofNat,map_zero] at aa
  constructor
  · rintro ⟨_,q,hq,eq⟩
    have h : z^14 * trunc p = z^14 * trunc (C 17*q) := by
      rw [map_mul,scalar_C,map_ofNat,← e,eq]
      linear_combination aa
    rw [coords_unique h,coords_mul]
    exact stable _ (by simp) hq
  · intro hp
    refine ⟨?_,C (1/17)*p,by rw [coords_mul];exact stable _ half_scale hp,?_⟩
    · have a' := congrArg (Rat.castHom ℝ) a
      rw [map_add,map_mul,map_natCast,map_ofNat,map_zero] at a'
      change (r:ℝ) + 17*(atZero v:ℝ) = 0 at a'
      linarith
    · rw [map_mul,scalar_C]
      apply sc17.mul_left_cancel
      have t : (17:Jet)*scalar (1/17) = 1 := by rw [← map_ofNat scalar 17,← map_mul];norm_num
      linear_combination e - aa - (z^14 * trunc p) * t

lemma allowed {x y : B} {n m : ℤ} (e : Eqn (chart 1 n m : B) x y) :
    Good L x ∧ Good L y ↔ quadratic n m ∈ L := by
  obtain ⟨a,b⟩ := endpoints e
  obtain ⟨c,d⟩ := jet_values e
  rw [criterion L 7 a c,criterion L 14 (p:=0) b (by rw [map_zero,mul_zero];exact d)]
  rw [effect_coords,coords_zero,and_iff_left L.zero_mem]

/- Relating the parameter chart to the fixed plane equation. -/
def first (y : R) : R[X] := (X-1)^3*(X-2)^2-C (14+17*y)*X
def second (x : R) : R[X] := (X-1)^2*(X-2)-C (7+17*x)*X
def curve (x y : R) : Prop := (first y).resultant (second x) = 0

lemma to_curve {u x y : K} (e : Eqn u x y) : curve x y := by
  apply resultant_eq_zero_iff.mpr
  constructor
  · left
    intro h
    have t := congrArg (eval 0) h
    norm_num [first] at t
  · intro h
    have t := h.map (evalRingHom u)
    simp only [coe_evalRingHom,first,second,eval_sub,eval_pow,eval_mul,eval_X,eval_C,
      eval_one,eval_ofNat,e.1,e.2,sub_self] at t
    exact not_isCoprime_zero_zero t

lemma curve_down {x y : B} (e : curve (x:K) (y:K)) : curve x y := by
  let v := (algebraMap B K)
  have hv : Function.Injective v := Subtype.val_injective
  have m₁ : (first y).map v = first (y:K) := by
    simp only [first,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_one,Polynomial.map_ofNat,map_X,Polynomial.map_add,map_C,map_add,map_mul,map_ofNat]
    rfl
  have m₂ : (second x).map v = second (x:K) := by
    simp only [second,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_one,Polynomial.map_ofNat,map_X,Polynomial.map_add,map_C,map_add,map_mul,map_ofNat]
    rfl
  unfold curve at e ⊢
  rw [← m₁,← m₂,natDegree_map_eq_of_injective hv,natDegree_map_eq_of_injective hv,
    resultant_map_map] at e
  exact hv (e.trans (map_zero v).symm)

lemma normalize_curve {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    [IsIntegrallyClosed T] (ht : ¬ IsUnit (17:T)) {x y : T} (s : curve x y) :
    ∃ u : T, Eqn u x y ∧ u ∣ 4 ∧ (17:T) ∣ u-3 := by
  have d := Conjectures.CenterManuscripts.QuinticNormalParameter T ht 0 x y
  dsimp only at d
  have e : (X-1)^2*(X-2)*(1+C (17*((0:ℕ):T))*(X-1))-C (7+17*x)*X = second x := by
    rw [Nat.cast_zero,mul_zero,C_0,zero_mul,add_zero,mul_one]
    rfl
  rw [e] at d
  unfold curve first at s
  obtain ⟨u,⟨hu,gu,h₄,h₁₇⟩,_⟩ := d s
  unfold second at gu
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,eval_C,sub_eq_zero] at hu gu
  have eq : Eqn u x y := ⟨gu.symm,hu.symm⟩
  exact ⟨u,eq,h₄,h₁₇⟩

lemma from_curve {x y : B} (a : Good L x) (b : Good L y) (e : curve (x:K) (y:K)) :
    ∃ n m : ℤ, Eqn (chart 1 n m : B) x y := by
  have s := curve_down e
  obtain ⟨u,eq,h₄,h₁₇⟩ := normalize_curve no17 s
  obtain ⟨n,m,rfl⟩ := parameter L a b eq h₄ h₁₇
  exact ⟨n,m,eq⟩

lemma make_xy (n m : ℤ) : ∃ x y : B, Eqn (chart 1 n m : B) x y := by
  let u := chart 1 n m
  obtain ⟨w,hw⟩ := at17 n m
  change (u:B) - 3 = 17*w at hw
  let v : B := u
  let p := v^2-v-5
  let r := v^4-4*v^3+7*v^2-4*v-10
  refine ⟨(w*p-1)*(↑u⁻¹:B),(w*r-2)*(↑u⁻¹:B),?_,?_⟩
  · change (7+17*((w*p-1)*(↑u⁻¹:B)))*(u:B) = (v-1)^2*(v-2)
    rw [add_mul,mul_assoc,mul_assoc,Units.inv_mul,mul_one]
    change 7*v+17*(w*p-1) = _
    unfold p
    change v-3=17*w at hw
    linear_combination -(v^2-v-5)*hw
  · change (14+17*((w*r-2)*(↑u⁻¹:B)))*(u:B) = (v-1)^3*(v-2)^2
    rw [add_mul,mul_assoc,mul_assoc,Units.inv_mul,mul_one]
    change 14*v+17*(w*r-2) = _
    unfold r
    change v-3=17*w at hw
    linear_combination -(v^4-4*v^3+7*v^2-4*v-10)*hw

lemma unique_xy {x y x' y' : B} {n m : ℤ} (a : Eqn (chart 1 n m : B) x y)
    (b : Eqn (chart 1 n m : B) x' y') : x=x' ∧ y=y' := by
  have cancel := (chart 1 n m).isUnit
  have h₁ := cancel.mul_right_cancel (a.1.trans b.1.symm)
  have h₂ := cancel.mul_right_cancel (a.2.trans b.2.symm)
  exact ⟨mul_left_cancel₀ (by norm_num : (17:B) ≠ 0) (add_left_cancel h₁),
    mul_left_cancel₀ (by norm_num : (17:B) ≠ 0) (add_left_cancel h₂)⟩

lemma unique_nm {x y x' y' : B} {n m n' m' : ℤ} (a : Eqn (chart 1 n m : B) x y)
    (b : Eqn (chart 1 n' m' : B) x' y') (ex : x=x') : n=n' ∧ m=m' := by
  subst x'
  have ht := coords_unique ((jet_values a).1.symm.trans (jet_values b).1)
  rw [effect_coords,effect_coords] at ht
  have h₁ : (n:ℚ) = n' := congrFun ht 1
  have h₂ : (m:ℚ) = m' := congrFun ht 2
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

/- Constants in the three local rings can be lifted together, even though
the only global rational constants are integers. -/
lemma liftScalar (r : ℚ) (h : r ∈ O) :
    ∃ v : B, atZero v = r ∧ atTwo v = r ∧ jet v = scalar r := by
  unfold O at h
  induction h using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx];push_cast;exact inverseScale
  | algebraMap i => exact ⟨i,by simp,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,e,f,g⟩ := hx
    obtain ⟨b,i,j,k⟩ := hy
    exact ⟨a+b,by rw [atZero.map_add,e,i],
      by rw [atTwo.map_add,f,j,Rat.cast_add],by rw [jet.map_add,g,k,scalar.map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,e,f,g⟩ := hx
    obtain ⟨b,i,j,k⟩ := hy
    exact ⟨a*b,by rw [atZero.map_mul,e,i],
      by rw [atTwo.map_mul,f,j,Rat.cast_mul],by rw [jet.map_mul,g,k,scalar.map_mul]⟩

abbrev includeO : O →+* ℚ := O.val.toRingHom

lemma liftJet (a : O[X]) : ∃ y : B, jet y = trunc (a.map includeO) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy,Polynomial.map_add,map_add]⟩
  | monomial n m =>
    obtain ⟨x,_,_,e⟩ := liftScalar m m.property
    refine ⟨x*Z^n,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,jet_Z,e,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_mul,map_pow,scalar_C]
    rfl

lemma liftVector (v : Lattice) :
    ∃ x : K, ∀ W : Space, x ∈ A W ↔ inc v ∈ W := by
  let P : O[X] :=
    C (-65536*v 0)*X^0 + C (393216*v 0 - 17408*v 1)*X^1 +
      C (-589824*v 0 + 87040*v 1 - 1156*v 3)*X^2 +
      C (-104448*v 1 + 4624*v 3 - 17408*v 2)*X^3 +
      C (87040*v 2 - 4624*v 3 - 2312*v 4)*X^4 +
      C (-9248*v 4 - 1156*v 5)*X^6
  have s : P.map includeO = sectionPoly (inc v) := by
    simp only [P,sectionPoly,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      map_X,map_C]
    simp only [includeO.map_neg,includeO.map_mul,map_ofNat,includeO.map_sub,includeO.map_add]
    rfl
  obtain ⟨y,hy⟩ := liftJet P
  rw [s] at hy
  let x := Z^14 * (1-128*Z^7) * y
  have a : atZero x = 0 := by
    unfold x
    rw [map_mul,map_mul,map_pow,atZero_Z,zero_pow (by decide),zero_mul,zero_mul]
  have b : atTwo x = 0 := by
    unfold x
    rw [atTwo.map_mul,atTwo.map_mul,atTwo.map_sub,atTwo.map_mul,atTwo.map_pow Z 7,
      atTwo.map_one,map_ofNat,atTwo_Z]
    norm_num
  have c : jet x = z^14 * trunc (sectionPoly (inc v)) := by
    unfold x
    rw [map_mul,hy,map_mul,map_pow,map_sub,map_one,map_mul,map_ofNat,map_pow,jet_Z]
    linear_combination -128 * trunc (sectionPoly (inc v)) * z21
  refine ⟨(x:K),fun W => ?_⟩
  rw [mem,Good,a,b,c,Rat.cast_zero,map_zero,and_iff_right rfl]
  simp only [zero_add]
  constructor
  · rintro ⟨q,hq,eq⟩
    rw [← section_eq (inc v),coords_unique eq]
    exact hq
  · intro h
    exact ⟨sectionPoly (inc v),by rwa [section_eq],rfl⟩

/-- The submodule read from any intermediate ring. The scalar lifts
are in the bottom ring, even when the coefficient is nonintegral. -/
def recovered (E : Subalgebra ℤ K) (lo : A ⊥ ≤ E) : Space := by
  refine { add_mem' := ?_
           carrier := {v | ∃ x : B, ∃ p : ℚ[X], (x:K) ∈ E ∧
              jet x = scalar (atZero x) + z^14 * trunc p ∧ coords p = v}
           zero_mem' := ⟨0,0,by simp,by simp,coords_zero⟩
           smul_mem' := ?_ }
  · rintro _ _ ⟨x,p,hx,ex,rfl⟩ ⟨y,q,hy,ey,rfl⟩
    refine ⟨x+y,p+q,E.add_mem hx hy,?_,coords_add p q⟩
    rw [jet.map_add,ex,ey,atZero.map_add,scalar.map_add,trunc.map_add]
    ring
  · rintro r _ ⟨x,p,hx,ex,rfl⟩
    obtain ⟨a,ha,hb,hc⟩ := liftScalar r r.property
    have h : (a:K) ∈ A ⊥ := (mem _ _).mpr (simple _ ha hb hc)
    refine ⟨a*x,C (r:ℚ)*p,E.mul_mem (lo h) hx,?_,coords_mul _ p⟩
    rw [jet.map_mul,hc,ex,atZero.map_mul,ha,scalar.map_mul,trunc.map_mul,scalar_C]
    ring

lemma mono {L M : Space} (e : L ≤ M) : A L ≤ A M := by
  rintro _ ⟨v,rfl,hv,p,hp,h⟩
  exact ⟨v,rfl,hv,p,e hp,h⟩

theorem recover (E : Subalgebra ℤ K) (lo : A ⊥ ≤ E) (hi : E ≤ A ⊤) :
    A (recovered E lo) = E := by
  apply le_antisymm
  · rintro _ ⟨x,rfl,hx,p,hp,ex⟩
    obtain ⟨y,q,hy,ey,e⟩ := hp
    have byy := ((mem ⊤ y).mp (hi hy)).1
    have h : ((x-y:B):K) ∈ A ⊥ := by
      refine (mem _ _).mpr ⟨?_,p+ C (-1)*q,?_,?_⟩
      · rw [atTwo.map_sub,hx,byy,atZero.map_sub,Rat.cast_sub]
      · rw [coords_add,coords_mul,e,neg_one_smul,add_neg_cancel]
        exact Submodule.zero_mem _
      · rw [jet.map_sub,ex,ey,atZero.map_sub,scalar.map_sub,trunc.map_add,
          trunc.map_mul,scalar_C,map_neg,map_one]
        ring
    simpa using E.add_mem (lo h) hy
  · intro x hx
    obtain ⟨y,rfl,a,p,_,ep⟩ := hi hx
    exact ⟨y,rfl,a,p,⟨y,p,hx,ep,rfl⟩,ep⟩

def family (W : Spaces) : Subalgebra ℤ K := A (W.map inc)

lemma inc_mem (v : Lattice) (W : Spaces) : inc v ∈ W.map inc ↔ v ∈ W := by
  exact ⟨fun ⟨w,h,e⟩ => inc_inj e ▸ h,fun h => ⟨v,h,rfl⟩⟩

lemma faithful (V W : Spaces) : family V ≤ family W ↔ V ≤ W := by
  constructor
  · intro le v hv
    obtain ⟨x,hx⟩ := liftVector v
    exact (inc_mem v W).mp ((hx _).mp (le ((hx _).mpr ((inc_mem v V).mpr hv))))
  · exact fun h => mono (Submodule.map_mono h)

lemma meets (V W : Spaces) : family (V ⊓ W) = family V ⊓ family W := by
  refine le_antisymm (le_inf ((faithful _ _).mpr inf_le_left)
    ((faithful _ _).mpr inf_le_right)) ?_
  rintro x ⟨hx,hy⟩
  obtain ⟨v,rfl,hv,p,hp,ep⟩ := (show x ∈ A (V.map inc) from hx)
  obtain ⟨_,q,hq,eq⟩ := (mem (W.map inc) v).mp hy
  have hc := coords_unique (add_left_cancel (ep.symm.trans eq))
  unfold family
  rw [Submodule.map_inf inc inc_inj]
  exact ⟨v,rfl,hv,p,⟨hp,hc.symm ▸ hq⟩,ep⟩

theorem all_intermediate (E : Subalgebra ℤ K) (lo : family ⊥ ≤ E) (hi : E ≤ family ⊤) :
    ∃! W : Spaces, family W = E := by
  have h₀ : A ⊥ ≤ E := by simpa only [family,Submodule.map_bot] using lo
  have h₁ : E ≤ A ⊤ := hi.trans (mono le_top)
  let U := recovered E h₀
  have hU : U ≤ LinearMap.range inc := by
    rintro _ ⟨x,p,hx,ex,rfl⟩
    obtain ⟨_,q,hq,eq⟩ := (mem _ _).mp (hi hx)
    rw [coords_unique (add_left_cancel (ex.symm.trans eq))]
    exact (show (⊤ : Spaces).map inc ≤ LinearMap.range inc by rw [Submodule.map_top]) hq
  have h : family (U.comap inc) = E := by
    rw [family,Submodule.map_comap_eq,inf_eq_right.mpr hU]
    exact recover E h₀ h₁
  refine ⟨_,h,fun W e => le_antisymm ((faithful _ _).mp ?_) ((faithful _ _).mp ?_)⟩
  · rw [h,e]
  · rw [h,e]

/-- Two rational evaluations coincide throughout the interval and separate
a pair of rational places on its common normalization. -/
theorem glued :
    ∃ α β : B →+* ℚ, (∃ w : B, (w:K) = (Z:K) ∧ α w = 0 ∧ β w = 1/2) ∧
      ∀ x : B, (x:K) ∈ family ⊤ → α x = β x := by
  let β : B →+* ℚ := liftAt (-(1/68)) (by
    rw [D,map_mul,map_mul,evalG,evalF,evalF]
    norm_num)
  have h : (Rat.castHom ℝ).comp β = atTwo := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D)
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,show algebraMap ℤ[X] B = j from rfl,jC,map_intCast]
    · change (Rat.castHom ℝ) (β (j X)) = atTwo (j X)
      unfold β atTwo
      rw [jX,liftS,liftS]
      norm_num
  refine ⟨atZero,β,⟨Z,rfl,atZero_Z,?_⟩,?_⟩
  · unfold β
    rw [liftZ]
    norm_num
  · intro x hx
    apply Rat.cast_injective (α:=ℝ)
    have e := ((mem _ x).mp hx).1
    rw [← h] at e
    exact e.symm

lemma label_inc (n m : ℤ) : inc (label n m) = quadratic n m := by
  funext i
  fin_cases i <;> norm_num [label,inc,quadratic]

abbrev Points := {p : K × K // p.1 ∈ family ⊤ ∧ p.2 ∈ family ⊤ ∧ curve p.1 p.2}

theorem incidence : ∃ e : (ℤ × ℤ) ≃ Points, ∀ (r : ℤ × ℤ) (W : Spaces),
    ((e r).val.1 ∈ family W ∧ (e r).val.2 ∈ family W) ↔ label r.1 r.2 ∈ W := by
  choose x y he using make_xy
  let send : ℤ × ℤ → Points := fun r => by
    let n := r.1
    let m := r.2
    have hs := (allowed ((⊤ : Spaces).map inc) (he n m)).mpr
      (by rw [← label_inc,inc_mem];exact Submodule.mem_top)
    exact ⟨((x n m:K),(y n m:K)),(mem _ _).mpr hs.1,(mem _ _).mpr hs.2,
      to_curve ((he n m).map (algebraMap B K))⟩
  have hb : Function.Bijective send := by
    constructor
    · rintro ⟨n,m⟩ ⟨n',m'⟩ eq
      have t : (x n m:K) = (x n' m':K) := congrArg (fun p : Points => p.val.1) eq
      obtain ⟨rfl,rfl⟩ := unique_nm (he n m) (he n' m') (Subtype.ext t)
      rfl
    · rintro ⟨⟨a,b⟩,ha,hb,hc⟩
      change a ∈ family ⊤ at ha
      change b ∈ family ⊤ at hb
      obtain ⟨v,rfl,hv⟩ := ha
      obtain ⟨w,rfl,hw⟩ := hb
      obtain ⟨n,m,e⟩ := from_curve _ hv hw hc
      obtain ⟨e₁,e₂⟩ := unique_xy (he n m) e
      refine ⟨(n,m),Subtype.ext ?_⟩
      change ((x n m:K),(y n m:K)) = ((v:K),(w:K))
      rw [e₁,e₂]
  refine ⟨Equiv.ofBijective send hb,?_⟩
  rintro ⟨n,m⟩ W
  change ((x n m:K) ∈ family W ∧ (y n m:K) ∈ family W) ↔ label n m ∈ W
  rw [family,mem,mem,allowed _ (he n m),← label_inc,inc_mem]


lemma nz_cond : (conductor:K) ≠ 0 := fun e => gen (Subtype.ext e)

lemma full_field : IsFractionRing (A L) K := by
  have _ := fractions
  apply IsFractionRing.of_field
  intro w
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective B w
  refine ⟨⟨_,cond_mem L a a.property⟩,⟨_,cond_mem L b b.property⟩,?_⟩
  exact e.symm.trans (mul_div_mul_left (a:K) (b:K) nz_cond).symm

lemma normalization (v : K) : IsIntegral (A L) v ↔ v ∈ B := by
  let _ := (Subalgebra.inclusion (subring L)).toAlgebra
  have _ : IsScalarTower (A L) B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ := fractions
  refine ⟨fun hv => ?_,integral L v⟩
  obtain ⟨b,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.tower_top (A:=B) hv)
  exact b.property

lemma explicitD : emb D =
    (1+256*(Z:K)^7*(3*(Z:K)-1))*(1+34*(Z:K)^8*(2*(Z:K)-1))*
      (1+34*(Z:K)^10*(2*(Z:K)-1)) := by
  rw [← j_val,D,map_mul,map_mul,← gj,← fj,← hj,gval,fval,hval]
  push_cast
  rfl

end
end OrderIncidence

open OrderIncidence

theorem Conjectures.CenterManuscripts.QuinticInterval : (by
  classical
  exact
    let T := (RatFunc.X : RatFunc ℚ)
    let Z := 1+34*T
    let R := 2*Z-1
    let D := (1+256*Z^7*(3*Z-1))*(1+34*Z^8*R)*(1+34*Z^10*R)
    let c := Z^21*R
    let B := Algebra.adjoin ℤ {T,D⁻¹}
    let R₀ := Algebra.adjoin ℤ ({1/34} : Set ℚ)
    let Q := fun (x y : RatFunc ℚ) =>
      let U : Polynomial (RatFunc ℚ) := Polynomial.X
      Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U)
        ((U-1)^2*(U-2)-Polynomial.C (7+17*x)*U) = 0
    B.FG ∧ IsIntegrallyClosed B ∧ IsFractionRing B (RatFunc ℚ) ∧ c ∈ B ∧ c ≠ 0 ∧
    ∃ A : (Submodule R₀ (Fin 6 → R₀) → Subalgebra ℤ (RatFunc ℚ)),
      (∀ V W, (A V ≤ A W ↔ V ≤ W) ∧ A (V ⊓ W) = A V ⊓ A W) ∧
      (∀ E : Subalgebra ℤ (RatFunc ℚ), A ⊥ ≤ E → E ≤ A ⊤ → ∃! W, A W = E) ∧
      (∃ α β : B →+* ℚ, (∃ w : B, (w:RatFunc ℚ) = Z ∧ α w = 0 ∧ β w = 1/2) ∧
        ∀ x : B, (x:RatFunc ℚ) ∈ A ⊤ → α x = β x) ∧
      (∀ W, (A W).FG ∧ IsFractionRing (A W) (RatFunc ℚ) ∧
        (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A W ↔ ∃ j : ℤ, q = j) ∧
        A W ≤ B ∧ (∀ v ∈ B, c*v ∈ A W) ∧
        (∀ v : RatFunc ℚ, IsIntegral (A W) v ↔ v ∈ B)) ∧
      ∃ e : (ℤ × ℤ) ≃ {p : RatFunc ℚ × RatFunc ℚ //
        p.1 ∈ A ⊤ ∧ p.2 ∈ A ⊤ ∧ Q p.1 p.2},
      ∀ (r : ℤ × ℤ) W, ((e r).val.1 ∈ A W ∧ (e r).val.2 ∈ A W) ↔
        ![1,(r.1:R₀),(r.2:R₀),(r.1:R₀)^2,(r.1:R₀)*r.2,(r.2:R₀)^2] ∈ W) := by
  classical
  intro t w r d c b o q
  have eb : b = B := by
    unfold B
    rw [explicitD]
    rfl
  have ec : c = (OrderIncidence.conductor:K) := by
    unfold OrderIncidence.conductor
    push_cast
    rfl
  rw [eb,ec]
  exact ⟨fg,normal,fractions,OrderIncidence.conductor.property,nz_cond,family,
    fun V W => ⟨faithful V W,meets V W⟩,all_intermediate,glued,
    fun W => ⟨order_finite (W.map inc),full_field (W.map inc),order_constants (W.map inc),
      subring (W.map inc),cond_mem (W.map inc),normalization (W.map inc)⟩,incidence⟩
