import Conjectures.Goldbach.Zsqrt2RamifiedTwo
import Conjectures.Goldbach.Zsqrt2PrimeNormCriterion
import Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Finite ternary Goldbach and joint Chen witnesses in ℤ[√2]

For the range of totally positive targets of norm at most 400, the least ternary
threshold is 37. All coefficients are allowed. The second result gives targets
of arbitrarily large norm that satisfy both registered conclusions with an
exactly two-factor Chen remainder. See Note.md for the statement IDs and replay.
-/

namespace Zsqrt2GoldbachEvidence

abbrev R := Zsqrtd 2
abbrev rootTwo : R := ⟨0, 1⟩
def TotallyPositive (z : R) : Prop := 0 < z.re ∧ 0 < z.norm
def TernaryAt (z : R) : Prop :=
  ∃ p q r : R, Prime p ∧ Prime q ∧ Prime r ∧
    TotallyPositive p ∧ TotallyPositive q ∧ TotallyPositive r ∧ z = p + q + r

def ChenAt (z : R) : Prop :=
  ∃ p q : R, Prime p ∧ (IsUnit q ∨ ∃ a b : R, Prime a ∧ Prime b ∧ q = a*b) ∧ z = p+q

/-! ## The obstruction at norm 36 -/

private local instance : Zsqrtd.Nonsquare 2 := by
  constructor
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn

private local instance : IsDomain R := @Zsqrtd.instIsDomainCastInt 2 inferInstance

private theorem re_ge_two {p : R} (hp : Prime p) (ht : TotallyPositive p) : 2 ≤ p.re := by
  by_contra h
  obtain ⟨ha, hn⟩ := ht
  have hre : p.re = 1 := by omega
  rw [Zsqrtd.norm_def, hre] at hn
  have him : p.im = 0 := by
    by_contra hne
    nlinarith [sq_pos_of_ne_zero hne]
  have hp1 : p = 1 := by ext <;> simp [hre, him]
  exact hp.not_isUnit (hp1 ▸ isUnit_one)

private theorem re_two_im {p : R} (hp : Prime p) (ht : TotallyPositive p) (hre : p.re = 2) :
    p.im = 1 ∨ p.im = -1 := by
  have hn := ht.2
  rw [Zsqrtd.norm_def, hre] at hn
  have hlo : -1 ≤ p.im := by nlinarith [sq_nonneg (p.im+2)]
  have hhi : p.im ≤ 1 := by nlinarith [sq_nonneg (p.im-2)]
  have hne : p.im ≠ 0 := by
    intro him
    have heq : p = rootTwo * rootTwo := by
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, rootTwo, hre, him]
    exact (hp.irreducible.isUnit_or_isUnit heq).elim
      RamifiedTwoProof.sqrt_prime.not_isUnit RamifiedTwoProof.sqrt_prime.not_isUnit
  omega

theorem six_has_no_ternary : ¬ TernaryAt (⟨6, 0⟩ : R) := by
  rintro ⟨p, q, r, hp, hq, hr, tp, tq, tr, he⟩
  have hreal : 6 = p.re + q.re + r.re := congrArg Zsqrtd.re he
  have himag : 0 = p.im + q.im + r.im := congrArg Zsqrtd.im he
  have bp := re_ge_two hp tp
  have bq := re_ge_two hq tq
  have br := re_ge_two hr tr
  have ip := re_two_im hp tp (by omega)
  have iq := re_two_im hq tq (by omega)
  have ir := re_two_im hr tr (by omega)
  omega

theorem ternary_threshold_ge_thirty_seven {N : ℕ}
    (h : ∀ z : R, TotallyPositive z → (N : ℤ) ≤ z.norm → TernaryAt z) : 37 ≤ N := by
  by_contra hn
  apply six_has_no_ternary
  apply h
  · change (0 : ℤ) < 6 ∧ 0 < (36 : ℤ)
    decide
  · change (N : ℤ) ≤ 36
    omega

/-! ## Reduction by totally positive units -/

/-- Multiplication by a totally positive unit transports all three summands. -/
theorem ternary_mul_positive_unit {z : R} (hz : TernaryAt z) (u : R) (hu : IsUnit u)
    (tu : TotallyPositive u) : TernaryAt (z*u) := by
  obtain ⟨p,q,r,hp,hq,hr,tp,tq,tr,hz⟩ := hz
  obtain ⟨e,he⟩ := hu
  have assoc (x : R) : Associated x (x*u) := ⟨e, by rw [he]⟩
  refine ⟨p*u,q*u,r*u,(assoc p).prime_iff.mp hp,(assoc q).prime_iff.mp hq,
    (assoc r).prime_iff.mp hr,Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed p u tp tu,
    Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed q u tq tu,
    Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed r u tr tu,?_⟩
  rw [hz, add_mul, add_mul]

/-- Each totally positive element is a balanced representative times a
totally positive unit of norm one. -/
theorem balanced_representative_unit {z : R} (tz : TotallyPositive z) :
    ∃ w e : R, TotallyPositive w ∧ w.norm = z.norm ∧ -w.re ≤ 2*w.im ∧ 2*w.im ≤ w.re ∧
      IsUnit e ∧ TotallyPositive e ∧ e.norm = 1 ∧ z = w*e := by
  suffices H : ∀ a : ℕ, ∀ z : R, z.re.toNat = a → TotallyPositive z →
      ∃ w e : R, TotallyPositive w ∧ w.norm = z.norm ∧ -w.re ≤ 2*w.im ∧ 2*w.im ≤ w.re ∧
        IsUnit e ∧ TotallyPositive e ∧ e.norm = 1 ∧ z = w*e from H _ z rfl tz
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro z ha tz
    have step (u v : R) (tu : TotallyPositive u) (tv : TotallyPositive v)
        (hun : u.norm = 1) (hvn : v.norm = 1) (hinv : u*v=1) (dec : (z*u).re < z.re) :
        ∃ w e : R, TotallyPositive w ∧ w.norm = z.norm ∧ -w.re ≤ 2*w.im ∧ 2*w.im ≤ w.re ∧
          IsUnit e ∧ TotallyPositive e ∧ e.norm = 1 ∧ z = w*e := by
      have tzu : TotallyPositive (z*u) :=
        Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed z u tz tu
      have hdec : (z*u).re.toNat < a := by
        have ht := tzu.1
        omega
      obtain ⟨w,e,tw,hn,hlo,hhi,he,te,hen,hzu⟩ := ih _ hdec (z*u) rfl tzu
      have hv : IsUnit v := Zsqrtd.norm_eq_one_iff.mp (by rw [hvn]; decide)
      refine ⟨w,e*v,tw,by simpa [Zsqrtd.norm_mul,hun] using hn,hlo,hhi,he.mul hv,
        Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed e v te tv,
        by rw [Zsqrtd.norm_mul,hen,hvn]; decide,?_⟩
      calc z = (z*u)*v := by rw [mul_assoc,hinv,mul_one]
           _ = w*(e*v) := by rw [hzu,mul_assoc]
    by_cases hl : -z.re ≤ 2*z.im
    · by_cases hu : 2*z.im ≤ z.re
      · exact ⟨z,1,tz,rfl,hl,hu,isUnit_one,by change (0:ℤ)<1 ∧ (0:ℤ)<1; decide,
          by decide,by rw [mul_one]⟩
      · apply step (⟨3,-2⟩ : R) (⟨3,2⟩ : R)
        · change (0 : ℤ) < 3 ∧ (0 : ℤ) < 1; decide
        · change (0 : ℤ) < 3 ∧ (0 : ℤ) < 1; decide
        · decide
        · decide
        · decide
        · change z.re*3 + 2*z.im*(-2) < z.re
          omega
    · apply step (⟨3,2⟩ : R) (⟨3,-2⟩ : R)
      · change (0 : ℤ) < 3 ∧ (0 : ℤ) < 1; decide
      · change (0 : ℤ) < 3 ∧ (0 : ℤ) < 1; decide
      · decide
      · decide
      · decide
      · change z.re*3 + 2*z.im*2 < z.re
        omega

/-- Ternary representations of a balanced representative lift to the
original element through a totally positive unit. -/
theorem balanced_representative {z : R} (tz : TotallyPositive z) :
    ∃ w : R, TotallyPositive w ∧ w.norm = z.norm ∧ -w.re ≤ 2*w.im ∧ 2*w.im ≤ w.re ∧
      (TernaryAt w → TernaryAt z) := by
  obtain ⟨w,e,tw,hn,hl,hu,he,te,_,hz⟩ := balanced_representative_unit tz
  refine ⟨w,tw,hn,hl,hu,?_⟩
  intro hw
  rw [hz]
  exact ternary_mul_positive_unit hw e he te

/-! ## The finite certificate -/

private def good (z : R) : Bool :=
  decide (0 < z.re ∧ 0 < z.norm ∧
    (z.norm.natAbs.Prime ∨ (let p := z.norm.natAbs.sqrt
      p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ z.norm.natAbs = p^2)))

private theorem good_sound {z : R} (hg : good z = true) : Prime z ∧ TotallyPositive z := by
  obtain ⟨hr,hn,hp⟩ := of_decide_eq_true hg
  refine ⟨(Conjectures.Goldbach.Zsqrt2PrimeNormCriterion z).mpr ?_,hr,hn⟩
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr ⟨_,h⟩

private def small : Fin 5 → R := ![⟨2,-1⟩, ⟨2,1⟩, ⟨3,-1⟩, ⟨3,0⟩, ⟨3,1⟩]

private theorem small_good : ∀ i : Fin 5, good (small i) = true := by decide +kernel

private def boxEntry (i j : Fin 29) : R := ⟨(i.val : ℤ), (j.val : ℤ)-14⟩

private def tested (z : R) : Prop :=
  -z.re ≤ 2*z.im ∧ 2*z.im ≤ z.re ∧ 37 ≤ z.norm ∧ z.norm ≤ 400

private instance (z : R) : Decidable (tested z) := by unfold tested; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem box_verified : ∀ i j : Fin 29,
    tested (boxEntry i j) → ∃ p q : Fin 5,
      good (boxEntry i j - small p - small q) = true := by decide +kernel

/-- Balanced representatives with norm from 37 through 400 all have a
three-prime decomposition. The first two primes belong to a set of five. -/
theorem ternary_balanced_norm37_400 {z : R} (tz : TotallyPositive z)
    (hl : -z.re ≤ 2*z.im) (hu : 2*z.im ≤ z.re)
    (hn : 37 ≤ z.norm) (hN : z.norm ≤ 400) : TernaryAt z := by
  have hsize : z.re*z.re ≤ 800 := by
    rw [Zsqrtd.norm_def] at hN
    have hprod := mul_nonneg (by omega : 0 ≤ z.re-2*z.im) (by omega : 0 ≤ z.re+2*z.im)
    nlinarith only [hprod,hN]
  have ha : z.re ≤ 28 := by
    by_contra h
    have h' : 29 ≤ z.re := by omega
    nlinarith [sq_nonneg (z.re-29)]
  obtain ⟨hpos,_⟩ := tz
  let i : Fin 29 := ⟨z.re.toNat, by omega⟩
  let j : Fin 29 := ⟨(z.im+14).toNat, by omega⟩
  have hentry : boxEntry i j = z := by
    ext
    · change (z.re.toNat : ℤ) = z.re
      omega
    · change ((z.im+14).toNat : ℤ)-14 = z.im
      omega
  have hm := box_verified i j
  rw [hentry] at hm
  obtain ⟨p,q,hg⟩ := hm ⟨hl,hu,hn,hN⟩
  obtain ⟨hpp,tpp⟩ := good_sound (small_good p)
  obtain ⟨hpq,tpq⟩ := good_sound (small_good q)
  obtain ⟨hpr,tpr⟩ := good_sound hg
  exact ⟨small p,small q,_,hpp,hpq,hpr,tpp,tpq,tpr,by abel⟩

/-- Every totally positive element of ℤ[√2] of norm in [37,400] is a sum
of three totally positive prime elements. -/
theorem ternary_norm37_400 {z : R} (tz : TotallyPositive z)
    (hn : 37 ≤ z.norm) (hN : z.norm ≤ 400) : TernaryAt z := by
  obtain ⟨w,tw,hw,hl,hu,lift⟩ := balanced_representative tz
  exact lift (ternary_balanced_norm37_400 tw hl hu (by simpa only [hw] using hn)
    (by simpa only [hw] using hN))

/-- On targets of norm at most 400, 37 is the least valid threshold. -/
theorem least_threshold_through_400 (N : ℕ) :
    (∀ z : R, TotallyPositive z → (N : ℤ) ≤ z.norm → z.norm ≤ 400 → TernaryAt z) ↔ 37 ≤ N := by
  constructor
  · intro h
    by_contra hN
    apply six_has_no_ternary
    apply h
    · change (0 : ℤ) < 6 ∧ (0 : ℤ) < 36
      decide
    · change (N : ℤ) ≤ 36
      omega
    · decide
  · intro h z tz hn hN
    exact ternary_norm37_400 tz (by omega) hN

/-! ## A common unbounded family -/

private def rationalNat (n : ℕ) : R := ⟨(n : ℤ),0⟩

private theorem inert_prime {p : ℕ} (hp : p.Prime) (hm : p%8=3 ∨ p%8=5) :
    Prime (rationalNat p) := by
  apply (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr
  right
  refine ⟨p,hp,hm,?_⟩
  simp [rationalNat,Zsqrtd.norm_def,Int.natAbs_mul,pow_two]

private theorem positive_nat {n : ℕ} (hn : 0<n) : TotallyPositive (rationalNat n) := by
  change 0<(n:ℤ) ∧ 0<(n:ℤ)*n-2*0*0
  have h : 0<(n:ℤ) := by exact_mod_cast hn
  simpa using And.intro h (mul_pos h h)

/-- The remainder is an exact product of two totally positive primes, which
strengthens the disjunction and sign requirements on the frozen Chen side. -/
def PositiveSemiprimeChenAt (z : R) : Prop :=
  ∃ p a b : R, Prime p ∧ Prime a ∧ Prime b ∧ TotallyPositive p ∧
    TotallyPositive a ∧ TotallyPositive b ∧ z=p+a*b

theorem PositiveSemiprimeChenAt.chenAt {z : R} (hz : PositiveSemiprimeChenAt z) : ChenAt z := by
  obtain ⟨p,a,b,hp,ha,hb,_,_,_,he⟩ := hz
  exact ⟨p,a*b,hp,Or.inr ⟨a,b,ha,hb,rfl⟩,he⟩

/-- For an inert odd rational prime p, the rational integer p+9 has both
representations. The identities 9=3·3=(2+√2)+(7−√2) give explicit summands. -/
theorem inert_prime_plus_nine {p : ℕ} (hp : p.Prime) (hm : p%8=3 ∨ p%8=5) :
    let z : R := ⟨((p+9:ℕ):ℤ),0⟩
    TotallyPositive z ∧ rootTwo ∣ z ∧ TernaryAt z ∧ PositiveSemiprimeChenAt z := by
  have hp' := inert_prime hp hm
  have pp := positive_nat hp.pos
  have h3 := inert_prime (p:=3) (by decide) (by decide)
  have p3 := positive_nat (n:=3) (by decide)
  have h2 : Prime (⟨2,1⟩ : R) :=
    (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr (Or.inl (by decide))
  have h7 : Prime (⟨7,-1⟩ : R) :=
    (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr (Or.inl (by decide))
  refine ⟨positive_nat (by omega),?_,?_,?_⟩
  · apply (RamifiedTwoProof.sqrt_dvd _).mpr
    change (2:ℤ) ∣ (↑(p+9) : ℤ)
    omega
  · refine ⟨rationalNat p,⟨2,1⟩,⟨7,-1⟩,hp',h2,h7,pp,
      ⟨by decide,by decide⟩,⟨by decide,by decide⟩,?_⟩
    ext <;> simp [rationalNat]
    omega
  · refine ⟨rationalNat p,rationalNat 3,rationalNat 3,hp',h3,h3,pp,p3,p3,?_⟩
    ext <;> simp [rationalNat,Zsqrtd.re_mul,Zsqrtd.im_mul]

/-- Both frozen conclusions hold simultaneously at rational even targets of
arbitrarily large norm, with the exact-two-factor branch of Chen. -/
theorem cofinal_common_rational_targets (N : ℕ) :
    ∃ n : ℕ, N<n ∧ let z : R := ⟨(n:ℤ),0⟩
      TotallyPositive z ∧ (N:ℤ)≤z.norm ∧ rootTwo ∣ z ∧ TernaryAt z ∧
        PositiveSemiprimeChenAt z := by
  obtain ⟨p,hp,hpr,hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q:=8) (a:=3) (by decide) (by decide)
  have hmod : p%8=3 := hm
  obtain ⟨hz,he,ht,hc⟩ := inert_prime_plus_nine hpr (.inl hmod)
  refine ⟨p+9,by omega,hz,?_,he,ht,hc⟩
  change (N:ℤ) ≤ (↑(p+9):ℤ)*↑(p+9)-2*0*0
  have hle : (N:ℤ) < (↑(p+9):ℤ) := by omega
  nlinarith [sq_nonneg ((↑(p+9):ℤ)-1)]

theorem cofinal_ternary_and_chen (N : ℕ) :
    ∃ n : ℕ, N < n ∧ let z : R := ⟨(n : ℤ), 0⟩
      TotallyPositive z ∧ (N : ℤ) ≤ z.norm ∧ rootTwo ∣ z ∧ TernaryAt z ∧ ChenAt z := by
  obtain ⟨n,hn,tz,hN,he,ht,hc⟩ := cofinal_common_rational_targets N
  exact ⟨n,hn,tz,hN,he,ht,hc.chenAt⟩

#print axioms ternary_threshold_ge_thirty_seven
#print axioms ternary_norm37_400
#print axioms least_threshold_through_400
#print axioms cofinal_common_rational_targets
#print axioms cofinal_ternary_and_chen

end Zsqrt2GoldbachEvidence
