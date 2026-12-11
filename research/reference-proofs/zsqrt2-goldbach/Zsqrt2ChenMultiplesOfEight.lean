import Zsqrt2FiniteTernaryAndChen

/-!
# Genuinely quadratic Chen witnesses at rational multiples of eight

Every Chen witness at a rational multiple of eight has two summands with
nonzero √2 coefficient. An explicit family at 8r for inert rational primes
r realizes the exact two-prime branch with arbitrarily large target norm.
-/

namespace Zsqrt2GoldbachEvidence

/-! ## The obstruction to rational summands -/

private local instance : Zsqrtd.Nonsquare 2 := by
  constructor
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn

private local instance : IsDomain R := @Zsqrtd.instIsDomainCastInt 2 inferInstance

private abbrev inert (n : ℕ) := n%8=3 ∨ n%8=5

private theorem table : ∀ i j : Fin 8, inert (i.val*j.val) →
    (inert i.val ∨ inert j.val) ∧ ¬ (inert i.val ∧ inert j.val) := by decide +kernel

private theorem inert_product (a b : ℕ) (hm : inert (a*b)) :
    (inert a ∨ inert b) ∧ ¬(inert a ∧ inert b) := by
  let i : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨b%8,Nat.mod_lt _ (by decide)⟩
  have hval : (i.val*j.val)%8 = (a*b)%8 := (Nat.mul_mod a b 8).symm
  have h := table i j (by simpa only [inert,hval] using hm)
  simpa only [i,j,inert,Nat.mod_mod] using h

private theorem inert_factor (n : ℕ) (hn : inert n) :
    ∃ p : ℕ, p.Prime ∧ inert p ∧ p∣n := by
  induction n using Nat.recOnMul with
  | zero => norm_num [inert] at hn
  | one => norm_num [inert] at hn
  | prime p hp => exact ⟨p,hp,hn,dvd_rfl⟩
  | mul a b ia ib =>
    rcases (inert_product a b hn).1 with ha | hb
    · obtain ⟨p,hp,hm,hd⟩ := ia ha
      exact ⟨p,hp,hm,dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p,hp,hm,hd⟩ := ib hb
      exact ⟨p,hp,hm,dvd_mul_of_dvd_right hd _⟩

private theorem scalar_norm (s : ℤ) : (s:R).norm.natAbs=s.natAbs^2 := by
  simp [Zsqrtd.norm_def,Int.natAbs_mul,pow_two]

private theorem scalar_prime (s : ℤ) :
    Prime (s:R) ↔ s.natAbs.Prime ∧ inert s.natAbs := by
  rw [Conjectures.Goldbach.Zsqrt2PrimeNormCriterion,scalar_norm]
  constructor
  · rintro (h | ⟨p,hp,hm,hs⟩)
    · exact ((Nat.Prime.not_prime_pow (by decide : 2≤2)) h).elim
    · have heq : s.natAbs=p := Nat.pow_left_injective (by decide : 2≠0) hs
      simpa only [heq] using And.intro hp hm
  · exact fun ⟨hp,hm⟩ => Or.inr ⟨s.natAbs,hp,hm,rfl⟩

private theorem signed_class (s : ℤ) :
    inert s.natAbs ↔ s%8=3 ∨ s%8=5 := by
  have convertClass (n : ℕ) : inert n ↔ (n:ℤ)%8=3 ∨ (n:ℤ)%8=5 := by
    constructor
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; exact_mod_cast h
  rw [convertClass,Int.natCast_natAbs]
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    omega

private theorem excludes_scalar_remainder {m : ℤ} (hm : inert m.natAbs) :
    ¬(IsUnit (m:R) ∨ ∃ a b : R, Prime a ∧ Prime b ∧ (m:R)=a*b) := by
  rintro (hunit | ⟨a,b,ha,hb,hab⟩)
  · have hu := Zsqrtd.norm_eq_one_iff.mpr hunit
    rw [scalar_norm] at hu
    have h : m.natAbs=1 := Nat.pow_left_injective (by decide : 2≠0) (by simpa using hu)
    simp [h,inert] at hm
  · obtain ⟨p,hp,hi,hd⟩ := inert_factor _ hm
    obtain ⟨s,hs⟩ := Int.natCast_dvd.mpr hd
    have hm' : inert (p*s.natAbs) := by simpa only [hs,Int.natAbs_mul,Int.natAbs_natCast] using hm
    have hni : ¬inert s.natAbs := fun h => (inert_product _ _ hm').2 ⟨hi,h⟩
    have hpr : Prime (p:R) := by
      simpa only [Int.cast_natCast,Int.natAbs_natCast] using
        ((scalar_prime (p:ℤ)).mpr (by simpa only [Int.natAbs_natCast] using And.intro hp hi))
    have hmul : (p:R)*(s:R)=a*b := by
      have hcast := congrArg (fun x : ℤ => (x:R)) hs
      simpa only [Int.cast_mul,Int.cast_natCast] using hcast.symm.trans hab
    have no_scalar (x y : R) (hx : Prime x) (hy : Prime y)
        (hxy : (p:R)*(s:R)=x*y) (hdx : (p:R)∣x) : False := by
      obtain ⟨u,hu⟩ := hpr.associated_of_dvd hx hdx
      have hrest : (s:R)=(u:R)*y :=
        mul_left_cancel₀ hpr.ne_zero (by rw [← mul_assoc,hu,hxy])
      have hAssoc : Associated y (s:R) := ⟨u,by rw [hrest,mul_comm]⟩
      exact hni ((scalar_prime s).mp (hAssoc.prime_iff.mp hy)).2
    have hdprod : (p:R)∣a*b := ⟨(s:R),hmul.symm⟩
    rcases hpr.dvd_or_dvd hdprod with h | h
    · exact no_scalar a b ha hb hmul h
    · exact no_scalar b a hb ha (by rw [mul_comm b a]; exact hmul) h

/-- For any multiple of eight, both summands of each frozen Chen witness have
nonzero √2 coefficient. This includes unrestricted signs and exact products
of arbitrary prime elements. -/
theorem chen_rational_multiple_eight_nonrational {n : ℤ} (hn : 8∣n) {p q : R}
    (hp : Prime p) (hq : IsUnit q ∨ ∃ a b : R, Prime a ∧ Prime b ∧ q=a*b)
    (hz : (n:R)=p+q) : p.im≠0 ∧ q.im≠0 := by
  have him : 0=p.im+q.im := congrArg Zsqrtd.im hz
  have hnp : p.im≠0 := by
    intro hzero
    have hpe : p=(p.re:R) := by ext <;> simp [hzero]
    have hpmod := (signed_class p.re).mp ((scalar_prime p.re).mp (hpe ▸ hp)).2
    have hqi : q.im=0 := by omega
    have hqe : q=(q.re:R) := by ext <;> simp [hqi]
    have hreal : n=p.re+q.re := congrArg Zsqrtd.re hz
    have hqmod : inert q.re.natAbs := (signed_class q.re).mpr (by omega)
    exact excludes_scalar_remainder hqmod (hqe ▸ hq)
  exact ⟨hnp,fun hq' => hnp (by omega)⟩

/-! ## Explicit witnesses with nonzero quadratic coefficients -/

private theorem positive_prime_times_unit {s u : R}
    (hs : Prime s) (ts : TotallyPositive s) (hu : IsUnit u) (tu : TotallyPositive u) :
    Prime (s*u) ∧ TotallyPositive (s*u) := by
  obtain ⟨e, he⟩ := hu
  have ha : Associated s (s*u) := ⟨e, by rw [he]⟩
  exact ⟨ha.prime_iff.mp hs, Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed s u ts tu⟩

/-- A positive unit-plus-prime representation becomes an exact Chen
representation after multiplication by any totally positive prime. -/
theorem positive_semiprime_mul_of_prime_plus_unit {s p u z : R}
    (hs : Prime s) (ts : TotallyPositive s) (hp : Prime p) (tp : TotallyPositive p)
    (hu : IsUnit u) (tu : TotallyPositive u) (hz : z = p+u) :
    PositiveSemiprimeChenAt (s*z) := by
  obtain ⟨hsu, tsu⟩ := positive_prime_times_unit hs ts hu tu
  exact ⟨s*u, s, p, hsu, hs, hp, tsu, ts, tp, by rw [hz, mul_add, add_comm]⟩

theorem eight_equals_prime_plus_unit :
    let p : R := ⟨5, 2⟩
    let u : R := ⟨3, -2⟩
    Prime p ∧ IsUnit u ∧ TotallyPositive p ∧ TotallyPositive u ∧
      (⟨8, 0⟩ : R) = p + u := by
  exact ⟨(Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr (Or.inl (by decide)),
    Zsqrtd.norm_eq_one_iff.mp (by decide), ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩

/-- Multiplying the seed identity by an inert rational prime produces an
exact two-prime remainder.  The displayed coefficients identify both
nonrational summands. -/
theorem eight_times_inert_prime {r : ℕ} (hp : r.Prime) (hi : r % 8 = 3 ∨ r % 8 = 5) :
    let s : R := ⟨(r : ℤ), 0⟩
    let u : R := ⟨3, -2⟩
    let v : R := ⟨5, 2⟩
    Prime (s*u) ∧ Prime s ∧ Prime v ∧
      TotallyPositive (s*u) ∧ TotallyPositive s ∧ TotallyPositive v ∧
      (s*u).im = -(2*(r : ℤ)) ∧ (s*v).im = 2*(r : ℤ) ∧
      (⟨8*(r : ℤ), 0⟩ : R) = s*u + s*v := by
  let s : R := ⟨(r : ℤ), 0⟩
  let u : R := ⟨3, -2⟩
  let v : R := ⟨5, 2⟩
  obtain ⟨hv, hu, tv, tu, _⟩ := eight_equals_prime_plus_unit
  have hs : Prime s := by
    apply (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr
    refine Or.inr ⟨r, hp, hi, ?_⟩
    simp [s, Zsqrtd.norm_def, Int.natAbs_mul, pow_two]
  have hr : (0 : ℤ) < r := by exact_mod_cast hp.pos
  have ts : TotallyPositive s := ⟨hr, by simpa [s, Zsqrtd.norm_def] using mul_pos hr hr⟩
  obtain ⟨hsu, tsu⟩ := positive_prime_times_unit hs ts hu tu
  refine ⟨hsu, hs, hv, tsu, ts, tv, ?_, ?_, ?_⟩
  · change (r : ℤ)*(-2) + 0*3 = -(2*(r : ℤ))
    ring
  · change (r : ℤ)*2 + 0*5 = 2*(r : ℤ)
    ring
  · ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

/-- The norm is unbounded even after restricting the rational targets to
multiples of eight and requiring three totally positive prime factors in
the representation p + a*b. -/
theorem cofinal_positive_chen_multiples_eight (N : ℕ) :
    ∃ r : ℕ, N < r ∧ r.Prime ∧ r % 8 = 3 ∧
      let z : R := ⟨8*(r : ℤ), 0⟩
      TotallyPositive z ∧ rootTwo ∣ z ∧ (N : ℤ) < z.norm ∧ PositiveSemiprimeChenAt z := by
  obtain ⟨r, hNr, hr, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q:=8) (a:=3) (by decide) (by decide)
  have hi : r % 8 = 3 := hmod
  obtain ⟨hpu, hs, hv, tpu, ts, tv, _, _, he⟩ := eight_times_inert_prime hr (Or.inl hi)
  let z : R := ⟨8*(r : ℤ), 0⟩
  have hpos : 0 < 8*(r : ℤ) := by exact_mod_cast (show 0 < 8*r by have := hr.pos; omega)
  have hz : z.norm = (8*(r : ℤ))^2 := by simp [z, Zsqrtd.norm_def, pow_two]
  refine ⟨r, hNr, hr, hi, ⟨hpos, hz.symm ▸ sq_pos_of_pos hpos⟩, ?_, ?_,
    ⟨_, _, _, hpu, hs, hv, tpu, ts, tv, he⟩⟩
  · apply (RamifiedTwoProof.sqrt_dvd _).mpr
    exact ⟨4*(r : ℤ), by change 8*(r : ℤ) = 2*(4*r); ring⟩
  · change (N : ℤ) < z.norm
    rw [hz]
    have hNr' : (N : ℤ) < r := by exact_mod_cast hNr
    nlinarith [sq_nonneg (8*(r : ℤ)-1)]

theorem cofinal_exact_chen_with_quadratic_summands (N : ℕ) :
    ∃ r : ℕ, N < r ∧ r.Prime ∧ r % 8 = 3 ∧ let z : R := ⟨8*(r:ℤ),0⟩
      TotallyPositive z ∧ rootTwo ∣ z ∧ (N:ℤ) < z.norm ∧ PositiveSemiprimeChenAt z ∧
      ∀ p q : R, Prime p → (IsUnit q ∨ ∃ a b : R, Prime a ∧ Prime b ∧ q = a*b) →
        z = p+q → p.im ≠ 0 ∧ q.im ≠ 0 := by
  obtain ⟨r,hn,hp,hm,tz,he,hN,hc⟩ := cofinal_positive_chen_multiples_eight N
  refine ⟨r,hn,hp,hm,tz,he,hN,hc,?_⟩
  intro p q hPrime hRem hSum
  exact chen_rational_multiple_eight_nonrational (n:=8*(r:ℤ)) ⟨r,rfl⟩ hPrime hRem hSum

/-! ## The three even residue classes with rational witnesses -/

def RationalExactChenAt (n : ℕ) : Prop :=
  ∃ p a b : ℕ, Prime (p:R) ∧ Prime (a:R) ∧ Prime (b:R) ∧ n=p+a*b

private theorem inert_nat {n : ℕ} (hp : n.Prime) (hm : n%8=3 ∨ n%8=5) : Prime (n:R) := by
  apply (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr
  refine .inr ⟨n,hp,hm,?_⟩
  simp [Zsqrtd.norm_def,Int.natAbs_mul,pow_two]

theorem RationalExactChenAt.chenAt {n : ℕ} (hc : RationalExactChenAt n) : ChenAt (n:R) := by
  obtain ⟨p,a,b,hp,ha,hb,hn⟩ := hc
  exact ⟨(p:R),(a:R)*(b:R),hp,.inr ⟨(a:R),(b:R),ha,hb,rfl⟩,by rw [hn]; push_cast; rfl⟩

set_option maxRecDepth 8000 in
private theorem common_offset {p b : ℕ} (hp : p.Prime) (hr : p%8=3 ∨ p%8=5)
    (hb : b=3 ∨ b=5) : TernaryAt ((p+3*b:ℕ):R) ∧ RationalExactChenAt (p+3*b) := by
  let x : R := ⟨2,1⟩
  let y : R := ⟨3*(b:ℤ)-2,-1⟩
  have hp' := inert_nat hp hr
  have h3 := inert_nat (n:=3) (by decide) (by decide)
  have hb' : Prime (b:R) := by
    rcases hb with rfl | rfl <;> exact inert_nat (by decide) (by decide)
  have tp : TotallyPositive (p:R) := by
    have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
    exact ⟨by simpa using hpos,by simpa [Zsqrtd.norm_def] using mul_pos hpos hpos⟩
  have hx : Prime x := (Conjectures.Goldbach.Zsqrt2PrimeNormCriterion x).mpr (.inl (by decide))
  have hy : Prime y ∧ TotallyPositive y := by
    rcases hb with rfl | rfl <;> exact
      ⟨(Conjectures.Goldbach.Zsqrt2PrimeNormCriterion _).mpr (.inl (by decide)),
        ⟨by decide,by decide⟩⟩
  refine ⟨⟨(p:R),x,y,hp',hx,hy.1,tp,⟨by decide,by decide⟩,hy.2,?_⟩,
    ⟨p,3,b,hp',h3,hb',rfl⟩⟩
  ext <;> simp [x,y]

private theorem cofinal_offset (r b : ℕ) (hr : r=3 ∨ r=5) (hb : b=3 ∨ b=5) (N : ℕ) :
    ∃ n : ℕ, N<n ∧ n%8=(r+3*b)%8 ∧ TernaryAt (n:R) ∧ RationalExactChenAt n := by
  have hcop : r.Coprime 8 := by rcases hr with rfl | rfl <;> decide
  obtain ⟨p,hN,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq N (q:=8) (a:=r) (by decide) hcop
  have hlt : r<8 := by omega
  have hmod : p%8=r := by simpa only [Nat.mod_eq_of_lt hlt] using (show p%8=r%8 from hm)
  obtain ⟨ht,hc⟩ := common_offset hp (by omega) hb
  refine ⟨p+3*b,by omega,?_,ht,hc⟩
  exact hm.add_right _

/-- For the four even residues modulo eight, precisely 2, 4 and 6 support
arbitrarily large targets with a positive ternary representation and an exact
Chen representation in which the first summand and both factors are rational
positive primes in ℤ[√2]. The impossibility in the zero class even holds when
the factors of the rational remainder are allowed to be quadratic. -/
theorem cofinal_even_rational_classes (c : ℕ) (hlt : c<8) (he : 2∣c) :
    (∀ N : ℕ, ∃ n : ℕ, N<n ∧ n%8=c ∧ TernaryAt (n:R) ∧ RationalExactChenAt n) ↔
      c=2 ∨ c=4 ∨ c=6 := by
  constructor
  · intro hw
    have hnonzero : c≠0 := by
      rintro rfl
      obtain ⟨n,_,hmod,_,p,a,b,hp,ha,hb,hn⟩ := hw 0
      have h8 : (8:ℤ)∣(n:ℤ) := by exact_mod_cast (Nat.dvd_of_mod_eq_zero hmod)
      have hsum : ((n:ℤ):R)=(p:R)+(a:R)*(b:R) := by rw [hn]; push_cast; rfl
      have hquadratic := chen_rational_multiple_eight_nonrational h8 hp
        (.inr ⟨(a:R),(b:R),ha,hb,rfl⟩) hsum
      exact hquadratic.1 (by simp)
    omega
  · rintro (rfl | rfl | rfl) N
    · exact cofinal_offset 3 5 (.inl rfl) (.inr rfl) N
    · exact cofinal_offset 3 3 (.inl rfl) (.inl rfl) N
    · exact cofinal_offset 5 3 (.inr rfl) (.inl rfl) N

#print axioms chen_rational_multiple_eight_nonrational
#print axioms positive_semiprime_mul_of_prime_plus_unit
#print axioms cofinal_positive_chen_multiples_eight
#print axioms cofinal_exact_chen_with_quadratic_summands
#print axioms cofinal_even_rational_classes

end Zsqrt2GoldbachEvidence
