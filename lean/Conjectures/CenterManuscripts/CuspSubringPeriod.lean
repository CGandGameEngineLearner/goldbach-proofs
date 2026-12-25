import Mathlib

-- A finite relation for x absorbs a power of any integral denominator u.
-- If 1 = x*u + v with x*v integral in the given subring, descend one
-- exponent at a time to obtain membership of x itself.
private theorem descend31 {F : Type} [Field F] (B : Subring F) (x u v : F)
    (hx : IsIntegral B x) (hu : u ∈ B) (hxu : x * u ∈ B)
    (hxv : x * v ∈ B) (he : x * u + v = 1) : x ∈ B := by
  let n := (minpoly B x).natDegree
  have hp : x ^ (n+1) ∈ Submodule.span B (Set.range fun i : Fin n => x ^ (i : ℕ)) :=
    hx.mem_span_pow ⟨Polynomial.X ^ (n+1), by rw [map_pow, Polynomial.aeval_X]⟩
  have hm : x ^ (n+1) * u ^ n ∈ B := by
    refine Submodule.span_induction (p := fun z _ => z * u ^ n ∈ B) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i,rfl⟩
      have hi : (i : ℕ) ≤ n := i.isLt.le
      have e : x ^ (i : ℕ) * u ^ n = (x * u) ^ (i : ℕ) * u ^ (n - (i : ℕ)) := by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
      rw [e]
      exact B.mul_mem (B.pow_mem hxu _) (B.pow_mem hu _)
    · rw [zero_mul]
      exact B.zero_mem
    · intro y z _ _ hy hz
      rw [add_mul]
      exact B.add_mem hy hz
    · intro a z _ hz
      change (a : F) * z * u ^ n ∈ B
      rw [mul_assoc]
      exact B.mul_mem a.property hz
  have down (k : ℕ) : x * (x * u) ^ k ∈ B → x ∈ B := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      apply ih
      have e : x * (x * u) ^ k =
          x * (x * u) ^ (k+1) + x * v * (x * u) ^ k := by
        calc
          _ = x * (x * u) ^ k * (x * u + v) := by rw [he, mul_one]
          _ = _ := by rw [pow_succ]; ring
      rw [e]
      exact B.add_mem h (B.mul_mem hxv (B.pow_mem hxu _))
  apply down n
  rw [mul_pow, ← mul_assoc, ← pow_succ']
  exact hm

open NumberField in
set_option maxHeartbeats 900000 in
theorem overring31 (F : Type) [Field F] [NumberField F] (B : Subring F)
    (hB : ∀ y : 𝓞 F, (y : F) ∈ B) (x : F) (hx : IsIntegral B x) : x ∈ B := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hb' : (b : F) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hb)
  have hxb : (a : F) = x * (b : F) := (div_eq_iff hb').mp hx'
  -- In the Dedekind domain O, choose C with (a,b)*C = (b).
  let J : Ideal (𝓞 F) := Ideal.span {a} ⊔ Ideal.span {b}
  have hj : J ∣ Ideal.span {b} := Ideal.dvd_iff_le.mpr le_sup_right
  obtain ⟨C,hC⟩ := hj
  have hcomb : b ∈ J * C := by
    rw [← hC]
    exact Ideal.mem_span_singleton_self b
  rw [show J = Ideal.span {a} ⊔ Ideal.span {b} from rfl, Ideal.sup_mul] at hcomb
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hcomb
  obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  have hmul (y : 𝓞 F) (hy : y ∈ C) : x * (y : F) ∈ B := by
    have ha : a ∈ J := Submodule.mem_sup_left (Ideal.mem_span_singleton_self a)
    have hay : a * y ∈ Ideal.span {b} := hC.symm ▸ Ideal.mul_mem_mul ha hy
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hay
    have hw' := congrArg (algebraMap (𝓞 F) F) hw
    rw [map_mul, map_mul] at hw'
    change (a : F) * (y : F) = (b : F) * (w : F) at hw'
    rw [hxb, mul_comm x, mul_assoc] at hw'
    rw [mul_left_cancel₀ hb' hw']
    exact hB w
  have he' : x * (u : F) + (v : F) = 1 := by
    have H := congrArg (algebraMap (𝓞 F) F) he
    rw [map_add, map_mul, map_mul] at H
    change (a : F) * (u : F) + (b : F) * (v : F) = (b : F) at H
    rw [hxb, mul_comm x, mul_assoc, ← mul_add] at H
    exact mul_left_cancel₀ hb' (H.trans (mul_one _).symm)
  exact descend31 B x u v hx (hB u) (hmul u hu) (hmul v hv) he'


theorem period31 (c : ℕ) (hc : 0 < c) :
    ∃ N p : ℕ, 0 < p ∧ ∀ e ≥ N,
      (219 * (c:ℤ)) ∣ (3:ℤ)^(12*(e+p+1)) - 3^(12*(e+1)) := by
  have : NeZero (219*c) := ⟨Nat.mul_ne_zero (by decide) hc.ne'⟩
  let a := (3 : ZMod (219*c))^12
  obtain ⟨i,j,hlt,heq⟩ : ∃ i j : ℕ, i < j ∧ a^i = a^j := by
    obtain ⟨r,s,hrs,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^n)
    rcases lt_or_gt_of_ne hrs with hlt | hlt
    · exact ⟨r,s,hlt,h⟩
    · exact ⟨s,r,hlt,h.symm⟩
  refine ⟨i,j-i,Nat.sub_pos_of_lt hlt,?_⟩
  intro e he
  rw [← Nat.cast_ofNat (n := 219) (R := ℤ), ← Nat.cast_mul,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [Int.cast_pow, Int.cast_ofNat, pow_mul]
  change a^(e+1) = a^(e+(j-i)+1)
  rw [show e+1 = i+(e+1-i) by omega, show e+(j-i)+1 = j+(e+1-i) by omega,
    pow_add, pow_add, heq]

theorem periodOne31 (e : ℕ) :
    (219 : ℤ) ∣ (3:ℤ)^(12*(e+1)) - 3^(12*(0+1)) := by
  rw [← Nat.cast_ofNat (n := 219) (R := ℤ), ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [Int.cast_pow, Int.cast_ofNat, pow_mul]
  let a := (3 : ZMod 219)^12
  have haa : a*a = a := by decide
  change a^(0+1) = a^(e+1)
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ a (e+1), ← ih, zero_add, pow_one, haa]


private theorem strip31 {K : Type} [Field K] (A : Subring K)
    (X b u : K) (hX : IsIntegral A X) (hb : IsIntegral A b)
    (h : X*u = 1 + 3*b) (n : ℕ) (v : K) (huv : IsIntegral A (u*v))
    (hv : IsIntegral A ((3:K)^n*v)) : IsIntegral A v := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    have h3 : IsIntegral A (3:K) := isIntegral_algebraMap (x := (3 : A))
    have h3v : IsIntegral A (3*v) := by
      apply ih
      · rw [mul_left_comm]
        exact h3.mul huv
      · rwa [← mul_assoc, ← pow_succ]
    have ht := (hX.mul huv).sub (hb.mul h3v)
    rwa [← mul_assoc, h, show (1 + 3*b)*v - b*(3*v) = v by ring] at ht

open Polynomial in
private theorem quadratic31 {K : Type} [Field K] (A : Subring K)
    (X₀ d u : K) (hX : X₀ ∈ A) (hd : d ∈ A)
    (h : u^2 - (X₀ + 2*d)*u + d^2 = 0) : IsIntegral A u := by
  let m : A := ⟨X₀ + 2*d, A.add_mem hX (A.mul_mem (ofNat_mem A 2) hd)⟩
  let b : A := ⟨d^2, A.pow_mem hd 2⟩
  refine ⟨X^2 - C m * X + C b, by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
  exact h

set_option maxHeartbeats 850000 in
theorem extract31 (K : Type) [Field K] [NumberField K] (A : Subring K)
    (e : ℕ) (x y : K) (hx : x ∈ A) (hy : y ∈ A) (hX : 31+219*x ≠ 0)
    (he : (166+219*y)^2 = (31+219*x)^2*(166+219*y) + 2*3^(12*(e+1))*(31+219*x)^3) :
    ∃ u v : K, u*v = 4 ∧ IsIntegral A u ∧ IsIntegral A v ∧
      (∃ a b : A, (b:K) ≠ 0 ∧ u * (b:K) = (a:K)) ∧
      (31+219*x = u - 4*3^(12*(e+1)) + (3^(12*(e+1)))^2 * v) ∧
      (166+219*y = (31+219*x)*(u-2*3^(12*(e+1)))) := by
  let X := 31+219*x
  let Y := 166+219*y
  let k := 12*(e+1)
  let t := (3:K)^k
  let d := 2*t
  let u := d+Y/X
  change X ≠ 0 at hX
  change Y^2 = X^2*Y + d*X^3 at he
  have hXmem : X ∈ A := A.add_mem (ofNat_mem A 31) (A.mul_mem (ofNat_mem A 219) hx)
  have hYmem : Y ∈ A := A.add_mem (ofNat_mem A 166) (A.mul_mem (ofNat_mem A 219) hy)
  have htmem : t ∈ A := A.pow_mem (ofNat_mem A 3) k
  have hdmem : d ∈ A := A.mul_mem (ofNat_mem A 2) htmem
  have hi {z : K} (hz : z ∈ A) : IsIntegral A z :=
    isIntegral_algebraMap (x := (⟨z,hz⟩ : A))
  have hY : Y = X*(u-d) := by
    dsimp only [u]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hX]
  have hq : u^2 - (X + 2*d)*u + d^2 = 0 := by
    rw [hY] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hX)
    rw [mul_zero]
    linear_combination he
  have hu := quadratic31 A X d u hXmem hdmem hq
  have hu0 : u ≠ 0 := by
    intro heq
    have hd0 : d ≠ 0 := mul_ne_zero (by norm_num : (2:K) ≠ 0) (pow_ne_zero k (by norm_num : (3:K) ≠ 0))
    rw [heq] at hq
    simp [hd0] at hq
  let v := 4/u
  have huv : u*v = 4 := mul_div_cancel₀ _ hu0
  have ht : t^2*v = X+2*d-u := by
    apply mul_left_cancel₀ hu0
    rw [mul_left_comm, huv]
    dsimp only [d] at hq ⊢
    linear_combination hq
  have hXu : X*u = Y+X*d := by rw [hY]; ring
  have hv : IsIntegral A v := by
    let r := 2*(3:K)^(k-1)
    let b := 55 + 73*y + X*r
    have hr : r ∈ A := A.mul_mem (ofNat_mem A 2) (A.pow_mem (ofNat_mem A 3) _)
    have hb : b ∈ A := A.add_mem (A.add_mem (ofNat_mem A 55)
      (A.mul_mem (ofNat_mem A 73) hy)) (A.mul_mem hXmem hr)
    have hd : d = 3*r := by
      have hk : k-1+1 = k := by dsimp [k]; omega
      dsimp only [d,t,r]
      rw [mul_left_comm (3:K) 2, ← pow_succ', hk]
    have hh : X*u = 1+3*b := by rw [hXu, hd]; dsimp only [b, Y]; ring
    apply strip31 A X b u (hi hXmem) (hi hb) hh (k*2) v
    · rw [huv]
      exact hi (ofNat_mem A 4)
    · rw [pow_mul]
      change IsIntegral A (t^2*v)
      rw [ht]
      exact ((hi hXmem).add ((hi (ofNat_mem A 2)).mul (hi hdmem))).sub hu
  refine ⟨u,v,huv,hu,hv,?_,?_,hY⟩
  · exact ⟨⟨Y+X*d, A.add_mem hYmem (A.mul_mem hXmem hdmem)⟩,
      ⟨X,hXmem⟩, hX, (mul_comm u X).trans hXu⟩
  · change X = u - 4*t + t^2*v
    rw [ht]
    dsimp only [d]
    ring


set_option maxHeartbeats 1400000 in
theorem denom31 (K : Type) [Field K] [NumberField K] (A : Subring K)
    (hA : ∀ x : K, ∃ a b : A, (b:K) ≠ 0 ∧ x * (b:K) = (a:K)) :
    ∃ c : ℕ, 0 < c ∧ ∀ x ∈ Subring.closure ((A : Set K) ∪
      Set.range (fun y : NumberField.RingOfIntegers K => (y : K))), (c:K)*x ∈ A := by
  classical
  have single (x : K) : ∃ d : ℕ, 0 < d ∧ (d:K) * x ∈ A := by
    obtain ⟨a,b,hb,he⟩ := hA x
    have alg : IsAlgebraic ℤ (b : K) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr ((NumberField.isAlgebraic K).1 (b:K))
    obtain ⟨t,ht,z,hz,htz⟩ := alg.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hb)
    have le : Algebra.adjoin ℤ ({(b:K)} : Set K) ≤ subalgebraOfSubring A :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr b.property)
    have htA : t ∈ A := le ht
    have hx : (z:K) * x ∈ A := by
      have h : (z:K) * x = (a:K) * t := by
        change (b : K) * t = (z : K) at htz
        rw [← he, ← htz]
        ring
      exact h.symm ▸ A.mul_mem a.property htA
    refine ⟨z.natAbs, Int.natAbs_pos.mpr hz, ?_⟩
    rcases Int.natAbs_eq z with hp | hn
    · rw [hp, Int.cast_natCast] at hx
      exact hx
    · rw [hn, Int.cast_neg, Int.cast_natCast, neg_mul] at hx
      simpa using A.neg_mem hx
  let B := NumberField.integralBasis K
  choose d hd hmem using fun i => single (B i)
  let c := ∏ i, d i
  have pos : 0 < c := Finset.prod_pos fun i _ => hd i
  have basisMem (i) : (c:K)*B i ∈ A := by
    obtain ⟨u,hu⟩ : d i ∣ c := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [hu, Nat.cast_mul, mul_comm (d i : K), mul_assoc]
    exact A.mul_mem (natCast_mem A u) (hmem i)
  let O := NumberField.RingOfIntegers K
  let f := algebraMap O K
  have integralMem (y : O) : (c:K) * f y ∈ A := by
    have hy : f y ∈ Submodule.span ℤ (Set.range B) :=
      (NumberField.mem_span_integralBasis K).mpr ⟨y,rfl⟩
    generalize f y = u at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact basisMem i
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ h k => rw [mul_add]; exact A.add_mem h k
    | smul z x _ h =>
      rw [zsmul_eq_mul, mul_left_comm]
      exact A.mul_mem (intCast_mem A z) h
  let T := fun z : K => ∀ y : O, (c:K) * (z * f y) ∈ A
  have one : T 1 := fun y => by rw [one_mul]; exact integralMem y
  refine ⟨c,pos,?_⟩
  intro x hx
  have stable : ∀ z, T z → T (x*z) := by
    induction hx using Subring.closure_induction with
    | mem u hu =>
      intro z hz y
      rcases hu with hu | ⟨v,rfl⟩
      · rw [mul_assoc u, mul_left_comm]
        exact A.mul_mem hu (hz y)
      · change (c:K) * (f v * z * f y) ∈ A
        rw [mul_comm (f v), mul_assoc z, ← map_mul]
        exact hz (v*y)
    | zero =>
      intro z _ y
      rw [zero_mul,zero_mul,mul_zero]
      exact A.zero_mem
    | one =>
      intro z hz
      rw [one_mul]
      exact hz
    | add u v _ _ h k =>
      intro z hz y
      rw [add_mul,add_mul,mul_add]
      exact A.add_mem (h z hz y) (k z hz y)
    | neg u _ h =>
      intro z hz y
      rw [neg_mul,neg_mul,mul_neg]
      exact A.neg_mem (h z hz y)
    | mul u v _ _ h k =>
      intro z hz
      rw [mul_assoc]
      exact h (v*z) (k z hz)
  simpa only [map_one, mul_one] using stable 1 one 1


def bounded31 {K : Type} [Field K] (A : Subring K) (c : ℕ) : Prop :=
  ∀ x : K, IsIntegral A x → (∃ a b : A, (b:K) ≠ 0 ∧ x * (b:K) = (a:K)) → (c:K)*x ∈ A

theorem descent31 {K : Type} [Field K] (A : Subring K) (c : ℕ)
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (hc : ∀ y : F, IsIntegral A y → (c:F)*y ∈ (algebraMap A F).range) : bounded31 A c := by
  let i : F →+* K := IsFractionRing.lift A.subtype_injective
  have hi (x : A) : i (algebraMap A F x) = (x:K) :=
    IsFractionRing.lift_algebraMap A.subtype_injective x
  intro x hx h
  obtain ⟨a,b,hb,he⟩ := h
  let y := algebraMap A F a / algebraMap A F b
  have hy : i y = x := by
    dsimp [y]
    rw [map_div₀, hi,hi]
    exact ((eq_div_iff hb).mpr he).symm
  have hiy : IsIntegral A y := by
    apply RingHom.IsIntegralElem.of_map (g := i) i.injective
    rw [hy,show i.comp (algebraMap A F) = algebraMap A K from RingHom.ext hi]
    exact hx
  obtain ⟨z,hz⟩ := hc y hiy
  have hz' := congrArg i hz
  rw [hi,map_mul,map_natCast,hy] at hz'
  exact hz' ▸ z.property

set_option maxHeartbeats 1600000 in
theorem normalization31 (K : Type) [Field K] [NumberField K] (A : Subring K) :
    ∃ c : ℕ, 0 < c ∧ bounded31 A c := by
  let F := FractionRing A
  let i : F →+* K := IsFractionRing.lift A.subtype_injective
  letI : CharZero F := i.charZero
  let j : F →ₐ[ℚ] K := { i with commutes' := fun r => by simp }
  letI : NumberField F := { to_finiteDimensional := FiniteDimensional.of_injective j.toLinearMap j.injective }
  let R := (algebraMap A F).range
  have hR (x : F) : ∃ a b : R, (b:F) ≠ 0 ∧ x * (b:F) = (a:F) := by
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
    have hb' : algebraMap A F b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
    exact ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,hb',div_mul_cancel₀ _ hb'⟩
  let B := Subring.closure ((R : Set F) ∪ Set.range (fun y : NumberField.RingOfIntegers F => (y : F)))
  obtain ⟨c,hc,h⟩ := denom31 F R hR
  refine ⟨c,hc,descent31 A c F ?_⟩
  intro y hy
  apply h
  apply overring31 F B (fun z => Subring.subset_closure (Or.inr ⟨z,rfl⟩))
  let φ : A →+* B := (algebraMap A F).codRestrict B fun x => Subring.subset_closure (Or.inl ⟨x,rfl⟩)
  exact IsIntegral.map_of_comp_eq φ (RingHom.id F) rfl hy

theorem normalOne31 {K : Type} [Field K] (A : Subring K) [IsIntegrallyClosed A] :
    bounded31 A 1 := by
  apply descent31 A 1 (FractionRing A)
  intro x hx
  rw [Nat.cast_one,one_mul]
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hx


theorem move31 {K : Type} [Field K] (A : Subring K) (x y u v a b : K)
    (hx : x ∈ A) (hy : y ∈ A) (huv : u*v = 4)
    (hX : 31+219*x = u-4*a+a^2*v)
    (hY : 166+219*y = (31+219*x)*(u-2*a))
    (ha : a ∈ A) (hb : b ∈ A) (d : K) (hd : b-a = 219*d)
    (hd0 : d ∈ A) (hdu : d*u ∈ A) (hdv : d*v ∈ A) :
    ∃ x' ∈ A, ∃ y' ∈ A, (166+219*y')^2 =
      (31+219*x')^2*(166+219*y')+2*b*(31+219*x')^3 := by
  let X := 31+219*x
  let q := (b+a)*(d*v)-4*d
  let x' := x+q
  let y' := y+q*(u-2*b)-2*d*X
  have hXmem : X ∈ A := A.add_mem (ofNat_mem A 31) (A.mul_mem (ofNat_mem A 219) hx)
  have hq : q ∈ A := A.sub_mem (A.mul_mem (A.add_mem hb ha) hdv)
    (A.mul_mem (ofNat_mem A 4) hd0)
  have hqu : q*u ∈ A := by
    have h : q*u = (b+a)*(d*4)-4*(d*u) := by
      dsimp only [q]
      linear_combination (b+a)*d*huv
    rw [h]
    exact A.sub_mem (A.mul_mem (A.add_mem hb ha) (A.mul_mem hd0 (ofNat_mem A 4)))
      (A.mul_mem (ofNat_mem A 4) hdu)
  have hy' : y' ∈ A := by
    dsimp only [y']
    rw [mul_sub]
    exact A.sub_mem (A.add_mem hy (A.sub_mem hqu (A.mul_mem hq
      (A.mul_mem (ofNat_mem A 2) hb)))) (A.mul_mem (A.mul_mem (ofNat_mem A 2) hd0) hXmem)
  have hX' : 31+219*x' = u-4*b+b^2*v := by
    dsimp only [x', q]
    linear_combination hX + (4-(b+a)*v)*hd
  have hY' : 166+219*y' = (31+219*x')*(u-2*b) := by
    dsimp only [y', x', X]
    linear_combination hY + 2*(31+219*x)*hd
  have hsq : (u-2*b)^2 = (31+219*x')*u := by
    rw [hX']
    linear_combination -b^2*huv
  refine ⟨x', A.add_mem hx hq, y', hy', ?_⟩
  rw [hY', mul_pow, hsq]
  ring


set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.CuspSubringPeriod : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (A : Subring K), let sol := fun (e : ℕ) (x y : K) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; let W := fun e => ∃ x ∈ A, ∃ y ∈ A, sol e x y; (∃ N p : ℕ, 0 < p ∧ ∀ e ≥ N, (W (e+p) ↔ W e)) ∧ (IsIntegrallyClosed A → ∀ e, (W e ↔ W 0))) := by
  classical
  intro K inst nf A sol W
  have transfer (c : ℕ) (hc : bounded31 A c) (e f : ℕ)
      (hd : (219*(c:ℤ)) ∣ (3:ℤ)^(12*(f+1)) - 3^(12*(e+1))) : W e → W f := by
    rintro ⟨x,hx,y,hy,he⟩
    by_cases hX : 31+219*x = 0
    · refine ⟨x,hx,y,hy,?_⟩
      simpa [sol,hX] using he
    obtain ⟨u,v,huv,hu,hv,fu,h1,h2⟩ := extract31 K A e x y hx hy hX he
    have cu := hc u hu fu
    have cv : (c:K)*v ∈ A := by
      apply hc v hv
      obtain ⟨a,b,hb,h⟩ := fu
      have heq : v * (a:K) = 4*(b:K) := by rw [← h,← mul_assoc,mul_comm v u,huv]
      have hn : (a:K) ≠ 0 := by
        rw [← h]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one (show u*(v/4)=1 by
          rw [← mul_div_assoc,huv];norm_num)) hb
      refine ⟨⟨4 * (b:K), A.mul_mem (ofNat_mem A 4) b.property⟩,a,hn,?_⟩
      exact heq
    obtain ⟨k,hk⟩ := hd
    have ha (n : ℕ) : (3:K)^n ∈ A := A.pow_mem (ofNat_mem A 3) n
    apply move31 A x y u v _ _ hx hy huv h1 h2 (ha _) (ha _) ((k:K)*c)
    · have e' := congrArg (fun z : ℤ => (z:K)) hk
      push_cast at e'
      rw [e']
      ring
    · exact A.mul_mem (intCast_mem A k) (natCast_mem A c)
    · rw [mul_assoc];exact A.mul_mem (intCast_mem A k) cu
    · rw [mul_assoc];exact A.mul_mem (intCast_mem A k) cv
  have equiv (c : ℕ) (hc : bounded31 A c) (e f : ℕ)
      (hd : (219*(c:ℤ)) ∣ (3:ℤ)^(12*(f+1)) - 3^(12*(e+1))) : W f ↔ W e :=
    ⟨transfer c hc f e (by rw [← neg_sub];exact dvd_neg.mpr hd), transfer c hc e f hd⟩
  constructor
  · obtain ⟨c,hc,h⟩ := normalization31 K A
    obtain ⟨N,p,hp,hh⟩ := period31 c hc
    exact ⟨N,p,hp,fun e he => equiv c h e _ (hh e he)⟩
  · intro hi e
    apply equiv 1 (normalOne31 A) 0 e
    simpa using periodOne31 e
