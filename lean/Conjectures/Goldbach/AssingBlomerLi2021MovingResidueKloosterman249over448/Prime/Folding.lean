import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Separation
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergKl
-- SPDX-License-Identifier: Apache-2.0

/-! ### MoveSelberg -/

/-! Selberg's identity with the inverse multiplier and normalization 1/q. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {q r d e : ℕ} {j A n : ℤ}

open Bfi47Scs

def den (q : ℕ) (j n : ℤ) := Nat.gcd (Nat.gcd q j.natAbs) n.natAbs
def red (r q : ℕ) (j n : ℤ) := kl r q j n / (q:ℂ)

lemma mem_den (hq : 0 < q) :
    d ∈ (den q j n).divisors ↔ d ∣ q ∧ (d:ℤ) ∣ j ∧ (d:ℤ) ∣ n := by
  have h : 0 < den q j n := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hq)
  rw [Nat.mem_divisors,and_iff_left h.ne',den,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,and_assoc,
    Int.natCast_dvd,Int.natCast_dvd]

lemma inv_map (hr : r.Coprime q) (hd : d ∣ q) :
    ZMod.castHom hd (ZMod d) ((r:ZMod q)⁻¹) = (r:ZMod d)⁻¹ := by
  have hr' := hr.coprime_dvd_right hd
  apply ((ZMod.isUnit_iff_coprime ..).mpr hr').mul_left_cancel
  rw [ZMod.coe_mul_inv_eq_one _ hr',←map_natCast (ZMod.castHom hd (ZMod d)) r,←map_mul,
    ZMod.coe_mul_inv_eq_one _ hr,map_one]

lemma piece (hq : 0 < q) [NeZero q] (hr : r.Coprime q) (hd : d ∣ q) (hp : 0 < d)
    (j n : ℤ) :
    scsSelbergTerm q j n (ZMod.unitOfCoprime r hr)⁻¹ d / (q:ℂ) =
    red r (q/d) (j/d*(n/d)) 1 := by
  have h := Nat.div_pos (Nat.le_of_dvd hq hd) hp
  let : NeZero (q/d) := ⟨h.ne'⟩
  rw [scsSelbergTerm_of_dvd hd hp,coe_unitOfCoprime_inv,inv_map hr,red,kl_eq,Int.cast_one,one_mul]
  have he : (d:ℂ)*(↑(q/d:ℕ):ℂ) = q := by rw [←Nat.cast_mul,Nat.mul_div_cancel' hd]
  exact (div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast h.ne')).mpr
    (by rw [mul_right_comm,he,mul_comm])

theorem selberg (hq : 0 < q) (hr : r.Coprime q) (j n : ℤ) :
    red r q j n = ∑ d ∈ (den q j n).divisors, red r (q/d) (j/d*(n/d)) 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [red,kl_eq,←coe_unitOfCoprime_inv r hr,kloostermanSum_selberg,sum_div,den,
    Nat.gcd_comm _ q,←Nat.gcd_assoc]
  exact sum_congr rfl fun d hd => piece hq hr
    ((Nat.dvd_of_mem_divisors hd).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
    (Nat.pos_of_mem_divisors hd) _ _

end MovingPlane.Transfer
end

/-! ### MoveDivisors -/

/-! Coprimality permits a shift between Kloosterman arguments using a divisor sum. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {q r d e : ℕ} {j A n : ℤ}

lemma cop_div (ha : A.natAbs.Coprime n.natAbs) (hd : (d:ℤ) ∣ A) :
    (A/d).natAbs.Coprime n.natAbs := by
  rw [Int.natAbs_ediv_of_dvd hd]
  exact ha.coprime_dvd_left (Nat.div_dvd_of_dvd (Int.natAbs_dvd_natAbs.mpr hd))

lemma den_shrink (ha : A.natAbs.Coprime n.natAbs) (hd : d ∣ q)
    (hj : (d:ℤ) ∣ j) (hA : (d:ℤ) ∣ A) :
    den (q/d) (A/d*(j/d)) n = den q j n := by
  have h₁ := (cop_div ha hA).coprime_dvd_right (Nat.gcd_dvd_right (q/d) n.natAbs)
  have h₂ := ha.coprime_dvd_left (Int.natCast_dvd.mp hA)
  have he : Nat.gcd q j.natAbs = d*Nat.gcd (q/d) (j/d).natAbs := by
    rw [←Nat.gcd_mul_left,Int.natAbs_ediv_of_dvd hj,Int.natAbs_natCast,
      Nat.mul_div_cancel' hd,Nat.mul_div_cancel' (Int.natCast_dvd.mp hj)]
  rw [den,den,he,h₂.gcd_mul_left_cancel _,Int.natAbs_mul,Nat.gcd_right_comm,
    Nat.gcd_comm _ ((A/d).natAbs*_ ),h₁.gcd_mul_left_cancel _,
    Nat.gcd_comm (j/d).natAbs,Nat.gcd_right_comm]

lemma split_divisors (q : ℕ) (j : ℤ) (ha : A.natAbs.Coprime n.natAbs) (F : ℕ → ℂ) :
    (∑ e ∈ (den q j (A*n)).divisors, F e) =
    ∑ d ∈ (den q j A).divisors, ∑ e ∈ (den q j n).divisors, F (d*e) := by
  have hc : (den q j A).Coprime (den q j n) :=
    (ha.coprime_dvd_left (Nat.gcd_dvd_right ..)).coprime_dvd_right (Nat.gcd_dvd_right ..)
  have hd : den q j (A*n) = den q j A * den q j n := by
    unfold den
    rw [Int.natAbs_mul,ha.gcd_mul]
  rw [hd,hc.divisors_mul,sum_map]
  let f := fun p : ℕ × ℕ => F (p.1*p.2)
  rw [←sum_product (f:=f)]
  exact sum_attach _ f

lemma split_ediv (ha : A.natAbs.Coprime n.natAbs)
    (hj : (d:ℤ) ∣ j) (hA : (d:ℤ) ∣ A) (he : (e:ℤ) ∣ j) (hn : (e:ℤ) ∣ n) :
    j/(↑(d*e:ℕ):ℤ)*(A*n/(↑(d*e:ℕ):ℤ)) =
    A/d*(j/d)/e*(n/e) := by
  have hc := (ha.coprime_dvd_left (Int.natCast_dvd.mp hA)).coprime_dvd_right
    (Int.natCast_dvd.mp hn)
  have hh : (e:ℤ) ∣ j/d := by
    rw [Int.natCast_dvd,Int.natAbs_ediv_of_dvd hj,Int.natAbs_natCast,
      Nat.dvd_div_iff_mul_dvd (Int.natCast_dvd.mp hj)]
    exact hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hj) (Int.natCast_dvd.mp he)
  rw [Nat.cast_mul,←Int.ediv_ediv_of_nonneg (Int.natCast_nonneg d),
    ←Int.ediv_ediv_of_nonneg (Int.natCast_nonneg d),Int.mul_ediv_assoc' _ hA,
    Int.mul_ediv_assoc _ hn,Int.mul_ediv_assoc _ hh]
  ring

theorem move (hq : 0 < q) (hr : r.Coprime q) (j : ℤ)
    (ha : A.natAbs.Coprime n.natAbs) :
    red r q j (A*n) = ∑ d ∈ (den q j A).divisors, red r (q/d) (A/d*(j/d)) n := by
  rw [selberg hq hr,split_divisors q j ha]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdq,hj,hA⟩ := (mem_den hq).mp hd
  have hqd := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_mem_divisors hd)
  rw [selberg hqd (hr.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)),den_shrink ha hdq hj hA]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨_,he,hn⟩ := (mem_den hq).mp he
  rw [Nat.div_div_eq_div_mul,split_ediv ha hj hA he hn]

end MovingPlane.Transfer
end

/-! ### MoveIndex -/

/-! Dividing the modulus by a prescribed divisor in a progression. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {q r d e : ℕ} {j A n : ℤ}

variable {s m : ℕ} {Y : ℝ}

def reduced (s d : ℕ) := s / s.gcd d

lemma reduced_pos (hs : 0 < s) (d : ℕ) : 0 < reduced s d :=
  Nat.div_pos (Nat.gcd_le_left d hs) (Nat.gcd_pos_of_pos_left d hs)
lemma reduced_mul (s d : ℕ) : s.gcd d * reduced s d = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
lemma reduced_dvd (s d : ℕ) : reduced s d ∣ s := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

lemma reduced_iff (hs : 0 < s) : reduced s d ∣ q ↔ s ∣ d*q := by
  constructor
  · intro h
    exact (reduced_mul s d) ▸ (mul_dvd_mul (Nat.gcd_dvd_right s d) h)
  intro h
  have hh : d*q ≡ d*0 [MOD s] := by rw [mul_zero,Nat.modEq_zero_iff_dvd]; exact h
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_div_gcd hs hh)

lemma range_iff (hd : 0 < d) :
    m ∈ Icc 1 ⌊Y/d⌋₊ ↔ d*m ∈ Icc 1 ⌊Y⌋₊ := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  rw [mem_Icc,mem_Icc]
  constructor
  · rintro ⟨hm,hu⟩
    refine ⟨Nat.mul_pos hd hm,Nat.le_floor ?_⟩
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hp).mp ((Nat.le_floor_iff' (Nat.ne_of_gt hm)).mp hu)
  rintro ⟨hm,hu⟩
  refine ⟨Nat.pos_of_mul_pos_left hm,Nat.le_floor ((le_div_iff₀ hp).mpr ?_)⟩
  rw [mul_comm,←Nat.cast_mul]
  exact (Nat.le_floor_iff' (Nat.ne_of_gt hm)).mp hu

lemma range_sum (hd : 0 < d) (Y : ℝ) (F : ℕ → ℂ) :
    (∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => d ∣ m), F m) =
    ∑ m ∈ Icc 1 ⌊Y/d⌋₊, F (d*m) := by
  have he : (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => d ∣ m) =
      (Icc 1 ⌊Y/d⌋₊).image (d * ·) := by
    ext m
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,⟨v,rfl⟩⟩
      exact ⟨v,(range_iff hd).mpr h,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨(range_iff hd).mp hv,dvd_mul_right ..⟩
  rw [he,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

abbrev lower (L : Level) (d : ℕ) : Level :=
  ⟨L.k,L.r,reduced L.s d,L.kp,L.rp,reduced_pos L.sp _,L.div⟩

variable {L : Level} {t : ZMod L.k}

lemma index_iff (hd : 0 < d) (hr : L.r.Coprime d) :
    q ∈ (lower L d).indices ((d:ZMod L.k)⁻¹*t) (2*(Y/d)) ↔ d*q ∈ L.indices t (2*Y) := by
  have hk := (hr.coprime_dvd_left L.div).symm
  have hq : 0 < d*q ↔ 0 < q := ⟨Nat.pos_of_mul_pos_left, Nat.mul_pos hd⟩
  have he : (d:ZMod L.k)⁻¹*t = q ↔ t=(↑(d*q:ℕ):ZMod L.k) := by
    rw [Nat.cast_mul,←((ZMod.isUnit_iff_coprime ..).mpr hk).mul_right_inj,
      ←mul_assoc,ZMod.coe_mul_inv_eq_one d hk,one_mul]
  have hc : (q:ZMod L.k) = (d:ZMod L.k)⁻¹*t ↔ (↑(d*q:ℕ):ZMod L.k)=t :=
    eq_comm.trans (he.trans eq_comm)
  rw [Level.indices,Level.indices,mem_filter,mem_filter,←mul_div_assoc,range_iff hd]
  change _ ∧ (0 < q ∧ L.r.Coprime q ∧ reduced L.s d ∣ q ∧ (q:ZMod L.k)=_) ↔
    _ ∧ (0 < d*q ∧ L.r.Coprime (d*q) ∧ L.s ∣ d*q ∧ (↑(d*q:ℕ):ZMod L.k)=_)
  rw [reduced_iff L.sp,hc,hq,Nat.coprime_mul_iff_right,and_iff_right hr]

theorem index_sum (hd : 0 < d) (hr : L.r.Coprime d) (t : ZMod L.k) (Y : ℝ) (F : ℕ → ℂ) :
    (∑ q ∈ (L.indices t (2*Y)).filter (fun q => d ∣ q), F q) =
    ∑ q ∈ (lower L d).indices ((d:ZMod L.k)⁻¹*t) (2*(Y/d)), F (d*q) := by
  have he : (L.indices t (2*Y)).filter (fun q => d ∣ q) =
      ((lower L d).indices ((d:ZMod L.k)⁻¹*t) (2*(Y/d))).image (d * ·) := by
    ext q
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,⟨v,rfl⟩⟩
      exact ⟨v,(index_iff hd hr).mpr h,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨(index_iff hd hr).mp hv,dvd_mul_right ..⟩
  rw [he,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

end MovingPlane.Transfer
end

/-! ### MoveExchange -/

/-! Exact factor transfer for arbitrary finite weights on a mixed progression sum. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {q r d e : ℕ} {j A n : ℤ}

variable {σ : ℤ} {m : ℕ} {M Y : ℝ}

def divisors (r : ℕ) (A : ℤ) := A.natAbs.divisors.filter r.Coprime
lemma divisors_dvd (hd : d ∈ divisors r A) : (d:ℤ) ∣ A :=
  Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

lemma divisors_pos (hd : d ∈ divisors r A) : 0 < d :=
  Nat.pos_of_mem_divisors (mem_filter.mp hd).1

lemma den_indices (hq : 0 < q) (hr : r.Coprime q) (ha : A ≠ 0) (hσ : |σ| = 1) (m : ℕ) :
    (den q (σ*m) A).divisors = (divisors r A).filter (fun d => d ∣ q ∧ d ∣ m) := by
  have h : σ.natAbs = 1 := by exact_mod_cast (show (σ.natAbs:ℤ) = (1:ℕ) by rw [Int.natCast_natAbs,hσ]; rfl)
  ext d
  rw [mem_den hq,divisors,mem_filter,mem_filter,Nat.mem_divisors,
    Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,h,one_mul,Int.natAbs_natCast]
  exact ⟨fun ⟨hd,hm,hA⟩ => ⟨⟨⟨hA,Int.natAbs_ne_zero.mpr ha⟩,hr.coprime_dvd_right hd⟩,hd,hm⟩,
    fun h => ⟨h.2.1,h.2.2,h.1.1.1⟩⟩

lemma move_eq (hq : 0 < q) (hr : r.Coprime q) (ha : A ≠ 0) (hσ : |σ| = 1)
    (m : ℕ) (hn : A.natAbs.Coprime n.natAbs) (F : ℂ) :
    F * red r q (σ*m) (A*n) = ∑ d ∈ divisors r A,
      if d ∣ q then (if d ∣ m then
        F * red r (q/d) (A/d*(σ*m/d)) n else 0) else 0 := by
  rw [move hq hr _ hn,den_indices hq hr ha hσ,mul_sum,sum_filter]
  exact sum_congr rfl fun d _ => by by_cases hd : d ∣ q <;> simp [hd]

variable {L : Level} {t : ZMod L.k} {I : Finset ℕ}

def cell (L : Level) (t : ZMod L.k) (A σ : ℤ) (Y M : ℝ) (I : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℂ) (d : ℕ) :=
  ∑ q ∈ (lower L d).indices ((d:ZMod L.k)⁻¹*t) (2*(Y/d)),
    ∑ m ∈ Icc 1 ⌊M/d⌋₊, ∑ n ∈ I, F (d*q) (d*m) n * red L.r q (A/d*σ*m) n

lemma sum_cell (L : Level) (t : ZMod L.k) (A σ : ℤ) (Y M : ℝ) (I : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℂ) (hd : d ∈ divisors L.r A) :
    (∑ q ∈ L.indices t (2*Y), ∑ m ∈ Icc 1 ⌊M⌋₊, ∑ n ∈ I,
      if d ∣ q then (if d ∣ m then
        F q m n * red L.r (q/d) (A/d*(σ*m/d)) n else 0) else 0) =
    cell L t A σ Y M I F d := by
  have hp := divisors_pos hd
  have he : (d:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [sum_ite_irrel,sum_const_zero]
  rw [←sum_filter,index_sum hp (mem_filter.mp hd).2]
  refine sum_congr rfl fun q _ => ?_
  rw [←sum_filter,range_sum hp]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [Nat.mul_div_cancel_left _ hp,Nat.cast_mul,mul_left_comm σ (d:ℤ),
    Int.mul_ediv_cancel_left _ he,mul_assoc]

theorem exchange (L : Level) (t : ZMod L.k) (Y M : ℝ)
    (ha : A ≠ 0) (hσ : |σ| = 1) (hi : ∀ n ∈ I, A.natAbs.Coprime n)
    (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ L.indices t (2*Y), ∑ m ∈ Icc 1 ⌊M⌋₊, ∑ n ∈ I,
      F q m n * red L.r q (σ*m) (A*n)) =
    ∑ d ∈ divisors L.r A, cell L t A σ Y M I F d := by
  have h (q) (hq : q ∈ L.indices t (2*Y)) (m n : ℕ) (hn : n ∈ I) :=
    move_eq (Level.mem_indices.mp hq).1.1 (Level.mem_indices.mp hq).1.2.1 ha hσ m
      (n:=(n:ℤ)) (by rw [Int.natAbs_natCast]; exact hi n hn) (F q m n)
  rw [←sum_congr (s₁:=divisors L.r A) rfl (fun _ hd => sum_cell L t A σ Y M I F hd)]
  rw [sum_comm (s:=divisors L.r A)]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm (s:=divisors L.r A)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=divisors L.r A)]
  exact sum_congr rfl fun n hn => h q hq m n hn

end MovingPlane.Transfer
end

/-! ### FoldMobius -/

/-! Möbius inversion of the normalized Selberg formula. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset ArithmeticFunction
open scoped Classical

variable {q r d e A m n l : ℕ} {σ : ℤ}

lemma invert_divisors (h : 0 < d) (F : ℕ → ℂ) :
    (∑ l ∈ d.divisors, (moebius l : ℂ) * ∑ e ∈ (d/l).divisors, F (l*e)) = F 1 := by
  let f (i : ℕ) := F (d/i)
  let g (i : ℕ) := ∑ j ∈ i.divisors, f j
  have hv := (sum_eq_iff_sum_mul_moebius_eq (f:=f) (g:=g)).mp (fun _ _ => rfl) d h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℂ)*g b)] at hv
  have he : f d = F 1 := by rw [show f d=F (d/d) from rfl,Nat.div_self h]
  rw [←he,←hv]
  refine sum_congr rfl fun l hl => congrArg ((moebius l:ℂ) * ·) ?_
  rw [show g (d/l) = _ from (Nat.sum_div_divisors (d/l) f).symm]
  refine sum_congr rfl fun e he => ?_
  unfold f
  rw [Nat.div_div_eq_div_mul,Nat.div_div_self
    ((Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hl)).mp
      (Nat.dvd_of_mem_divisors he)) h.ne']

lemma den_div {j z : ℤ} (hd : d ∣ q) (hj : (d:ℤ) ∣ j) (hz : (d:ℤ) ∣ z) :
    den (q/d) (j/d) (z/d) = den q j z / d := by
  unfold den
  rw [Int.natAbs_ediv_of_dvd hj,Int.natAbs_ediv_of_dvd hz,Int.natAbs_natCast,
    Nat.gcd_div hd (Int.natCast_dvd.mp hj),
    Nat.gcd_div (Nat.dvd_gcd hd (Int.natCast_dvd.mp hj)) (Int.natCast_dvd.mp hz)]

theorem selberg_inverse (hq : 0 < q) (hr : r.Coprime q) (j z : ℤ) :
    red r q (j*z) 1 = ∑ d ∈ (den q j z).divisors,
      (moebius d:ℂ) * red r (q/d) (j/d) (z/d) := by
  let F := fun d : ℕ => red r (q/d) (j/d*(z/d)) 1
  have h : 0 < den q j z := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hq)
  have he : red r q (j*z) 1 = F 1 := by simp [F]
  rw [he,←invert_divisors h F]
  refine sum_congr rfl fun d hd => congrArg ((moebius d:ℂ)*·) ?_
  have ⟨hdq,hj,hz⟩ := (mem_den hq).mp hd
  have hq' := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_mem_divisors hd)
  rw [selberg hq' (hr.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)),den_div hdq hj hz]
  exact sum_congr rfl fun e _ => by
    simp only [F,Nat.div_div_eq_div_mul,Nat.cast_mul,
      Int.ediv_ediv_of_nonneg (Int.natCast_nonneg d)]


end MovingPlane.Transfer
end

/-! ### FoldIdentity -/

/-! Reduction of each Kloosterman sum to singleton and product frequencies. -/

noncomputable section
namespace MovingPlane.Transfer
open Finset ArithmeticFunction
open scoped Classical

variable {q r d e A m n l : ℕ} {σ : ℤ}

def core (A d : ℕ) := A / d.gcd A
def mix (A d m n : ℕ) := m/d*(n/reduced d A)

lemma cap_dvd (A d : ℕ) : core A d ∣ A := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)
lemma cap_pos (ha : 0 < A) (d : ℕ) : 0 < core A d :=
  Nat.div_pos (Nat.gcd_le_right d ha) (Nat.gcd_pos_of_pos_right d ha)

lemma cap_mul (A d : ℕ) : d.gcd A * core A d = A :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)

lemma cap_div (hd : 0 < d) (hn : d ∣ A*n) :
    A*n/d = core A d * (n/reduced d A) := by
  have h := (reduced_iff hd).mpr hn
  rw [Nat.div_eq_of_eq_mul_left hd]
  conv_rhs => rhs; rw [←reduced_mul d A]
  have hh := cap_mul A d
  calc
    A*n = (d.gcd A * core A d)*(reduced d A*(n/reduced d A)) := by
      rw [hh,Nat.mul_div_cancel' h]
    _ = _ := by ring

lemma cast_sign (hσ : |σ| = 1) : σ.natAbs = 1 := by
  exact_mod_cast (show (σ.natAbs:ℤ) = (1:ℕ) by rw [Int.natCast_natAbs,hσ]; rfl)

lemma sig_div (hd : d ∣ n) :
    σ * (n:ℤ) / d = σ * (↑(n/d:ℕ):ℤ) := by
  rw [Int.mul_ediv_assoc _ (Int.natCast_dvd_natCast.mpr hd), Int.natCast_ediv]

lemma expand_prime (hd : 0 < d) (hn : d ∣ A*n) (m : ℕ) (σ : ℤ) :
    (m:ℤ)/d*(σ*A*n/d) = (σ*core A d)*(mix A d m n:ℤ) := by
  rw [mul_assoc σ,←Nat.cast_mul,sig_div hn,cap_div hd hn,mix,
    ←Int.natCast_ediv,Nat.cast_mul,Nat.cast_mul]
  ring

lemma swap_den (hq : 0 < q) (hσ : |σ| = 1) (m n A : ℕ) :
    d ∈ (den q (m:ℤ) (σ*A*n)).divisors ↔ d ∣ q ∧ d ∣ m ∧ d ∣ A*n := by
  rw [mem_den hq,Int.natCast_dvd_natCast,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,cast_sign hσ,one_mul]

lemma flip_den (hq : 0 < q) (hσ : |σ| = 1) (x A : ℕ) :
    l ∈ (den q (σ*A) (x:ℤ)).divisors ↔ l ∣ q ∧ l ∣ A ∧ l ∣ x := by
  rw [mem_den hq,Int.natCast_dvd_natCast,Int.natCast_dvd,Int.natAbs_mul,
    Int.natAbs_natCast,cast_sign hσ,one_mul]

def term (r q A d l m n : ℕ) (σ : ℤ) :=
  (moebius l:ℂ) * red r (q/(d*l)) (σ*↑(core A d/l:ℕ)) (↑(mix A d m n/l:ℕ):ℤ)

lemma red_fold (hq : 0 < q) (hr : r.Coprime q) (hσ : |σ| = 1) (A m n : ℕ) :
    red r q m (σ*A*n) = ∑ d ∈ (den q (m:ℤ) (σ*A*n)).divisors,
      ∑ l ∈ (den (q/d) (σ*core A d) (mix A d m n:ℤ)).divisors, term r q A d l m n σ := by
  rw [selberg hq hr]
  refine sum_congr rfl fun d hd => ?_
  have ⟨hdq,_,hn⟩ := (swap_den hq hσ m n A).mp hd
  have hp := Nat.pos_of_mem_divisors hd
  have hq' := Nat.div_pos (Nat.le_of_dvd hq hdq) hp
  rw [expand_prime hp hn,selberg_inverse hq' (hr.coprime_dvd_right (Nat.div_dvd_of_dvd hdq))]
  refine sum_congr rfl fun l hl => ?_
  rw [term,sig_div ((flip_den hq' hσ _ _).mp hl).2.1,←Int.natCast_ediv,
    Nat.div_div_eq_div_mul]


end MovingPlane.Transfer
end

/-! ### ShiftAreas -/

/-! Real conditions for choosing the two supporting rectangles. -/

noncomputable section
namespace MovingPlane
open Finset
variable {U V Z : ℝ}

structure Windows (U V Z : ℝ) where
  left : Strip
  right : Strip
  half₁ : 2*left.W ≤ left.P
  half₂ : 2*right.W ≤ right.P
  scale : left.P * right.P = 4*Z
  one : left.area = U
  two : right.area = V

theorem windows_exist (hu : 0 < U) (hv : 0 < V) (hz : 0 < Z) (he : U*V ≤ 4*Z^2) :
    Nonempty (Windows U V Z) := by
  let P := Real.sqrt (2*U)
  let Q := 4*Z/P
  have hp : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < Q := by unfold Q; positivity
  have he₁ : P^2 = 2*U := Real.sq_sqrt (by positivity)
  have he₂ : 2*V ≤ Q^2 := by
    rw [show Q = 4*Z/P from rfl,div_pow,le_div_iff₀ (by positivity),he₁]
    linarith
  refine ⟨⟨⟨P,U/P,hp,by positivity⟩,⟨Q,V/Q,hq,by positivity⟩,?_,?_,?_,?_,?_⟩⟩
  · change 2*(U/P) ≤ P
    field_simp
    exact he₁.ge
  · change 2*(V/Q) ≤ Q
    field_simp
    exact he₂
  · exact mul_div_cancel₀ _ hp.ne'
  · exact mul_div_cancel₀ _ hp.ne'
  exact mul_div_cancel₀ _ hq.ne'

lemma Windows.matching (w : Windows U V Z) {a b : Edge} (ha : a.U = w.left)
    (hb : b.U = w.right) (h₁ : a.rate*V ≤ 4*Z^2) (h₂ : b.rate*U ≤ 4*Z^2) : Match a b Z := by
  constructor
  · rw [ha,hb,w.scale]
  · rw [ha,hb]
    apply le_of_mul_le_mul_right _ w.right.hp
    rw [mul_assoc,mul_comm w.right.W,←Strip.area,w.two,mul_assoc,w.scale]
    linarith
  · rw [ha,hb]
    apply le_of_mul_le_mul_right _ w.left.hp
    rw [mul_assoc,mul_comm w.left.W,←Strip.area,w.one,mul_assoc,mul_comm w.right.P,w.scale]
    linarith

def price (q A : ℕ) (M U : ℝ) :=
  1 + min (U/q) (M*Real.sqrt (WattEnergy.gfac q A)*Real.sqrt U/q)

lemma price_eq (e : Edge) (L : Level) : e.cost L = price L.q e.σ.natAbs e.M e.U.area := rfl

lemma price_one (q A : ℕ) {M U : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ U) :
    1 ≤ price q A M U := by
  unfold price
  exact le_add_of_nonneg_right (le_min (by positivity) (by positivity))

end MovingPlane
end

/-! ### FoldSheet -/

/-! Parameters and finite sums for folding a product onto one edge. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V : ℝ}


structure Sheet where
  L : Level
  t : ZMod L.k
  σ : ℤ
  sign : |σ| = 1
  A : ℕ
  ha : 0 < A
  Y : ℝ
  hy : 0 < Y
  M : ℝ
  N : ℝ
  mp : 0 < M
  np : 0 < N
  I : Finset ℕ
  J : Finset ℕ
  im : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ M
  jn : ∀ n ∈ J, 0 < n ∧ (n:ℝ) ≤ N
  b : ℕ → ℝ
  a : ℕ × ℕ → ℂ
  coef : ∀ m ∈ I, ∀ n ∈ J, ‖a (m,n)‖ ≤ b n
  g : ℕ × ℕ → ℝ → ℂ
  C : ℝ
  nn : 0 ≤ C
  meas : ∀ i, Measurable (g i)
  smooth : ∀ m ∈ I, ∀ n ∈ J, Twice (g (m,n)) C
  support : ∀ m ∈ I, ∀ n ∈ J, ∀ x ∉ Set.Icc (1:ℝ) 2, g (m,n) x = 0

namespace Sheet
variable (p : Sheet)

def energy := ∑ n ∈ p.J, (p.b n)^2
def Z := p.Y*p.L.root

def total := ∑ q ∈ p.L.indices p.t (2*p.Y), ∑ m ∈ p.I, ∑ n ∈ p.J,
  p.a (m,n)*p.g (m,n) (q/p.Y)*red p.L.r q m (p.σ*p.A*n)

def D := (Icc 1 ⌊p.M⌋₊).filter p.L.r.Coprime
def E (d : ℕ) := (core p.A d).divisors.filter p.L.r.Coprime
def slice (d l : ℕ) := (p.I ×ˢ p.J).filter fun i =>
  d ∣ i.1 ∧ d ∣ p.A*i.2 ∧ l ∣ mix p.A d i.1 i.2
def power (d : ℕ) := ∑ n ∈ p.J, if d ∣ p.A*n then p.b n ^ 2 else 0

def H (d l : ℕ) := (core p.A d)/l
def idx (d l : ℕ) (i : ℕ × ℕ) := mix p.A d i.1 i.2/l
def sub (d l : ℕ) := lower p.L (d*l)
def res (d l : ℕ) : ZMod p.L.k := (↑(d*l:ℕ):ZMod p.L.k)⁻¹*p.t
def size (d l : ℕ) := p.Y/↑(d*l:ℕ)

def subtotal (d l : ℕ) (B : Finset (ℕ × ℕ)) :=
  ∑ q ∈ (p.sub d l).indices (p.res d l) (2*p.size d l),
    ∑ i ∈ B, p.a i * p.g i (q/p.size d l) *
      red p.L.r q (p.σ*p.H d l) (p.idx d l i)

lemma energy_nn : 0 ≤ p.energy := sum_nonneg fun _ _ => sq_nonneg _
lemma power_nn (d : ℕ) : 0 ≤ p.power d := sum_nonneg fun _ _ => by split <;> positivity
lemma Zp : 0 < p.Z := mul_pos p.hy p.L.root_pos
lemma dp (h : d ∈ p.D) : 0 < d := (mem_Icc.mp (mem_filter.mp h).1).1
lemma lp (h : l ∈ p.E d) : 0 < l := Nat.pos_of_mem_divisors (mem_filter.mp h).1
lemma hp (h : l ∈ p.E d) : 0 < p.H d l :=
  Nat.div_pos (Nat.divisor_le (mem_filter.mp h).1) (p.lp h)
lemma scale_pos (hd : d ∈ p.D) (hl : l ∈ p.E d) : 0 < p.size d l :=
  div_pos p.hy (Nat.cast_pos.mpr (mul_pos (p.dp hd) (p.lp hl)))
lemma ldiv (hl : l ∈ p.E d) : l ∣ core p.A d :=
  Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
lemma hdvd (hl : l ∈ p.E d) : p.H d l ∣ p.A :=
  (Nat.div_dvd_of_dvd (p.ldiv hl)).trans (cap_dvd ..)
lemma cop (hd : d ∈ p.D) (hl : l ∈ p.E d) : p.L.r.Coprime (d*l) :=
  (mem_filter.mp hd).2.mul_right (mem_filter.mp hl).2

structure Fit (U V X : ℝ) : Prop where
  up : 0 < U
  vp : 0 < V
  vol : U*V ≤ 4*p.Z^2
  left : (p.A:ℝ)*V ≤ 4*p.Z^2
  right : p.M*p.N*U ≤ 4*p.Z^2
  one : 1 ≤ X
  area : 4*U ≤ X
  area' : 4*V ≤ X
  first : (p.A:ℝ) ≤ X
  prod : p.M*p.N ≤ X
  cap : (p.A:ℝ)*p.N ≤ X
  level : (p.L.s:ℝ) ≤ X
  top : p.M ≤ X

end Sheet

end MovingPlane.Folding
end

/-! ### FoldScale -/

/-! Product indices and areas when the modulus decreases. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

def shrink (d l : ℕ) := d.gcd p.A * l
def offset (d l : ℕ) := (d*l) * reduced d p.A

lemma shrink_dvd (hl : l ∈ p.E d) : p.shrink d l ∣ p.A :=
  (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right d p.A)).mp (p.ldiv hl)

lemma shrink_pos (hl : l ∈ p.E d) : 0 < p.shrink d l :=
  mul_pos (Nat.gcd_pos_of_pos_right _ p.ha) (p.lp hl)

lemma offset_pos (hd : d ∈ p.D) (hl : l ∈ p.E d) : 0 < p.offset d l :=
  mul_pos (mul_pos (p.dp hd) (p.lp hl)) (reduced_pos (p.dp hd) _)

lemma pair_mul (d l : ℕ) : p.shrink d l * p.offset d l = (d*l)^2 := by
  unfold shrink offset
  calc
    _ = d.gcd p.A * reduced d p.A * (d*l*l) := by ring
    _ = _ := by rw [reduced_mul]; ring

lemma H_eq (hl : l ∈ p.E d) : p.shrink d l * p.H d l = p.A := by
  rw [shrink,H,mul_assoc,Nat.mul_div_cancel' (p.ldiv hl),cap_mul]

lemma offset_eq {i : ℕ × ℕ} (hd : d ∈ p.D) (hi : i ∈ p.slice d l) :
    p.offset d l * p.idx d l i = i.1*i.2 := by
  have ⟨hm,hn,hu⟩ := (mem_filter.mp hi).2
  have hh := (reduced_iff (p.dp hd)).mpr hn
  rw [offset,idx,show d*l*reduced d p.A = d*reduced d p.A*l by ring,
    mul_assoc,Nat.mul_div_cancel' hu,mix,Nat.div_mul_div_comm hm hh,
    Nat.mul_div_cancel' (mul_dvd_mul hm hh)]

lemma index_data {i : ℕ × ℕ} (hi : i ∈ p.slice d l) :
    0 < i.1 ∧ 0 < i.2 ∧ (↑(i.1*i.2:ℕ):ℝ) ≤ p.M*p.N := by
  have ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hi).1
  refine ⟨(p.im _ hm).1,(p.jn _ hn).1,?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul (p.im _ hm).2 (p.jn _ hn).2 (Nat.cast_nonneg _) p.mp.le

lemma index_bound {i : ℕ × ℕ} (hd : d ∈ p.D) (hl : l ∈ p.E d) (hi : i ∈ p.slice d l) :
    0 < p.idx d l i ∧ (p.idx d l i:ℝ) ≤ p.M*p.N / p.offset d l := by
  have h := p.index_data hi
  have hpos : 0 < p.offset d l * p.idx d l i := by
    rw [p.offset_eq hd hi]
    exact Nat.mul_pos h.1 h.2.1
  refine ⟨Nat.pos_of_mul_pos_left hpos, ?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (p.offset_pos hd hl)),mul_comm,←Nat.cast_mul,
    p.offset_eq hd hi]
  exact h.2.2

def sl (p : Sheet) (d l : ℕ) (U : ℝ) := U/p.shrink d l
def sr (p : Sheet) (d l : ℕ) (V : ℝ) := V/p.offset d l
lemma subZ (d l : ℕ) : p.size d l*(p.sub d l).root = p.Z / ↑(d*l:ℕ) := by
  change p.Y/↑(d*l:ℕ)*p.L.root = p.Y*p.L.root/↑(d*l:ℕ)
  ring

lemma area_eq (d l : ℕ) (U V : ℝ) :
    p.sl d l U * p.sr d l V = U*V/(↑(d*l:ℕ):ℝ)^2 := by
  rw [sl,sr,div_mul_div_comm,←Nat.cast_mul,p.pair_mul,Nat.cast_pow]

lemma scale_eq (hd : d ∈ p.D) (hl : l ∈ p.E d) (U V : ℝ) :
    (p.size d l*(p.sub d l).root)^2/(p.sl d l U*p.sr d l V) = p.Z^2/(U*V) := by
  rw [p.subZ,p.area_eq,div_pow,div_div_div_cancel_right₀ (by
    have := p.dp hd; have := p.lp hl; positivity)]

end Sheet

end MovingPlane.Folding
end

/-! ### FoldGCD -/

/-! The common factor with the new level, retaining a harmonic weight in d. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

def fee (U V : ℝ) := (1 + Real.sqrt (gfac p.L.q p.A*U) / p.L.q) * (1+V/p.L.q)

lemma fee_nn (U : ℝ) (h : 0 < V) : 0 ≤ p.fee U V := by unfold fee; positivity

lemma q_mul (d l : ℕ) :
    p.L.s.gcd (d*l) * (p.sub d l).q = p.L.q := by
  change _ * (p.L.r * reduced p.L.s (d*l)) = p.L.r*p.L.s
  rw [mul_left_comm,reduced_mul]

lemma g_dvd (hl : l ∈ p.E d) :
    p.L.s.gcd l * ((p.sub d l).q.gcd (p.H d l)) ∣ p.L.q.gcd p.A := by
  have h : p.L.s.gcd l ∣ p.L.s.gcd (d*l) := Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((Nat.gcd_dvd_right ..).trans (dvd_mul_left ..))
  have h' : p.L.s.gcd l ∣ p.shrink d l :=
    (Nat.gcd_dvd_right ..).trans (dvd_mul_left ..)
  apply Nat.dvd_gcd
  · exact (mul_dvd_mul h (Nat.gcd_dvd_left ..)).trans (dvd_of_eq (p.q_mul d l))
  exact (mul_dvd_mul h' (Nat.gcd_dvd_right ..)).trans (dvd_of_eq (p.H_eq hl))

lemma g_le (hl : l ∈ p.E d) :
    gfac p.L.s l * gfac (p.sub d l).q (p.H d l) ≤ gfac p.L.q p.A := by
  unfold WattEnergy.gfac
  rw [←Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ p.ha) (p.g_dvd hl))

lemma z_le (d l : ℕ) :
    gfac p.L.s (d*l) ≤ gfac p.L.s d * gfac p.L.s l := gcd_prod p.L.sp d l

lemma z_sq (hl : l ∈ p.E d) :
    gfac p.L.s (d*l)^2 * gfac (p.sub d l).q (p.H d l) ≤
    (gfac p.L.s d)^2 * gfac p.L.q p.A * p.shrink d l := by
  have hv : gfac p.L.s l ≤ p.shrink d l := Nat.cast_le.mpr ((Nat.gcd_le_right _ (p.lp hl)).trans
    (Nat.le_mul_of_pos_left l (Nat.gcd_pos_of_pos_right _ p.ha)))
  calc
    _ ≤ (gfac p.L.s d * gfac p.L.s l)^2 * gfac (p.sub d l).q (p.H d l) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gcd_nn ..) (p.z_le d l) 2) (gcd_nn ..)
    _ = (gfac p.L.s d)^2 * (gfac p.L.s l * gfac (p.sub d l).q (p.H d l)) *
          gfac p.L.s l := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (p.g_le hl) (sq_nonneg _)) hv
      (gcd_nn ..) (mul_nonneg (sq_nonneg _) (gcd_nn ..))

lemma z_div (hl : l ∈ p.E d) (hu : 0 < U) :
    gfac p.L.s (d*l) * (Real.sqrt (gfac (p.sub d l).q (p.H d l)) *
      Real.sqrt (p.sl d l U)) ≤ gfac p.L.s d * Real.sqrt (gfac p.L.q p.A * U) := by
  have ha := gcd_nn p.L.q p.A
  have hb := gcd_nn (p.sub d l).q (p.H d l)
  have hv := p.shrink_pos hl
  apply le_of_sq_le_sq _ (mul_nonneg (gcd_nn ..) (Real.sqrt_nonneg _))
  rw [sl,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  calc
    _ = (gfac p.L.s (d*l)^2 * gfac (p.sub d l).q (p.H d l)) * (U/p.shrink d l) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (p.z_sq hl)
      (by positivity : 0 ≤ U/p.shrink d l)).trans_eq (by field_simp)

end Sheet

end MovingPlane.Folding
end

/-! ### FoldCost -/

/-! Bound the two arithmetic costs at every pair of reducing divisors. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

lemma qpos : 0 < (p.L.q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos p.L.rp p.L.sp)
lemma subpos (d l : ℕ) : 0 < ((p.sub d l).q:ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (p.sub d l).rp (p.sub d l).sp)

lemma by_level (d l : ℕ) (F : ℝ) :
    F / (p.sub d l).q = (gfac p.L.s (d*l)*F)/p.L.q := by
  have h : gfac p.L.s (d*l) * ((p.sub d l).q:ℝ) = p.L.q := by
    rw [gfac,←Nat.cast_mul,p.q_mul]
  exact (div_eq_div_iff (p.subpos d l).ne' p.qpos.ne').mpr
    (by rw [mul_right_comm (gfac _ _) F,h,mul_comm])

lemma cost₁ (hl : l ∈ p.E d) (hu : 0 < U) :
    price (p.sub d l).q (p.H d l) 1 (p.sl d l U) ≤
      gfac p.L.s d * (1+Real.sqrt (gfac p.L.q p.A*U)/p.L.q) := by
  have hn : 1 ≤ gfac p.L.s d := by exact_mod_cast Nat.gcd_pos_of_pos_left d p.L.sp
  rw [price,one_mul,mul_add,mul_one]
  refine add_le_add hn ((min_le_right ..).trans ?_)
  rw [p.by_level,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (p.z_div hl hu) p.qpos.le

lemma cost₂ (hd : d ∈ p.D) (hl : l ∈ p.E d) (hv : 0 < V) (J : ℝ) :
    price (p.sub d l).q 1 J (p.sr d l V) ≤ 1+V/p.L.q := by
  have hz : gfac p.L.s (d*l) ≤ p.offset d l :=
    Nat.cast_le.mpr ((Nat.gcd_le_right _ (mul_pos (p.dp hd) (p.lp hl))).trans
      (Nat.le_mul_of_pos_right _ (reduced_pos (p.dp hd) _)))
  refine add_le_add le_rfl ((min_le_left ..).trans ?_)
  rw [p.by_level,sr]
  refine div_le_div_of_nonneg_right ?_ p.qpos.le
  rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (p.offset_pos hd hl)),mul_comm]
  exact mul_le_mul_of_nonneg_left hz hv.le

lemma cost_both (hd : d ∈ p.D) (hl : l ∈ p.E d) (hu : 0 < U) (hv : 0 < V)
    {J : ℝ} (hj : 0 ≤ J) :
    price (p.sub d l).q (p.H d l) 1 (p.sl d l U) * price (p.sub d l).q 1 J (p.sr d l V) ≤
      gfac p.L.s d * p.fee U V := by
  have h₂ := price_one (p.sub d l).q 1 hj
    (div_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) (p.offset d l)))
  rw [fee,←mul_assoc]
  exact mul_le_mul (p.cost₁ hl hu) (p.cost₂ hd hl hv _) (zero_le_one.trans h₂)
    (mul_nonneg (gcd_nn ..) (by positivity))

end Sheet

end MovingPlane.Folding
end

/-! ### FoldEdges -/

/-! Realization as a mixed progression estimate on an injective set of products. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

structure Piece (d l : ℕ) (U V : ℝ) where
  hd : d ∈ p.D
  hl : l ∈ p.E d
  B : Finset (ℕ × ℕ)
  subset : B ⊆ p.slice d l
  inj : Set.InjOn (p.idx d l) B
  w : Windows (p.sl d l U) (p.sr d l V) (p.size d l*(p.sub d l).root)

variable {p}
namespace Piece
variable (b : p.Piece d l U V)

lemma abs_α : (p.σ*p.H d l).natAbs = p.H d l := by
  rw [Int.natAbs_mul,cast_sign p.sign,Int.natAbs_natCast,one_mul]

def left : Edge where
  U := b.w.left
  half := b.w.half₁
  I := {1}
  a := fun _ => 1
  σ := p.σ*p.H d l
  nz := Int.natAbs_pos.mp ((abs_α (p:=p) (d:=d) (l:=l)).symm ▸ p.hp b.hl)
  M := 1
  pos := zero_le_one
  indices m hm := by simp [(mem_singleton.mp hm)]

def atIdx := Function.invFunOn (p.idx d l) b.B
lemma at_eq {i : ℕ × ℕ} (hi : i ∈ b.B) : b.atIdx (p.idx d l i) = i :=
  b.inj.leftInvOn_invFunOn hi

lemma at_mem {n : ℕ} (hn : n ∈ b.B.image (p.idx d l)) : b.atIdx n ∈ b.B := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  rwa [b.at_eq hi]

def right : Edge where
  U := b.w.right
  half := b.w.half₂
  I := b.B.image (p.idx d l)
  a := fun n => p.a (b.atIdx n)
  σ := 1
  nz := one_ne_zero
  M := p.M*p.N/p.offset d l
  pos := div_nonneg (mul_pos p.mp p.np).le (Nat.cast_nonneg _)
  indices n hn := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact p.index_bound b.hd b.hl (b.subset hi)

def weight : Weight b.left b.right where
  g := fun n => p.g (b.atIdx n)
  ξ := fun _ => 0
  C := p.C
  Y := 1
  nn := p.nn
  one := le_rfl
  phase _ _ := by norm_num
  meas _ := p.meas _
  smooth _ hn := by
    have ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp (b.subset (b.at_mem hn))).1
    exact p.smooth _ hm _ hn
  outside _ hn := by
    have ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp (b.subset (b.at_mem hn))).1
    exact p.support _ hm _ hn

lemma left_energy : b.left.energy = 1 := by simp [Edge.energy,left]
lemma right_energy : b.right.energy = ∑ i ∈ b.B, ‖p.a i‖^2 := by
  simp only [Edge.energy,right,sum_image b.inj]
  exact sum_congr rfl fun i hi => by rw [b.at_eq hi]

theorem repr : p.subtotal d l b.B = b.weight.arithmetic (p.sub d l) (p.res d l)
    (p.size d l) := by
  unfold subtotal Weight.arithmetic
  refine sum_congr rfl fun q _ => ?_
  change _ = ∑ m ∈ ({1}:Finset ℕ), ∑ n ∈ b.B.image (p.idx d l), b.weight.entry
    (p.sub d l) (p.size d l) q m n
  rw [sum_singleton,sum_image b.inj]
  refine sum_congr rfl fun i hi => ?_
  simp only [Weight.entry,Weight.eval,weight,left,right,Edge.freq,b.at_eq hi,
    Nat.cast_one,zero_mul,osc_zero,mul_one,one_mul,red,mul_div_assoc]
  rfl
end Piece

end Sheet

end MovingPlane.Folding
end

/-! ### FoldBound -/

/-! Bound on a single injective part of each reduced sum. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

def base (U V T : ℝ) :=
  (p.L.r:ℝ) * ((720*T^3*(Weight.constant*p.C))^2 * (p.Z^2/(U*V))) * p.fee U V

lemma base_nn (hu : 0 < U) (hv : 0 < V) (T : ℝ) : 0 ≤ p.base U V T :=
  mul_nonneg (by positivity) (p.fee_nn U hv)

lemma sized (h : p.Fit U V X) (d l : ℕ) :
    p.sl d l U*p.sr d l V ≤ 4*(p.size d l*(p.sub d l).root)^2 := by
  rw [p.area_eq,p.subZ,div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h.vol (sq_nonneg _)

lemma windows (h : p.Fit U V X) (hd : d ∈ p.D) (hl : l ∈ p.E d) :
    Nonempty (Windows (p.sl d l U) (p.sr d l V) (p.size d l*(p.sub d l).root)) :=
  windows_exist (div_pos h.up (Nat.cast_pos.mpr (p.shrink_pos hl)))
    (div_pos h.vp (Nat.cast_pos.mpr (p.offset_pos hd hl)))
    (mul_pos (p.scale_pos hd hl) (p.sub d l).root_pos) (p.sized h d l)

variable {p}
namespace Piece
variable (b : p.Piece d l U V)

lemma fit_left (h : p.Fit U V X) : b.left.Fits X := by
  change ((p.σ*p.H d l).natAbs:ℝ) ≤ X ∧ 4*b.w.left.area ≤ X
  rw [abs_α,b.w.one,sl]
  exact ⟨(Nat.cast_le.mpr (Nat.le_of_dvd p.ha (p.hdvd b.hl))).trans h.first,
    (mul_le_mul_of_nonneg_left (div_le_self h.up.le (by exact_mod_cast p.shrink_pos b.hl :
      1 ≤ (p.shrink d l:ℝ))) (by norm_num : (0:ℝ) ≤ 4)).trans h.area⟩

lemma fit_right (h : p.Fit U V X) : b.right.Fits X := by
  change ((1:ℤ).natAbs:ℝ) ≤ X ∧ 4*b.w.right.area ≤ X
  rw [Int.natAbs_one,Nat.cast_one,b.w.two,sr]
  exact ⟨h.one,(mul_le_mul_of_nonneg_left (div_le_self h.vp.le (by
    exact_mod_cast p.offset_pos b.hd b.hl : 1 ≤ (p.offset d l:ℝ))) (by norm_num : (0:ℝ) ≤ 4)).trans h.area'⟩

lemma matching (h : p.Fit U V X) :
    Match b.left b.right (p.size d l*(p.sub d l).root) := by
  have hh : b.left.rate = p.sl d l p.A := by
    change ((p.σ*p.H d l).natAbs:ℝ)*1 = (p.A:ℝ)/p.shrink d l
    rw [abs_α,mul_one,eq_div_iff (Nat.cast_pos.mpr (p.shrink_pos b.hl)).ne',
      mul_comm,←Nat.cast_mul,p.H_eq b.hl]
  have hh' : b.right.rate = p.sr d l (p.M*p.N) := by
    change ((1:ℤ).natAbs:ℝ)*(p.M*p.N/p.offset d l) = _
    rw [Int.natAbs_one,Nat.cast_one,one_mul,sr]
  refine b.w.matching (a:=b.left) (b:=b.right) rfl rfl ?_ ?_
  · rw [hh,p.area_eq,p.subZ,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right h.left (sq_nonneg _)
  rw [hh',mul_comm,p.area_eq,p.subZ,div_pow,←mul_div_assoc,mul_comm U]
  exact div_le_div_of_nonneg_right h.right (sq_nonneg _)

lemma charge (h : p.Fit U V X) : b.left.cost (p.sub d l) * b.right.cost (p.sub d l) ≤
    gfac p.L.s d * p.fee U V := by
  rw [price_eq,price_eq]
  change price _ (p.σ*p.H d l).natAbs 1 b.w.left.area *
    price _ (1:ℤ).natAbs (p.M*p.N/p.offset d l) b.w.right.area ≤ _
  rw [abs_α,Int.natAbs_one,b.w.one,b.w.two]
  exact p.cost_both b.hd b.hl h.up h.vp (div_nonneg (mul_pos p.mp p.np).le (Nat.cast_nonneg _))

theorem piece_le (h : p.Fit U V X) (ht : Allowance X T) :
    ‖p.subtotal d l b.B‖^2 ≤ p.base U V T * gfac p.L.s d * ∑ i ∈ b.B, ‖p.a i‖^2 := by
  rw [b.repr]
  have hc := b.weight.arithmetic_le (p.sub d l) (p.res d l) _ (p.scale_pos b.hd b.hl)
    (b.matching h) ht (b.fit_left h) (b.fit_right h)
  have harea : b.left.U.area*b.right.U.area = p.sl d l U*p.sr d l V :=
    congrArg₂ (· * ·) b.w.one b.w.two
  have hcharge : b.weight.charge = Weight.constant*p.C := by
    simp only [Weight.charge,weight,one_pow,mul_one]
  rw [harea,p.scale_eq b.hd b.hl,hcharge] at hc
  have he := mul_le_mul_of_nonneg_left (b.charge h) (show 0 ≤
    (720*T^3*(Weight.constant*p.C))^2 * (p.Z^2/(U*V)) * (b.left.energy*b.right.energy) from
      mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos h.up h.vp).le))
        (mul_nonneg b.left.energy_nn b.right.energy_nn))
  refine hc.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq ?_)
  rw [b.left_energy,b.right_energy,base]
  change (p.L.r:ℝ) * _ = _
  ring

end Piece

end Sheet

end MovingPlane.Folding
end

/-! ### FoldColors -/

/-! Injective classes indexed by the position of a divisor. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

def color (i : ℕ × ℕ) := (i.1*i.2).divisors.toList.idxOf i.1
def part (d l c : ℕ) := (p.slice d l).filter fun i => color i = c

lemma lists {i : ℕ × ℕ} (hi : i ∈ p.slice d l) :
    i.1 ∈ (i.1*i.2).divisors.toList := by
  have h := p.index_data hi
  exact mem_toList.mpr (Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(mul_pos h.1 h.2.1).ne'⟩)

lemma colors (h : p.Fit U V X) (ht : Allowance X T) (d l : ℕ) (i) (hi : i ∈ p.slice d l) :
    color i ∈ range ⌊T⌋₊ := by
  have hb := p.index_data hi
  have he := ht.divisors _ (mul_pos hb.1 hb.2.1) (hb.2.2.trans h.prod)
  have hv := List.idxOf_lt_length_iff.mpr (p.lists hi)
  rw [length_toList] at hv
  exact mem_range.mpr (hv.trans_le (Nat.le_floor he))

lemma by_color (hd : d ∈ p.D) (l c : ℕ) :
    Set.InjOn (p.idx d l) (p.part d l c) := by
  intro i hi j hj he
  obtain ⟨hi,hci⟩ := mem_filter.mp hi
  obtain ⟨hj,hcj⟩ := mem_filter.mp hj
  have hh : i.1*i.2 = j.1*j.2 := by rw [←p.offset_eq hd hi,he,p.offset_eq hd hj]
  have hec := hci.trans hcj.symm
  unfold color at hec
  rw [←hh] at hec
  have he₁ := (List.idxOf_inj (p.lists hi)).mp hec
  rw [←he₁] at hh
  exact Prod.ext he₁ (Nat.eq_of_mul_eq_mul_left (p.index_data hi).1 hh)

lemma separate (h : p.Fit U V X) (ht : Allowance X T) (d l : ℕ) :
    p.subtotal d l (p.slice d l) =
      ∑ c ∈ range ⌊T⌋₊, p.subtotal d l (p.part d l c) := by
  unfold subtotal part
  rw [sum_comm (s:=range _)]
  exact sum_congr rfl fun q _ => (sum_fiberwise_of_maps_to (p.colors h ht d l) _).symm

theorem slice_bound (h : p.Fit U V X) (ht : Allowance X T) (hd : d ∈ p.D) (hl : l ∈ p.E d) :
    ‖p.subtotal d l (p.slice d l)‖^2 ≤
      T * (p.base U V T * gfac p.L.s d * ∑ i ∈ p.slice d l, ‖p.a i‖^2) := by
  obtain ⟨w⟩ := p.windows h hd hl
  have hp (c : ℕ) : ‖p.subtotal d l (p.part d l c)‖^2 ≤
      p.base U V T * gfac p.L.s d * ∑ i ∈ p.part d l c, ‖p.a i‖^2 :=
    Piece.piece_le (b:=(⟨hd,hl,p.part d l c,filter_subset ..,p.by_color hd l c,w⟩ :
      p.Piece d l U V)) h ht
  rw [p.separate h ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine mul_le_mul (by rw [card_range]; exact Nat.floor_le ht.pos.le)
    ((sum_le_sum fun c _ => hp c).trans_eq ?_) (sum_nonneg fun _ _ => sq_nonneg _) ht.pos.le
  rw [←mul_sum]
  exact congrArg (_ * ·) (sum_fiberwise_of_maps_to (p.colors h ht d l) _)

end Sheet

end MovingPlane.Folding
end

/-! ### FoldEnergy -/

/-! Count the restricted pairs and keep the divisor condition in the energy. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

lemma count_multiples (d : ℕ) : ((p.I.filter (d ∣ ·)).card:ℝ) ≤ p.M/d := by
  have hc : p.I.filter (d ∣ ·) ⊆
      (range ⌊p.M⌋₊.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    intro m hm
    obtain ⟨hi,he⟩ := mem_filter.mp hm
    have hh := p.im _ hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hh.2)),hh.1.ne',he⟩
  have h := card_le_card hc
  rw [Nat.card_multiples'] at h
  exact (Nat.cast_le.mpr h).trans ((Nat.cast_div_le ..).trans
    (div_le_div_of_nonneg_right (Nat.floor_le p.mp.le) (Nat.cast_nonneg _)))

lemma restricted_power (d l : ℕ) :
    (∑ i ∈ p.slice d l, ‖p.a i‖^2) ≤ p.M/d * p.power d := by
  let F := fun i : ℕ × ℕ => if d ∣ p.A*i.2 then p.b i.2^2 else 0
  have hsub : p.slice d l ⊆ (p.I.filter (d ∣ ·)) ×ˢ p.J := by
    intro i hi
    have hh := mem_filter.mp hi
    have hh' := mem_product.mp hh.1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hh'.1,hh.2.1⟩,hh'.2⟩
  calc
    _ ≤ ∑ i ∈ p.slice d l, F i := by
      apply sum_le_sum
      intro i hi
      have h := mem_filter.mp hi
      have he := mem_product.mp h.1
      rw [show F i = p.b i.2^2 from ite_eq_left h.2.2.1]
      exact pow_le_pow_left₀ (norm_nonneg _) (p.coef _ he.1 _ he.2) 2
    _ ≤ ∑ i ∈ (p.I.filter (d ∣ ·)) ×ˢ p.J, F i :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold F; split <;> positivity
    _ = ((p.I.filter (d ∣ ·)).card:ℝ) * p.power d := by
      rw [sum_product]
      simp only [F,sum_const,nsmul_eq_mul,power]
    _ ≤ _ := mul_le_mul_of_nonneg_right (p.count_multiples d) (p.power_nn _)

lemma all_power (h : p.Fit U V X) (ht : Allowance X T) :
    (∑ d ∈ p.D, p.power d) ≤ T * p.energy := by
  unfold power energy
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hpos := Nat.mul_pos p.ha (p.jn n hn).1
  have hc : p.D.filter (· ∣ p.A*n) ⊆ (p.A*n).divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hpos.ne'⟩
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hc)).trans
    (ht.divisors _ hpos ?_)) (sq_nonneg _)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (p.jn n hn).2 (Nat.cast_nonneg _)).trans h.cap

lemma count_E (h : p.Fit U V X) (ht : Allowance X T) (d : ℕ) : ((p.E d).card:ℝ) ≤ T :=
  (Nat.cast_le.mpr (card_filter_le ..)).trans
    (ht.divisors _ (cap_pos p.ha d)
      ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans h.first))

lemma bound_E (h : p.Fit U V X) (ht : Allowance X T) (hd : d ∈ p.D) :
    ‖∑ l ∈ p.E d, (moebius l:ℂ) * p.subtotal d l (p.slice d l)‖^2 ≤
      T^3 * p.base U V T * p.M * (gfac p.L.s d / d) * p.power d := by
  have hb : 0 ≤ p.base U V T := p.base_nn h.up h.vp T
  have hm := p.mp
  have ht' := ht.pos
  have he : 0 ≤ gfac p.L.s d := gcd_nn _ _
  have hw := p.power_nn d
  have ha := p.count_E h ht d
  have hu : ∀ l ∈ p.E d, ‖(moebius l:ℂ) * p.subtotal d l (p.slice d l)‖^2 ≤
      T * (p.base U V T * gfac p.L.s d * (p.M/d*p.power d)) := by
    intro l hl
    have hc : ‖(moebius l:ℂ)‖ ≤ 1 := by
      rcases moebius_eq_or l with he|he|he <;> rw [he] <;> simp
    rw [norm_mul]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc) 2).trans
      ((p.slice_bound h ht hd hl).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.restricted_power d l)
      (mul_nonneg hb he)) ht'.le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  apply le_trans (mul_le_mul ha (sum_le_sum hu) (sum_nonneg fun _ _ => sq_nonneg _) ht'.le)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) ht'.le).trans_eq
    (by ring)

end Sheet

end MovingPlane.Folding
end

/-! ### FoldHarmonic -/

/-! Harmonic average of the common factor lost upon lowering the level. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

lemma sum_inv (ht : Allowance X T) (hu : (n:ℝ) ≤ X) :
    (∑ k ∈ Icc 1 n, (k:ℝ)⁻¹) ≤ T := by
  rcases eq_or_ne n 0 with h|h
  · simp [h,ht.pos.le]
  have hh := (harmonic_le_one_add_log n).trans
    ((add_comm ..).le.trans (ht.logarithms n (Nat.pos_of_ne_zero h) hu))
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  exact hh

lemma sum_multi {F : Finset ℕ} (hf : F ⊆ Icc 1 n) (ht : Allowance X T) (hu : (n:ℝ) ≤ X)
    (hl : 0 < l) : (∑ d ∈ F, if l ∣ d then (l:ℝ)/d else 0) ≤ T := by
  have hp (d : ℕ) (h : d ∈ F.filter (l ∣ ·)) : d/l ∈ Icc 1 n := by
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp (hf h)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha he) hl,(Nat.div_le_self d l).trans hb⟩
  have hi : Set.InjOn (· / l) (↑(F.filter (l ∣ ·)) : Set ℕ) := by
    intro i h j g he
    change i/l = j/l at he
    rw [←Nat.mul_div_cancel' (mem_filter.mp h).2,he,Nat.mul_div_cancel' (mem_filter.mp g).2]
  rw [←sum_filter]
  refine le_trans ?_ (sum_inv ht hu)
  have hs : (F.filter (l ∣ ·)).image (· / l) ⊆ Icc 1 n :=
    image_subset_iff.mpr hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by positivity)
  rw [sum_image hi]
  exact sum_le_sum fun d hd => by
    rw [Nat.cast_div (mem_filter.mp hd).2 (Nat.cast_ne_zero.mpr hl.ne'),inv_div]

lemma average_gcd {F : Finset ℕ} (hf : F ⊆ Icc 1 n) (ht : Allowance X T)
    (hu : (n:ℝ) ≤ X) (hp : 0 < m) (hm : (m:ℝ) ≤ X) :
    ∑ d ∈ F, gfac m d / d ≤ T^2 := by
  calc
    _ ≤ ∑ d ∈ F, ∑ l ∈ m.divisors, if l ∣ d then (l:ℝ)/d else 0 := by
      refine sum_le_sum fun d _ => ?_
      have hv : m.gcd d ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hp.ne'⟩
      refine le_trans ?_ (single_le_sum (s:=m.divisors) (f:=fun l => if l ∣ d then
        (l:ℝ)/d else 0) (fun _ _ => by split <;> positivity) hv)
      rw [ite_eq_left (Nat.gcd_dvd_right ..),gfac]
    _ ≤ ∑ _l ∈ m.divisors, T := by
      rw [sum_comm]
      exact sum_le_sum fun l hl => sum_multi hf ht hu (Nat.pos_of_mem_divisors hl)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (ht.divisors m hp hm) ht.pos.le

end MovingPlane.Folding
end

/-! ### FoldExpand -/

/-! An exact reindexing of all divisor terms, prior to taking absolute values. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

namespace Sheet
variable (p : Sheet)

lemma den_lists (hq : q ∈ p.L.indices p.t (2*p.Y)) (hm : m ∈ p.I) (n : ℕ) :
    (den q m (p.σ*p.A*n)).divisors =
    p.D.filter fun d => d ∣ q ∧ d ∣ m ∧ d ∣ p.A*n := by
  have h := (Level.mem_indices.mp hq).1
  ext d
  rw [swap_den h.1 p.sign,mem_filter]
  refine ⟨fun hd => ⟨?_,hd⟩,fun h => h.2⟩

  have hp := Nat.pos_of_dvd_of_pos hd.1 h.1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd (p.im m hm).1 hd.2.1).trans
    (Nat.le_floor (p.im m hm).2)⟩,h.2.1.coprime_dvd_right hd.1⟩

lemma mix_lists (hq : q ∈ p.L.indices p.t (2*p.Y)) (hd : d ∈ p.D) (hq' : d ∣ q) (z : ℕ) :
    (den (q/d) (p.σ*core p.A d) (z:ℤ)).divisors =
    (p.E d).filter fun l => d*l ∣ q ∧ l ∣ z := by
  have h := (Level.mem_indices.mp hq).1
  have hp := Nat.div_pos (Nat.le_of_dvd h.1 hq') (p.dp hd)
  ext l
  rw [flip_den hp p.sign,Nat.dvd_div_iff_mul_dvd hq',mem_filter,E,mem_filter,Nat.mem_divisors]
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨⟨⟨h₂,(cap_pos p.ha d).ne'⟩,
    h.2.1.coprime_dvd_right ((dvd_mul_left _ _).trans h₁)⟩,h₁,h₃⟩,
    fun h' => ⟨h'.2.1,h'.1.1.1,h'.2.2⟩⟩

def atom (q d l : ℕ) (i : ℕ × ℕ) :=
  p.a i * p.g i (q/p.Y) * red p.L.r (q/(d*l)) (p.σ*p.H d l) (p.idx d l i)

lemma atom_eq (hq : q ∈ p.L.indices p.t (2*p.Y)) (hm : m ∈ p.I) (hn : n ∈ p.J) :
    p.a (m,n)*p.g (m,n) (q/p.Y)*red p.L.r q m (p.σ*p.A*n) =
    ∑ d ∈ p.D, ∑ l ∈ p.E d, if d*l ∣ q then
      if (m,n) ∈ p.slice d l then (moebius l:ℂ) * p.atom q d l (m,n) else 0
    else 0 := by
  have h := (Level.mem_indices.mp hq).1
  rw [red_fold h.1 h.2.1 p.sign,p.den_lists hq hm,sum_filter,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases hc : d ∣ q ∧ d ∣ m ∧ d ∣ p.A*n
  · rw [ite_eq_left hc,p.mix_lists hq hd hc.1,sum_filter,mul_sum]
    refine sum_congr rfl fun l hl => ?_
    simp only [slice,mem_filter,mem_product,hm,hn,hc.2.1,hc.2.2,true_and]
    by_cases hdq : d*l ∣ q <;> by_cases hdz : l ∣ mix p.A d m n <;>
      simp [hdq,hdz,atom,term,H,idx,mul_left_comm]
  rw [ite_eq_right hc,mul_zero]
  symm
  refine sum_eq_zero fun l hl => ?_
  split_ifs with hdq hi
  · have h' := (mem_filter.mp hi).2
    exact False.elim (hc ⟨(dvd_mul_right ..).trans hdq,h'.1,h'.2.1⟩)
  all_goals rfl

lemma split_at (hd : d ∈ p.D) (hl : l ∈ p.E d) :
    (∑ q ∈ p.L.indices p.t (2*p.Y), ∑ i ∈ p.I ×ˢ p.J, if d*l ∣ q then
      if i ∈ p.slice d l then (moebius l:ℂ) * p.atom q d l i else 0
    else 0) = (moebius l:ℂ)*p.subtotal d l (p.slice d l) := by
  simp only [sum_ite_irrel,sum_const_zero]
  have hdl := mul_pos (p.dp hd) (p.lp hl)
  rw [←sum_filter,index_sum hdl (p.cop hd hl),subtotal,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have hs : ((p.I ×ˢ p.J).filter fun i => i ∈ p.slice d l) = p.slice d l := by
    ext i; rw [mem_filter,and_iff_right_of_imp]; exact fun h => (mem_filter.mp h).1
  rw [←sum_filter,hs,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (↑(d*l*q:ℕ):ℝ)/p.Y = (q:ℝ)/p.size d l := by
    rw [size,div_div_eq_mul_div,←Nat.cast_mul,mul_comm q]
  rw [atom,h,Nat.mul_div_cancel_left _ hdl]

theorem total_eq :
    p.total = ∑ d ∈ p.D, ∑ l ∈ p.E d, (moebius l:ℂ) * p.subtotal d l (p.slice d l) := by
  rw [sum_congr (s₁:=p.D) rfl (fun d hd => sum_congr (s₁:=p.E d) rfl
    (fun l hl => (p.split_at hd hl).symm))]
  simp_rw [sum_comm (s:=p.E _) (t:=p.L.indices _ _)]
  rw [sum_comm (s:=p.D)]
  refine sum_congr rfl fun q hq => ?_
  simp_rw [sum_comm (s:=p.E _) (t:=p.I ×ˢ p.J)]
  rw [sum_comm (s:=p.D),sum_product]
  exact sum_congr rfl fun m hm => sum_congr rfl fun n hn => p.atom_eq hq hm hn

end Sheet

end MovingPlane.Folding
end

/-! ### FoldTotal -/

/-! An unconditional singleton and product bound for a mixed progression of Kloosterman sums. -/

noncomputable section
namespace MovingPlane.Folding
open Finset ArithmeticFunction MovingPlane.Transfer MovingPlane.Sep WattEnergy
open scoped Classical

variable {q r d l m n : ℕ} {X T U V Z : ℝ}

lemma cs_squares {ι : Type*} (S : Finset ι) (z : ι → ℂ) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ S, ‖z i‖^2 ≤ f i * g i) :
    ‖∑ i ∈ S, z i‖^2 ≤ (∑ i ∈ S, f i) * ∑ i ∈ S, g i := by
  have he : ‖∑ i ∈ S, z i‖ ≤ ∑ i ∈ S, Real.sqrt (f i)*Real.sqrt (g i) := by
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [←Real.sqrt_mul (hf i hi)]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i))
      (fun i => Real.sqrt (g i))).trans_eq ?_)
  exact congrArg₂ (· * ·) (sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi))
    (sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi))

namespace Sheet
variable (p : Sheet)

theorem folded (h : p.Fit U V X) (ht : Allowance X T) :
    ‖p.total‖^2 ≤ (720*Weight.constant*T^6*p.C)^2 * p.L.r * (p.Z^2/(U*V)) *
      (p.M*p.energy) * p.fee U V := by
  have hb := p.base_nn h.up h.vp T
  have ht' := ht.pos
  have hm := p.mp
  have hu := average_gcd (n:=⌊p.M⌋₊) (F:=p.D) (filter_subset ..) ht
    ((Nat.floor_le hm.le).trans h.top) p.L.sp h.level
  let K := T^3 * p.base U V T * p.M
  have hk : 0 ≤ K := by unfold K; positivity
  rw [p.total_eq]
  refine (cs_squares p.D _ (fun d => K*(gfac p.L.s d/d)) p.power
    (fun d _ => mul_nonneg hk (by positivity)) (fun d _ => p.power_nn d)
    (fun d hd => p.bound_E h ht hd)).trans ?_
  rw [←mul_sum]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hk) (p.all_power h ht)
    (sum_nonneg fun d _ => p.power_nn d) (mul_nonneg hk (sq_nonneg _)))
  unfold K base
  exact le_of_eq (by ring)

end Sheet

end MovingPlane.Folding
end
