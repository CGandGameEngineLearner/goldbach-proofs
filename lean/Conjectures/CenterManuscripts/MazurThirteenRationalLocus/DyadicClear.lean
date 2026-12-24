import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicSquare

namespace X13.Dyadic

open Polynomial

lemma shiftDisk {u : ℤ[X]} {v h l : ℚ[X]} {s : ℕ}
    (hd : Disk u v s) (dl : l.natDegree ≤ 1) (e : h-v=rat u*l) : Disk u h s := by
  obtain ⟨k,A,L,hk,dA,dL,ea,hA⟩ := hd
  refine ⟨k,A,L-C ((k:ℚ)*2^s)*l,hk,dA,degSub dL (degConst _ dl),?_,hA⟩
  linear_combination ea - C ((k:ℚ)*2^s)*e

lemma atZero {u H : ℤ[X]} {h : ℚ[X]} {s : ℕ} {d : ℤ}
    (hu : Form u) (hd : Disk u h s) (ho : Odd d)
    (e : rat H = C (d:ℚ)*(h-g)) : red2 H ≠ 0 := by
  obtain ⟨k,A,L,_,_,dL,ea,hA⟩ := hd
  have ee : rat (C d*A - (2^s*C k)*H) = rat u * (C (d:ℚ)*L) := by
    rw [rs,rm,rm,rc,ratScale,ea,e]
    ring
  obtain ⟨r,er,dr⟩ := integralDeg hu.1 ee (degConst _ dL)
  intro ez
  have em := congrArg red2 er
  rw [ds,dm,dm,ez,mul_zero,sub_zero,do' ho,one_mul,dm] at em
  exact hA ⟨red2 r,(degRed _).trans dr,em⟩

lemma clearWithExponent (p : ℚ[X]) :
    ∃ (n : ℕ) (d : ℤ) (H : ℤ[X]), Odd d ∧ rat H = C ((d:ℚ)*2^n)*p := by
  obtain ⟨b,H,hb,e⟩ := clearRat p
  have hf : FiniteMultiplicity (2:ℤ) b := Int.finiteMultiplicity_iff.mpr ⟨by decide,hb⟩
  obtain ⟨d,ed,hd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity (2:ℤ) b,d,H,Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd),?_⟩
  have eb : (b:ℚ) = (d:ℚ)*2^(multiplicity (2:ℤ) b) := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm]
      using congrArg (fun x : ℤ => (x:ℚ)) ed
  rw [e,eb]

lemma chooseScale {u : ℤ[X]} {h : ℚ[X]} {s : ℕ}
    (hu : Form u) (hd : Disk u h s) (dh : h.natDegree ≤ 3) :
    ∃ (n : ℕ) (d : ℤ) (H : ℤ[X]), Odd d ∧
      rat H = C ((d:ℚ)*2^n)*(h-g) ∧ red2 H ≠ 0 ∧ H.natDegree ≤ 3 := by
  classical
  have ex := clearWithExponent (h-g)
  obtain ⟨d,H,ho,e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,d,H,ho,e,?_,?_⟩
  · generalize hn : Nat.find ex = n at e
    cases n with
    | zero =>
      rw [pow_zero,mul_one] at e
      exact atZero hu hd ho e
    | succ n =>
      intro h0
      obtain ⟨U,hU⟩ := evenRed h0
      apply Nat.find_min ex (m:=n) (by omega)
      refine ⟨d,U,ho,?_⟩
      apply mul_left_cancel₀ (show (2:ℚ[X]) ≠ 0 by norm_num)
      rw [hU,rm,rt,pow_succ,← mul_assoc,map_mul C ((d:ℚ)*2^n),map_ofNat] at e
      linear_combination e
  · rw [← degRat,e]
    exact degConst _ (degSub dh degg)

lemma align {u H : ℤ[X]} {h : ℚ[X]} {s n m : ℕ} {d : ℤ}
    (hu : Form u) (hd : Disk u h s) (e : rat H = C ((d:ℚ)*2^n)*(h-g))
    (hle : m+s ≤ n) :
    ∃ (x : ℤ) (L Y : ℤ[X]), Odd x ∧ L.natDegree ≤ 1 ∧ C x*H = u*L + 2^m*Y := by
  obtain ⟨x,A,R,hx,_,dR,eA,_⟩ := hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  let y := 2^(m+k)*C d
  have ee : rat (C x*H-y*A) = rat u * (C (-((d:ℚ)*2^(m+k)))*R) := by
    unfold y
    rw [rs,rm,rm,rc,ratScale,e,eA,hk,pow_add (2:ℚ) (m+s),pow_add (2:ℚ) m s]
    simp only [map_neg,map_mul,map_pow]
    ring
  obtain ⟨L,eL,dL⟩ := integralDeg hu.1 ee (degConst _ dR)
  refine ⟨x,L,(2^k*C d)*A,hx,dL,?_⟩
  unfold y at eL
  rw [pow_add] at eL
  linear_combination eL

lemma quadEquation {q u H : ℤ[X]} {h : ℚ[X]} {n : ℕ} {d : ℤ} {a : ℚ}
    (hu : Form u) (hq : Form q)
    (e : rat H = C ((d:ℚ)*2^n)*(h-g)) (hH : red2 H ≠ 0)
    (he : F - h^2 = C a * rat u * (rat q)^2) :
    ∃ b : ℤ, red2 (C b) = 1 ∧ delta H (2^n*C d) = q^2*(u*C b) := by
  have eq : rat (delta H (2^n*C d)) =
      rat (q^2*u)*C (-(((d:ℚ)*2^n)^2*a)) := by
    rw [ratDelta,ratScale,e,rm,rp,map_neg,map_mul C (((d:ℚ)*2^n)^2),map_pow C ((d:ℚ)*2^n)]
    linear_combination -(C ((d:ℚ)*2^n))^2 * he
  obtain ⟨b,hb⟩ := scalarIntegral ((primSquare hq.1).mul hu.1) eq
  have hn : red2 (delta H (2^n*C d)) ≠ 0 := by
    rw [redDelta]
    exact pow_ne_zero 2 hH
  exact ⟨b,scalarRed hn hb,by rwa [mul_assoc] at hb⟩

lemma newDisk {q H A B : ℤ[X]} {h : ℚ[X]} {m t : ℕ} {d : ℤ}
    (ho : Odd d) (e : rat H = C ((d:ℚ)*2^(m+t))*(h-g))
    (dA : A.natDegree ≤ 1) (dB : B.natDegree ≤ 3) (eH : H=q*A+2^m*B)
    (hB : ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ red2 B = red2 q*l) :
    Disk q h t := by
  refine ⟨d,B,C (-((2:ℚ)^m)⁻¹)*rat A,ho,dB,degConst _ (by rwa [degRat]),?_,hB⟩
  have hv : C ((2:ℚ)^m)*C (-((2:ℚ)^m)⁻¹) = -(1:ℚ[X]) := by
    rw [← map_mul,mul_neg,mul_inv_cancel₀ (by norm_num),map_neg,map_one]
  have hc : C ((d:ℚ)*2^(m+t)) = C ((2:ℚ)^m)*C ((d:ℚ)*2^t) := by
    rw [← map_mul,pow_add]
    congr 1
    ring
  apply mul_left_cancel₀ (show C ((2:ℚ)^m) ≠ (0:ℚ[X]) by simp)
  rw [eH,ra,rm,rm,rp,rt,hc] at e
  rw [map_pow C (2:ℚ) m,map_ofNat] at e hv ⊢
  linear_combination e - rat q * rat A * hv

end X13.Dyadic
