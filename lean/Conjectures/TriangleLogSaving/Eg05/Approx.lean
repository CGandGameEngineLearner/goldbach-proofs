import Conjectures.TriangleLogSaving.Eg05.Frequency
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/- Adapted from Conjectures.TriangleLogSaving.Ek04.FreqWave, FreqRat and FreqCount
   for arbitrary cyclic orders, arbitrary progression lengths and unrestricted slopes. -/
open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section
namespace EG05.Approx
variable {P : ℕ} [NeZero P]

private theorem char_angle (t : ℤ) :
    ZMod.stdAddChar (t : ZMod P) =
    Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / P : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem chord_upper (t : ℤ) :
    ‖ZMod.stdAddChar (t : ZMod P) - 1‖ ≤ 8 * |(t : ℝ)| / P := by
  rw [char_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
    (show (0 : ℝ) ≤ 2*Real.pi by positivity),
    abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)) (by positivity)

theorem chord_lower (t : ℤ) (ht : |t| * 2 ≤ (P : ℤ)) :
    4 * |(t : ℝ)| / P ≤ ‖ZMod.stdAddChar (t : ZMod P) - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hp' := Real.pi_pos
  have ht' : |(t : ℝ)| * 2 ≤ (P : ℝ) := by exact_mod_cast ht
  have hs : |Real.pi * (t : ℝ) / P| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp', div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht' hp'.le]
  rw [char_angle, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t : ℝ) / P / 2 = Real.pi * (t : ℝ) / P by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hs)
    (show (0 : ℝ) ≤ 2 by norm_num))
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp']
  exact le_of_eq (by field_simp; ring)

def wave (i : ZMod P) (b : ℕ) : ℂ :=
  ZMod.stdAddChar ((b : ZMod P)*i)

theorem wave_unit (i : ZMod P) (b : ℕ) : ‖wave i b‖ = 1 := by
  simp [wave, ZMod.stdAddChar_apply]

def close (i : ZMod P) (T b : ℕ) : Prop :=
  (((b : ZMod P) * i).valMinAbs).natAbs * T < P

theorem far (n : ℕ) (i : ZMod P) (T b : ℕ) (hT : 0 < T) (hf : ¬ close i T b) :
    ‖∑ j ∈ range n, wave i b ^ j‖ ≤ (T : ℝ) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  let t := ((b : ZMod P) * i).valMinAbs
  have hl : 4 * |(t : ℝ)| / P ≤ ‖wave i b - 1‖ := by
    have hs : |t| * 2 ≤ (P : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨(ZMod.valMinAbs_mem_Ioc _).1.le, (ZMod.valMinAbs_mem_Ioc _).2⟩
    have hh := chord_lower (P := P) t hs
    simpa [t, wave] using hh
  have hfa : (P : ℝ) ≤ |(t : ℝ)| * T := by
    have hnat : P ≤ t.natAbs * T := Nat.le_of_not_gt hf
    simpa using (Nat.cast_le (α := ℝ)).mpr hnat
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : 4 ≤ (T : ℝ) * ‖wave i b - 1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ht.le)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  have hpos : 0 < ‖wave i b - 1‖ := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hh]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, wave_unit, one_pow, norm_one]
  linarith

/-- An integral form of the approximation, retaining coprimality. -/
theorem approximate (i : ZMod P) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ IsCoprime (q : ℤ) a ∧
      |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ) := by
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((i.val : ℝ) / (P : ℝ)) hQ
  refine ⟨r.num,r.den,r.pos,hq,?_,?_⟩
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
  have hp : 0 < (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  rw [Rat.cast_def, div_sub_div _ _ hp.ne' hd.ne', abs_div,
    abs_of_pos (mul_pos hp hd), div_le_div_iff₀ (mul_pos hp hd) (by positivity)] at hr
  have hh : |(r.den : ℝ)*i.val - r.num*P| * ((Q : ℝ)+1) ≤ (P : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    rw [mul_assoc, mul_comm (r.den : ℝ) (i.val : ℝ)]
    simpa only [one_mul, mul_comm (P : ℝ) (r.num : ℝ)] using hr
  have hh' : |(r.den : ℝ)*i.val - r.num*P| * (Q : ℝ) ≤ P :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans hh
  exact_mod_cast hh'

def remLift (i : ZMod P) (b : ℕ) : ℤ := ((b : ZMod P)*i).valMinAbs

def quotient (i : ZMod P) (b : ℕ) : ℤ :=
  ((b : ℤ)*i.val - remLift i b) / P

def residue (i : ZMod P) (a : ℤ) (q b : ℕ) : ℤ :=
  a*b - (q : ℤ)*quotient i b

theorem residue_eq (i : ZMod P) (a : ℤ) (q b : ℕ) :
    (P : ℤ) * residue i a q b =
      (q : ℤ) * remLift i b - (b : ℤ) * ((q : ℤ)*i.val - a*P) := by
  have hdiv : (P : ℤ) ∣ ((b : ℤ)*i.val - remLift i b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, remLift, ZMod.coe_valMinAbs, sub_self]
  have hmul : (P : ℤ) * quotient i b = (b : ℤ)*i.val - remLift i b :=
    Int.mul_ediv_cancel' hdiv
  unfold residue
  rw [mul_sub, mul_left_comm (P : ℤ) (q : ℤ), hmul]
  ring

theorem residue_ne (i : ZMod P) (a : ℤ) (q b : ℕ) (ha : IsCoprime (q : ℤ) a)
    (hb : ¬ q ∣ b) : residue i a q b ≠ 0 := by
  intro h
  have he : (q : ℤ) ∣ a*b := ⟨quotient i b, sub_eq_zero.mp h⟩
  exact hb (by exact_mod_cast ha.dvd_of_dvd_mul_left he)

theorem residue_inj (i : ZMod P) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (ha : IsCoprime (q : ℤ) a) :
    Function.Injective (fun b : ℕ => (b/q,residue i a q b)) := by
  intro b c h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hd : (q : ℤ) ∣ a*((b : ℤ)-c) := by
    refine ⟨quotient i b - quotient i c, ?_⟩
    unfold residue at h2
    linarith
  have he : (q : ℤ) ∣ ((b : ℤ)-c) := ha.dvd_of_dvd_mul_left hd
  have hcast : (b : ℤ)-c = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
    have h3 := Nat.mod_add_div b q
    have h4 := Nat.mod_add_div c q
    rw [h1] at h3
    have h5 := Nat.mod_lt b hq
    have h6 := Nat.mod_lt c hq
    omega
  omega

theorem residue_short (i : ZMod P) (a : ℤ) (q Q T b : ℕ)
    (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hb : 2*b ≤ Q) (hn : ¬ q ∣ b) (hc : close i T b) :
    (residue i a q b).natAbs * T ≤ 2*q := by
  have hp : (0 : ℤ) < P := by exact_mod_cast NeZero.pos P
  have hclose : |remLift i b| * (T : ℤ) < (P : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show (remLift i b).natAbs * T < P from hc)
  have hlarge : 1 ≤ |residue i a q b| := by
    have hh := abs_pos.mpr (residue_ne i a q b ha hn)
    omega
  have hmain : (P : ℤ) * |residue i a q b| ≤
      (q : ℤ) * |remLift i b| + (b : ℤ) * |(q : ℤ)*i.val - a*P| := by
    have hh := abs_sub ((q : ℤ) * remLift i b) ((b : ℤ) * ((q : ℤ)*i.val - a*P))
    rwa [← residue_eq, abs_mul, abs_of_pos hp, abs_mul, abs_of_nonneg (Int.natCast_nonneg q),
      abs_mul, abs_of_nonneg (Int.natCast_nonneg b)] at hh
  have hb' : 2*(b : ℤ) ≤ Q := by exact_mod_cast hb
  have hl : (P : ℤ) * |residue i a q b| ≤ 2 * q * |remLift i b| := by
    nlinarith only [hmain, hap, mul_le_mul_of_nonneg_left hb'
      (abs_nonneg ((q : ℤ)*i.val - a*P)), mul_le_mul_of_nonneg_left hlarge hp.le]
  have hr : |residue i a q b| * (T : ℤ) ≤ 2 * (q : ℤ) := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    nlinarith only [mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg T),
      mul_le_mul_of_nonneg_left hclose.le (show 0 ≤ 2*(q : ℤ) by positivity)]
  rw [← Int.natCast_natAbs] at hr
  exact_mod_cast hr

theorem card_short_excl (D : Finset ℕ) (i : ZMod P) (a : ℤ) (q Q T B : ℕ)
    (hq : 0 < q) (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hB : 2*B ≤ Q) (hT : 0 < T)
    (hd : ∀ b ∈ D, b ≤ B ∧ ¬ q ∣ b ∧ close i T b) :
    D.card * T ≤ 4*(B+q) := by
  let L := 2*q/T
  let R := (Icc (-(L : ℤ)) (L : ℤ)).erase 0
  have hr : R.card = 2*L := by
    have hm : (0 : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ) :=
      mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg L), Int.natCast_nonneg L⟩
    unfold R
    rw [card_erase_of_mem hm, Int.card_Icc]
    omega
  have hc : D.card ≤ ((range (B/q+1)) ×ˢ R).card := by
    refine card_le_card_of_injOn _ ?_ (residue_inj i a q hq ha).injOn
    intro b hb
    obtain ⟨hb',hn,hh⟩ := hd b hb
    have hres := residue_short i a q Q T b ha hap ((Nat.mul_le_mul_left 2 hb').trans hB) hn hh
    have hres' : (residue i a q b).natAbs ≤ L := (Nat.le_div_iff_mul_le hT).mpr hres
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb')), ?_⟩
    exact mem_erase.mpr ⟨residue_ne i a q b ha hn, mem_Icc.mpr (by dsimp; omega)⟩
  rw [card_product, card_range, hr] at hc
  have hl : L*T ≤ 2*q := Nat.div_mul_le_self _ _
  calc
    _ ≤ ((B/q+1)*(2*L))*T := Nat.mul_le_mul_right T hc
    _ = (B/q+1)*2*(L*T) := by ring
    _ ≤ (B/q+1)*2*(2*q) := Nat.mul_le_mul_left _ hl
    _ = 4*((B/q)*q+q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

end EG05.Approx
end
