import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.TriangleLogSaving.Fb08.Denominators

noncomputable section
namespace FB08
open scoped Classical ComplexConjugate
open Finset

theorem apChar {N : ℕ} [NeZero N] (t : ZMod N) (j : ℕ) :
    e (ang t * (j : ℝ)) = ZMod.stdAddChar (t * (j : ZMod N)) := by
  rw [e, ang, ZMod.stdAddChar_apply, show t * (j : ZMod N) =
    ((t.val * j : ℕ) : ZMod N) by rw [Nat.cast_mul, ZMod.natCast_zmod_val],
    ZMod.toCircle_natCast]
  push_cast
  congr 1
  ring

theorem apFT {N : ℕ} [NeZero N] (X : ℕ) (v : ℕ → ℝ) (t : ZMod N) :
    ft X v t = ∑ j ∈ Icc 1 (2*X), (v j : ℂ) * ZMod.stdAddChar (t * (j : ZMod N)) := by
  simp only [ft, freq, apChar]

theorem apOrth {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ t : ZMod N, ZMod.stdAddChar (t*x) * conj (ZMod.stdAddChar (t*y))) =
      if x = y then (N : ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← mul_sub, AddChar.sum_mulShift (x-y) (ZMod.isPrimitive_stdAddChar N),
    ZMod.card, sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero]

private theorem apParsevalOne {N : ℕ} [NeZero N] (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < N) (w : ℕ → ℂ) (i : ℕ) (hi : i ∈ S) :
    (∑ t : ZMod N, (w i * ZMod.stdAddChar (t*(i:ZMod N))) *
        conj (∑ j ∈ S, w j * ZMod.stdAddChar (t*(j:ZMod N)))) = (N:ℂ) * (w i * conj (w i)) := by
  simp only [map_sum, map_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ S, (w i * conj (w j)) * (if i = j then (N : ℂ) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have h : ((i : ZMod N) = j) ↔ i = j := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hs i hi), Nat.mod_eq_of_lt (hs j hj)]
      have horth := apOrth (i : ZMod N) (j : ZMod N)
      simp only [h] at horth
      rw [← horth, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by simp [hi, mul_comm]

theorem apParseval {N : ℕ} [NeZero N] (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < N) (w : ℕ → ℂ) :
    (∑ t : ZMod N, ‖∑ j ∈ S, w j * ZMod.stdAddChar (t*(j:ZMod N))‖^2) =
    (N:ℝ) * ∑ i ∈ S, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.mul_conj']
  conv_lhs => arg 2; ext t; rw [sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i hi => apParsevalOne S hs w i hi

theorem ft_parseval (N X : ℕ) [NeZero N] (hN : 4*X < N) (v : ℕ → ℝ) :
    (∑ t : ZMod N, ‖ft X v t‖^2) =
       (N:ℝ) * ∑ j ∈ Finset.Icc 1 (2*X), (v j)^2 := by
  have hs : ∀ j ∈ Icc 1 (2*X), j < N := by
    intro j hj
    have := (mem_Icc.mp hj).2
    omega
  simp only [apFT]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    apParseval (Icc 1 (2*X)) hs (fun j => (v j : ℂ))

end FB08
end

noncomputable section

namespace FB08

open scoped Classical ComplexConjugate

open Filter Finset

def apConv {N : ℕ} [NeZero N] (X : ℕ) (p v : ℕ → ℝ) (r : ZMod N) (n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 (2*X), if n-q ∈ Icc 1 (2*X) then
    ((p q * v (n-q) : ℝ) : ℂ) * ZMod.stdAddChar (r * ((n-q:ℕ) : ZMod N)) else 0

private theorem apConvOne {N X : ℕ} [NeZero N] (p v : ℕ → ℝ) (r t : ZMod N)
    (q : ℕ) (hq : q ∈ Icc 1 (2*X)) :
    (∑ n ∈ Icc 1 (4*X),
      (if n-q ∈ Icc 1 (2*X) then
        ((p q * v (n-q) : ℝ) : ℂ) * ZMod.stdAddChar (r * ((n-q:ℕ) : ZMod N)) else 0)
      * ZMod.stdAddChar (t * (n : ZMod N))) =
      ((p q : ℂ) * ZMod.stdAddChar (t * (q : ZMod N))) * ft X v (t+r) := by
  rw [apFT, mul_sum]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij' (fun n _ => n-q) (fun j _ => j+q) ?_ ?_ ?_ ?_ ?_
  · exact fun n hn => (mem_filter.mp hn).2
  · intro j hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩
    · have := mem_Icc.mp hq
      have := mem_Icc.mp hj
      omega
    · simpa only [Nat.add_sub_cancel] using hj
  · intro n hn
    have := mem_Icc.mp (mem_filter.mp hn).2
    omega
  · intro j _
    exact Nat.add_sub_cancel j q
  · intro n hn
    have hle : q ≤ n := by
      have := mem_Icc.mp (mem_filter.mp hn).2
      omega
    have hc : (t*(n:ZMod N)) =
        t * (q : ZMod N) + t * ((n-q:ℕ) : ZMod N) := by
      rw [Nat.cast_sub hle]
      ring
    rw [Complex.ofReal_mul, hc, AddChar.map_add_eq_mul, add_mul,
      AddChar.map_add_eq_mul]
    ring

theorem apConvFT {N : ℕ} [NeZero N] (X : ℕ) (p v : ℕ → ℝ) (r t : ZMod N) :
    (∑ n ∈ Icc 1 (4*X), apConv X p v r n * ZMod.stdAddChar (t * (n : ZMod N))) =
      ft X p t * ft X v (t+r) := by
  simp only [apConv, sum_mul]
  rw [sum_comm, apFT X p, sum_mul]
  exact sum_congr rfl fun q hq => apConvOne p v r t q hq

theorem apConvEnergy (N X : ℕ) [NeZero N] (hN : 4*X < N) (p v : ℕ → ℝ) :
    corr N X p v = (N:ℝ) * ∑ r ∈ rats N (D X), ∑ n ∈ Icc 1 (4*X), ‖apConv X p v r n‖^2 := by
  have hs : ∀ n ∈ Icc 1 (4*X), n < N := fun n hn => lt_of_le_of_lt (mem_Icc.mp hn).2 hN
  unfold corr
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simpa only [apConvFT, norm_mul, mul_pow, mul_sum] using apParseval (Icc 1 (4*X)) hs (apConv X p v r)


private def apLift (N : ℕ) {d : ℕ} [NeZero d] (j : ZMod d) : ZMod N :=
  ((j.val * (N/d) : ℕ) : ZMod N)

private theorem apLiftVal {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N) (j : ZMod d) :
    (apLift N j).val = j.val * (N/d) := by
  have hm := Nat.mul_div_cancel' hd
  have hg : 0 < N/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) (NeZero.pos d)
  exact ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right (ZMod.val_lt j) hg).trans_eq hm)

private theorem apLiftInj {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N) :
    Function.Injective (apLift N (d:=d)) := by
  intro i j hij
  have hg : 0 < N/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) (NeZero.pos d)
  apply ZMod.val_injective d
  apply Nat.mul_right_cancel hg
  rw [← apLiftVal hd, ← apLiftVal hd, hij]

private theorem apLiftOrder {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N) (j : ZMod d) :
    addOrderOf (apLift N j) ∣ d := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [nsmul_eq_mul, apLift, ← Nat.cast_mul, mul_left_comm, Nat.mul_div_cancel' hd,
    Nat.cast_mul, ZMod.natCast_self, mul_zero]

private theorem apLiftChar {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    (j : ZMod d) (x : ℕ) :
    ZMod.stdAddChar (apLift N j * (x : ZMod N)) = ZMod.stdAddChar (j * (x : ZMod d)) := by
  have hc : ang (apLift N j) = ang j := by
    rw [ang, ang, apLiftVal hd, Nat.cast_mul]
    rw [div_eq_div_iff (by exact_mod_cast NeZero.ne N) (by exact_mod_cast NeZero.ne d)]
    rw [mul_assoc, mul_comm (↑(N / d) : ℝ), ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  rw [← apChar, ← apChar, hc]

private theorem apResidueOne {N d X : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    {n a : ℕ} (hn : n ≤ 2*X) (ha : a < d)
    (p v : ℕ → ℝ) (hv : v 0 = 0) (q : ℕ) :
    (∑ j : ZMod d, (if n-q ∈ Icc 1 (2*X) then
       ((p q * v (n-q) : ℝ) : ℂ) * ZMod.stdAddChar (apLift N j * ((n-q:ℕ) : ZMod N)) else 0) *
       conj (ZMod.stdAddChar (j * ((n : ZMod d) - (a : ZMod d))))) =
    if q ≤ n ∧ q % d = a then (d:ℂ) * ((p q * v (n-q) : ℝ) : ℂ) else 0 := by
  by_cases hq : q < n
  · have hmem : n-q ∈ Icc 1 (2*X) := mem_Icc.mpr (by omega)
    simp only [ite_eq_left hmem, apLiftChar hd, mul_assoc, ← mul_sum]
    rw [apOrth]
    have heq : (((n-q : ℕ) : ZMod d) = (n : ZMod d) - (a : ZMod d)) ↔ q % d = a := by
      rw [Nat.cast_sub hq.le, sub_right_inj, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt ha]
    simp only [heq, hq.le, true_and]
    split <;> simp [mul_comm]
  · have hz : n-q = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hz, hv]

private theorem apResidue {N d X : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    {n a : ℕ} (hn : n ≤ 2*X) (ha : a < d)
    (p v : ℕ → ℝ) (hv : v 0 = 0) :
    (d:ℂ) * (rowSum X p v n d a : ℂ) =
      ∑ j : ZMod d, apConv X p v (apLift N j) n *
        conj (ZMod.stdAddChar (j * ((n : ZMod d) - (a : ZMod d)))) := by
  simp only [apConv, sum_mul]
  rw [sum_comm]
  simp only [apResidueOne hd hn ha p v hv]
  rw [rowSum, Complex.ofReal_sum, mul_sum, sum_filter]

def apRowMajor (N X : ℕ) [NeZero N] (p v : ℕ → ℝ) (n d : ℕ) : ℝ :=
  (d:ℝ)⁻¹ * ∑ r ∈ (rats N (D X)).filter (fun r => addOrderOf r ∣ d), ‖apConv X p v r n‖

theorem apRowLe {N d X : ℕ} [NeZero N] (hd : d ∣ N) (hd' : d ≤ D X)
    {n a : ℕ} (hn : n ≤ 2*X) (ha : a < d)
    (p v : ℕ → ℝ) (hv : v 0 = 0) :
    |rowSum X p v n d a| ≤ apRowMajor N X p v n d := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have hsub : univ.image (apLift N (d:=d)) ⊆
      (rats N (D X)).filter (fun r => addOrderOf r ∣ d) := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    have hj := apLiftOrder hd j
    exact mem_filter.mpr ⟨mem_rats.mpr ((Nat.le_of_dvd hd0 hj).trans hd'), hj⟩
  rw [apRowMajor, le_inv_mul_iff₀ (by exact_mod_cast hd0 : (0:ℝ) < d)]
  calc
    _ = ‖(d:ℂ) * (rowSum X p v n d a : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : ZMod d, ‖apConv X p v (apLift N j) n *
          conj (ZMod.stdAddChar (j * ((n : ZMod d) - (a : ZMod d))))‖ := by
      rw [apResidue hd hn ha p v hv]
      exact norm_sum_le _ _
    _ = ∑ r ∈ univ.image (apLift N (d:=d)), ‖apConv X p v r n‖ := by
      rw [sum_image (apLiftInj hd).injOn]
      simp only [norm_mul, RCLike.norm_conj, AddChar.norm_apply, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)


private theorem apJD {X n d : ℕ} (hn : n ≤ 2*X) (hd : d ∈ J n) : d ≤ D X :=
  (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr ((mem_filter.mp hd).2.trans hn)

private theorem apHarmonic {X n : ℕ} (hn : n ≤ 2*X) {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ (J n).filter (fun d => m ∣ d), (d:ℝ)⁻¹) ≤
      (1 + Real.log (D X)) * (m:ℝ)⁻¹ := by
  let S := (J n).filter (fun d => m ∣ d)
  have hdiv (d : ℕ) (hd : d ∈ S) : m ∣ d := (mem_filter.mp hd).2
  have hsub : S.image (fun d => d/m) ⊆ Icc 1 (D X) := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    have hd' := (mem_filter.mp hd).1
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd').1).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 (hdiv d hd)) hm,
      (Nat.div_le_self d m).trans (apJD hn hd')⟩
  have hinj : Set.InjOn (fun d => d/m) (S : Set ℕ) := by
    intro d hd e he h
    change d/m = e/m at h
    exact (Nat.div_mul_cancel (hdiv d hd)).symm.trans
      ((congrArg (fun a => a*m) h).trans (Nat.div_mul_cancel (hdiv e he)))
  calc
    _ = (∑ u ∈ S.image (fun d => d/m), (u:ℝ)⁻¹) * (m:ℝ)⁻¹ := by
      rw [sum_image hinj, sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_inv, ← Nat.cast_mul, Nat.div_mul_cancel (hdiv d hd)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (farey_harmonic (D X))) (by positivity)

private theorem apRowMass (N X : ℕ) [NeZero N] (p v : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2*X) :
    (∑ d ∈ J n, apRowMajor N X p v n d) ≤ (1 + Real.log (D X)) *
      ∑ r ∈ rats N (D X), (addOrderOf r : ℝ)⁻¹ * ‖apConv X p v r n‖ := by
  simp only [apRowMajor, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  have hi (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a*b else 0) = (if P then a else 0) * b := by
    rw [ite_mul, zero_mul]
  simp only [hi, ← sum_mul, ← sum_filter, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (apHarmonic hn (addOrderOf_pos r)) (norm_nonneg _)

private theorem apConvCut (N X : ℕ) [NeZero N] (p v : ℕ → ℝ)
    (hX : 1 ≤ X) (hN : 4*X < N)
    (hb : corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ)) :
    (∑ n ∈ E X, ∑ r ∈ rats N (D X), ‖apConv X p v r n‖^2) ≤
       (X:ℝ)^(299/100:ℝ) := by
  have hs : E X ⊆ Icc 1 (4*X) := by
    intro n hn
    have := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hX.trans this.1, by omega⟩
  rw [apConvEnergy N X hN] at hb
  rw [sum_comm]
  exact (sum_le_sum (fun r _ =>
     sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg ‖apConv X p v r n‖))).trans
       (le_of_mul_le_mul_left hb (by exact_mod_cast NeZero.pos N : (0:ℝ) < N))

private theorem apCS (N X : ℕ) [NeZero N] (p v : ℕ → ℝ) (hX : 1 ≤ X)
    (hN : 4*X < N) (hb : corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ)) :
    (∑ n ∈ E X, ∑ r ∈ rats N (D X), (addOrderOf r : ℝ)⁻¹ * ‖apConv X p v r n‖)^2 ≤
       ((X:ℝ) * (1 + Real.log (D X))) * (X:ℝ)^(299/100:ℝ) := by
  have he : ((E X).card:ℝ) ≤ X := by
    have hh : (E X).card ≤ (Ico X (2*X)).card := card_filter_le _ _
    rw [Nat.card_Ico] at hh
    exact_mod_cast (by omega : (E X).card ≤ X)
  have hs := sum_mul_sq_le_sq_mul_sq ((E X) ×ˢ (rats N (D X)))
    (fun z => (addOrderOf z.2 : ℝ)⁻¹) (fun z => ‖apConv X p v z.2 z.1‖)
  simp only [sum_product] at hs
  refine hs.trans (mul_le_mul ?_ (apConvCut N X p v hX hN hb)
    (by exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul he (rats_order_sum N (D X)) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem apSquare (N X : ℕ) [NeZero N] (p v : ℕ → ℝ) (hX : 1 ≤ X)
    (hN : 4*X < N) (hb : corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ)) :
    (∑ n ∈ E X, ∑ d ∈ J n, apRowMajor N X p v n d)^2 ≤
      (1 + Real.log (D X))^3 * X * (X:ℝ)^(299/100:ℝ) := by
  have h := sum_le_sum (s := E X) (fun n hn =>
    apRowMass N X p v (mem_Ico.mp (mem_filter.mp hn).1).2.le)
  rw [← mul_sum] at h
  have h0 : 0 ≤ ∑ n ∈ E X, ∑ d ∈ J n, apRowMajor N X p v n d := by
    exact sum_nonneg fun n _ => sum_nonneg fun d _ =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  refine (pow_le_pow_left₀ h0 h 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (apCS N X p v hX hN hb) (sq_nonneg _)).trans_eq (by ring)


private theorem apLogD {X : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X) :
    1 + Real.log (D X) ≤ 3 * Real.log X := by
  have hd : 1 ≤ D X := by
    rw [D, Nat.le_nthRoot_iff (by decide : 4 ≠ 0), one_pow]
    omega
  have hd' : D X ≤ 2 * X := by
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      (Nat.pow_nthRoot_le (.inl (by decide : 4 ≠ 0)))
  have h1 := Real.log_le_log (by positivity : (0:ℝ) < D X)
    (by exact_mod_cast hd' : (D X:ℝ) ≤ 2 * (X:ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast hX : (2:ℝ) ≤ X)
  linarith only [h1,h2,hl]

private theorem apLogSaving (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, 27 * (Real.log X)^k ≤ (X:ℝ)^(1/100:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1/100)).bound
    (by norm_num : (0:ℝ) < 1/27)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  simp only [Real.rpow_natCast] at hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hX
  linarith only [hX]

private theorem apPower {x : ℝ} (hx : 0 < x) :
    x^(1/100:ℝ) * x * x^(299/100:ℝ) = (x^2)^2 := by
  calc
    _ = x ^ (1/100 + 1 + 299/100:ℝ) := by
      rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
    _ = (x^2)^2 := by
      rw [show (1/100 + 1 + 299/100:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

private theorem apSave (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, (1 + Real.log (D X))^3 * X * (X:ℝ)^(299/100:ℝ) ≤
      ((X:ℝ)^2 / (Real.log X)^B)^2 := by
  filter_upwards [apLogSaving (3+B*2), eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with X hs hX hl
  change 1 ≤ Real.log (X : ℝ) at hl
  have hl0 : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hl
  have hx : (0:ℝ) < X := by positivity
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (3 * Real.log X)^3 * X * (X:ℝ)^(299/100:ℝ) * ((Real.log X)^B)^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (apLogD hX hl) 3)
            hx.le) (by positivity)) (by positivity)
    _ = (27 * (Real.log X)^(3+B*2)) * X * (X:ℝ)^(299/100:ℝ) := by
      rw [pow_add, pow_mul]
      ring
    _ ≤ (X:ℝ)^(1/100:ℝ) * X * (X:ℝ)^(299/100:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hx.le) (by positivity)
    _ = _ := apPower hx

theorem fourier_rows (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ p v : ℕ → ℝ, v 0 = 0 →
    (∀ (N : ℕ) [NeZero N], 4*X < N → (∀ d : ℕ, 1 ≤ d → d ≤ D X → d ∣ N) →
      corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ)) →
    AllRows X p v ((X:ℝ)^2 / (Real.log X)^B) := by
  filter_upwards [apSave B, eventually_ge_atTop 1] with X hs hX
  intro p v hv hb
  let N := (4*X+1) * (D X).factorial
  have hN : 4*X < N :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (4*X))
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt hN).ne'⟩
  have hdN : ∀ d : ℕ, 1 ≤ d → d ≤ D X → d ∣ N :=
    fun d hd hd' => dvd_mul_of_dvd_right (Nat.dvd_factorial hd hd') _
  refine ⟨apRowMajor N X p v, ?_, ?_⟩
  · exact le_of_sq_le_sq ((apSquare N X p v hX hN (hb N hN hdN)).trans hs) (by positivity)
  · intro n hn d hd a ha
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2.le
    have hd' : d ≤ D X := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr
      ((mem_filter.mp hd).2.trans hn')
    exact apRowLe (hdN d (mem_Icc.mp (mem_filter.mp hd).1).1 hd') hd' hn' ha p v hv

end FB08
end
