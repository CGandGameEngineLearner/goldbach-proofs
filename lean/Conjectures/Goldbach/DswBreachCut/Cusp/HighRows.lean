import Conjectures.Goldbach.DswBreachCut.Cusp.Selberg
import Conjectures.Goldbach.DswBreachCut.Cusp.Dispersion
import Conjectures.Goldbach.DswBreachCut.Cusp.Gram
import Conjectures.Goldbach.DswBreachCut.Cusp.RightBound

-- Adapted from the verified proof by xiao-qiu-qiu, 4f319140d5.
-- Namespace and module paths changed for the progression bound.
-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.HighRows
namespace BreachPort
section
/- Coordinates and local congruences from goldbach-proofs,
   OddtwinCuspGeometricUnfolding (Apache-2.0). Here the last digit
   is free. We count the two Weyl parameters and sum over row orbits. -/

open scoped Classical Polynomial
open Polynomial Finset CGU

noncomputable section
namespace FruitG1.HighRows

variable {F : Type} [Field F]

section Digits

abbrev rf (a : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) a

lemma small_shift {x y : RatFunc F} (h : qsm (x - y)) : qsm x ↔ qsm y := by
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using qsm_sub hx h
  · intro hy
    simpa only [sub_add_cancel] using qsm_add h hy

lemma small_neg (x : RatFunc F) : qsm (-x) ↔ qsm x :=
  ⟨fun h => by simpa only [neg_neg] using qsm_neg h, qsm_neg⟩

lemma small_pow {x : RatFunc F} (r : ℕ) :
    qsm (rf X ^ r * x) ↔ x = 0 ∨ x.intDegree < -(r : ℤ) := by
  by_cases hx : x = 0
  · simp [hx, qsm]
  have hp : rf (X : F[X]) ^ r ≠ 0 := pow_ne_zero _ ed_u_ne
  unfold qsm
  rw [RatFunc.intDegree_mul hp hx]
  have hd : (rf (X : F[X]) ^ r).intDegree = (r : ℤ) := by
    rw [rf, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rw [hd]
  simp only [mul_ne_zero hp hx, hx, false_or]
  omega

lemma small_scale {c : RatFunc F} (hc : c ≠ 0) (x : RatFunc F) (r : ℕ)
    (he : c.intDegree = (r : ℤ)) :
    qsm (c * x) ↔ qsm (rf X ^ r * x) := by
  rw [small_pow]
  by_cases hx : x = 0
  · simp [hx, qsm]
  unfold qsm
  rw [RatFunc.intDegree_mul hc hx, he]
  simp only [mul_ne_zero hc hx, hx, false_or]
  omega

lemma small_quot {c : RatFunc F} (hc : c ≠ 0) (x : RatFunc F) (r : ℕ)
    (he : c.intDegree = -(r : ℤ)) :
    qsm (x / c) ↔ qsm (rf X ^ r * x) := by
  rw [div_eq_inv_mul]
  exact small_scale (inv_ne_zero hc) x r (by rw [RatFunc.intDegree_inv, he, neg_neg])

lemma deg_tt (r : ℕ) : ((tt (F := F)) ^ r).intDegree = -(r : ℤ) := by
  rw [tt, inv_pow, RatFunc.intDegree_inv, ← map_pow, RatFunc.intDegree_polynomial,
    natDegree_X_pow]

lemma xx_eq (r : ℕ) (v : Fin r → F) : xx r v = rf (PP r 1 v) * tt ^ r := by
  simpa only [map_one, one_mul] using ed_y_eq r 1 v

lemma xx_small (r : ℕ) (v : Fin r → F) : qsm (xx r v) := by
  rw [xx_eq]
  exact (ed_sm_iff (PP r 1 v) r).mpr (PP_mem' r 1 v)

lemma polynomial_approx (x : RatFunc F) : ∃ a : F[X], qsm (x - rf a) := by
  refine ⟨x.num / x.denom, ?_⟩
  have hd := x.denom_ne_zero
  have hr := ed_rat_ne _ hd
  have he : x - rf (x.num / x.denom) = rf (x.num % x.denom) / rf x.denom := by
    have ha := congrArg (algebraMap F[X] (RatFunc F))
      (EuclideanDomain.mod_add_div x.num x.denom)
    rw [map_add, map_mul] at ha
    conv_lhs => lhs; rw [← x.num_div_denom]
    unfold rf
    field_simp
    linear_combination -ha
  rw [he]
  by_cases hb : x.num % x.denom = 0
  · left
    rw [hb, rf, map_zero, zero_div]
  right
  have ht := Polynomial.degree_mod_lt x.num hd
  rw [degree_eq_natDegree hd, degree_eq_natDegree hb] at ht
  rw [RatFunc.intDegree_div (ed_rat_ne _ hb) hr,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  exact sub_neg.mpr (by exact_mod_cast ht)

lemma pp_exists {a : F[X]} {r : ℕ} (ha : a ∈ degreeLT F r) :
    ∃ v : Fin r → F, PP r 1 v = a := by
  let v : Fin r → F := fun i => a.coeff (r - 1 - (i : ℕ))
  refine ⟨v, ?_⟩
  ext n
  by_cases hn : n < r
  · let i : Fin r := ⟨r-1-n, by omega⟩
    have ht : r - 1 - (i : ℕ) = n := by simp only [i]; omega
    have hh := qb_PP_coeff_at r v i
    rw [ht] at hh
    exact hh.trans (congrArg a.coeff ht)
  rw [qb_PP_coeff_ge r 1 v n (by omega)]
  symm
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp ha)
    (by exact_mod_cast le_of_not_gt hn))

lemma approx_exact (x : RatFunc F) (r : ℕ) (hx : qsm x) :
    ∃! v : Fin r → F, qsm (rf X ^ r * (x - xx r v)) := by
  obtain ⟨a, ha⟩ := polynomial_approx (rf X ^ r * x)
  have hp := ed_ut (F := F) r
  have hb : qbd ((tt (F := F)) ^ r) := Or.inr (by rw [deg_tt]; omega)
  have hc := qsm_mul_bd ha hb
  rw [sub_mul, mul_right_comm (rf X ^ r) x, hp, one_mul] at hc
  obtain ⟨v,hv⟩ := pp_exists ((ed_sm_iff a r).mp ((small_shift hc).mp hx))
  have hscale (w : Fin r → F) :
      rf X ^ r * (x - xx r w) = rf X ^ r * x - rf (PP r 1 w) := by
    rw [xx_eq, mul_sub, mul_left_comm (rf X ^ r), hp, mul_one]
  refine ⟨v, ?_, ?_⟩
  · change qsm (rf X ^ r * (x - xx r v))
    rw [hscale, hv]
    exact ha
  intro w hw
  rw [hscale] at hw
  have he := qsm_sub ha hw
  rw [sub_sub_sub_cancel_left, rf, rf, ← map_sub] at he
  have hwv : PP r 1 w = a := by
    apply sub_eq_zero.mp
    rcases he with he|he
    · apply IsFractionRing.injective F[X] (RatFunc F)
      rwa [map_zero]
    rw [RatFunc.intDegree_polynomial] at he
    omega
  funext i
  rw [← qb_PP_coeff_at r w i, hwv, ← hv, qb_PP_coeff_at]

lemma xx_append {a b : ℕ} (u : Fin a → F) (v : Fin b → F) :
    xx (a+b) (Fin.append u v) = xx a u + tt ^ a * xx b v := by
  unfold xx
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Fin.append_right, Fin.val_natAdd, add_assoc, pow_add]
  ring

variable [Fintype F]

lemma count_exact (x : RatFunc F) (r : ℕ) :
    ∑ w : Fin r → F, (if qsm (rf X ^ r * (x - xx r w)) then 1 else 0 : ℕ) =
      if qsm x then 1 else 0 := by
  by_cases hx : qsm x
  · obtain ⟨v,hv,hu⟩ := approx_exact x r hx
    rw [Finset.sum_eq_single v, ite_eq_left hv, ite_eq_left hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (hu _ e))
    · simp
  rw [ite_eq_right hx]
  apply Finset.sum_eq_zero
  intro w _
  apply ite_eq_right
  intro he
  have ht : qsm (x - xx r w) := by
    rcases (small_pow r).mp he with h|h
    · exact Or.inl h
    exact Or.inr (by omega)
  exact hx ((small_shift ht).mpr (xx_small r w))

lemma count_start (x : RatFunc F) (r k : ℕ) (hle : r ≤ k) :
    ∑ w : Fin k → F, (if qsm (rf X ^ r * (x - xx k w)) then 1 else 0 : ℕ) =
      if qsm x then (Fintype.card F)^(k-r) else 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := F) r b), Fintype.sum_prod_type]
  have hh (u : Fin r → F) (v : Fin b → F) :
      qsm (rf X ^ r * (x - xx (r+b) ((Fin.appendEquiv r b) (u,v)))) ↔
        qsm (rf X ^ r * (x - xx r u)) := by
    apply small_shift
    change qsm (rf X ^ r * (x - xx (r+b) (Fin.append u v)) - _)
    rw [xx_append, sub_add_eq_sub_sub, mul_sub, ← mul_assoc, ed_ut, one_mul,
      sub_right_comm, sub_self, zero_sub]
    exact qsm_neg (xx_small b v)
  simp_rw [hh]
  simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, count_exact, Nat.add_sub_cancel_left]
  split <;> simp

end Digits

section LocalCount

def nearOne (a : RatFunc F) : Prop := qsm (a - 1)

lemma near_props {a : RatFunc F} (ha : nearOne a) :
    a ≠ 0 ∧ qbd a ∧ qbd a⁻¹ := by
  have hu := qunit ha
  rw [add_sub_cancel] at hu
  refine ⟨hu.1, Or.inr ?_, hu.2⟩
  have he := RatFunc.intDegree_add_le (x := 1) (y := a - 1)
    (by rw [add_sub_cancel]; exact hu.1)
  rw [add_sub_cancel, RatFunc.intDegree_one] at he
  rcases ha with h|h
  · rw [sub_eq_zero.mp h, RatFunc.intDegree_one]
  exact he.trans (max_le le_rfl h.le)

lemma small_mul_unit {a : RatFunc F} (ha : nearOne a) (x : RatFunc F) :
    qsm (x * a) ↔ qsm x := by
  obtain ⟨hn,hb,hi⟩ := near_props ha
  exact ⟨fun h => by simpa only [mul_inv_cancel_right₀ hn] using qsm_mul_bd h hi,
    fun h => qsm_mul_bd h hb⟩

lemma inv_shift {a b c : RatFunc F} (ha : nearOne a) (hb : nearOne b)
    (hc : c ≠ 0) (he : qsm ((a - b) / c)) (d : RatFunc F) :
    qsm ((d - a⁻¹) / c) ↔ qsm ((d - b⁻¹) / c) := by
  obtain ⟨hna,_,hia⟩ := near_props ha
  obtain ⟨hnb,_,hib⟩ := near_props hb
  apply small_shift
  have ht : (d - a⁻¹) / c - (d - b⁻¹) / c = (a-b) / c * a⁻¹ * b⁻¹ := by
    field_simp
    ring
  rw [ht]
  exact qsm_mul_bd (qsm_mul_bd he hia) hib

def compatible (a b c d w : RatFunc F) : Prop :=
  nearOne (a - w*c) ∧ qsm (w*d-b)

lemma compat_det {a b c d w : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hu : nearOne (a - w*c)) :
    qsm (w*d-b) ↔ qsm ((d - (a - w*c)⁻¹) / c) := by
  have hn := (near_props hu).1
  have ht : ((d - (a - w*c)⁻¹) / c) * (a - w*c) = -(w*d-b) := by
    rw [div_mul_eq_mul_div, sub_mul, inv_mul_cancel₀ hn]
    apply (div_eq_iff hc).mpr
    linear_combination hd
  rw [← small_mul_unit hu ((d - (a - w*c)⁻¹) / c), ht, small_neg]

lemma compat_large {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hb : qbd c⁻¹) (w : RatFunc F) :
    compatible a b c d w ↔ qsm (c * ((a-1)/c - w)) ∧ qsm ((d-1)/c) := by
  have hfirst : nearOne (a - w*c) ↔ qsm (c * ((a-1)/c - w)) := by
    rw [nearOne, mul_sub, mul_div_cancel₀ _ hc]
    rw [mul_comm c w, sub_right_comm]
  unfold compatible
  rw [← hfirst]
  apply and_congr_right
  intro hu
  rw [compat_det hd hc hu]
  have he : qsm ((a-w*c-1) / c) := by
    rw [div_eq_mul_inv]
    exact qsm_mul_bd hu hb
  have ho : nearOne (1 : RatFunc F) := by left; ring
  simpa only [inv_one] using inv_shift hu ho hc he d

def sigCell (a c d s : RatFunc F) : Prop :=
  qsm ((a-s)/c) ∧ qsm ((d-s⁻¹)/c)

lemma compat_small {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hs : qsm c) {w : RatFunc F} (hw : qsm w) :
    compatible a b c d w ↔ nearOne a ∧ qsm ((d-a⁻¹)/c) := by
  have hfirst : nearOne (a - w*c) ↔ nearOne a := by
    apply small_shift
    rw [sub_sub_sub_cancel_right, sub_right_comm, sub_self, zero_sub]
    exact qsm_neg (qsm_mul_bd hw (qsm_bd hs))
  unfold compatible
  rw [← hfirst]
  apply and_congr_right
  intro hu
  have he : qsm ((a-w*c-a)/c) := by
    rw [sub_right_comm, sub_self, zero_sub, neg_div, mul_div_cancel_right₀ _ hc]
    exact qsm_neg hw
  exact (compat_det hd hc hu).trans (inv_shift hu (hfirst.mp hu) hc he d)

lemma sig_iff {a c d : RatFunc F} (hc : c ≠ 0) (hs : qsm c) {s : RatFunc F}
    (hu : nearOne s) :
    sigCell a c d s ↔ qsm ((a-s)/c) ∧ qsm ((d-a⁻¹)/c) := by
  apply and_congr_right
  intro h
  have ha : nearOne a := by
    have ht := qsm_mul_bd h (qsm_bd hs)
    rw [div_mul_cancel₀ _ hc] at ht
    simpa only [nearOne, sub_add_sub_cancel] using qsm_add ht hu
  exact (inv_shift ha hu hc h d).symm

variable [Fintype F]

def trials (a b c d : RatFunc F) (k : ℕ) : ℕ :=
  ∑ v : Fin k → F, if compatible a b c d (xx k v) then 1 else 0

lemma trials_le (a b c d : RatFunc F) (k : ℕ) :
    trials a b c d k ≤ Fintype.card F ^ k := by
  unfold trials
  calc
    _ ≤ ∑ _v : Fin k → F, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

lemma trials_large {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (hi : i ≤ k) (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^i *
      (if sigCell a c d 1 then 1 else 0) := by
  have hb : qbd c⁻¹ := Or.inr (by rw [RatFunc.intDegree_inv, he]; omega)
  have het : c.intDegree = ((k-i:ℕ):ℤ) := by omega
  unfold trials
  simp_rw [compat_large hd hc hb, small_scale hc _ (k-i) het]
  unfold sigCell
  rw [inv_one]
  by_cases ht : qsm ((d - 1)/c)
  · simp only [ht, and_true]
    rw [count_start _ _ _ (by omega), Nat.sub_sub_self hi]
    split <;> simp
  simp [ht]

lemma trials_small {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (hi : k < i) (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^k *
      ∑ t : Fin (i-k) → F, (if sigCell a c d (1 + xx (i-k) t) then 1 else 0) := by
  have hs : qsm c := Or.inr (by omega)
  have het : c.intDegree = -((i-k:ℕ):ℤ) := by omega
  have hcell (t : Fin (i-k) → F) :
      sigCell a c d (1 + xx (i-k) t) ↔
      qsm (rf X ^ (i-k) * (a-1 - xx (i-k) t)) ∧ qsm ((d-a⁻¹)/c) := by
    have hu : nearOne (1 + xx (i-k) t) := by
      rw [nearOne, add_sub_cancel_left]
      exact xx_small _ _
    rw [sig_iff hc hs hu, small_quot hc _ _ het, sub_add_eq_sub_sub]
  unfold trials
  simp_rw [fun v => compat_small hd hc hs (xx_small k v), hcell]
  by_cases ht : qsm ((d-a⁻¹)/c)
  · simp only [ht, and_true, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, count_exact, nearOne]
  simp [ht]

/- For a nonzero lower left entry of degree k-i, a free tail of
   length min i k remains. The other digits index a single unit cell. -/
lemma trials_count {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^(min i k) *
      ∑ t : Fin (i-k) → F, (if sigCell a c d (1 + xx (i-k) t) then 1 else 0) := by
  rcases le_or_gt i k with hi|hi
  · rw [trials_large hd hc hi he, min_eq_left hi, Nat.sub_eq_zero_of_le hi]
    simp [xx]
  rw [min_eq_right hi.le, trials_small hd hc hi he]

end LocalCount

open FruitG1.Cusp FruitG1.RightBound

section TestMatrix

abbrev AtInf (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) (RatFunc F)

def center (g : ℕ) (z : F) : AtInf F :=
  test (g+1) 1 (lastDigit g z)

/- Divide the conjugated polynomial matrix by its determinant root h.
   This keeps the two by two determinant equal to one. -/
def localMat (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) : AtInf F :=
  (rf h)⁻¹ • ((center g z)⁻¹ * M.map (algebraMap F[X] (RatFunc F)) * center g z')

def wheel (k : ℕ) (h : F[X]) (w : Fin k → F) : AtInf F :=
  WW k h.leadingCoeff w

def testCond (h : F[X]) (k : ℕ) (B : AtInf F) (w w' : Fin k → F) : Prop :=
  qK ((wheel k h w)⁻¹ * B * wheel k h w')

lemma qK_three (U : AtInf F) (hd : U.det = 1) :
    qK U ↔ qsm (U 0 1) ∧ nearOne (U 1 1) ∧ qsm (U 1 0) := by
  constructor
  · intro hu
    exact ⟨by simpa using hu 0 1, by simpa [nearOne] using hu 1 1, by simpa using hu 1 0⟩
  rintro ⟨hb,hd',hc⟩
  have ha : qsm (U 0 0 - 1) := by
    rw [← small_mul_unit hd' (U 0 0 - 1)]
    rw [Matrix.det_fin_two] at hd
    rw [show (U 0 0 - 1) * U 1 1 = U 0 1 * U 1 0 - (U 1 1 - 1) by linear_combination hd]
    exact qsm_sub (qsm_mul_bd hb (qsm_bd hc)) hd'
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa [nearOne] using hd'

def spin (h : F[X]) (k : ℕ) : RatFunc F := rf (C h.leadingCoeff) * tt ^ k

lemma spin_ne {h : F[X]} (hh : h ≠ 0) (k : ℕ) : spin h k ≠ 0 :=
  mul_ne_zero (ed_rat_ne _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)))
    (pow_ne_zero _ ef_tt_ne)

lemma spin_deg {h : F[X]} (hh : h ≠ 0) (k : ℕ) : (spin h k).intDegree = -(k : ℤ) := by
  rw [spin, RatFunc.intDegree_mul
    (ed_rat_ne _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh))) (pow_ne_zero _ ef_tt_ne),
    RatFunc.intDegree_polynomial, natDegree_C, Nat.cast_zero, zero_add, deg_tt]

lemma wheel_formula (k : ℕ) (h : F[X]) (w : Fin k → F) :
    wheel k h w = !![xx k w, -spin h k; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wheel, WW, spin, rf, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 1500000 in
lemma testCond_iff {h : F[X]} (hh : h ≠ 0) (k : ℕ) (B : AtInf F) (hb : B.det = 1)
    (w w' : Fin k → F) :
    testCond h k B w w' ↔
      qsm (spin h k * B 1 0) ∧ nearOne (B 0 0 - xx k w * B 1 0) ∧
        qsm (((xx k w * B 1 1 - B 0 1) - (B 0 0 - xx k w * B 1 0) * xx k w') / spin h k) := by
  have hn := spin_ne hh k
  have hdet (v : Fin k → F) : (wheel k h v).det = spin h k := by
    rw [wheel_formula, Matrix.det_fin_two_of]; ring
  have hu : ((wheel k h w)⁻¹ * B * wheel k h w').det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hb, Matrix.det_nonsing_inv, hdet, hdet]
    simp [hn]
  rw [testCond, qK_three _ hu, Matrix.inv_def, Ring.inverse_eq_inv', hdet,
    wheel_formula, wheel_formula]
  have e01 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 0 1 = -(spin h k * B 1 0) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    field_simp
  have e11 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 1 1 = B 0 0 - xx k w * B 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    field_simp
    ring
  have e10 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 1 0 =
        ((xx k w * B 1 1 - B 0 1) - (B 0 0 - xx k w * B 1 0) * xx k w') / spin h k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    ring
  rw [e01, e11, e10, small_neg]

variable [Fintype F]

def multiplicity (h : F[X]) (k : ℕ) (B : AtInf F) : ℕ :=
  ∑ w : Fin k → F, ∑ w' : Fin k → F, if testCond h k B w w' then 1 else 0

def number (h : F[X]) (g k : ℕ) : Count F :=
  fun M z z' => multiplicity h k (localMat h g M z z')

/- The first Weyl parameter fixes the second whenever its numerator
   has strictly negative degree. This includes k = 0. -/
lemma solve_second {a : RatFunc F} (ha : nearOne a) (b : RatFunc F)
    {h : F[X]} (hh : h ≠ 0) (k : ℕ) :
    ∑ w' : Fin k → F, (if qsm ((b - a * xx k w') / spin h k) then 1 else 0 : ℕ) =
      if qsm b then 1 else 0 := by
  have he (w' : Fin k → F) :
      qsm ((b - a * xx k w') / spin h k) ↔ qsm (rf X ^ k * (b/a - xx k w')) := by
    rw [small_quot (spin_ne hh k) _ _ (spin_deg hh k),
      ← small_mul_unit ha (rf X ^ k * (b/a - xx k w')), mul_assoc, sub_mul,
      div_mul_cancel₀ _ (near_props ha).1, mul_comm (xx k w')]
  simp_rw [he]
  rw [count_exact, ← small_mul_unit ha (b/a), div_mul_cancel₀ _ (near_props ha).1]

lemma mult_eq {h : F[X]} (hh : h ≠ 0) (k : ℕ) (B : AtInf F) (hb : B.det = 1) :
    multiplicity h k B =
      if qsm (spin h k * B 1 0) then trials (B 0 0) (B 0 1) (B 1 0) (B 1 1) k else 0 := by
  unfold multiplicity trials
  simp_rw [testCond_iff hh k B hb]
  by_cases hc : qsm (spin h k * B 1 0)
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases ha : nearOne (B 0 0 - xx k w * B 1 0)
    · simp only [compatible, hc, ha, true_and]
      exact solve_second ha _ hh _
    simp [compatible, ha]
  simp [hc]

end TestMatrix

section HeadConditions

lemma center_eq (g : ℕ) (z : F) :
    center g z = !![tt^(g+1), rf (C z) * tt^(g+1); 0, 1] := by
  have he : xx (g+1) (lastDigit g z) = rf (C z) * tt^(g+1) := by
    unfold xx
    rw [Finset.sum_eq_single (Fin.last g)]
    · simp [lastDigit, rf]
    · intro i _ hn
      have hi : i.val ≠ g := fun he => hn (Fin.ext he)
      simp [lastDigit, hi]
    simp
  unfold center test
  rw [he, map_one, map_one, one_mul]

lemma center_inv (g : ℕ) (z : F) :
    (center g z)⁻¹ = !![rf X ^ (g+1), -rf (C z); 0, 1] := by
  rw [center_eq, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.det_fin_two_of,
    mul_one, mul_zero, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, tt, rf, RatFunc.X_ne_zero]
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), mul_one]

lemma local_det {h : F[X]} (hh : h ≠ 0) (g : ℕ) {M : Mat F} (hm : M.det = h^2)
    (z z' : F) : (localMat h g M z z').det = 1 := by
  have hn := ed_rat_ne _ hh
  have hp : (tt (F := F))^(g+1) ≠ 0 := pow_ne_zero _ ef_tt_ne
  rw [localMat, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hm, map_pow]
  simp only [center, ef_det_test, Fintype.card_fin, Ring.inverse_eq_inv', rf]
  field_simp

lemma local_10 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 1 0 = rf (M 1 0) * tt^(g+1) / rf h := by
  rw [localMat, center_inv, center_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp [rf, div_eq_mul_inv, mul_comm]

lemma local_00 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 0 0 =
      rf (M 0 0) / rf h - rf (C z) * localMat h g M z z' 1 0 := by
  rw [local_10, localMat, center_inv, center_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp [rf, div_eq_mul_inv]
  have ht := ed_ut (F := F) (g+1)
  simp at ht
  linear_combination ((algebraMap F[X] (RatFunc F) h)⁻¹ *
    algebraMap F[X] (RatFunc F) (M 0 0)) * ht

lemma local_11 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 1 1 =
      rf (M 1 1) / rf h + rf (C z') * localMat h g M z z' 1 0 := by
  rw [local_10, localMat, center_inv, center_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp [rf, div_eq_mul_inv]
  ring

lemma local_01_zero (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) (hc : M 1 0 = 0) :
    localMat h g M z z' 0 1 =
      rf X ^ (g+1) * (rf (M 0 1) / rf h) +
      rf (C z') * (rf (M 0 0) / rf h) - rf (C z) * (rf (M 1 1) / rf h) := by
  rw [localMat, center_inv, center_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp [hc, rf, div_eq_mul_inv]
  have ht := ed_ut (F := F) (g+1)
  simp at ht
  linear_combination ((algebraMap F[X] (RatFunc F) h)⁻¹ *
    algebraMap F[X] (RatFunc F) (M 0 0) * RatFunc.C z') * ht

lemma local_ne {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) : localMat h g M z z' 1 0 ≠ 0 := by
  rw [local_10]
  exact div_ne_zero (mul_ne_zero (ed_rat_ne _ hc) (pow_ne_zero _ ef_tt_ne)) (ed_rat_ne _ hh)

lemma local_deg {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) :
    (localMat h g M z z' 1 0).intDegree =
      ((M 1 0).natDegree : ℤ) - (g+1:ℕ) - h.natDegree := by
  have ha := ed_rat_ne _ hc
  have ht : (tt (F := F))^(g+1) ≠ 0 := pow_ne_zero _ ef_tt_ne
  rw [local_10, RatFunc.intDegree_div (mul_ne_zero ha ht) (ed_rat_ne _ hh),
    RatFunc.intDegree_mul ha ht, RatFunc.intDegree_polynomial, deg_tt,
    RatFunc.intDegree_polynomial]
  ring

set_option maxHeartbeats 1300000 in
lemma local_heads {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) (s : RatFunc F) :
    sigCell (localMat h g M z z' 0 0) (localMat h g M z z' 1 0)
      (localMat h g M z z' 1 1) s ↔
    RightBound.head g (M 0 0) (M 1 0) (rf h * s) z ∧
    RightBound.head g (M 1 1) (M 1 0) (rf h / s) (-z') := by
  have hhn := ed_rat_ne _ hh
  have hcn := ed_rat_ne _ hc
  have hxn := ed_u_ne (F := F)
  rw [sigCell, local_00, local_11, local_10, RightBound.head, RightBound.head, map_neg, map_neg]
  constructor <;> intro e
  · constructor
    · convert e.1 using 1
      unfold rf tt
      rw [inv_pow]
      field_simp
      ring
    · convert e.2 using 1
      unfold rf tt
      rw [inv_pow, div_eq_mul_inv _ s]
      field_simp
      ring
  · constructor
    · convert e.1 using 1
      unfold rf tt
      rw [inv_pow]
      field_simp
      ring
    · convert e.2 using 1
      unfold rf tt
      rw [inv_pow, div_eq_mul_inv _ s]
      field_simp
      ring

variable [Fintype F]

lemma bottom {h : F[X]} (hh : h ≠ 0) (g k : ℕ) {M : Mat F} (hm : M.det = h^2)
    (z z' : F) (hn : number h g k M z z' ≠ 0) :
    (M 1 0).natDegree < h.natDegree + k + (g+1) := by
  by_cases hc : M 1 0 = 0
  · rw [hc, natDegree_zero]; omega
  rw [number, mult_eq hh _ _ (local_det hh g hm z z')] at hn
  have hsm : qsm (spin h k * localMat h g M z z' 1 0) := by
    by_contra he
    exact hn (ite_eq_right he)
  rcases hsm with he|he
  · exact absurd he (mul_ne_zero (spin_ne hh k) (local_ne hh g M z z' hc))
  rw [RatFunc.intDegree_mul (spin_ne hh k) (local_ne hh g M z z' hc),
      spin_deg hh, local_deg hh g M z z' hc] at he
  omega

lemma pieces {L h : F[X]} (hh : h ≠ 0) (g k : ℕ) (c : F[X]) (i : ℕ)
    (hc : c ≠ 0) (_hl : L ∣ c) (hi : 0 < i)
    (he : i + c.natDegree = h.natDegree + k + (g+1)) :
    ∃ A B : (Fin (i-k) → F) → RatFunc F,
    ∀ M, valid h L M → M 1 0 = c → ∀ z z',
      number h g k M z z' = (Fintype.card F)^(min i k) *
        ((Finset.univ : Finset (Fin (i-k) → F)).filter (fun t =>
          RightBound.head g (M 0 0) c (A t) z ∧ RightBound.head g (M 1 1) c (B t) (-z'))).card := by
  refine ⟨fun t => rf h * (1 + xx (i-k) t), fun t => rf h / (1 + xx (i-k) t), ?_⟩
  intro M hm hmc z z'
  subst c
  have hd := local_det hh g hm.1 z z'
  have hn := local_ne hh g M z z' hc
  have ht : (localMat h g M z z' 1 0).intDegree = (k : ℤ) - i := by
    rw [local_deg hh g M z z' hc]
    omega
  have hb : qsm (spin h k * localMat h g M z z' 1 0) := by
    right
    rw [RatFunc.intDegree_mul (spin_ne hh k) hn, spin_deg hh, ht]
    omega
  rw [number, mult_eq hh _ _ hd, ite_eq_left hb]
  rw [Matrix.det_fin_two] at hd
  rw [trials_count hd hn ht, Finset.card_filter]
  simp_rw [local_heads hh g M z z' hc]

end HeadConditions

section FiniteSupport

lemma bd_add {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x + y) := by
  by_cases h : x+y = 0
  · exact Or.inl h
  rcases hx with h0|hx
  · rwa [h0, zero_add]
  rcases hy with h0|hy
  · rw [h0, add_zero]
    exact Or.inr hx
  exact Or.inr ((RatFunc.intDegree_add_le h).trans (max_le hx hy))

lemma bd_sub {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x-y) := by
  rw [sub_eq_add_neg]
  apply bd_add hx
  rcases hy with he|he
  · left; rw [he,neg_zero]
  right; rwa [RatFunc.intDegree_neg]

lemma bd_mul {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x*y) := by
  by_cases h1 : x = 0
  · left; rw [h1, zero_mul]
  by_cases h2 : y = 0
  · left; rw [h2, mul_zero]
  exact Or.inr (by
    rw [RatFunc.intDegree_mul h1 h2]
    exact add_nonpos (hx.resolve_left h1) (hy.resolve_left h2))

lemma bd_const (a : F) : qbd (rf (C a)) := by
  right
  rw [rf, RatFunc.intDegree_polynomial, natDegree_C, Nat.cast_zero]

lemma bd_polynomial {a h : F[X]} (hh : h ≠ 0) {k : ℕ}
    (hb : qbd (spin h k * (rf a / rf h))) : a.natDegree ≤ h.natDegree + k := by
  by_cases ha : a = 0
  · simp [ha]
  have hn := div_ne_zero (ed_rat_ne _ ha) (ed_rat_ne _ hh)
  have ht := hb.resolve_left (mul_ne_zero (spin_ne hh k) hn)
  rw [RatFunc.intDegree_mul (spin_ne hh k) hn, spin_deg hh,
    RatFunc.intDegree_div (ed_rat_ne _ ha) (ed_rat_ne _ hh),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at ht
  omega

lemma near_diagonal {h : F[X]} (hh : h ≠ 0) {k : ℕ} {B : AtInf F} (hb : B.det = 1)
    {w w' : Fin k → F} (hu : testCond h k B w w') :
    nearOne (B 0 0 - xx k w * B 1 0) ∧ nearOne (B 1 1 + xx k w' * B 1 0) := by
  refine ⟨((testCond_iff hh k B hb w w').mp hu).2.1, ?_⟩
  have hv := hu 0 0
  have hn := spin_ne hh k
  have e : (wheel k h w).det = spin h k := by rw [wheel_formula, Matrix.det_fin_two_of]; ring
  have he : ((wheel k h w)⁻¹ * B * wheel k h w') 0 0 = B 1 1 + xx k w' * B 1 0 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', e, wheel_formula, wheel_formula]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two, hn, mul_comm, add_comm]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, he] at hv
  exact hv

variable [Fintype F]

lemma get_test {h : F[X]} {k : ℕ} {B : AtInf F} (hn : multiplicity h k B ≠ 0) :
    ∃ w w', testCond h k B w w' := by
  by_contra! hbad
  exact hn (by simp [multiplicity,hbad])

lemma diag_bound {h : F[X]} (hh : h ≠ 0) {g k : ℕ} {M : Mat F}
    (hm : M.det = h^2) {z z' : F} (hn : number h g k M z z' ≠ 0) :
    (M 0 0).natDegree ≤ h.natDegree + k ∧ (M 1 1).natDegree ≤ h.natDegree + k := by
  let B := localMat h g M z z'
  obtain ⟨u,v,ht⟩ := get_test (h := h) (k := k) (B := B) hn
  have hd : B.det = 1 := local_det hh g hm z z'
  have hbound : qbd (spin h k) := Or.inr (by rw [spin_deg hh]; omega)
  have hc := qsm_bd ((testCond_iff hh k B hd u v).mp ht).1
  obtain ⟨ha,hb⟩ := near_diagonal hh hd ht
  have h1 := bd_mul hbound (near_props ha).2.1
  have h2 := bd_mul hbound (near_props hb).2.1
  have he : B 0 0 = rf (M 0 0) / rf h - rf (C z) * B 1 0 := local_00 _ _ _ _ _
  have hf : B 1 1 = rf (M 1 1) / rf h + rf (C z') * B 1 0 := local_11 _ _ _ _ _
  constructor
  · apply bd_polynomial hh (k := k)
    convert bd_add h1 (bd_mul (bd_add (bd_const z) (qsm_bd (xx_small k u))) hc) using 1
    rw [he]; ring
  apply bd_polynomial hh (k := k)
  convert bd_sub h2 (bd_mul (bd_add (bd_const z') (qsm_bd (xx_small k v))) hc) using 1
  rw [hf]; ring

set_option maxHeartbeats 1300000 in
lemma zero_est {h : F[X]} (hh : h ≠ 0) {g k : ℕ} {M : Mat F}
    (hm : M.det = h^2) (hc : M 1 0 = 0) (z z' : F) (hn : number h g k M z z' ≠ 0) :
    (M 0 1).natDegree ≤ h.natDegree ∧ number h g k M z z' ≤ Fintype.card F ^ k := by
  let B := localMat h g M z z'
  have hd : B.det = 1 := local_det hh g hm z z'
  have he : B 1 0 = 0 := by
    change localMat h g M z z' 1 0 = 0
    rw [local_10, hc, rf, map_zero, zero_mul, zero_div]
  have hv : qsm (spin h k * B 1 0) := Or.inl (by rw [he,mul_zero])
  have hj : number h g k M z z' = trials (B 0 0) (B 0 1) (B 1 0) (B 1 1) k := by
    change multiplicity h k B = _
    rw [mult_eq hh _ _ hd, ite_eq_left hv]
  refine ⟨?_, hj.trans_le (trials_le _ _ _ _ _)⟩
  obtain ⟨u,v,ht⟩ := get_test (h := h) (k := k) (B := B) hn
  obtain ⟨ha,hb⟩ := near_diagonal hh hd ht
  rw [he, mul_zero, sub_zero] at ha
  rw [he, mul_zero, add_zero] at hb
  have h0 := (testCond_iff hh k B hd u v).mp ht
  have hr := qsm_mul_bd h0.2.2 (show qbd (spin h k) from Or.inr (by rw [spin_deg hh]; omega))
  rw [div_mul_cancel₀ _ (spin_ne hh k), he, mul_zero, sub_zero] at hr
  have h1 := (near_props ha).2.1
  have h2 := (near_props hb).2.1
  have hub : qbd (B 0 1) := by
    convert bd_sub (bd_sub (bd_mul (qsm_bd (xx_small k u)) h2)
      (bd_mul h1 (qsm_bd (xx_small k v)))) (qsm_bd hr) using 1
    ring
  have h00 : B 0 0 = rf (M 0 0) / rf h := by
    rw [show B 0 0 = _ from local_00 h g M z z']
    change _ - _ * B 1 0 = _
    rw [he, mul_zero, sub_zero]
  have h11 : B 1 1 = rf (M 1 1) / rf h := by
    rw [show B 1 1 = _ from local_11 h g M z z']
    change _ + _ * B 1 0 = _
    rw [he, mul_zero, add_zero]
  have hu : qbd (rf X ^ (g+1) * (rf (M 0 1) / rf h)) := by
    convert bd_sub (bd_add hub (bd_mul (bd_const z) h2)) (bd_mul (bd_const z') h1) using 1
    rw [show B 0 1 = _ from local_01_zero h g M z z' hc, h00, h11]
    ring
  by_cases hzero : M 0 1 = 0
  · simp [hzero]
  have hxn := pow_ne_zero (g+1) (ed_u_ne (F := F))
  have hbn := div_ne_zero (ed_rat_ne _ hzero) (ed_rat_ne _ hh)
  have hdg := hu.resolve_left (mul_ne_zero hxn hbn)
  rw [RatFunc.intDegree_mul hxn hbn, RatFunc.intDegree_div (ed_rat_ne _ hzero)
    (ed_rat_ne _ hh), ← map_pow, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_pow] at hdg
  omega

set_option maxHeartbeats 1300000 in
lemma finite_support {h : F[X]} (hh : h ≠ 0) (L : F[X]) (g k : ℕ) :
    {M : Mat F | valid h L M ∧ ∃ z z', number h g k M z z' ≠ 0}.Finite := by
  let n := 2 * (h.natDegree + k + g + 1) + 1
  have hdeg (M : Mat F) (hm : valid h L M) (z z' : F) (hn : number h g k M z z' ≠ 0)
      (i j : Fin 2) : (M i j).natDegree < n := by
    obtain ⟨ha,hd⟩ := diag_bound hh hm.1 hn
    have hb := bottom hh g k hm.1 z z' hn
    dsimp only [n]
    fin_cases i <;> fin_cases j
    · change (M 0 0).natDegree < _
      omega
    · change (M 0 1).natDegree < _
      by_cases hc : M 1 0 = 0
      · have ht := (zero_est hh hm.1 hc z z' hn).1
        omega
      by_cases he : M 0 1 = 0
      · rw [he, natDegree_zero]; omega
      have ht := hm.1
      rw [Matrix.det_fin_two, sub_eq_iff_eq_add] at ht
      have eq : M 0 1 * M 1 0 = M 0 0 * M 1 1 - h ^ 2 := by linear_combination -ht
      have hj := natDegree_sub_le (M 0 0 * M 1 1) (h ^ 2)
      rw [← eq, natDegree_mul he hc, natDegree_pow] at hj
      have hmul := natDegree_mul_le (p := M 0 0) (q := M 1 1)
      omega
    · change (M 1 0).natDegree < _
      omega
    · change (M 1 1).natDegree < _
      omega
  let enc : Mat F → Fin 2 → Fin 2 → Fin n → F := fun M i j => toV n (M i j)
  refine Set.Finite.of_injOn (f := enc) (fun _ _ => Set.mem_univ _) ?_ (Set.finite_univ)
  rintro M ⟨hm,z,z',hn⟩ N ⟨hm',v,v',hn'⟩ he
  apply Matrix.ext
  intro i j
  have mem (p : F[X]) (hp : p.natDegree < n) : p ∈ degreeLT F n :=
    mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))
  have eq : toV n (M i j) = toV n (N i j) := congrFun (congrFun he i) j
  exact (mkV_toV n _ (mem _ (hdeg M hm z z' hn i j))).symm.trans
    ((congrArg (mkV n) eq).trans (mkV_toV n _ (mem _ (hdeg N hm' v v' hn' i j))))

end FiniteSupport

open FruitG1.RowLattice OddTwin OddTwin.Char3ReflectionEngine

section Orbits

variable [Fintype F] {h L : F[X]}

def productMat (h : F[X]) (e e' : Rt h) (u : Mat F) : Mat F :=
  (herm h e).adjugate * u * herm h e'

abbrev indexAt {h : F[X]} {k : ℕ} (z : F) (w : Fin k → F) (e : Rt h) : RightIndex h k :=
  ((z,w),e)

set_option maxHeartbeats 1500000 in
lemma transform (hh : h ≠ 0) (g k : ℕ) (z z' : F) (w w' : Fin k → F) (e e' : Rt h)
    (u : Mat F) :
    qK ((rightMatrix h g k (indexAt z w e))⁻¹ * u.map (algebraMap F[X] (RatFunc F)) *
      rightMatrix h g k (indexAt z' w' e')) ↔
    testCond h k (localMat h g (productMat h e e' u) z z') w w' := by
  have hdet : (Bt h e).det = rf h := by
    rw [← herm_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, herm_det hh]
  have he : (productMat h e e' u).map (algebraMap F[X] (RatFunc F)) =
      (Bt h e).adjugate * (u.map (algebraMap F[X] (RatFunc F))) * Bt h e' := by
    rw [productMat, Matrix.map_mul, Matrix.map_mul, ← herm_map, ← herm_map]
    rw [show (herm h e).adjugate.map (algebraMap F[X] (RatFunc F)) =
      ((herm h e).map (algebraMap F[X] (RatFunc F))).adjugate from
        RingHom.map_adjugate (algebraMap F[X] (RatFunc F)) (herm h e)]
  change qK ((Bt h e * (center g z * wheel k h w))⁻¹ * u.map (algebraMap F[X] (RatFunc F)) *
    (Bt h e' * (center g z' * wheel k h w'))) ↔ _
  rw [testCond, localMat, he, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_def (Bt h e), Ring.inverse_eq_inv', hdet]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

abbrev paired (L h : F[X]) (g k : ℕ) (z z' : F) (w w' : Fin k → F) :=
  Σ e : Rt h × Rt h, Sg L (rightMatrix h g k (indexAt z w e.1))
    (rightMatrix h g k (indexAt z' w' e.2))

variable {g k : ℕ} {z z' : F} {w w' : Fin k → F}

def label (x : paired L h g k z z' w w') : Mat F :=
  productMat h x.1.1 x.1.2 x.2.val

lemma label_test (hh : h ≠ 0) (x : paired L h g k z z' w w') :
    testCond h k (localMat h g (label x) z z') w w' :=
  (transform hh g k z z' w w' x.1.1 x.1.2 x.2.val).mp x.2.property.2.2

lemma label_mem (hh : h ≠ 0) (x : paired L h g k z z' w w') :
    valid h L (label x) ∧ ∃ a b, number h g k (label x) a b ≠ 0 := by
  have horb : (x.1.1,x.1.2,x.2.val) ∈ orbit L h (label x) :=
    ⟨x.2.property.1,x.2.property.2.1,rfl⟩
  refine ⟨orbit_spec hh horb,z,z',?_⟩
  unfold number multiplicity
  apply Nat.ne_of_gt
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w,mem_univ _,?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w',mem_univ _,?_⟩
  rw [ite_eq_left (label_test hh x)]
  exact Nat.one_pos

abbrev ticket (L h : F[X]) (g k : ℕ) (z z' : F) (w w' : Fin k → F) (M : Mat F) :=
  {x : paired L h g k z z' w w' // label x = M}

/- Once the test at infinity holds, the fiber of the matrix label is
   precisely the finite orbit in the row lattice calculation. -/
def ticketEquiv (hh : h ≠ 0) (L : F[X]) {M : Mat F}
    (ht : testCond h k (localMat h g M z z') w w') :
    ticket L h g k z z' w w' M ≃ orbit L h M where
  toFun x := ⟨(x.val.1.1,x.val.1.2,x.val.2.val),
    x.val.2.property.1,x.val.2.property.2.1,x.property⟩
  invFun t := ⟨⟨(t.val.1,t.val.2.1),⟨t.val.2.2,t.property.1,t.property.2.1,
    (transform hh g k z z' w w' _ _ _).mpr (by
      rw [show productMat h t.val.1 t.val.2.1 t.val.2.2 = M from t.property.2.2]
      exact ht)⟩⟩,t.property.2.2⟩
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩; rfl
  right_inv t := rfl

lemma ticket_info (hh : h ≠ 0) (L : F[X]) (g k : ℕ) (z z' : F)
    (w w' : Fin k → F) (M : Mat F) :
    Finite (ticket L h g k z z' w w' M) ∧
    Nat.card (ticket L h g k z z' w w' M) = Nat.card (orbit L h M) *
      (if testCond h k (localMat h g M z z') w w' then 1 else 0) := by
  by_cases ht : testCond h k (localMat h g M z z') w w'
  · let : Finite (orbit L h M) := (orbit_finite hh L M).to_subtype
    rw [ite_eq_left ht, mul_one]
    exact ⟨Finite.of_equiv _ (ticketEquiv hh L ht).symm,
      Nat.card_congr (ticketEquiv hh L ht)⟩
  have : IsEmpty (ticket L h g k z z' w w' M) := ⟨fun t => ht (by
    rw [← t.property]
    exact label_test hh t.val)⟩
  exact ⟨inferInstance, by simp [ht]⟩

set_option maxHeartbeats 2000000 in
lemma card_pair (hh : h ≠ 0) (g k : ℕ) (z z' : F) (w w' : Fin k → F)
    (S : Finset (Mat F))
    (hcover : ∀ M, valid h L M → ∀ a b, number h g k M a b ≠ 0 → M ∈ S) :
    ∑ e : Rt h, ∑ e' : Rt h,
      (Nat.card (Sg L (rightMatrix h g k (indexAt z w e))
        (rightMatrix h g k (indexAt z' w' e'))) : ℂ) =
    ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) *
      ((if testCond h k (localMat h g M z z') w w' then 1 else 0 : ℕ) : ℂ) := by
  have hr (x : paired L h g k z z' w w') : label x ∈ S := by
    obtain ⟨hm,a,b,he⟩ := label_mem hh x
    exact hcover _ hm a b he
  let eqv := Equiv.sigmaSubtypeFiberEquiv
    (label : paired L h g k z z' w w' → Mat F) (fun M => M ∈ S) hr
  let : ∀ M : ↥S, Finite (ticket L h g k z z' w w' M.val) :=
    fun M => (ticket_info hh L g k z z' w w' M.val).1
  have : Finite (paired L h g k z z' w w') := Finite.of_equiv _ eqv
  have : ∀ e : Rt h × Rt h, Finite (Sg L (rightMatrix h g k (indexAt z w e.1))
      (rightMatrix h g k (indexAt z' w' e.2))) :=
    fun e => Finite.of_injective
      (Sigma.mk e : _ → paired L h g k z z' w w') (sigma_mk_injective)
  have he := Nat.card_congr eqv.symm
  change Nat.card (paired L h g k z z' w w') =
    Nat.card (Σ M : ↥S, ticket L h g k z z' w w' M.val) at he
  unfold paired at he
  rw [Nat.card_sigma, Nat.card_sigma, Fintype.sum_prod_type] at he
  simp_rw [fun M => (ticket_info hh L g k z z' w w' M).2] at he
  rw [Finset.sum_coe_sort (s := S) (f := fun M => Nat.card (orbit L h M) *
    (if testCond h k (localMat h g M z z') w w' then 1 else 0))] at he
  exact_mod_cast he

end Orbits

section Gram

variable [Fintype F]

lemma interleave {α β : Type} [Fintype α] [Fintype β] (f : α × β → α × β → ℂ) :
    (∑ x, ∑ y, f x y) = ∑ a, ∑ a', ∑ b, ∑ b', f (a,b) (a',b') := by
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

set_option maxHeartbeats 2000000 in
lemma gram_eq (ψ : AddChar F ℂ) {L h : F[X]} (hh : h ≠ 0)
    (g k : ℕ) (S : Finset (Mat F))
    (horbit : ∀ M : Mat F, M.det = h^2 → L ∣ M 1 0 → ∀ u : ℂ,
      (Nat.card (orbit L h M) : ℂ) * u = ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ M i j then (Fintype.card F : ℂ)^D.natDegree * u else 0)
    (hm : ∀ M ∈ S, valid h L M)
    (hcover : ∀ M, valid h L M → ∀ a b, number h g k M a b ≠ 0 → M ∈ S) :
    rightGram ψ L h g k =
      ∑ M ∈ S, ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ M i j then
          (Fintype.card F : ℂ)^D.natDegree * term ψ (number h g k) M else 0 := by
  let A (x y : F × (Fin k → F)) (e e' : Rt h) : ℂ :=
    (Nat.card (Sg L (rightMatrix h g k (x,e)) (rightMatrix h g k (y,e'))) : ℂ)
  let W (M : Mat F) (x y : F × (Fin k → F)) : ℕ :=
    if testCond h k (localMat h g M x.1 y.1) x.2 y.2 then 1 else 0
  have hpair (x y : F × (Fin k → F)) :
      (∑ e, ∑ e', A x y e e' * ψ x.1 * ψ (-y.1)) =
      ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) * (W M x y * ψ x.1 * ψ (-y.1)) := by
    simp only [← Finset.sum_mul]
    rw [show (∑ e, ∑ e', A x y e e') =
       ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) * W M x y from
       card_pair hh g k x.1 y.1 x.2 y.2 S hcover]
    simp only [Finset.sum_mul, mul_assoc]
  have hterm (M : Mat F) :
      (∑ x, ∑ y, (W M x y : ℂ) * ψ x.1 * ψ (-y.1)) = term ψ (number h g k) M := by
    rw [interleave]
    simp only [term, number, multiplicity, Nat.cast_sum, Finset.sum_mul, W]
  rw [rightGram, interleave]
  change (∑ x, ∑ y, ∑ e, ∑ e', A x y e e' * ψ x.1 * ψ (-y.1)) = _
  simp_rw [hpair]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun M hM => ?_)
  simp only [← Finset.mul_sum, hterm]
  exact horbit M (hm M hM).1 (hm M hM).2 _

end Gram

end FruitG1.HighRows
end
end

section
open scoped Classical Polynomial
open Polynomial Finset CGU
open FruitG1.Cusp FruitG1.RightBound FruitG1.RowLattice
open OddTwin OddTwin.Char3ReflectionEngine

noncomputable section
namespace FruitG1.HighRows

variable {F : Type} [Field F] [Fintype F]

theorem expansion (ψ : AddChar F ℂ) {L h : F[X]} (hl : L.Monic) (hh : h ≠ 0)
    (hc : IsCoprime L h) (g k : ℕ) :
    ∃ (N : Count F) (S : Finset (Mat F)), Expansion ψ L h g k N S := by
  let S := (finite_support hh L g k).toFinset
  have hm (M : Mat F) (he : M ∈ S) : valid h L M :=
    ((finite_support hh L g k).mem_toFinset.mp he).1
  have hcover (M : Mat F) (hv : valid h L M) (z z' : F) (hn : number h g k M z z' ≠ 0) :
      M ∈ S :=
    (finite_support hh L g k).mem_toFinset.mpr ⟨hv,z,z',hn⟩
  refine ⟨number h g k, S, hm, hcover, ?_, ?_, ?_, pieces hh g k⟩
  · exact gram_eq ψ hh g k S (fun _ => orbit_weight hh hl hc) hm hcover
  · exact fun M he => bottom hh g k (hm M he).1
  · exact fun M he => zero_est hh (hm M he).1

end FruitG1.HighRows
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.RatioBlocks
namespace BreachPort
section
/- SPDX-License-Identifier: Apache-2.0
   The divisor estimates below use the monic content and degree-box
   counting results from Selberg.Fibers and the Goldbach proof library.
   The vector bound uses division by a shortest solution. -/

open scoped BigOperators Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Selberg

noncomputable section
namespace FruitG1.RatioBlocks

variable {F : Type*} [Field F] [Fintype F] {P : F[X]}

/-- Polynomial representatives of the additive box. -/
def low (F : Type*) [Field F] [Fintype F] (h : ℕ) : Finset F[X] :=
  (univ : Finset (V F h)).image Subtype.val

lemma mem_low {h : ℕ} {f : F[X]} : f ∈ low F h ↔ f ∈ V F h := by
  constructor
  · intro hf
    obtain ⟨v, _, rfl⟩ := mem_image.mp hf
    exact v.property
  · exact fun hf => mem_image.mpr ⟨⟨f, hf⟩, mem_univ _, rfl⟩

lemma card_low (F : Type*) [Field F] [Fintype F] (h : ℕ) :
    (low F h).card = Fintype.card F ^ h := by
  rw [low, card_image_of_injective _ Subtype.val_injective, card_univ, card_V]

lemma low_degree {h : ℕ} {f : F[X]} (hf : f ≠ 0) :
    f ∈ low F h ↔ f.natDegree < h := by
  rw [mem_low, mem_degreeLT, degree_eq_natDegree hf, Nat.cast_lt]

lemma low_mono {h k : ℕ} (h₁ : h ≤ k) : low F h ⊆ low F k := by
  intro f hf
  rw [mem_low, mem_degreeLT] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr h₁)

lemma zero_low (F : Type*) [Field F] [Fintype F] (h : ℕ) : (0 : F[X]) ∈ low F h :=
  mem_low.mpr (V F h).zero_mem

lemma low_sub {h : ℕ} {a b : F[X]} (ha : a ∈ low F h) (hb : b ∈ low F h) :
    a - b ∈ low F h :=
  mem_low.mpr ((V F h).sub_mem (mem_low.mp ha) (mem_low.mp hb))

lemma low_dvd_zero (_hp : P.Monic) {f : F[X]} (hf : f ∈ low F P.natDegree)
    (hd : P ∣ f) : f = 0 := by
  by_contra hn
  exact (not_lt.mpr (natDegree_le_of_dvd hd hn)) ((low_degree hn).mp hf)

def units (P : F[X]) : Finset (V F P.natDegree) :=
  univ.filter fun x => IsCoprime x.val P

lemma units_card (P : F[X]) : (units P).card ≤ Fintype.card F ^ P.natDegree :=
  (card_le_univ _).trans_eq (card_V F _)

lemma card_linear_le (hp : P.Monic) (a b : F[X]) :
    ((units P).filter fun x => P ∣ x.val*a-b).card ≤
      Fintype.card F ^ (content P a).natDegree := by
  let S := (units P).filter fun x => P ∣ x.val*a-b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he | ⟨x₀,h₀⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain ⟨hD, _, u,v,hbez⟩ := content_spec hp a
  have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
  obtain ⟨hr, he, _⟩ := div_monic_of_mem_monicDivisors hp hD
  have hdeg := congrArg natDegree he
  rw [hd.natDegree_mul hr] at hdeg
  refine le_trans ?_ ((card_V_dvd_sub_le hr.ne_zero x₀.val P.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply (mul_dvd_mul_iff_left hd.ne_zero).mp
  rw [he]
  have hmul : P ∣ a * (x.val - x₀.val) := by
    have ht := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp h₀).2
    rwa [sub_sub_sub_cancel_right, ← sub_mul, mul_comm] at ht
  rw [hbez, add_mul, mul_assoc, mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hmul u)
    (dvd_mul_of_dvd_right (dvd_mul_right P (x.val - x₀.val)) v)

lemma card_low_dvd {D : F[X]} (hd : D ≠ 0) (h : ℕ) :
    ((low F h).filter fun a => D ∣ a).card ≤ Fintype.card F ^ (h-D.natDegree) := by
  have hsub : (low F h).filter (fun a => D ∣ a) ⊆
      ((univ : Finset (V F h)).filter (fun a => D ∣ a.val - 0)).image Subtype.val := by
    intro a ha
    obtain ⟨hm,hdv⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨⟨a,mem_low.mp hm⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hdv⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_V_dvd_sub_le hd 0 h))

theorem content_mass (hp : P.Monic) (h : ℕ) :
    (∑ a ∈ (low F h).erase 0, Fintype.card F ^ (content P a).natDegree) ≤
      (monicDivisors P).card * Fintype.card F ^ h := by
  let q := Fintype.card F
  let S := (low F h).erase 0
  calc
    _ ≤ ∑ a ∈ S, ∑ D ∈ monicDivisors P, if D ∣ a then q ^ D.natDegree else 0 := by
      refine sum_le_sum fun a _ => ?_
      obtain ⟨hc,hd,_⟩ := content_spec hp a
      refine le_trans ?_ (single_le_sum (f := fun D : F[X] => if D ∣ a then q ^ D.natDegree else 0)
        (fun _ _ => Nat.zero_le _) hc)
      rw [ite_eq_left hd]
    _ ≤ ∑ _D ∈ monicDivisors P, q ^ h := by
      rw [sum_comm]
      refine sum_le_sum fun D hD => ?_
      have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
      rw [← sum_filter, sum_const, smul_eq_mul]
      rcases (S.filter (fun a => D ∣ a)).eq_empty_or_nonempty with he | ⟨a,ha⟩
      · rw [he, card_empty, zero_mul]
        exact Nat.zero_le _
      obtain ⟨has, hdv⟩ := mem_filter.mp ha
      obtain ⟨han, hal⟩ := mem_erase.mp has
      have hdh := (natDegree_le_of_dvd hdv han).trans ((low_degree han).mp hal).le
      have hcard : (S.filter (fun a => D ∣ a)).card ≤ q ^ (h-D.natDegree) :=
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (card_low_dvd hd.ne_zero h)
      exact (Nat.mul_le_mul_right _ hcard).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hdh])
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Nonzero vectors in the kernel of the ratio congruence. -/
def vectors (P x : F[X]) (h k : ℕ) : Finset (F[X] × F[X]) :=
  (low F h ×ˢ low F k).filter fun z => z ≠ (0,0) ∧ P ∣ x*z.1-z.2

variable {h k : ℕ} {x : F[X]} {z w : F[X] × F[X]}

lemma mem_vectors :
    z ∈ vectors P x h k ↔ z.1 ∈ low F h ∧ z.2 ∈ low F k ∧
      z ≠ (0,0) ∧ P ∣ x*z.1-z.2 := by
  rw [vectors, mem_filter, mem_product, and_assoc]

lemma vector_ne (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k) : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  obtain ⟨ha,hb,hn,hd⟩ := mem_vectors.mp hz
  constructor
  · intro h0
    rw [h0, mul_zero, zero_sub, dvd_neg] at hd
    exact hn (Prod.ext h0 (low_dvd_zero hp (low_mono (by omega) hb) hd))
  · intro h0
    rw [h0, sub_zero] at hd
    exact hn (Prod.ext (low_dvd_zero hp (low_mono (by omega) ha)
      (hx.symm.dvd_of_dvd_mul_left hd)) h0)

lemma low_mul {a b : F[X]} (ha : a ∈ low F h) (hb : b ∈ low F k) :
    a*b ∈ low F (h+k) := by
  by_cases h0 : a*b = 0
  · rw [h0]
    exact zero_low _ _
  obtain ⟨han,hbn⟩ := not_or.mp (mt mul_eq_zero.mpr h0)
  rw [low_degree h0, natDegree_mul han hbn]
  exact Nat.add_lt_add ((low_degree han).mp ha) ((low_degree hbn).mp hb)

lemma determinant (hp : P.Monic) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k) (hw : w ∈ vectors P x h k) :
    z.1 * w.2 = w.1 * z.2 := by
  obtain ⟨ha,hb,_,hd⟩ := mem_vectors.mp hz
  obtain ⟨hc,he,_,hf⟩ := mem_vectors.mp hw
  refine sub_eq_zero.mp (low_dvd_zero hp
    (low_mono hk (low_sub (low_mul ha he) (low_mul hc hb))) ?_)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hf
  exact ⟨w.1*u-z.1*v, by linear_combination w.1 * hu - z.1 * hv⟩

/-- A vector with minimal first degree generates every vector in the box. -/
theorem shortest_divides (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k)
    (hmin : ∀ w ∈ vectors P x h k, z.1.natDegree ≤ w.1.natDegree)
    (hw : w ∈ vectors P x h k) :
    w.1 = z.1 * (w.1 / z.1) ∧ w.2 = z.2 * (w.1 / z.1) := by
  obtain ⟨ha,hb⟩ := vector_ne hp hx hk hz
  have hdet := determinant hp hk hz hw
  let t := w.1 / z.1
  let a := w.1 - z.1*t
  let b := w.2 - z.2*t
  have hcross : a*z.2 = z.1*b := by
    unfold a b
    linear_combination -hdet
  have haz : a = 0 := by
    by_contra han
    have hal : a.natDegree < z.1.natDegree := by
      have hmod : a = w.1 % z.1 := by
        exact sub_eq_iff_eq_add'.mpr (EuclideanDomain.div_add_mod w.1 z.1).symm
      have hlt : a.degree < z.1.degree := hmod.symm ▸ degree_mod_lt w.1 ha
      rwa [degree_eq_natDegree han, degree_eq_natDegree ha, Nat.cast_lt] at hlt
    have hbn : b ≠ 0 := fun he => mul_ne_zero han hb (by rw [hcross,he,mul_zero])
    have hbl : b.natDegree < z.2.natDegree := by
      have hdeg := congrArg natDegree hcross
      rw [natDegree_mul han hb, natDegree_mul ha hbn] at hdeg
      omega
    obtain ⟨h₁,h₂,_,u,hu⟩ := mem_vectors.mp hz
    obtain ⟨_,_,_,v,hv⟩ := mem_vectors.mp hw
    have hr : (a,b) ∈ vectors P x h k := by
      refine mem_vectors.mpr ⟨(low_degree han).mpr (hal.trans ((low_degree ha).mp h₁)),
        (low_degree hbn).mpr (hbl.trans ((low_degree hb).mp h₂)),
        fun he => han (congrArg Prod.fst he), v-t*u, ?_⟩
      change x*a-b = _
      unfold a b
      linear_combination hv - t * hu
    exact (not_lt.mpr (hmin _ hr)) hal
  have hbz : b = 0 := (mul_eq_zero.mp (hcross.symm.trans (by rw [haz, zero_mul]))).resolve_left ha
  exact ⟨sub_eq_zero.mp haz, sub_eq_zero.mp hbz⟩

theorem vector_scale (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hne : (vectors P x h k).Nonempty) :
    ∃ i ∈ range (min h k), ∃ a ∈ (low F (h-i)).erase 0, ∃ b ∈ low F (k-i),
      P ∣ x*a-b ∧ (vectors P x h k).card ≤ Fintype.card F ^ (i+1) := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image (vectors P x h k) (fun z => z.1.natDegree) hne
  obtain ⟨ha,hb⟩ := vector_ne hp hx hk hz
  obtain ⟨h₁,h₂,_,hd⟩ := mem_vectors.mp hz
  have ha' := (low_degree ha).mp h₁
  have hb' := (low_degree hb).mp h₂
  let i := min (h-z.1.natDegree) (k-z.2.natDegree) - 1
  have hi : i+1 = min (h-z.1.natDegree) (k-z.2.natDegree) := by unfold i; omega
  refine ⟨i, mem_range.mpr (by omega), z.1, mem_erase.mpr ⟨ha,(low_degree ha).mpr (by omega)⟩,
    z.2, (low_degree hb).mpr (by omega), hd, ?_⟩
  rw [← card_low]
  have hgen := fun w (hw : w ∈ vectors P x h k) => shortest_divides hp hx hk hz hmin hw
  refine card_le_card_of_injOn (fun w => w.1 / z.1) ?_ ?_
  · intro w hw
    obtain ⟨hc,hd'⟩ := vector_ne hp hx hk hw
    obtain ⟨hw₁,hw₂,_⟩ := mem_vectors.mp hw
    have h₃ := (low_degree hc).mp hw₁
    have h₄ := (low_degree hd').mp hw₂
    obtain ⟨he₁,he₂⟩ := hgen w hw
    have ht : w.1 / z.1 ≠ 0 := fun he => hc (he₁.trans (by rw [he,mul_zero]))
    rw [he₁,natDegree_mul ha ht] at h₃
    rw [he₂,natDegree_mul hb ht] at h₄
    change w.1 / z.1 ∈ low F (i + 1)
    rw [low_degree ht]
    omega
  · intro w hw v hv he
    obtain ⟨hw₁,hw₂⟩ := hgen w hw
    obtain ⟨hv₁,hv₂⟩ := hgen v hv
    exact Prod.ext (hw₁.trans ((congrArg (z.1 * ·) he).trans hv₁.symm))
      (hw₂.trans ((congrArg (z.2 * ·) he).trans hv₂.symm))

private lemma scale_cover (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree) :
    (vectors P x h k).card ^ 2 ≤
    ∑ i ∈ range (min h k), ∑ a ∈ (low F (h-i)).erase 0, ∑ b ∈ low F (k-i),
      if P ∣ x*a-b then Fintype.card F ^ (2*(i+1)) else 0 := by
  rcases (vectors P x h k).eq_empty_or_nonempty with he | hne
  · rw [he,card_empty]
    simp
  obtain ⟨i,hi,a,ha,b,hb,hd,hcard⟩ := vector_scale hp hx hk hne
  refine le_trans ?_ (single_le_sum (f := fun j =>
    ∑ u ∈ (low F (h-j)).erase 0, ∑ v ∈ low F (k-j),
      if P ∣ x*u-v then Fintype.card F ^ (2*(j+1)) else 0) (fun _ _ => Nat.zero_le _) hi)
  refine le_trans ?_ (single_le_sum (f := fun u =>
    ∑ v ∈ low F (k-i), if P ∣ x*u-v then Fintype.card F ^ (2*(i+1)) else 0)
    (fun _ _ => Nat.zero_le _) ha)
  refine le_trans ?_ (single_le_sum (f := fun v =>
    if P ∣ x*a-v then Fintype.card F ^ (2*(i+1)) else 0) (fun _ _ => Nat.zero_le _) hb)
  rw [ite_eq_left hd, mul_comm 2, pow_mul]
  exact Nat.pow_le_pow_left hcard 2

/-- Nonzero kernel energy, with the field-size loss and divisor factor explicit. -/
theorem energy_le (hp : P.Monic) (hk : h+k ≤ P.natDegree) :
    ∑ x ∈ units P, (vectors P x.val h k).card ^ 2 ≤
      min h k * (monicDivisors P).card * Fintype.card F ^ (h+k+2) := by
  let q := Fintype.card F
  let τ := (monicDivisors P).card
  refine (sum_le_sum (s := units P) (fun x hx =>
    scale_cover (x := x.val) hp (mem_filter.mp hx).2 hk)).trans ?_
  rw [sum_comm, mul_assoc (min h k)]
  suffices hb : ∀ i ∈ range (min h k),
      (∑ a ∈ (low F (h-i)).erase 0, ∑ b ∈ low F (k-i), ∑ x ∈ units P,
        if P ∣ x.val*a-b then q ^ (2*(i+1)) else 0) ≤ τ * q ^ (h+k+2) by
    refine le_trans (b := ∑ _i ∈ range (min h k), τ * q ^ (h+k+2)) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) (hb i hi)
    · rw [sum_const,card_range,smul_eq_mul]
  intro i hi
  have hil := mem_range.mp hi
  calc
    _ ≤ ∑ a ∈ (low F (h-i)).erase 0, ∑ _b ∈ low F (k-i),
          q ^ (content P a).natDegree * q ^ (2*(i+1)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_linear_le hp a b)
    _ = q ^ (k-i) * ((∑ a ∈ (low F (h-i)).erase 0, q ^ (content P a).natDegree) *
          q ^ (2*(i+1))) := by
      simp only [sum_const, smul_eq_mul, card_low, ← Finset.mul_sum, ← Finset.sum_mul, q]
    _ ≤ q ^ (k-i) * (τ * q ^ (h-i) * q ^ (2*(i+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (content_mass hp _))
    _ = τ * q ^ (h+k+2) := by
      rw [mul_assoc τ, mul_left_comm, ← pow_add, ← pow_add,
        show k-i + (h-i + 2*(i+1)) = h+k+2 by omega]

end FruitG1.RatioBlocks
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.SharpWeight
namespace BreachPort
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin FruitG1.Dispersion FruitG1.Collapse

noncomputable section
namespace FruitG1.SharpWeight

variable {F : Type} [Field F] [Fintype F]

abbrev Point (F : Type) [Field F] (z s r : ℕ) :=
  (V F (2*z+s) × V F (2*z+s)) × (V F r × V F r)

def Hit (π D S N a a' b₁ b₂ E A t t' : F[X]) (l : ℕ) : Prop :=
  ∃ U V' : V F (l+1),
    π * D * S ∣ b₁ - a * E + t * N - U.val ∧
    π * D * S ∣ a' * A - b₂ + t' * N - V'.val

def points (z d r s : ℕ) (P R D S a a' b₁ b₂ : F[X]) :
    Finset (Point F z s r) :=
  univ.filter fun x =>
    let N := P * R * S
    N ∣ x.1.1.val * x.1.2.val - 1 ∧
    Hit P D S N a a' b₁ b₂ x.1.1.val x.1.2.val x.2.1.val x.2.2.val (d+r+s) ∧
    Hit R D S N a a' b₁ b₂ x.1.1.val x.1.2.val x.2.1.val x.2.2.val (d+r+s)

def CountBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {n z d r s m B : ℕ} {e : ℝ},
    Budget F n e B → z ≤ n → d ≤ z → r < z → s < z → m ≤ n →
    ∀ (h : F[X]) {D S : F[X]}, D.Monic → D.natDegree = r → S ≠ 0 → S.natDegree = s →
    ∀ (b₁ b₂ : F[X] → F[X]),
    (∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n) →
    (∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) →
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
    (Fintype.card F : ℝ)^(((2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) : ℕ) : ℝ) + 12*e + 8)

open FruitG1.Cusp

def weightPlus (ψ : AddChar F ℂ) (P R D : F[X]) (H b f : ℕ) (y : Fin f → F) : ℂ :=
  ∑ a ∈ frequencies F (b-D.natDegree),
    ∑ t : V F H, ∑ t' : V F H,
      if D ∣ delta P R t.val t'.val then
        signs ψ t t' * evalHead ψ (a.val * (delta P R t.val t'.val / D)) y
      else 0

def ParsevalBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {n z H b f r B : ℕ} {e : ℝ},
    Budget F n e B → z ≤ n → 0 < H → H < z → b ≤ n → r < b →
    f + 2*r + 1 = z + H + b → 2*b ≤ z+H+(b-2*(z-H)) →
    ∀ {ψ : AddChar F ℂ}, ψ ≠ 1 → ∀ {h : F[X]} {p : M F z × M F z}, p ∈ modPairs z h →
    (∑ D : M F r, ∑ y, ‖weight ψ p.1.val p.2.val D.val H b f y‖ ^ 2) ≤
      (Fintype.card F : ℝ)^(((f+2*H+b-r : ℕ) : ℝ) + 12*e + 8) ∧
    (2*z < f →
      (∑ D : M F r, (Fintype.card F : ℝ)^(f-2*z) *
        ∑ y, ‖weight ψ p.1.val p.2.val D.val H b f y -
             weightPlus ψ p.1.val p.2.val D.val H b f y‖ ^ 2) ≤
        (Fintype.card F : ℝ)^(((f+2*H+b-r+(b-2*(z-H)) : ℕ) : ℝ) + 12*e + 8))

end FruitG1.SharpWeight
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp

noncomputable section
namespace FruitG1.SharpWeight

variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

lemma sum_head (hψ : ψ ≠ 1) {A : F[X]} (ha : A ∈ V F f) :
    ∑ y : Fin f → F, evalHead ψ A y =
      if A = 0 then (Fintype.card F : ℂ)^f else 0 := by
  by_cases h : A = 0
  · simp [h,evalHead,AddChar.map_zero_eq_one]
  rw [ite_eq_right h]
  have hh := mem_degreeLT.mp ha
  rw [← natDegree_lt_iff_degree_lt h] at hh
  let i : Fin f := ⟨A.natDegree,hh⟩
  have hu : A.coeff i.val ≠ 0 := leadingCoeff_ne_zero.mpr h
  obtain ⟨c,hc⟩ := AddChar.ne_one_iff.mp hψ
  let t := fun j : Fin f => if i = j then c / A.coeff i.val else 0
  have ht : evalHead ψ A t ≠ 1 := by
    have he : ∑ j : Fin f, A.coeff j.val * t j = c := by
      rw [sum_eq_single i]
      · simp [t, mul_div_cancel₀ _ hu]
      · intro j _ hj
        simp [t,Ne.symm hj]
      · exact fun hi => (hi (mem_univ _)).elim
    rwa [evalHead,he]
  have hsum : (∑ y : Fin f → F, evalHead ψ A y) =
      evalHead ψ A t * ∑ y : Fin f → F, evalHead ψ A y := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft t) (evalHead ψ A)]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    change evalHead ψ A (t+y) = _
    simp only [evalHead,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (evalHead ψ A t-1) *
      (∑ y : Fin f → F, evalHead ψ A y) = 0 by linear_combination -hsum)).resolve_left
    (sub_ne_zero.mpr ht)

lemma head_mul (ψ : AddChar F ℂ) (A B : F[X]) (y : Fin f → F) :
    evalHead ψ A y * conj (evalHead ψ B y) = evalHead ψ (A-B) y := by
  unfold evalHead
  rw [conj_addChar_eq_neg,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  simp only [coeff_sub,sub_mul,sum_sub_distrib]

theorem packet_energy {ι : Type} (hψ : ψ ≠ 1) (I : Finset ι) (g : ι → F[X])
    (c : ι → ℂ) (hg : ∀ i ∈ I, g i ∈ V F f) (hc : ∀ i ∈ I, ‖c i‖ = 1)
    (hb : ∀ i ∈ I, (I.filter fun j => g j = g i).card ≤ B) :
    (∑ y : Fin f → F, ‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2) ≤
      I.card * (B * (Fintype.card F : ℝ)^f) := by
  have he (y : Fin f → F) :
      ((‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2 : ℝ) : ℂ) =
        ∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) * evalHead ψ (g i-g j) y := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul,mul_mul_mul_comm,head_mul]
  let T := ∑ y : Fin f → F, ‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2
  have hp : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hs : (T:ℂ) = ∑ i ∈ I, ∑ j ∈ I.filter (fun j => g j = g i),
      c i * conj (c j) * (Fintype.card F : ℂ)^f := by
    unfold T
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum,sum_head hψ ((V F f).sub_mem (hg i hi) (hg j hj))]
    by_cases h : g i = g j
    · rw [ite_eq_left (sub_eq_zero.mpr h),ite_eq_left h.symm]
    · rw [ite_eq_right (sub_ne_zero.mpr h),ite_eq_right (Ne.symm h),mul_zero]
  calc
    T = ‖(T:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    _ ≤ ∑ _i ∈ I, (B * (Fintype.card F : ℝ)^f) := by
      rw [hs]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      apply (norm_sum_le _ _).trans
      calc
        _ = ∑ _j ∈ I.filter (fun j => g j = g i), (Fintype.card F:ℝ)^f := by
          refine sum_congr rfl fun j hj => ?_
          rw [norm_mul,norm_mul,Complex.norm_conj,hc i hi,hc j (mem_filter.mp hj).1,
            one_mul,one_mul,norm_pow,Complex.norm_natCast]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i hi)) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

abbrev Marks (F : Type) [Field F] (H : ℕ) := V F H × V F H

def packet (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H)) :
    Finset (V F m × Marks F H) :=
  frequencies F m ×ˢ T.filter fun x => D ∣ det P R x

def signal (P R D : F[X]) (x : V F m × Marks F H) : F[X] :=
  x.1.val * (det P R x.2 / D)

def band (ψ : AddChar F ℂ) (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H))
    (y : Fin f → F) : ℂ :=
  ∑ x ∈ packet P R D m T, signs ψ x.2.1 x.2.2 * evalHead ψ (signal P R D x) y

omit [Fintype F] in
lemma mark_ne (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {x : Marks F H} (hx : x ≠ 0) : det P.val R.val x ≠ 0 := by
  intro h
  apply hx
  apply det_injective hc hz
  simpa [det,delta] using h

lemma signal_mem (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hf : f+r+1 = z+H+m) {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × Marks F H} (hx : x ∈ packet P.val R.val D.val m T) :
    signal P.val R.val D.val x ≠ 0 ∧ signal P.val R.val D.val x ∈ V F f := by
  obtain ⟨ha,htx⟩ := mem_product.mp hx
  obtain ⟨hm,hd⟩ := mem_filter.mp htx
  have hd₀ := mark_ne hc hz (ht _ hm)
  have hb := (mem_filter.mp ha).2
  have hn := div_ne hd₀ hd D.property.1
  have hn' := mul_ne_zero hb hn
  refine ⟨hn',?_⟩
  have hl := div_lt hd₀ hd D.property.1 (det_degree x.2 hd₀)
  have ha' := mem_degreeLT.mp x.1.property
  rw [← natDegree_lt_iff_degree_lt hb] at ha'
  rw [D.property.2] at hl
  rw [signal,mem_degreeLT,← natDegree_lt_iff_degree_lt hn',natDegree_mul hb hn]
  omega

lemma collisions (budget : lossAt F (20*n) B)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hf : f+r+1 = z+H+m) (hfn : f ≤ 20*n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × Marks F H} (hx : x ∈ packet P.val R.val D.val m T) :
    ((packet P.val R.val D.val m T).filter
      (fun y => signal P.val R.val D.val y = signal P.val R.val D.val x)).card ≤
        B * Fintype.card F := by
  let g := signal P.val R.val D.val x
  obtain ⟨hgn,hgm⟩ := signal_mem hc hz hf ht hx
  have hdeg : g.natDegree ≤ 20*n :=
    ((natDegree_lt_iff_degree_lt hgn).mpr (mem_degreeLT.mp hgm)).le.trans hfn
  have hdiv := budget g hgn hdeg
  let code := fun y : V F m × Marks F H => (normalize y.1.val,y.1.val.leadingCoeff)
  calc
    _ ≤ (monicDivisors g ×ˢ (univ : Finset F)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have ha := (mem_filter.mp (mem_product.mp hy).1).2
        exact mem_product.mpr ⟨(mem_monicDivisors_iff hgn).mpr
          ⟨monic_normalize ha,(normalize_associated _).dvd.trans ⟨_,he.symm⟩⟩,mem_univ _⟩
      · intro y hy w hw he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        have ha : y.1.val = w.1.val := by
          calc
            _ = C y.1.val.leadingCoeff * normalize y.1.val := (leadingCoeff_mul_normalize _).symm
            _ = _ := by rw [h₁,h₂,leadingCoeff_mul_normalize]
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        have hn := (mem_filter.mp (mem_product.mp hy).1).2
        have hdy := (mem_filter.mp (mem_product.mp hy).2).2
        have hdw := (mem_filter.mp (mem_product.mp hw).2).2
        have hsig := hy'.trans hw'.symm
        unfold signal at hsig
        rw [← ha] at hsig
        have hd := congrArg (D.val * ·) (mul_left_cancel₀ hn hsig)
        rw [EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdy,
          EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdw] at hd
        exact Prod.ext (Subtype.ext ha) (det_injective hc hz hd)
    _ ≤ _ := by rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ hdiv

lemma packet_mass (budget : lossAt F (20*n) B)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0) (m r : ℕ) :
    (∑ D : M F r, (packet P.val R.val D.val m T).card) ≤
      Fintype.card F ^ m * (T.card * B) := by
  have hf (x : Marks F H) (hx : x ∈ T) :
      ((univ : Finset (M F r)).filter fun D => D.val ∣ det P.val R.val x).card ≤ B := by
    have hx₀ := mark_ne hc hz (ht _ hx)
    apply le_trans _ (budget _ hx₀ ((det_degree x hx₀).le.trans (by omega)))
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro D hD
    exact (mem_monicDivisors_iff hx₀).mpr ⟨D.property.1,(mem_filter.mp hD).2⟩
  simp only [packet,card_product,← mul_sum]
  refine Nat.mul_le_mul ((card_le_univ _).trans_eq (card_V F _)) ?_
  calc
    _ = ∑ x ∈ T, ((univ : Finset (M F r)).filter fun D => D.val ∣ det P.val R.val x).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ T, B := sum_le_sum hf
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem band_mass (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n)
    (hf : f+r+1 = z+H+m) (hfn : f ≤ 20*n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0) :
    (∑ D : M F r, ∑ y : Fin f → F, ‖band ψ P.val R.val D.val m T y‖^2) ≤
      (T.card:ℝ) * (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+m+1) := by
  have hk : (∑ D : M F r, ((packet P.val R.val D.val m T).card:ℝ)) ≤
      (Fintype.card F:ℝ)^m * (T.card * (B:ℝ)) := by
    exact_mod_cast packet_mass budget hc hz hn ht m r
  calc
    _ ≤ ∑ D : M F r, ((packet P.val R.val D.val m T).card:ℝ) *
        (((B * Fintype.card F : ℕ):ℝ) * (Fintype.card F:ℝ)^f) := by
      refine sum_le_sum fun D _ => packet_energy hψ _ (signal P.val R.val D.val)
        (fun x => signs ψ x.2.1 x.2.2) (fun _ hx => (signal_mem hc hz hf ht hx).2)
        (fun x _ => norm_signs ψ _ _) (fun _ hx => collisions budget hc hz hf hfn ht hx)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq
      rw [pow_succ _ (f+m),pow_add _ f,Nat.cast_mul]
      ring

def core (F : Type) [Field F] [Fintype F] (H : ℕ) : Finset (Marks F H) :=
  frequencies F H ×ˢ frequencies F H

def border (F : Type) [Field F] [Fintype F] (H : ℕ) : Finset (Marks F H) :=
  (univ \ core F H).erase 0

lemma core_ne {x : Marks F H} (hx : x ∈ core F H) : x ≠ 0 := by
  intro he
  exact (mem_filter.mp (mem_product.mp hx).1).2 (by subst x; rfl)

lemma core_card (F : Type) [Field F] [Fintype F] (H : ℕ) :
    (core F H).card ≤ Fintype.card F^(2*H) := by
  apply (card_le_univ _).trans
  change Fintype.card (V F H × V F H) ≤ _
  rw [Fintype.card_prod,card_V,two_mul,pow_add]

lemma border_card (F : Type) [Field F] [Fintype F] (H : ℕ) :
    (border F H).card ≤ 2 * Fintype.card F ^ H := by
  let V₀ := (univ : Finset (V F H))
  have hs : border F H ⊆ (V₀ ×ˢ {0}) ∪ ({0} ×ˢ V₀) := by
    rintro ⟨x,y⟩ hxy
    have hn := (mem_sdiff.mp (mem_erase.mp hxy).2).2
    by_cases hx : x.val = 0
    · have he : x = 0 := Subtype.ext hx
      exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr he,mem_univ _⟩)
    by_cases hy : y.val = 0
    · have he : y = 0 := Subtype.ext hy
      exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr he⟩)
    exact (hn (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_filter.mpr ⟨mem_univ _,hy⟩⟩)).elim
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (by simp [V₀,card_V,two_mul])

lemma band_expand (ψ : AddChar F ℂ) (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H))
    (y : Fin f → F) :
    band ψ P R D m T y =
      ∑ a ∈ frequencies F m, ∑ x ∈ T,
        if D ∣ det P R x then signs ψ x.1 x.2 * evalHead ψ (a.val*(det P R x/D)) y else 0 := by
  simp only [band,packet,sum_product,sum_filter,signal]

lemma weight_eq (ψ : AddChar F ℂ) (P R D : F[X]) (H b : ℕ) (y : Fin f → F) :
    weight ψ P R D H b f y = band ψ P R D (b-D.natDegree) (core F H) y := by
  simp only [band_expand,weight,core,sum_product,det]
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma diff_eq (ψ : AddChar F ℂ) (P R D : F[X]) (H b : ℕ) (y : Fin f → F) :
    weightPlus ψ P R D H b f y - weight ψ P R D H b f y =
      band ψ P R D (b-D.natDegree) (border F H) y +
        ((frequencies F (b-D.natDegree)).card : ℂ) := by
  let W := fun (a : V F (b-D.natDegree)) (x : Marks F H) =>
    if D ∣ det P R x then signs ψ x.1 x.2 * evalHead ψ (a.val*(det P R x/D)) y else 0
  have hz : (0 : Marks F H) ∈ univ \ core F H :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => core_ne h rfl⟩
  have hs (a : V F (b-D.natDegree)) :
      (∑ x, W a x) - (∑ x ∈ core F H, W a x) = (∑ x ∈ border F H, W a x) + 1 := by
    have hw : W a 0 = 1 := by
      simp [W,det,delta,signs,evalHead,AddChar.map_zero_eq_one]
    have hb : (∑ x ∈ border F H, W a x) + W a 0 = ∑ x ∈ univ \ core F H, W a x :=
      sum_erase_add _ _ hz
    rw [hw] at hb
    rw [hb,sub_eq_iff_eq_add]
    exact (sum_sdiff (subset_univ (core F H))).symm
  have hp : weightPlus ψ P R D H b f y = ∑ a ∈ frequencies F (b-D.natDegree), ∑ x, W a x := by
    simp only [weightPlus,W,Fintype.sum_prod_type,det]
    refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hp,weight_eq,band_expand,band_expand,← sum_sub_distrib]
  change (∑ a ∈ frequencies F (b-D.natDegree), ((∑ x, W a x) - ∑ x ∈ core F H, W a x)) =
    (∑ a ∈ frequencies F (b-D.natDegree), ∑ x ∈ border F H, W a x) + _
  simp_rw [hs]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

lemma one_weight (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) :
    (∑ D : M F r, ∑ y, ‖weight ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
    (by omega) (by omega) (T := core F H) (fun _ hx => core_ne hx)
  have ht : ((core F H).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*H) := by
    exact_mod_cast core_card F H
  calc
    _ = ∑ D : M F r, ∑ y : Fin f → F, ‖band ψ P.val R.val D.val (b-r) (core F H) y‖^2 := by
      refine sum_congr rfl fun D _ => sum_congr rfl fun y _ => ?_
      rw [weight_eq,D.property.2]
    _ ≤ _ := by
      apply h.trans
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
        (by positivity)).trans_eq
      rw [show f+2*H+b-r+1 = 2*H+(f+(b-r)+1) by omega,pow_add _ (2*H)]
      ring

lemma zero_pair (F : Type) [Field F] [Fintype F] (r f m : ℕ) :
    (∑ _D : M F r, ∑ _y : Fin f → F, ‖((frequencies F m).card : ℂ)‖^2) ≤
      (Fintype.card F : ℝ)^(r+f+2*m) := by
  have h : ((frequencies F m).card : ℝ) ≤ (Fintype.card F : ℝ)^m := by
    exact_mod_cast ((card_le_univ (frequencies F m)).trans_eq (card_V F _))
  simp only [sum_const,card_univ,card_M,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Complex.norm_natCast,Nat.cast_pow]
  rw [pow_add,pow_add,mul_comm 2 m,pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by positivity)) (by positivity)

lemma diff_mass (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hbh : 2*b ≤ z+H+(b-2*(z-H))) (hbig : 2*z < f) :
    (∑ D : M F r, (Fintype.card F : ℝ)^(f-2*z) *
      ∑ y, ‖weight ψ P.val R.val D.val H b f y -
             weightPlus ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      (4*(B:ℝ)^2+2) * (Fintype.card F:ℝ)^(f+2*H+b-r+(b-2*(z-H))+1) := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let J := f+2*H+b-r+(b-2*(z-H))+1
  let w := fun (D : M F r) (y : Fin f → F) =>
    band ψ P.val R.val D.val (b-r) (border F H) y
  let c : ℂ := (frequencies F (b-r)).card
  have hpart (D : M F r) (y : Fin f → F) :
      ‖weight ψ P.val R.val D.val H b f y - weightPlus ψ P.val R.val D.val H b f y‖^2 ≤
        2*(‖w D y‖^2 + ‖c‖^2) := by
    rw [norm_sub_rev,diff_eq,D.property.2]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
  have hborder : ((border F H).card:ℝ) ≤ 2*q^H := by
    unfold q
    exact_mod_cast border_card F H
  have hm : q^(f-2*z)*(∑ D, ∑ y, ‖w D y‖^2) ≤ 2*(B:ℝ)^2*q^J := by
    have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
      (by omega) (by omega) (T := border F H) (fun _ hx => (mem_erase.mp hx).1)
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hq₀ _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hborder (by positivity)) (by positivity))
      (pow_nonneg hq₀ _)).trans
    calc
      _ = 2*(B:ℝ)^2*q^((f-2*z)+H+(f+(b-r)+1)) := by
        change q^(f-2*z)*(2*q^H*(B:ℝ)^2*q^(f+(b-r)+1)) = _
        rw [pow_add q (f-2*z+H),pow_add q (f-2*z)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq
        (by unfold J; omega)) (by positivity)
  have hz₀ : q^(f-2*z)*(∑ _D : M F r, ∑ _y : Fin f → F, ‖c‖^2) ≤ q^J := by
    apply (mul_le_mul_of_nonneg_left (zero_pair F r f (b-r)) (pow_nonneg hq₀ _)).trans
    change q^(f-2*z)*q^(r+f+2*(b-r)) ≤ q^J
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (by unfold J; omega)
  calc
    _ ≤ ∑ D : M F r, q^(f-2*z) * ∑ y : Fin f → F, 2*(‖w D y‖^2 + ‖c‖^2) :=
      sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        hpart D y) (pow_nonneg hq₀ _)
    _ = 2*(q^(f-2*z)*(∑ D, ∑ y, ‖w D y‖^2) +
        q^(f-2*z)*(∑ _D : M F r, ∑ _y : Fin f → F, ‖c‖^2)) := by
      simp only [← mul_sum,sum_add_distrib]
      ring
    _ ≤ 2*(2*(B:ℝ)^2*q^J + q^J) := mul_le_mul_of_nonneg_left (add_le_add hm hz₀) (by norm_num)
    _ = _ := by change _ = (4*(B:ℝ)^2+2)*q^J; ring

lemma absorb {e : ℝ} (bud : Budget F n e B) (J : ℕ) :
    (4*(B:ℝ)^2+2) * (Fintype.card F:ℝ)^(J+1) ≤
      (Fintype.card F:ℝ)^((J:ℝ)+12*e+8) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  have hq₁ : 2 ≤ q := by
    have hh : 2 ≤ Fintype.card F := Fintype.one_lt_card
    unfold q
    exact_mod_cast hh
  have hh : 4*(B:ℝ)^2+2 ≤ q^(3:ℕ)*(q^e)^2 := by
    have ht : (B:ℝ)^2 ≤ (q^e)^2 := pow_le_pow_left₀ (by positivity) bud.bound 2
    have hk : 1 ≤ (q^e)^2 := one_le_pow₀ (le_trans (by norm_num : (1:ℝ) ≤ 3) bud.constant)
    have hl : 8 ≤ q^(3:ℕ) := (by norm_num : (8:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by positivity) hq₁ 3)
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (q^e))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ q^(J+1))).trans
  change q^(3:ℕ)*(q^e)^2*q^(J+1) ≤ q^((J:ℝ)+12*e+8)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast q (J+1),
    ← Real.rpow_natCast q 3,← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith [bud.unit]

theorem parseval (F : Type) [Field F] [Fintype F] : ParsevalBound F := by
  intro n z H b f r B e bud hz _hH hHz hb hr hf hbh ψ hψ h p hp
  have hc := coprime_modPairs hp
  constructor
  · apply (one_weight bud.loss hψ hc hHz.le hz hb hr.le hf).trans
    apply le_trans _ (absorb bud (f+2*H+b-r))
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (B:ℝ)]) (by positivity)
  · intro hbig
    exact (diff_mass bud.loss hψ hc hHz.le hz hb hr.le hf hbh hbig).trans
      (absorb bud (f+2*H+b-r+(b-2*(z-H))))

end FruitG1.SharpWeight
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks

noncomputable section
namespace FruitG1.SharpWeight

variable {F : Type} [Field F] [Fintype F] {z l n B m s r d : ℕ}
variable {T a a' b₁ b₂ : F[X]}

abbrev Pair (F : Type) [Field F] (l : ℕ) := V F (l+1) × V F (l+1)

def obstruction (a a' b₁ b₂ : F[X]) (x : Pair F l) : F[X] :=
  (b₁-x.1.val)*(b₂+x.2.val)-a*a'

def rows (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  univ.filter fun x =>
    T ∣ E*a-(b₁-x.2.1.val) ∧
    T ∣ x.2.2.val-(a'*polyModInv T E-b₂) ∧
    x.1.val ∣ obstruction a a' b₁ b₂ x.2

def vanishing (l : ℕ) (a a' b₁ b₂ : F[X]) : Finset (Pair F l) :=
  univ.filter fun x => obstruction a a' b₁ b₂ x = 0

def special (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  (univ ×ˢ vanishing l a a' b₁ b₂).filter fun x => T ∣ E*a-(b₁-x.2.1.val)

omit [Fintype F] in
lemma degree_box (x : V F (l+1)) : x.val.natDegree ≤ l := by
  by_cases hx : x.val = 0
  · simp [hx]
  have ht := mem_degreeLT.mp x.property
  rw [← natDegree_lt_iff_degree_lt hx] at ht
  exact Nat.le_of_lt_succ ht

omit [Fintype F] in
lemma obstruction_degree (hl : l ≤ 3*n) (ha : a.natDegree ≤ n) (ha' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) (x : Pair F l) :
    (obstruction a a' b₁ b₂ x).natDegree ≤ 20*n := by
  have hu := (natDegree_sub_le b₁ x.1.val).trans
    (max_le_max h₁ (degree_box x.1))
  have hv := (natDegree_add_le b₂ x.2.val).trans
    (max_le_max h₂ (degree_box x.2))
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans ((Nat.add_le_add hu hv).trans (by omega)))
    (natDegree_mul_le.trans (by omega)))

theorem vanishing_bound (budget : lossAt F (20*n) B)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hdeg : (a*a').natDegree ≤ 20*n)
    (l : ℕ) (b₁ b₂ : F[X]) :
    (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F := by
  have hn := mul_ne_zero ha ha'
  let S := vanishing l a a' b₁ b₂
  have he (x : Pair F l) (hx : x ∈ S) :
      (b₁-x.1.val)*(b₂+x.2.val) = a*a' :=
    sub_eq_zero.mp (mem_filter.mp hx).2
  have hne (x : Pair F l) (hx : x ∈ S) : b₁-x.1.val ≠ 0 := by
    intro h
    exact hn (by rw [← he x hx,h,zero_mul])
  let code := fun x : Pair F l => (normalize (b₁-x.1.val), (b₁-x.1.val).leadingCoeff)
  calc
    _ ≤ ((monicDivisors (a*a')) ×ˢ (univ : Finset F)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro x hx
        exact mem_product.mpr ⟨(mem_monicDivisors_iff hn).mpr
          ⟨monic_normalize (hne x hx), (normalize_associated _).dvd.trans
            ⟨_,(he x hx).symm⟩⟩,mem_univ _⟩
      · intro x hx y hy hxy
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
        have hu : b₁-x.1.val = b₁-y.1.val := by
          calc
            _ = C (b₁-x.1.val).leadingCoeff * normalize (b₁-x.1.val) :=
              (leadingCoeff_mul_normalize _).symm
            _ = _ := by rw [h₁,h₂,leadingCoeff_mul_normalize]
        have hv := he y hy
        rw [← hu,← he x hx] at hv
        exact Prod.ext (Subtype.ext (sub_right_inj.mp hu))
          (Subtype.ext (add_left_cancel (mul_left_cancel₀ (hne x hx) hv.symm)))
    _ ≤ _ := by
      rw [card_product,card_univ]
      exact Nat.mul_le_mul_right _ (budget _ hn hdeg)

theorem special_bound (hc : (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F)
    (z : ℕ) (T E : F[X]) :
    (special z l T a a' b₁ b₂ E).card ≤
      Fintype.card F ^ z * (B * Fintype.card F) := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_univ,card_M]
  exact Nat.mul_le_mul_left _ hc

theorem special_sum (ht : T.Monic)
    (hc : (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F) (z : ℕ) :
    (∑ e ∈ units T, (special z l T a a' b₁ b₂ e.val).card) ≤
      Fintype.card F ^ z * (B * Fintype.card F) *
        Fintype.card F ^ (content T a).natDegree := by
  let S := (univ : Finset (M F z)) ×ˢ vanishing l a a' b₁ b₂
  calc
    _ = ∑ x ∈ S, ((units T).filter fun e => T ∣ e.val*a-(b₁-x.2.1.val)).card := by
      simp only [special,S,Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ S, Fintype.card F ^ (content T a).natDegree :=
      sum_le_sum fun x _ => card_linear_le ht a _
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      unfold S
      rw [card_product,card_univ,card_M]
      exact Nat.mul_le_mul_left _ hc

def ordinary (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  (rows z l T a a' b₁ b₂ E).filter fun x => obstruction a a' b₁ b₂ x.2 ≠ 0

theorem ordinary_bound (ht : T.Monic) (budget : lossAt F (20*n) B)
    (hl : l ≤ 3*n) (ha : a.natDegree ≤ n) (ha' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) (z : ℕ) (E : F[X]) :
    (ordinary z l T a a' b₁ b₂ E).card ≤
      Fintype.card F ^ (2*(l+1-T.natDegree)) * B := by
  let P := ((univ : Finset (V F (l+1))).filter fun x => T ∣ x.val-(b₁-E*a)) ×ˢ
    ((univ : Finset (V F (l+1))).filter fun y => T ∣ y.val-(a'*polyModInv T E-b₂))
  let W := ordinary z l T a a' b₁ b₂ E
  have hm : ∀ x ∈ W, x.2 ∈ P := by
    intro x hx
    obtain ⟨hU,hV,_⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
      rwa [show x.2.1.val-(b₁-E*a) = E*a-(b₁-x.2.1.val) by ring]⟩,
      mem_filter.mpr ⟨mem_univ _,hV⟩⟩
  have hf (t : Pair F l) : (W.filter fun x => x.2 = t).card ≤ B := by
    by_cases h : obstruction a a' b₁ b₂ t = 0
    · have hem : (W.filter fun x => x.2 = t) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact (mem_filter.mp hx).2 (hx'.symm ▸ h)
      rw [hem,card_empty]
      exact Nat.zero_le _
    refine le_trans ?_ (budget _ h (obstruction_degree hl ha ha' h₁ h₂ t))
    refine card_le_card_of_injOn (fun x => x.1.val) ?_ ?_
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hd := (mem_filter.mp (mem_filter.mp hx).1).2.2.2
      exact (mem_monicDivisors_iff h).mpr ⟨x.1.property.1,hx' ▸ hd⟩
    · intro x hx y hy he
      exact Prod.ext (Subtype.ext he) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hw := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hw
  change W.card ≤ _
  rw [← hw]
  refine (sum_le_sum fun t _ => hf t).trans ?_
  rw [sum_const,smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  unfold P
  rw [card_product,two_mul,pow_add]
  exact Nat.mul_le_mul (card_V_dvd_sub_le ht.ne_zero _ _) (card_V_dvd_sub_le ht.ne_zero _ _)

theorem rows_le (z l : ℕ) (T a a' b₁ b₂ E : F[X]) :
    (rows z l T a a' b₁ b₂ E).card ≤
      (ordinary z l T a a' b₁ b₂ E).card + (special z l T a a' b₁ b₂ E).card := by
  apply le_trans _ (card_union_le _ _)
  refine card_le_card fun x hx => ?_
  by_cases he : obstruction a a' b₁ b₂ x.2 = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩,(mem_filter.mp hx).2.1⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)

variable {π D S N : F[X]}

def Link (π D S N a a' b₁ b₂ : F[X]) (x : Point F z s r) (u : Pair F l) : Prop :=
  π*D*S ∣ b₁-a*x.1.1.val+x.2.1.val*N-u.1.val ∧
  π*D*S ∣ a'*x.1.2.val-b₂+x.2.2.val*N-u.2.val

omit [Fintype F] in
lemma inverse_unit {E A : F[X]} (h : T ∣ E*A-1) : IsCoprime E T := by
  obtain ⟨u,hu⟩ := h
  exact ⟨A,-u,by linear_combination hu⟩

omit [Fintype F] in
lemma Link.reduce {x : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u) {M : F[X]} (hm : M ∣ π*D*S) (hc : M ∣ N) :
    M ∣ b₁-u.1.val-a*x.1.1.val ∧ M ∣ b₂+u.2.val-a'*x.1.2.val := by
  constructor
  · have hh := dvd_sub (hm.trans hx.1) (dvd_mul_of_dvd_right hc x.2.1.val)
    convert hh using 1
    ring
  · have hh := dvd_sub (dvd_mul_of_dvd_right hc x.2.2.val) (hm.trans hx.2)
    convert hh using 1
    ring

omit [Fintype F] in
lemma Link.factor {x : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u)
    (hp : π ∣ N) (hd : N ∣ x.1.1.val*x.1.2.val-1) :
    π ∣ obstruction a a' b₁ b₂ u := by
  obtain ⟨⟨c,hc⟩,⟨t,ht⟩⟩ := hx.reduce
    ((dvd_mul_right π D).trans (dvd_mul_right _ S)) hp
  obtain ⟨v,hv⟩ := hp.trans hd
  refine ⟨c*(b₂+u.2.val)+a*x.1.1.val*t+a*a'*v,?_⟩
  unfold obstruction
  linear_combination (b₂+u.2.val)*hc + a*x.1.1.val*ht + a*a'*hv

lemma Link.row {x : Point F z s r} {u : Pair F l} {P : M F z}
    (hx : Link P.val D S N a a' b₁ b₂ x u)
    (hp : P.val ∣ N) (hs : S ∣ N) (ht : T ∣ S)
    (hd : N ∣ x.1.1.val*x.1.2.val-1)
    {E : F[X]} (he : T ∣ E-x.1.1.val) :
    (P,u) ∈ rows z l T a a' b₁ b₂ E := by
  obtain ⟨hu,hv⟩ := hx.reduce (ht.trans (dvd_mul_left S _)) (ht.trans hs)
  have hi : T ∣ E*x.1.2.val-1 := by
    have hh := dvd_add (dvd_mul_of_dvd_left he x.1.2.val) ((ht.trans hs).trans hd)
    convert hh using 1
    ring
  have hinv := dvd_sub_polyModInv_of_mul_sub_one (inverse_unit hi) hi
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hx.factor hp hd⟩
  · have hh := dvd_sub (dvd_mul_of_dvd_right he a) hu
    convert hh using 1
    ring
  · have hh := dvd_add hv (dvd_mul_of_dvd_right hinv a')
    convert hh using 1
    ring

omit [Fintype F] in
lemma low_eq {u v : V F l} (h : T ∣ u.val-v.val) (ht : T.natDegree = l) : u = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hh := mem_degreeLT.mp ((V F l).sub_mem u.property v.property)
  rw [← natDegree_lt_iff_degree_lt hn] at hh
  exact hh.not_ge (ht.ge.trans (natDegree_le_of_dvd h hn))

omit [Fintype F] in
lemma Link.recover {x y : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u) (hy : Link π D S N a a' b₁ b₂ y u)
    (hp : π ∣ N) (hc : IsCoprime π a) : π ∣ x.1.1.val-y.1.1.val := by
  have hm : π ∣ π*D*S := (dvd_mul_right π D).trans (dvd_mul_right _ S)
  apply hc.dvd_of_dvd_mul_left
  have hh := dvd_sub (hy.reduce hm hp).1 (hx.reduce hm hp).1
  convert hh using 1
  ring

omit [Fintype F] in
lemma recover_shift {P R U : F[X]} {t t' : V F r}
    (hc : IsCoprime D R) (hd : D.natDegree = r) (hp : P ≠ 0) (hs : S ≠ 0)
    (h₁ : P*D*S ∣ U + t.val*(P*R*S)) (h₂ : P*D*S ∣ U + t'.val*(P*R*S)) : t = t' := by
  have hv := dvd_sub h₁ h₂
  rw [add_sub_add_left_eq_sub,← sub_mul] at hv
  apply low_eq (T := D) _ hd
  apply hc.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left (mul_ne_zero hp hs)).mp
  convert hv using 1 <;> ring

omit [Fintype F] in
lemma short_prime (P : M F z) (hp : Irreducible P.val) {x : F[X]}
    (hx : x ≠ 0) (hd : x.natDegree < z) : IsCoprime P.val x := by
  refine hp.coprime_iff_not_dvd.mpr fun h => ?_
  exact hd.not_ge (P.property.2.ge.trans (natDegree_le_of_dvd h hx))

omit [Fintype F] in
lemma pair_recover {P R : M F z} (hp : Irreducible P.val) (hq : Irreducible R.val)
    (hc : IsCoprime P.val R.val)
    (hs : S ≠ 0) (hss : S.natDegree = s) (hsz : s < z)
    (hd : D ≠ 0) (hdr : D.natDegree = r) (hrz : r < z)
    (ha : a ≠ 0)
    {x y : Point F z s r} {u v : Pair F l}
    (hx : P.val*R.val*S ∣ x.1.1.val*x.1.2.val-1)
    (hy : P.val*R.val*S ∣ y.1.1.val*y.1.2.val-1)
    (he : S ∣ x.1.1.val-y.1.1.val)
    (hres : content (normalize a) a' ∣ x.1.1.val-y.1.1.val)
    (hx₁ : Link P.val D S (P.val*R.val*S) a a' b₁ b₂ x u)
    (hy₁ : Link P.val D S (P.val*R.val*S) a a' b₁ b₂ y u)
    (hx₂ : Link R.val D S (P.val*R.val*S) a a' b₁ b₂ x v)
    (hy₂ : Link R.val D S (P.val*R.val*S) a a' b₁ b₂ y v) :
    x = y := by
  have hp₁ := P.property.1.ne_zero
  have hq₁ := R.property.1.ne_zero
  have hn : (P.val*R.val*S).natDegree = 2*z+s := by
    rw [natDegree_mul (mul_ne_zero hp₁ hq₁) hs,natDegree_mul hp₁ hq₁,
      P.property.2,R.property.2,hss,two_mul]
  have key {π : F[X]} (hp : Irreducible π) (hv : π ∣ P.val*R.val*S) {w : Pair F l}
      (h1 : Link π D S (P.val*R.val*S) a a' b₁ b₂ x w)
      (h2 : Link π D S (P.val*R.val*S) a a' b₁ b₂ y w) :
      π ∣ x.1.1.val-y.1.1.val := by
    by_cases had : π ∣ a
    · by_cases had' : π ∣ a'
      · obtain ⟨_,_,t,t',hdvd⟩ := content_spec (monic_normalize ha) a'
        refine dvd_trans ?_ hres
        rw [hdvd]
        exact dvd_add (dvd_mul_of_dvd_right had' _)
          (dvd_mul_of_dvd_right (had.trans (normalize_associated a).symm.dvd) _)
      · have hm : π ∣ π*D*S := (dvd_mul_right π D).trans (dvd_mul_right _ S)
        have ht : π ∣ x.1.2.val-y.1.2.val := by
          apply (hp.coprime_iff_not_dvd.mpr had').dvd_of_dvd_mul_left
          have hh := dvd_sub (h2.reduce hm hv).2 (h1.reduce hm hv).2
          convert hh using 1
          ring
        have ht' : π ∣ x.1.2.val*x.1.1.val-1 := by rw [mul_comm]; exact hv.trans hx
        apply (inverse_unit ht').symm.dvd_of_dvd_mul_left
        have heq := dvd_add (dvd_sub (hv.trans hx) (hv.trans hy)) (dvd_mul_of_dvd_right ht (-y.1.1.val))
        convert heq using 1
        ring
    · exact h1.recover h2 hv (hp.coprime_iff_not_dvd.mpr had)
  have hep := key hp ((dvd_mul_right _ R.val).trans (dvd_mul_right _ S)) hx₁ hy₁
  have heq := key hq ((dvd_mul_left _ P.val).trans (dvd_mul_right _ S)) hx₂ hy₂
  have hps := short_prime P hp hs (hss.trans_lt hsz)
  have hqs := short_prime R hq hs (hss.trans_lt hsz)
  have he₁ : x.1.1 = y.1.1 :=
    low_eq ((hps.mul_left hqs).mul_dvd (hc.mul_dvd hep heq) he) hn
  have he₂ : x.1.2 = y.1.2 := by
    rw [← he₁] at hy
    apply low_eq _ hn
    apply (inverse_unit hx).symm.dvd_of_dvd_mul_left
    simpa only [sub_sub_sub_cancel_right, mul_sub] using dvd_sub hx hy
  have hu := hy₁.1
  have hv := hy₁.2
  rw [← he₁] at hu
  rw [← he₂] at hv
  have hrd := (short_prime R hq hd (hdr.trans_lt hrz)).symm
  refine Prod.ext (Prod.ext he₁ he₂) (Prod.ext ?_ ?_)
  · apply recover_shift (U := b₁-a*x.1.1.val-u.1.val) hrd hdr hp₁ hs
    · convert hx₁.1 using 1
      ring
    · convert hu using 1
      ring
  · apply recover_shift (U := a'*x.1.2.val-b₂-u.2.val) hrd hdr hp₁ hs
    · convert hx₁.2 using 1
      ring
    · convert hv using 1
      ring

def admissible (z l : ℕ) (T a a' b₁ b₂ : F[X]) :=
  (units T).sigma fun e =>
    rows z l T a a' b₁ b₂ e.val ×ˢ rows z l T a a' b₁ b₂ e.val

lemma admissible_card (z l : ℕ) (T a a' b₁ b₂ : F[X]) :
    (admissible z l T a a' b₁ b₂).card =
      ∑ e ∈ units T, (rows z l T a a' b₁ b₂ e.val).card ^ 2 := by
  simp only [admissible,card_sigma,card_product,sq]

set_option maxHeartbeats 900000 in
theorem reduce_points (h : F[X]) (d : ℕ) (hs : S ≠ 0) (hss : S.natDegree = s) (hsz : s < z)
    (hd : D ≠ 0) (hdr : D.natDegree = r) (hrz : r < z)
    (ha : a ≠ 0) (a' b₁ b₂ : F[X]) :
    (∑ p ∈ modPairs z h, (points z d r s p.1.val p.2.val D S a a' b₁ b₂).card) ≤
    (admissible z (d+r+s) (normalize S) a a' b₁ b₂).card *
      Fintype.card F ^ (content (normalize a) a').natDegree := by
  let W := (modPairs z h).sigma fun p => points z d r s p.1.val p.2.val D S a a' b₁ b₂
  let T := normalize S
  have ht : T.Monic := monic_normalize hs
  have hm : T ∣ S := (normalize_associated S).dvd
  let C₀ := fun x : ↥W => x.val.1.1.val*x.val.1.2.val*S
  let E := fun x : ↥W => rep ht x.val.2.1.1.val
  have hl (x : ↥W) :
      C₀ x ∣ x.val.2.1.1.val*x.val.2.1.2.val-1 ∧
      (∃ u : Pair F (d+r+s),
        Link x.val.1.1.val D S (C₀ x) a a' b₁ b₂ x.val.2 u) ∧
      (∃ v : Pair F (d+r+s),
        Link x.val.1.2.val D S (C₀ x) a a' b₁ b₂ x.val.2 v) := by
    obtain ⟨hc,⟨u,v,hu⟩,⟨u',v',hv⟩⟩ := (mem_filter.mp (mem_sigma.mp x.property).2).2
    exact ⟨hc,⟨(u,v),hu⟩,⟨(u',v'),hv⟩⟩
  choose u hu using fun x => (hl x).2.1
  choose v hv using fun x => (hl x).2.2
  let code := fun x : ↥W =>
    (⟨E x,((x.val.1.1,u x),(x.val.1.2,v x))⟩ :
        Σ _ : V F T.natDegree, (M F z × Pair F (d+r+s)) × (M F z × Pair F (d+r+s)))
  have he (x : ↥W) : T ∣ (E x).val-x.val.2.1.1.val := rep_mod ht _
  have hmap (x : ↥W) : code x ∈ admissible z (d+r+s) T a a' b₁ b₂ := by
    have hsx : S ∣ C₀ x := dvd_mul_left _ _
    have hxc := (hl x).1
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · apply inverse_unit (A := x.val.2.1.2.val)
      have hh := dvd_add (dvd_mul_of_dvd_left (he x) x.val.2.1.2.val)
        ((hm.trans hsx).trans hxc)
      change T ∣ (E x).val*x.val.2.1.2.val-1
      convert hh using 1
      ring
    · exact (hu x).row ((dvd_mul_right _ _).trans (dvd_mul_right _ S)) hsx hm hxc (he x)
    · exact (hv x).row ((dvd_mul_left _ _).trans (dvd_mul_right _ S)) hsx hm hxc (he x)
  let G := content (normalize a) a'
  have hg : G.Monic := ((mem_monicDivisors_iff (monic_normalize ha).ne_zero).mp
    (content_spec (monic_normalize ha) a').1).1
  let save := fun x : ↥W => rep hg x.val.2.1.1.val
  have hi : Function.Injective (fun x : ↥W => (code x,save x)) := by
    intro x y hh
    have hxy : code x = code y := congrArg Prod.fst hh
    have hsaved : save x = save y := congrArg Prod.snd hh
    have hres : G ∣ x.val.2.1.1.val-y.val.2.1.1.val := by
      have ht (w : ↥W) : G ∣ (save w).val-w.val.2.1.1.val := rep_mod hg _
      have ht' := ht y
      rw [← hsaved] at ht'
      simpa only [sub_sub_sub_cancel_left] using dvd_sub ht' (ht x)
    have hre : E x = E y := congrArg Sigma.fst hxy
    have hrow : ((x.val.1.1,u x),(x.val.1.2,v x)) =
        ((y.val.1.1,u y),(y.val.1.2,v y)) := congrArg (fun t => t.2) hxy
    obtain ⟨hL,hR⟩ := Prod.mk.inj hrow
    obtain ⟨hp,huv⟩ := Prod.mk.inj hL
    obtain ⟨hq,hvv⟩ := Prod.mk.inj hR
    have hmem := (mem_sigma.mp x.property).1
    obtain ⟨hp₀,hq₀⟩ := mem_product.mp (mem_filter.mp hmem).1
    have hyp := (hl y).1
    have hy₁ := hu y
    have hy₂ := hv y
    unfold C₀ at hyp hy₁ hy₂
    rw [← hp,← hq] at hyp
    rw [← hp,← hq,← huv] at hy₁
    rw [← hp,← hq,← hvv] at hy₂
    have he' := he y
    rw [← hre] at he'
    have heq : S ∣ x.val.2.1.1.val-y.val.2.1.1.val := by
      apply (normalize_associated S).symm.dvd.trans
      simpa only [sub_sub_sub_cancel_left] using dvd_sub he' (he x)
    have hx := pair_recover (mem_filter.mp hp₀).2.1 (mem_filter.mp hq₀).2.1
      (coprime_modPairs hmem) hs hss hsz hd hdr hrz ha (hl x).1 hyp heq hres
      (hu x) hy₁ (hv x) hy₂
    exact Subtype.ext (Sigma.ext (Prod.ext hp hq) (heq_of_eq hx))
  have hw : W.card =
      ∑ p ∈ modPairs z h, (points z d r s p.1.val p.2.val D S a a' b₁ b₂).card :=
    by unfold W; rw [card_sigma]
  rw [← hw,← Fintype.card_coe]
  rw [← card_univ]
  rw [← card_V F G.natDegree,← card_univ,← card_product]
  exact card_le_card_of_injOn (fun x => (code x,save x))
    (fun x _ => mem_product.mpr ⟨hmap x,mem_univ _⟩) hi.injOn

private lemma squares {ι : Type} (I : Finset ι) (c k : ι → ℕ) {U V W G : ℕ}
    (hu : I.card ≤ U) (hc : ∀ i ∈ I, c i ≤ V+k i)
    (hk : ∀ i ∈ I, k i ≤ W) (hm : ∑ i ∈ I, k i ≤ W*G) :
    ∑ i ∈ I, c i ^ 2 ≤ 2 * (U*V^2 + W^2*G) := by
  calc
    _ ≤ ∑ i ∈ I, 2 * (V^2 + W*k i) := by
      refine sum_le_sum fun i hi => ?_
      apply (Nat.pow_le_pow_left (hc i hi) 2).trans
      have hsq : (V+k i)^2 ≤ 2*(V^2+k i*k i) := by
        rw [← sq (k i)]
        exact_mod_cast (add_sq_le (a := (V:ℤ)) (b := (k i:ℤ)))
      exact hsq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (hk i hi))))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sq W,mul_assoc W]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hu)
        (Nat.mul_le_mul_left _ hm))

private lemma two_scales {q E : ℕ} (hq : 1 ≤ q)
    (h₁ : s+4*(d+r) ≤ E) (h₂ : 2*z ≤ E) (B t : ℕ) :
    2 * (q^s*(q^(2*(d+r+1))*B)^2+(q^z*(B*q))^2*q^t) ≤
      4*B^2*q^(E+4)*q^t := by
  have p₁ : q^(s+2*(2*(d+r+1))) ≤ q^(E+4) := Nat.pow_le_pow_right hq (by omega)
  have p₂ : q^(2*(z+1)) ≤ q^(E+4) := Nat.pow_le_pow_right hq (by omega)
  have hq' : 1 ≤ q^t := one_le_pow₀ hq
  calc
    _ = 2 * (B^2*q^(s+2*(2*(d+r+1))) + B^2*q^(2*(z+1))*q^t) := by
      rw [pow_add _ s,mul_comm 2 (2*(d+r+1)),pow_mul q _ 2,
        mul_comm 2 (z+1),pow_mul q (z+1),pow_succ q z]
      ring
    _ ≤ 2 * (B^2*q^(E+4)*q^t + B^2*q^(E+4)*q^t) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_left _ p₁).trans (Nat.le_mul_of_pos_right _ hq')
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p₂)
    _ = _ := by ring

lemma admissible_bound (budget : lossAt F (20*n) B) (ht : T.Monic)
    (hz : z ≤ n) (hd : d ≤ z) (hr : r < z) (hs : s < z) (hts : T.natDegree = s)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hza : a.natDegree ≤ n) (hza' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) :
    (admissible z (d+r+s) T a a' b₁ b₂).card ≤
    4*B^2*Fintype.card F^(max (s+4*(d+r)) (z+max z (2*(d+r)))+4) *
      Fintype.card F^(content T a).natDegree := by
  have hv := vanishing_bound budget ha ha'
    (natDegree_mul_le.trans (by omega)) (d+r+s) b₁ b₂
  have ho (e : F[X]) := ordinary_bound ht budget (l := d+r+s)
    (by omega) hza hza' h₁ h₂ z e
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [admissible_card]
  apply le_trans _ (two_scales (E := max (s+4*(d+r)) (z+max z (2*(d+r))))
    (s := s) (d := d) (r := r) (z := z) hq
    (le_max_left _ _) (by omega) B (content T a).natDegree)
  refine squares (units T) _ (fun e => (special z (d+r+s) T a a' b₁ b₂ e.val).card)
    ((units_card T).trans_eq (by rw [hts])) ?_
    (fun e _ => special_bound hv z T e.val) (special_sum ht hv z)
  intro e _
  apply (rows_le _ _ _ _ _ _ _ _).trans
  have hh := ho e.val
  rw [show d+r+s+1-T.natDegree = d+r+1 by omega] at hh
  exact Nat.add_le_add hh le_rfl

lemma frequency_card (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (frequencies F m).card ≤ Fintype.card F ^ m :=
  (card_le_univ _).trans_eq (card_V F _)

lemma frequency_mass (ht : T.Monic) (m : ℕ) :
    (∑ a ∈ frequencies F m, Fintype.card F ^ (content T a.val).natDegree) ≤
      (monicDivisors T).card * Fintype.card F ^ m := by
  have hsub : (frequencies F m).image Subtype.val ⊆ (low F m).erase 0 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp ha).2,mem_low.mpr a.property⟩
  apply le_trans _ (content_mass ht m)
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_image Subtype.val_injective.injOn]

omit [Fintype F] in
lemma degree_nonzero {x : V F m} (hx : x.val ≠ 0) : x.val.natDegree < m := by
  rw [natDegree_lt_iff_degree_lt hx]
  exact mem_degreeLT.mp x.property

lemma count_nat {D S : F[X]} (budget : lossAt F (20*n) B) (hz : z ≤ n) (hd : d ≤ z)
    (hr : r < z) (hs : s < z) (hm : m ≤ n)
    (h : F[X]) (hD : D.Monic) (hDr : D.natDegree = r)
    (hS : S ≠ 0) (hSs : S.natDegree = s) (b₁ b₂ : F[X] → F[X])
    (h₁ : ∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n)
    (h₂ : ∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) :
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      (points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card) ≤
    4*B^4*Fintype.card F^(2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) + 4) := by
  let U := 4*B^2*Fintype.card F^(max (s+4*(d+r)) (z+max z (2*(d+r))) + 4)
  let G := fun a : V F m => Fintype.card F ^ (content (normalize S) a.val).natDegree
  have ht := monic_normalize hS
  have hts : (normalize S).natDegree = s := by rw [natDegree_normalize,hSs]
  have hmass : ∑ a ∈ frequencies F m, G a ≤ B*Fintype.card F^m :=
    (frequency_mass ht m).trans (Nat.mul_le_mul_right _ (budget _ ht.ne_zero (by omega)))
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ frequencies F m, U * G a * (B*Fintype.card F^m) := by
      refine sum_le_sum fun a ha => ?_
      have hna := (mem_filter.mp ha).2
      have hda := (degree_nonzero hna).trans_le hm
      have hf := (frequency_mass (monic_normalize hna) m).trans
        (Nat.mul_le_mul_right _ (budget _ (monic_normalize hna).ne_zero
          (by rw [natDegree_normalize]; omega)))
      rw [sum_comm]
      apply le_trans _ (Nat.mul_le_mul_left (U * G a) hf)
      rw [mul_sum]
      refine sum_le_sum fun a' ha' => ?_
      have hn' := (mem_filter.mp ha').2
      have hz₂ := (degree_nonzero hn').trans_le hm
      exact (reduce_points h d hS hSs hs hD.ne_zero hDr hr hna a'.val
        (b₁ a.val) (b₂ a'.val)).trans (Nat.mul_le_mul_right _
        (admissible_bound budget ht hz hd hr hs hts hna hn' (by omega) (by omega)
          (h₁ a ha) (h₂ a' ha')))
    _ ≤ U * (B*Fintype.card F^m) * (B*Fintype.card F^m) := by
      rw [← sum_mul,← mul_sum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmass)
    _ = _ := by
      unfold U
      rw [Nat.add_assoc (2*m),pow_add _ (2*m),two_mul m,pow_add _ m]
      ring


theorem count_bound {n z d r s m B : ℕ} {e : ℝ}
    (bud : Budget F n e B) (hz : z ≤ n) (hd : d ≤ z)
    (hr : r < z) (hs : s < z) (hm : m ≤ n)
    (h : F[X]) {D S : F[X]} (hD : D.Monic) (hDr : D.natDegree = r)
    (hS : S ≠ 0) (hSs : S.natDegree = s)
    (b₁ b₂ : F[X] → F[X])
    (h₁ : ∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n)
    (h₂ : ∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) :
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
    (Fintype.card F : ℝ)^(((2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) : ℕ) : ℝ) + 12*e + 8) := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let j := 2*m + max (s+4*(d+r)) (z+max z (2*(d+r)))
  have hh : (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
      4*(B:ℝ)^4*q^(j+4) := by
    unfold q j
    exact_mod_cast count_nat bud.loss hz hd hr hs hm h hD hDr hS hSs b₁ b₂ h₁ h₂
  apply hh.trans
  have hfour : (4:ℝ) ≤ q^(2:ℕ) := by
    have htwo : 2 ≤ q := by
      have h : 2 ≤ Fintype.card F := Fintype.one_lt_card
      unfold q
      exact_mod_cast h
    nlinarith
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hfour (pow_le_pow_left₀ (Nat.cast_nonneg B) bud.bound 4)
      (by positivity) (by positivity)) (by positivity : 0 ≤ q^(j+4))).trans
  change q^(2:ℕ)*(q^e)^4*q^(j+4) ≤ q^((j:ℝ)+12*e+8)
  rw [← Real.rpow_mul_natCast hq₀.le,← Real.rpow_natCast q (j+4),
    ← Real.rpow_natCast q 2,← Real.rpow_add hq₀,← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith [bud.unit]

theorem bound (F : Type) [Field F] [Fintype F] : CountBound F := by
  intro n z d r s m B e bud hz hd hr hs hm h D S hD hDr hS hSs b₁ b₂ h₁ h₂
  exact count_bound bud hz hd hr hs hm h hD hDr hS hSs b₁ b₂ h₁ h₂

end FruitG1.SharpWeight
end
end
end BreachPort
