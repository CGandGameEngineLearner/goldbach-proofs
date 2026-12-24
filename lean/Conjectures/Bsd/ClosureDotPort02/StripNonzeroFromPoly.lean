import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.PortErEulerHalfplaneGlue

-- Adapted from accepted ClosureErCoreContinuedScores, blob 019ad049917597e824d7e9ff4b7061dabe25b59c.

open Set Filter Polynomial Topology MeasureTheory
open scoped BigOperators Classical Topology Polynomial
noncomputable section

namespace StripNonzeroFromPoly

open ContinuedScoresLocal
open Conjectures.Bsd.SeedTests.Window

universe u

private def tentAt (w t : ℝ) : ℝ := max (w - |t|) 0

private def momentR (w s : ℝ) : ℝ :=
  if s = 0 then w ^ 2 else
    ((Real.exp (w*s)-1)*(1-Real.exp (-(w*s))))/s^2

private def momentC (w : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp ((w:ℂ)*s)-1)*(1-Complex.exp (-((w:ℂ)*s))))/s^2

private lemma tent_ramps (w t : ℝ) (hw : 0 ≤ w) :
    tentAt w t = max (t+w) 0 - 2*max t 0 + max (t-w) 0 := by
  unfold tentAt
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_left (by linarith : 0 ≤ t+w)]
    by_cases H : t ≤ w
    · rw [max_eq_left (by linarith : 0 ≤ w-t), max_eq_right (by linarith : t-w ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : w-t ≤ 0), max_eq_left (by linarith : 0 ≤ t-w)]
      ring
  · rw [abs_of_neg (lt_of_not_ge ht), max_eq_right (le_of_not_ge ht),
      max_eq_right (by linarith : t-w ≤ 0)]
    simp only [sub_neg_eq_add, add_comm w t]
    ring

private lemma scaled_decay {ι : Type u} (b y : ι → ℝ) {s : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : 1 ≤ s)
    (h : Summable (fun i => |b i| * Real.exp (-y i))) :
    Summable (fun i => b i * Real.exp (-s*y i)) := by
  refine Summable.of_norm_bounded h fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)

private theorem patch_laplace {ι : Type u} [Countable ι] (b y : ι → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hy : ∀ i, w ≤ y i)
    (hbase : Summable (fun i => |b i| * Real.exp (-y i)))
    (patch : ℝ → Finset ι)
    (hpatch : ∀ x i, b i * tentAt w (x-y i) ≠ 0 → i ∈ patch x) :
    let K := fun x : ℝ => ∑ i ∈ patch x, b i * tentAt w (x-y i)
    Continuous K ∧ ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x) * K x)
        = momentR w s * ∑' i, b i * Real.exp (-s * y i) := by
  classical
  intro K
  have hy0 (i : ι) : 0 ≤ y i := hw.trans (hy i)
  let T (d : ℝ) (x : ℝ) := ∑' i, b i * max (x-(y i+d)) 0
  have hshift (d : ℝ) : Summable (fun i => |b i| *Real.exp (-(y i+d))) := by
    convert hbase.mul_right (Real.exp (-d)) using 1
    ext i
    rw [show -(y i+d) = -y i + -d by ring, Real.exp_add]
    ring
  have hsum (d x : ℝ) : Summable (fun i => b i * max (x-(y i+d)) 0) := by
    refine Summable.of_norm_bounded ((hshift d).mul_right (Real.exp x)) fun i => ?_
    rw [Real.norm_eq_abs]
    exact Ramps.bound _ _ _
  have hK (x : ℝ) : K x = T (-w) x - 2*T 0 x + T w x := by
    rw [← (hsum 0 x).tsum_mul_left, ← (hsum (-w) x).tsum_sub ((hsum 0 x).mul_left 2),
      ← ((hsum (-w) x).sub ((hsum 0 x).mul_left 2)).tsum_add (hsum w x)]
    change ∑ i ∈ patch x, b i * tentAt w (x-y i) = _
    have ht : (∑' i : ι, b i * tentAt w (x-y i)) =
        ∑ i ∈ patch x, b i * tentAt w (x-y i) :=
      tsum_eq_sum (fun i hi => not_ne_iff.mp (mt (hpatch x i) hi))
    rw [← ht]
    apply tsum_congr
    intro i
    rw [tent_ramps _ _ hw]
    simp only [sub_eq_add_neg, add_zero]
    rw [show x + -(y i + -w) = x + -y i + w by ring,
      show x + -(y i + w) = x + -y i + -w by ring]
    ring
  have hramp (d s : ℝ) (hd : ∀ i, 0 ≤ y i+d) (hs : 1<s) :=
    Conjectures.Bsd.ClosureRampSeriesLaplace b (fun i => y i+d) hd (hshift d) s hs
  have hdMinus (i : ι) : 0 ≤ y i + -w := by linarith [hy i]
  have hd₀ (i : ι) : 0 ≤ y i + 0 := by simpa using hy0 i
  have hdPlus (i : ι) : 0 ≤ y i + w := add_nonneg (hy0 i) hw
  refine ⟨?_,?_⟩
  · have eq : K = fun x => T (-w) x - 2*T 0 x + T w x := funext hK
    rw [eq]
    exact (((hramp (-w) 2 hdMinus (by norm_num)).1).sub
      ((continuous_const (y := (2:ℝ))).mul (hramp 0 2 hd₀ (by norm_num)).1)).add
      (hramp w 2 hdPlus (by norm_num)).1
  · intro s hs
    let O := Set.Ioi (0:ℝ)
    let V (d : ℝ) (x : ℝ) := T d x * Real.exp (-s*x)
    have vMinus : IntegrableOn (V (-w)) O := (hramp (-w) s hdMinus hs).2.1
    have v₀ : IntegrableOn (V 0) O := (hramp 0 s hd₀ hs).2.1
    have vPlus : IntegrableOn (V w) O := (hramp w s hdPlus hs).2.1
    have vin (d : ℝ) (hd : ∀ i, 0 ≤ y i+d) :
        (∫ x in O, V d x) =
          (Real.exp (-s*d)*(∑' i, b i * Real.exp (-s*y i)))/s^2 := by
      rw [(hramp d s hd hs).2.2]
      congr 1
      rw [← (scaled_decay b y hy0 hs.le hbase).tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [show -s*(y i+d) = -s*d + -s*y i by ring, Real.exp_add]
      ring
    have intEq : (∫ x in O, Real.exp (-s*x)*K x) =
        ∫ x in O, V (-w) x - 2*V 0 x + V w x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-s*x)*K x = V (-w) x - 2*V 0 x + V w x
        rw [hK]
        dsimp [V]
        ring
    change (∫ x in O, Real.exp (-s*x)*K x) = _
    have hIA :
        (∫ x in O, V (-w) x - 2*V 0 x + V w x) =
          (∫ x in O, V (-w) x - 2*V 0 x) + ∫ x in O, V w x :=
      integral_add (vMinus.sub (v₀.const_mul 2)) vPlus
    have hIS :
        (∫ x in O, V (-w) x - 2*V 0 x) =
          (∫ x in O, V (-w) x) - ∫ x in O, 2*V 0 x :=
      integral_sub vMinus (v₀.const_mul 2)
    rw [intEq, hIA,hIS, integral_const_mul, vin _ hdMinus, vin _ hd₀, vin _ hdPlus]
    have hs0 : s ≠ 0 := by linarith
    have he : Real.exp (w*s)*Real.exp (-(w*s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [momentR, if_neg hs0]
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [show -s * -w = w*s by ring, show -s*w = -(w*s) by ring]
    linear_combination he * (∑' i, b i * Real.exp (-s*y i)) / s^2

private lemma momentC_regular (w : ℝ) (hw : 0 < w) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (momentC w) s ∧ momentC w s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hel : Complex.exp ((w:ℂ)*s) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  have her : Complex.exp (-((w:ℂ)*s)) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  constructor
  · unfold momentC
    exact (show DifferentiableAt ℂ
      (fun t : ℂ => (Complex.exp ((w:ℂ)*t)-1)*(1-Complex.exp (-((w:ℂ)*t)))) s by
      fun_prop).div (by fun_prop) (pow_ne_zero _ hs0)
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hel) (sub_ne_zero.mpr her.symm))
      (pow_ne_zero _ hs0)

private lemma moment_ofReal (w s : ℝ) (hs : s ≠ 0) :
    momentC w (s:ℂ) = (momentR w s : ℂ) := by
  simp only [momentC, momentR, if_neg hs, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow]

private abbrev Idx := Nat.Primes × ℕ+
private abbrev ShortIdx := Nat.Primes × Bool

private def plog (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)
private def timeOf (q : Idx) : ℝ := (q.2.val : ℝ) * plog q.1

private lemma plog_pos (p : Nat.Primes) : 0 < plog p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private lemma plog_lower (p : Nat.Primes) : Real.log 2 ≤ plog p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

private lemma timeOf_ge (q : Idx) : plog q.1 ≤ timeOf q := by
  have hk : (1:ℝ) ≤ q.2.val := by exact_mod_cast q.2.pos
  exact le_mul_of_one_le_left (plog_pos _).le hk

private lemma timeOf_pos (q : Idx) : 0 < timeOf q :=
  (plog_pos _).trans_le (timeOf_ge _)

private theorem summable_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => Real.exp (-u * timeOf q)) := by
  let R : ℝ := Real.exp (-u * Real.log 2)
  let A (p : Nat.Primes) : ℝ := Real.exp (-u * plog p)
  have hA : Summable A := by
    have h := (Real.summable_nat_rpow_inv.mpr hu).comp_injective
      (Subtype.val_injective (p := Nat.Prime))
    refine h.congr fun p => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    change ((p.val:ℝ)^u)⁻¹ = A p
    rw [← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp]
    dsimp only [A,plog]
    congr 1
    ring
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := by
    dsimp only [R]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith)
      (Real.log_pos (by norm_num)))
  have hGeom : Summable (fun k : ℕ+ => R ^ (k.val-1)) := by
    have hNat : Summable (fun n : ℕ => R ^ (n-1)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hR0 hR1
    exact hNat.comp_injective Subtype.val_injective
  have hProd := Summable.mul_of_nonneg hA hGeom
    (fun _ => (Real.exp_pos _).le) (fun _ => pow_nonneg hR0 _)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hProd
  intro q
  have hk : (q.2.val : ℝ) = ((q.2.val-1 : ℕ):ℝ)+1 := by
    rw [Nat.cast_sub q.2.pos]
    norm_num
  have he : Real.exp (-u*timeOf q) = A q.1 * A q.1 ^ (q.2.val-1) := by
    dsimp only [A,timeOf]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hk]
    ring
  rw [he]
  have hAR : A q.1 ≤ R := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (plog_lower _) (by linarith))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hAR _) (Real.exp_pos _).le

private theorem summable_log_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => plog q.1 * Real.exp (-u * timeOf q)) := by
  let δ : ℝ := (u-1)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hu' : 1 < u-δ := by dsimp [δ]; linarith
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (plog_pos _).le (Real.exp_pos _).le) ?_
    ((summable_time (u-δ) hu').mul_left δ⁻¹)
  intro q
  have hl : plog q.1 ≤ Real.exp (δ*timeOf q)/δ := by
    apply (le_div_iff₀ hd).mpr
    have h₀ := mul_le_mul_of_nonneg_left (timeOf_ge q) hd.le
    linarith [Real.add_one_le_exp (δ*timeOf q)]
  calc
    plog q.1 * Real.exp (-u*timeOf q)
        ≤ (Real.exp (δ*timeOf q)/δ)*Real.exp (-u*timeOf q) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (-(u-δ)*timeOf q) := by
      rw [div_eq_mul_inv, mul_comm (Real.exp _) δ⁻¹, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def aCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.1 ∈ S then 2 * Real.cos (q.2.val * θ q.1) else 0

private lemma aCoeff_abs (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) :
    |aCoeff S θ q| ≤ 2 := by
  unfold aCoeff
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.abs_cos_le_one ((q.2.val:ℝ)*θ q.1)]
  · norm_num

private def corrCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.2.val ≤ 2 then 0 else aCoeff S θ q

private def expAt (q : Idx) (z : ℂ) : ℂ :=
  Complex.exp (-(z+1/2) * (timeOf q:ℂ))

private def dPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  (((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)) * expAt q z

private def pPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * aCoeff S θ q : ℝ):ℂ) * expAt q z

private def tPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * corrCoeff S θ q : ℝ):ℂ) * expAt q z

private def Dsum (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, dPiece S θ q z

private def Pfull (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, pPiece S θ q z

private def Ptail (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, tPiece S θ q z

private lemma expAt_norm (q : Idx) (z : ℂ) :
    ‖expAt q z‖ = Real.exp (-(z.re+1/2)*timeOf q) := by
  rw [expAt, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.one_re, mul_zero,sub_zero]

private lemma expAt_bound (q : Idx) (z : ℂ) (a : ℝ) (ha : a ≤ z.re) :
    ‖expAt q z‖ ≤ Real.exp (-(a+1/2)*timeOf q) := by
  rw [expAt_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (timeOf_pos _).le)

private lemma expAt_deriv (q : Idx) (z : ℂ) :
    HasDerivAt (expAt q) (expAt q z * -(timeOf q:ℂ)) z := by
  change HasDerivAt (fun t : ℂ => Complex.exp (-(t+1/2)*(timeOf q:ℂ)))
    (Complex.exp (-(z+1/2)*(timeOf q:ℂ)) * -(timeOf q:ℂ)) z
  simpa only [one_mul,Pi.neg_apply,id_eq,neg_mul] using
    ((((hasDerivAt_id z).add_const (1/2:ℂ)).neg.mul_const (timeOf q:ℂ)).cexp)

private lemma dPiece_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) :
    HasDerivAt (dPiece S θ q) (-pPiece S θ q z) z := by
  have h := (expAt_deriv q z).const_mul ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)
  have he : ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ) *
      (expAt q z * -(timeOf q:ℂ)) = -pPiece S θ q z := by
    simp only [pPiece,timeOf,Complex.ofReal_mul,Complex.ofReal_div,neg_mul,Complex.ofReal_natCast]
    have hk : ((q.2.val:ℕ):ℂ) ≠ 0 := by exact_mod_cast q.2.pos.ne'
    field_simp [hk]
    <;> ring
  rw [he] at h
  exact h

private theorem Dsum_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-Pfull S θ z) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  let u := fun q : Idx => 2 * Real.exp (-(a+1/2)*timeOf q)
  have hu : Summable u := (summable_time _ (by linarith)).mul_left 2
  have hf (q : Idx) : DifferentiableOn ℂ (dPiece S θ q) O :=
    fun s _ => (dPiece_deriv S θ q s).differentiableAt.differentiableWithinAt
  have hle (q : Idx) (s : ℂ) (hs : s ∈ O) : ‖dPiece S θ q s‖ ≤ u q := by
    rw [dPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div]
    have hk : (1:ℝ)≤q.2.val := by exact_mod_cast q.2.pos
    rw [abs_of_nonneg (by positivity : 0≤(q.2.val:ℝ))]
    have hcoef : |aCoeff S θ q|/(q.2.val:ℝ) ≤ 2 := by
      exact (div_le_iff₀ (by positivity)).mpr
        ((aCoeff_abs S θ q).trans (by linarith))
    exact mul_le_mul hcoef (expAt_bound q s a hs.le) (norm_nonneg _) (by norm_num)
  have Hd := Complex.differentiableOn_tsum_of_summable_norm hu hf hOpen hle
  have Hs := Complex.hasSum_deriv_of_summable_norm hu hf hOpen hle hz'
  have h₁ : HasDerivAt (Dsum S θ) (deriv (Dsum S θ) z) z :=
    (Hd.differentiableAt (hOpen.mem_nhds hz')).hasDerivAt
  have h₂ : HasSum (fun q => -pPiece S θ q z) (deriv (Dsum S θ) z) := by
    change HasSum (fun q => -pPiece S θ q z) (deriv (fun w => ∑' q, dPiece S θ q w) z)
    convert Hs using 1
    funext q
    exact (dPiece_deriv S θ q z).deriv.symm
  rw [← h₂.tsum_eq, tsum_neg] at h₁
  exact h₁

private theorem Pfull_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : Summable (fun q : Idx => pPiece S θ q z) := by
  refine Summable.of_norm_bounded ((summable_log_time (z.re+1/2) (by linarith)).mul_left 2)
    fun q => ?_
  rw [pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (plog_pos _),expAt_norm]
  calc
    _ ≤ plog q.1 * 2 * Real.exp (-(z.re+1/2)*timeOf q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ q) (plog_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

private theorem corr_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Summable (fun q : Idx => |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2)) := by
  have hb (q : Idx) : |corrCoeff S θ q| ≤ 2 := by
    unfold corrCoeff
    split
    · norm_num
    · exact aCoeff_abs S θ q
  have H := Conjectures.Bsd.ClosureSummableCorrection S (corrCoeff S θ)
      (fun _ _ => 0) hS hb (Filter.Eventually.of_forall fun p k hk => by
        simp only [corrCoeff, hk, ite_true])
  convert H using 1
  ext q
  simp only [timeOf,plog,mul_zero,ite_self,zero_sub,abs_neg,abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  ring

private lemma tPiece_bound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ)
    (hz : 0 ≤ z.re) :
    ‖tPiece S θ q z‖ ≤ |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2) := by
  rw [tPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,expAt_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [timeOf_pos q])) (abs_nonneg _)

private theorem Ptail_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Ptail S θ) z := by
  let O : Set ℂ := {s | 0 < s.re}
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (corr_summable S θ hS)
    (fun q z _ => by
      have h := (expAt_deriv q z).const_mul ((plog q.1 * corrCoeff S θ q:ℝ):ℂ)
      exact h.differentiableAt.differentiableWithinAt)
    hOpen (fun q z hz => tPiece_bound S θ q z hz.le)
  exact H.differentiableAt (hOpen.mem_nhds hz)


private def liftShort (i : ShortIdx) : Idx :=
  (i.1, if i.2 then 2 else 1)

private lemma liftShort_inj : Function.Injective liftShort := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ e
  obtain rfl : p = p' := congrArg Prod.fst e
  cases b <;> cases b' <;> simp_all [liftShort]

private lemma liftShort_val (q : ShortIdx) :
    ((liftShort q).2.val : ℝ) = if q.2 then 2 else 1 := by
  rcases q with ⟨p,b⟩; cases b <;> rfl

private lemma liftShort_range (q : Idx) (hq : q.2.val≤2) :
    q ∈ Set.range liftShort := by
  refine ⟨(q.1, decide (q.2.val=2)), Prod.ext rfl ?_⟩
  apply Subtype.ext
  have h := q.2.pos
  by_cases h2 : q.2.val=2
  · simp only [liftShort,h2,decide_true,ite_true]
    exact h2.symm
  · have h1 : q.2.val=1 := by omega
    simp only [liftShort,h2,decide_false,ite_false]
    exact h1.symm

private def shortTime (q : ShortIdx) : ℝ := timeOf (liftShort q)

private def shortCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) : ℝ :=
  plog q.1 * Real.exp (-shortTime q / 2) * aCoeff S θ (liftShort q)

private def Pshort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : ShortIdx, (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ))

private lemma short_exp (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) (z : ℂ) :
    (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ)) =
      pPiece S θ (liftShort q) z := by
  simp only [shortCoeff,shortTime,pPiece,liftShort,expAt,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_right_comm (plog q.1 : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem pitch_split (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) {z : ℂ}
    (hz : 1/2 < z.re) : Pfull S θ z = Pshort S θ z + Ptail S θ z := by
  let f (q : Idx) := if q.2.val≤2 then pPiece S θ q z else 0
  have ht : Summable (fun q => tPiece S θ q z) :=
    Summable.of_norm_bounded (corr_summable S θ hS)
      (fun q => tPiece_bound S θ q z (by linarith))
  have heq (q : Idx) : pPiece S θ q z = f q + tPiece S θ q z := by
    by_cases h : q.2.val≤2 <;> simp [f,tPiece,corrCoeff,pPiece,h]
  have hf : Summable f := ((Pfull_summable S θ hz).sub ht).congr fun q => by
    rw [heq]
    ring
  have hsmall : ∀ q : ShortIdx, (liftShort q).2.val≤2 := by
    rintro ⟨p,b⟩; cases b
    · change 1 ≤ 2; decide
    · change 2 ≤ 2; decide
  have hfs : Function.support f ⊆ Set.range liftShort := by
    intro q hq
    by_cases h : q.2.val≤2
    · exact liftShort_range q h
    · exact False.elim (hq (if_neg h))
  have eqShort : Pshort S θ z = ∑' q : Idx, f q := by
    rw [Pshort, ← liftShort_inj.tsum_eq hfs]
    exact tsum_congr fun q => by rw [short_exp, show f (liftShort q) = _ from if_pos (hsmall q)]
  unfold Pfull Ptail
  simp_rw [heq]
  rw [hf.tsum_add ht,eqShort]

private theorem short_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Summable (fun q : ShortIdx => |shortCoeff S θ q| * Real.exp (-shortTime q)) := by
  have H := ((summable_log_time (3/2) (by norm_num)).mul_left 2).comp_injective liftShort_inj
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ H
  intro q
  simp only [Function.comp_def,shortCoeff,shortTime,abs_mul,abs_of_pos (plog_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ plog q.1 * Real.exp (-timeOf (liftShort q)/2)*2 * Real.exp (-timeOf (liftShort q)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ (liftShort q))
          (mul_nonneg (plog_pos _).le (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_right_comm (plog q.1) _ 2, mul_assoc (_*2), ← Real.exp_add]
      rw [show -timeOf (liftShort q)/2 + -timeOf (liftShort q) =
        -(3/2:ℝ)*timeOf (liftShort q) by ring]
      rw [mul_comm (plog q.1) 2, mul_assoc]
      rfl

private lemma Pshort_ofReal (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℝ) :
    Pshort S θ (s:ℂ) = ((∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q)):ℝ) := by
  rw [Pshort,Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

private theorem Pshort_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    {z : ℂ} (hz : 1/2 < z.re) : DifferentiableAt ℂ (Pshort S θ) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (((summable_log_time (a+1/2) (by linarith)).mul_left 2).comp_injective liftShort_inj)
    (fun q => show DifferentiableOn ℂ
      (fun s : ℂ => (shortCoeff S θ q:ℂ) * Complex.exp (-s*(shortTime q:ℂ))) O by fun_prop)
    hOpen ?_
  · exact H.differentiableAt (hOpen.mem_nhds hz')
  · intro q s hs
    rw [short_exp,pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (plog_pos _)]
    have hcoef : plog q.1 * |aCoeff S θ (liftShort q)| ≤ 2*plog q.1 :=
      (mul_le_mul_of_nonneg_left (aCoeff_abs S θ _) (plog_pos _).le).trans_eq (mul_comm _ _)
    simpa only [Function.comp_def, liftShort, mul_assoc] using
      mul_le_mul hcoef (expAt_bound (liftShort q) s a hs.le)
        (norm_nonneg _) (mul_nonneg (by norm_num) (plog_pos _).le)

private def badProduct (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ T, factor E s p

private theorem bad_regular (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes)
    (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (badProduct E T) s ∧ badProduct E T s ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [badProduct,Finset.prod_empty]
      exact ⟨analyticAt_const,one_ne_zero⟩
  | @insert p T hp ih =>
      have hlocal := localFactor_reg E p hs
      have he : badProduct E (insert p T) = fun z => factor E z p * badProduct E T z := by
        funext z
        exact Finset.prod_insert hp
      rw [he]
      exact ⟨hlocal.1.mul ih.1,mul_ne_zero hlocal.2 ih.2⟩

private theorem euler_D (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (s : ℂ) (hs : 1/2 < s.re) :
    HasProd (factor E (1+s)) (badProduct E hS.toFinset (1+s) * Complex.exp (Dsum S θ s)) := by
  classical
  have H := Conjectures.Bsd.ClosureErEulerAnglesProd E S θ hN hS s hs
  have eq : Dsum S θ s = ∑' q : Idx,
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
       Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ)) := by
    unfold Dsum
    refine tsum_congr fun q => ?_
    by_cases h : q.1 ∈ S <;> simp only [dPiece,expAt,timeOf,plog,aCoeff,h,ite_true,ite_false,zero_div]
  rw [eq]
  exact H


private theorem closeStrip (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (K : ℝ → ℝ) (w : ℝ) (hw : 0 < w) (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
        1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
          + (p.val:ℂ) * (basePow p s)^2)
    (hK : Continuous K)
    (hpoly : ∃ (C : ℝ) (n : ℕ), 0<C ∧ ∀ x, 0≤x → |K x|≤C*(1+x)^n)
    (hL : ∀ s : ℝ, 1 < s →
       (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K x) =
         momentR w s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q)) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) ∧
      (∀ s : ℂ, 1<s.re → DifferentiableAt ℂ L s) ∧
      (∀ s : ℂ, 1<s.re → L s ≠ 0) := by
  classical
  let A := ContinuedLaplaceAux.CLap K
  let bad := badProduct E hS.toFinset
  let pitch (z : ℂ) : ℂ := A z / momentC w z + Ptail S θ z
  have hA (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ A s :=
    ContinuedLaplaceAux.differentiableAt_cLap K hK hpoly hs
  have hProd (s : ℂ) (hs : 1/2 < s.re) :
      DifferentiableAt ℂ (fun z => momentC w z * Pshort S θ z) s :=
    (momentC_regular w hw s (by linarith)).1.mul (Pshort_diff S θ hs)
  have hRe (x : ℝ) (hx : 1 < x) :
      A (x:ℂ) = momentC w (x:ℂ) * Pshort S θ (x:ℂ) := by
    rw [show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x (by linarith), Pshort_ofReal, ← Complex.ofReal_mul, hL x hx]
  have hEq (s : ℂ) (hs : 1/2 < s.re) :
      A s = momentC w s * Pshort S θ s :=
    ContinuedLaplaceAux.halfplane_eq_of_real
      (fun z hz => hA z (by linarith)) hProd hRe hs
  have hDiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ pitch z :=
    ((hA z hz).div (momentC_regular w hw z hz).1 (momentC_regular w hw z hz).2).add
      (Ptail_diff S θ hS hz)
  have hD (z : ℂ) (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-pitch z) z := by
    have he : pitch z = Pfull S θ z := by
      change A z / momentC w z + Ptail S θ z = Pfull S θ z
      rw [hEq z hz, mul_comm (momentC w z),mul_div_cancel_right₀ _
        (momentC_regular w hw z (by linarith)).2, pitch_split S θ hS hz]
    rw [he]
    exact Dsum_deriv S θ hz
  have hBad (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ bad s ∧ bad s ≠ 0 :=
    bad_regular E _ s hs
  obtain ⟨L,hEuler,hLdiff,hLnonzero,hLog⟩ :=
    Conjectures.Bsd.ClosureErContinuedGlue E S bad (Dsum S θ) pitch hS hBad hDiff hD
      (euler_D E S θ hS hN)
  exact ⟨L,hEuler,hLdiff,hLnonzero⟩

theorem continued_nonzero_of_poly (E : WeierstrassCurve ℚ) (S : Set Nat.Primes)
    (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) (hpoly : polyBound (K S θ))
    (hNice : ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (θ p)) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) ∧
      (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s) ∧
      (∀ s : ℂ, 1 < s.re → L s ≠ 0) := by
  classical
  have htime (q : ShortIdx) : shortTime q = shift q := by
    rcases q with ⟨p,b⟩
    cases b <;> rfl
  have hp (d : ℝ) (q : PPIdx) :
      q ∈ patch S d ↔ q.1 ∈ S ∧ |d-shift q| ≤ 1 := by
    dsimp only [patch]
    exact Set.Finite.mem_toFinset _
  let K' (d : ℝ) := ∑ q ∈ patch S d, shortCoeff S θ q * tentAt width (d-shortTime q)
  have hK : K S θ = K' := by
    funext d
    change (∑ q ∈ patch S d, weight q * tent (d-shift q) * (2*Real.cos (ppAngle θ q))) = _
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqS := ((hp d q).mp hq).1
    have ha : aCoeff S θ (liftShort q) = 2*Real.cos (ppAngle θ q) := by
      have hp' : (liftShort q).1 ∈ S := hqS
      unfold aCoeff
      rw [if_pos hp',liftShort_val]
      rcases q with ⟨p,b⟩
      cases b <;> rfl
    rw [shortCoeff,ha,htime]
    change (logp q.1*Real.exp (-shift q/2))*tentAt width (d-shift q)*
      (2*Real.cos (ppAngle θ q)) =
      (logp q.1*Real.exp (-shift q/2))*(2*Real.cos (ppAngle θ q))*tentAt width (d-shift q)
    ring
  have hK' : Continuous K' ∧ ∀ s : ℝ, 1<s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K' x) =
        momentR width s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q) := by
    refine patch_laplace (shortCoeff S θ) shortTime width width_pos.le ?_
      (short_summable S θ) (patch S) ?_
    · intro q
      rw [htime]
      exact (width_lt_shift q).le
    · intro x q hn
      apply (hp x q).mpr
      have hq : q.1 ∈ S := by
        by_contra hq
        have h' : (liftShort q).1 ∉ S := hq
        simp [shortCoeff,aCoeff,h'] at hn
      refine ⟨hq,?_⟩
      by_contra hn'
      have hz : tentAt width (x-shortTime q) = 0 := by
        rw [tentAt,htime,max_eq_right]
        linarith [width_lt_half]
      exact hn (by rw [hz,mul_zero])
  exact closeStrip E S θ (K S θ) width width_pos hS
    (fun p hp s => hNice p hp s) (hK.symm ▸ hK'.1) hpoly
    (fun s hs => by rw [hK]; exact hK'.2 s hs)

theorem strip_nonzero_of_poly (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEuler : ∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s))
    (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite)
    (hpoly : polyBound (K S θ))
    (hNice : ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (θ p))
    (s : ℂ) (hs : 1 < s.re) : L s ≠ 0 := by
  obtain ⟨G,hG,hGdiff,hGNZ⟩ := continued_nonzero_of_poly E S θ hS hpoly hNice
  have he := Conjectures.Bsd.PortErEulerHalfplaneGlue E hE L G hEuler hG
    (fun z hz => ⟨hL z,hGdiff z hz⟩) s hs
  rw [he]
  exact hGNZ s hs

end StripNonzeroFromPoly
