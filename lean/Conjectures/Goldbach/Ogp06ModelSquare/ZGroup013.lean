import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup012

-- Light
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n k N q : ℕ} {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {C R X t : ℝ}

lemma budget_rate [NeZero n] (hn : (n:ℝ) ≤ N*R^2)
    (ha : Regular n k (R*C) a) (hb : Regular n k (R*C) b) (hr : 2 ≤ R) (ht : |t| ≤ R)
    (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    ‖heat k a b (height (baseY X) (cone t)) - main k a b‖ ≤ expense/R^3 := by
  have h0 : 0 < R := by linarith
  have hi : 2 ≤ R^3 := hr.trans (le_self_pow₀ (by linarith) (by decide))
  have hd : 0 ≤ diskCost k (R*C) (margin R) := by unfold diskCost cost margin; positivity
  have hl : 0 ≤ riseCost k (R*C) (margin R) := by unfold riseCost cost margin; positivity
  have he : 0 ≤ N*R^2*riseCost k (R*C) (margin R) := by positivity
  have hn' : 0 ≤ N*R^2 := by positivity
  have he' := mul_le_mul_of_nonneg_right hn hl
  refine (heat_rate ha hb (margin_pos R) (cone_bound ht) (A := budget k N C R)
    ?_ ?_ ?_ ?_ (by unfold baseY; positivity) hy).trans
    (div_le_div_of_nonneg_left expense_pos.le (by positivity) ?_) <;> unfold budget <;> linarith

def lead (k : ℕ) (a : ℕ → ℂ) := ((4:ℂ)*π)^k * main k a a
def scaleCost (k : ℕ) := (4*π)^k * expense

lemma pulse_est [NeZero n] (hn : (n:ℝ) ≤ N*R^2)
    (ha : Regular n k (R*C) a) (hb : Regular n k (R*C) b)
    (W : ℕ → ℂ) (hw : ∀ m : ℕ, (m:ℂ)^(k-1) * W m = a m * conj (b m))
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t W) ∧
    ‖(hzeta t)^k * amp k X t W - ((4:ℂ)*π)^k * main k a b‖ ≤ scaleCost k/R^3 := by
  have h := conic_sum ha.summ hb.summ hb.bound hx t W hw
  refine ⟨(summable_mul_left_iff (pow_ne_zero k (hzeta_ne t))).mp h.summable,?_⟩
  rw [amp,← tsum_mul_left,h.tsum_eq,← mul_sub,norm_mul,norm_pow,
    show ‖(4:ℂ)*π‖ = 4*π by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le];norm_num,
    scaleCost,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (budget_rate hn ha hb hr ht hx hy) (by positivity)

lemma plain_est (f : Form N k χ a) (hC : Moderate k C (series a))
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t (plain k a)) ∧
    ‖(hzeta t)^k * amp k X t (plain k a) - lead k a‖ ≤ scaleCost k/R^3 := by
  have : NeZero N := ⟨f.level.ne'⟩
  have ha := form_regular f (hC.mono (le_mul_of_one_le_left hC.pos.le
    (by linarith : 1 ≤ R))) dvd_rfl
  exact pulse_est (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀
    (by linarith : 1 ≤ R))) ha ha _ (wt_mul f) hr ht hx hy

lemma twist_est [NeZero q] (f : Form N k χ a) (hC : Moderate k C (series a))
    (h : ¬ CM a) (ψ : DirichletCharacter ℂ q) (hne : ψ ≠ 1) (hq : (q:ℝ) ≤ R)
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t (twisted k a ψ)) ∧
    ‖amp k X t (twisted k a ψ)‖ ≤ scaleCost k/R^3 := by
  have : NeZero (N*q^2) := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have hn : ((N*q^2:ℕ):ℝ) ≤ N*R^2 := by push_cast;gcongr
  have hd := mul_le_mul_of_nonneg_right hq hC.pos.le
  obtain ⟨h1,h2⟩ := pulse_est hn ((both f hC (q := q) dvd_rfl).mono hd)
    ((twist_regular f hC ψ dvd_rfl).mono hd) (twisted k a ψ)
    (fun m => by rw [twisted,← mul_assoc,wt_mul f,twist,map_mul,mul_assoc]) hr ht hx hy
  rw [main_zero f h ψ hne,mul_zero,sub_zero,norm_mul,norm_pow] at h2
  exact ⟨h1,(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hzeta_ge t))).trans h2⟩

end DM
end

-- Lead
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {C R X t : ℝ}

def mass (k : ℕ) (a : ℕ → ℂ) := (lead k a).re / (k-1).factorial

lemma lead_eq (f : Form N k χ a) : lead k a = mass k a * (↑(k-1).factorial:ℂ) := by
  obtain ⟨C,hC⟩ := form_bound f
  have : NeZero N := ⟨f.level.ne'⟩
  have hh := form_regular f hC dvd_rfl
  have he : conj (main k a a) = main k a a := by
    have h := main_real (one_pow 2 : (1:DirichletCharacter ℂ 1)^2 = 1) hh
      (by rw [twist_one];exact hh)
    rwa [twist_one] at h
  have hc : conj (lead k a) = lead k a := by
    rw [lead,map_mul,map_pow,map_mul,Complex.conj_ofReal,map_ofNat,he]
  rw [mass,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _
    (by exact_mod_cast (Nat.factorial_ne_zero (k-1)))]
  exact (Complex.conj_eq_iff_re.mp hc).symm

lemma mass_pos (f : Form N k χ a) : 0 < mass k a := by
  have : NeZero N := ⟨f.level.ne'⟩
  obtain ⟨C,h⟩ := form_bound f
  have hf := form_regular f h dvd_rfl
  obtain ⟨c,hc,he⟩ := f.wave.lineLower
  have hm : c ≤ (main k a a).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (heat_limit hf hf)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [Function.comp_apply,self_heat f ht.1,Complex.ofReal_re]
    exact (div_le_iff₀' (pow_pos ht.1 k)).mp (he t ht.1 ht.2)
  rw [mass,lead,show ((4:ℂ)*π)^k = (↑((4*π)^k:ℝ):ℂ) by push_cast;rfl,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact div_pos (mul_pos (by positivity) (hc.trans_le hm)) (by positivity)

lemma shifted_est (f : Form N k χ a) (hC : Moderate k C (series a))
    {B : ℝ}
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R))
    (he : ‖gammaModel (k-1) (beamQ X t) - (↑(k-1).factorial:ℂ)‖ ≤ B/R^3) :
    ‖amp k X t (plain k a) - mass k a * amp k X t 1‖ ≤
      (scaleCost k + mass k a * B)/R^3 := by
  have h1 := (plain_est f hC hr ht hx hy).2
  have h2 := flat_amp (show 1 ≤ k by have := f.weight;omega) hx t
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hzeta_ge t) (n := k))) ?_
  rw [← norm_pow,← norm_mul,mul_sub,mul_left_comm _ (mass k a:ℂ),h2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lead k a) _).trans ?_
  rw [add_div,mul_div_assoc]
  refine add_le_add h1 ?_
  rw [lead_eq f,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_pos f).le,
    norm_sub_rev]
  exact mul_le_mul_of_nonneg_left he (mass_pos f).le

end DM
end

-- Effective
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k : ℕ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {C R X : ℝ}

def Accurate (k : ℕ) (R X : ℝ) (W : ℕ → ℂ) (c : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ R → Summable (pulse k X t W) ∧
    ‖amp k X t W - c * amp k X t 1‖ ≤ 1/R

theorem effective (f : Form N k χ a) (h : ¬ CM a) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^d ≤ X →
      Accurate k R X (plain k a) (mass k a) ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → (q:ℝ) ≤ R →
        Accurate k R X (twisted k a ψ) 0 := by
  obtain ⟨C,hC⟩ := form_bound f
  obtain ⟨d,hd⟩ := budget_radius k N hC.pos.le
  obtain ⟨B,δ,hB,hδ,he⟩ := gammaModel_rate (k-1)
  have hm := mass_pos f
  have hs : 0 < scaleCost k := by unfold scaleCost; have := expense_pos; positivity
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 2,eventually_ge_atTop
    (scaleCost k + mass k a * (2*B)),eventually_gt_atTop (2/δ)] with R hR hr hu hv X hX
  have hr0 : 0 < R := by linarith
  obtain ⟨h4,hy⟩ := hR X hX
  have hx : 0 < X := lt_of_lt_of_le (by positivity) h4
  have hu' : (scaleCost k + mass k a * (2*B))/R^3 ≤ 1/R := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith [mul_le_mul_of_nonneg_right hu hr0.le,
      show R^2 ≤ R^3 from pow_le_pow_right₀ (by linarith) (by decide)]
  constructor
  · intro t ht
    refine ⟨(plain_est f hC hr ht hx hy).1, (shifted_est f hC hr ht hx hy ?_).trans hu'⟩
    have hq : ‖beamQ X t‖ ≤ 2/R^3 := by
      refine (beamQ_le hx ht).trans ?_
      rw [div_le_div_iff₀ hx (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1+R ≤ 2*R)
        (pow_nonneg hr0.le 3)]
    have ht' : ‖beamQ X t‖ < δ := hq.trans_lt (lt_of_le_of_lt
      (div_le_div_of_nonneg_left (by norm_num) hr0 (le_self_pow₀ (by linarith) (by decide)))
      ((div_lt_iff₀' hr0).mpr ((div_lt_iff₀ hδ).mp hv)))
    refine (he _ ht').trans ?_
    rw [mul_comm (2:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq hB.le
  · intro q _ ψ hne hq t ht
    obtain ⟨h1,h2⟩ := twist_est f hC h ψ hne hq hr ht hx hy
    rw [Complex.ofReal_zero,zero_mul,sub_zero]
    exact ⟨h1,h2.trans ((div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ mass k a * (2*B))) (by positivity)).trans hu')⟩

end DM
end

-- Fejer
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def expi (x : ℝ) := ph (2*π*x)
def dirichlet (P : ℕ) (x : ℝ) := ∑ j ∈ range P, expi (j*x)
def fejer (P : ℕ) (x : ℝ) := ‖dirichlet P x‖^2 / (P:ℝ)^2

lemma expi_add (x y : ℝ) : expi (x+y) = expi x * expi y := by
  rw [expi,expi,expi,mul_add,ph_add]

lemma expi_neg (x : ℝ) : expi (-x) = conj (expi x) := by
  simp only [expi,ph,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.ofReal_neg,neg_mul]

lemma expi_norm (x : ℝ) : ‖expi x‖ = 1 := ph_norm _

lemma expi_zero : expi 0 = 1 := by simp [expi,ph]

lemma expi_nat (x : ℝ) (n : ℕ) : expi (n*x) = expi x ^ n := by
  unfold expi ph
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma expi_one (x : ℝ) : expi (x+1) = expi x := by
  have h : expi 1 = 1 := by
    rw [expi,ph,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  rw [expi_add,h,mul_one]

lemma expi_gap_small {x : ℝ} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖expi x-1‖ := by
  rw [expi,ph,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*x/2 = π*x by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.mul_abs_le_abs_sin (x := π*x) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at h
  linarith

lemma expi_gap {x δ : ℝ} (hx : |x| ≤ 3/4) (hδ : δ ≤ 1/4) (hd : δ ≤ |x|) :
    4*δ ≤ ‖expi x-1‖ := by
  rcases le_or_gt |x| (1/2) with he|he
  · exact (by linarith : 4*δ ≤ 4*|x|).trans (expi_gap_small he)
  rw [abs_le] at hx
  rcases lt_abs.mp he with he|he
  · have h : |x-1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [show expi (x-1) = expi x by rw [← expi_one (x-1),sub_add_cancel]] at e
    linarith [neg_le_abs (x-1)]
  · have h : |x+1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [expi_one] at e
    linarith [le_abs_self (x+1)]

lemma dirichlet_mul (P : ℕ) (x : ℝ) :
    ‖dirichlet P x‖ * ‖expi x - 1‖ ≤ 2 := by
  simp only [dirichlet,expi_nat,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,expi_norm,one_pow,norm_one]; norm_num)

lemma fejer_nn (P : ℕ) (x : ℝ) : 0 ≤ fejer P x := by unfold fejer; positivity

lemma fejer_far {x δ : ℝ} (P : ℕ) (hx : |x| ≤ 3/4) (h0 : 0 < δ)
    (hδ : δ ≤ 1/4) (hd : δ ≤ |x|) :
    fejer P x ≤ (1/δ)^2 / (P:ℝ)^2 := by
  have he : ‖dirichlet P x‖ ≤ 1/δ := by
    rw [le_div_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left (expi_gap hx hδ hd)
      (norm_nonneg (dirichlet P x)),dirichlet_mul P x]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)

lemma fejer_expand (P : ℕ) (x : ℝ) :
    (fejer P x:ℂ) =
      (∑ i ∈ range P, ∑ j ∈ range P, expi (((i:ℝ)-j)*x)) / (P:ℂ)^2 := by
  rw [fejer,Complex.ofReal_div,Complex.ofReal_pow (P:ℝ),Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,dirichlet]
  rw [map_sum,sum_mul]
  simp only [mul_sum,sub_mul]
  simp only [sub_eq_add_neg,expi_add,expi_neg]


variable {P : ℕ} [NeZero P]

lemma expi_cell (i j : ℕ) (l : ZMod P) :
    expi (((j:ℝ)-i)*(l.val/P)) = ZMod.stdAddChar (l*((j:ZMod P)-(i:ZMod P))) := by
  have h := ZMod.stdAddChar_coe (N := P) ((l.val:ℤ)*((j:ℤ)-i))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h,expi,ph]
  push_cast
  congr 1
  ring

lemma expi_sum {i j : ℕ} (hi : i ∈ range P) (hj : j ∈ range P) (x : ℝ) :
    (∑ l : ZMod P, expi (((i:ℝ)-j)*(x-l.val/P))) = if i = j then (P:ℂ) else 0 := by
  have he (l : ZMod P) : expi (((i:ℝ)-j)*(x-l.val/P)) =
      expi (((i:ℝ)-j)*x) * ZMod.stdAddChar (l*((j:ZMod P)-(i:ZMod P))) := by
    rw [← expi_cell,← expi_add]
    congr 1;ring
  simp_rw [he]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),ZMod.card]
  have iff' : (j:ZMod P)-(i:ZMod P) = 0 ↔ i = j := by
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hj),
      Nat.mod_eq_of_lt (mem_range.mp hi),eq_comm]
  simp only [iff']
  split
  next h => simp [h,expi_zero]
  next => simp

lemma fejer_one (P : ℕ) [NeZero P] (x : ℝ) :
    ∑ l : ZMod P, fejer P (x-l.val/P) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [fejer_expand]
  rw [← sum_div,sum_comm]
  have he (i : ℕ) (hi : i ∈ range P) :
      ∑ l : ZMod P, ∑ j ∈ range P, expi (((i:ℝ)-j)*(x-l.val/P)) = P := by
    rw [sum_comm]
    exact (sum_congr rfl fun j hj => expi_sum hi hj x).trans (by simp [hi])
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,← sq,div_self (by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne P))]

end DM
end

-- Blur
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def mesh {P : ℕ} (S : ℝ) (l : ZMod P) := S * ((l.val:ℝ)/P - 1/4)
def corner (S x : ℝ) := x/S+1/4
def blur (P : ℕ) [NeZero P] (S : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ l : ZMod P, F (mesh S l) * fejer P (corner S x - l.val/P)

structure Test (S : ℝ) (F : ℝ → ℝ) : Prop where
  range : ∀ x, F x ∈ Set.Icc (0:ℝ) 1
  lip : ∀ x y, |F x - F y| ≤ S * |x-y|

variable {P : ℕ} [NeZero P] {S x : ℝ} {F : ℝ → ℝ}

lemma blur_value (P : ℕ) [NeZero P] (S : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    F x - blur P S F x =
    ∑ l : ZMod P, (F x - F (mesh S l)) * fejer P (corner S x - l.val/P) := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,fejer_one,mul_one,blur]

lemma Test.blur_le (h : Test S F) (P : ℕ) [NeZero P] (x : ℝ) :
    |F x - blur P S F x| ≤ 1 := by
  rw [blur_value]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g :=
    fun l : ZMod P => fejer P (corner S x - l.val/P)) (fun l _ => ?_)).trans
      (fejer_one _ _).le)
  rw [abs_mul,abs_of_nonneg (fejer_nn _ _)]
  exact mul_le_of_le_one_left (fejer_nn _ _) (abs_sub_le_iff.mpr
    ⟨by linarith [(h.range x).2,(h.range (mesh S l)).1],
      by linarith [(h.range x).1,(h.range (mesh S l)).2]⟩)

lemma Test.local_error (h : Test S F) (hs : 2 ≤ S) (hx : 0 ≤ x)
    (hu : x ≤ S/2) (l : ZMod P) :
    |F x - F (mesh S l)| * fejer P (corner S x - l.val/P) ≤
      (1/S) * fejer P (corner S x - l.val/P) + (S^3)^2/(P:ℝ)^2 := by
  let u := corner S x - l.val/P
  have h0 : 0 < S := by linarith
  have hp : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  have hk := fejer_nn P u
  by_cases he : |u| < 1/S^3
  · have h1 : |F x - F (mesh S l)| ≤ 1/S := by
      refine (h.lip _ _).trans ?_
      rw [show x - mesh S l = S*u by unfold u corner mesh;field_simp;ring,
        abs_mul,abs_of_pos h0]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.le h0.le) h0.le).trans ?_
      apply le_of_eq
      field_simp
    exact (mul_le_mul_of_nonneg_right h1 hk).trans (le_add_of_nonneg_right (by positivity))
  · have h2 : |u| ≤ 3/4 := by
      have h1 : x/S ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
      have hl : (l.val:ℝ)/P ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast l.val_lt.le)
      have hl' : 0 ≤ (l.val:ℝ)/P := by positivity
      unfold u corner
      rw [abs_le]
      constructor <;> linarith [div_nonneg hx h0.le]
    have hd : 1/S^3 ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 3])
    have h3 := fejer_far P h2 (by positivity) hd (not_lt.mp he)
    rw [one_div_one_div] at h3
    refine le_trans (mul_le_of_le_one_left hk ?_) (h3.trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hk)))
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h.range x).1,(h.range x).2,(h.range (mesh S l)).1,
      (h.range (mesh S l)).2]

lemma Test.near (h : Test S F) (hs : 2 ≤ S) (hx : 0 ≤ x) (hu : x ≤ S/2)
    (hp : S^7 ≤ (P:ℝ)) : |F x - blur P S F x| ≤ 2/S := by
  have hS : 0 < S := by linarith
  have hP : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  rw [blur_value]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun l : ZMod P =>
    (1/S) * fejer P (corner S x - l.val/P) + (S^3)^2/(P:ℝ)^2)
    (fun l _ => by rw [abs_mul,abs_of_nonneg (fejer_nn _ _)]; exact h.local_error hs hx hu l)).trans ?_)
  rw [sum_add_distrib,← mul_sum,fejer_one,mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp
  linarith


def ramp (S b x : ℝ) := max 0 (min 1 (1 + S*(b-x)))

lemma ramp_test (hs : 0 ≤ S) (b : ℝ) : Test S (ramp S b) := by
  refine ⟨fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,fun x y => ?_⟩
  unfold ramp
  have hn := mul_nonneg hs (abs_nonneg (x-y))
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hn)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)))
  rw [show 1+S*(b-x)-(1+S*(b-y)) = S*(y-x) by ring,abs_mul,abs_of_nonneg hs,abs_sub_comm]

lemma ramp_one {b : ℝ} (hs : 0 ≤ S) (hx : x ≤ b) : ramp S b x = 1 := by
  rw [ramp,min_eq_left (le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hx))),
    max_eq_right zero_le_one]

lemma ramp_zero {b : ℝ} (hs : 0 < S) (hx : b+1/S ≤ x) : ramp S b x = 0 := by
  have h := (div_le_iff₀ hs).mp (by linarith : 1/S ≤ x-b)
  rw [ramp,max_eq_left (min_le_of_right_le (by linarith))]

end DM
end

-- Signal
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Small (a : ℕ → ℂ) (u : ℝ) := Summable a ∧ ‖∑' n, a n‖ ≤ u
def Signal (X R : ℝ) (D : ℕ → ℂ) :=
  ∀ t : ℝ, |t| ≤ R → Small (fun m => D m * ph (t*(m/X))) (1/R)

variable {S R X u v : ℝ} {a D : ℕ → ℂ} {P : ℕ} [NeZero P]

lemma Small.mono (h : Small a u) (he : u ≤ v) : Small a v := ⟨h.1,h.2.trans he⟩

lemma Small.mul (h : Small a u) (c : ℂ) :
    Small (fun m => a m * c) (u * ‖c‖) := by
  refine ⟨h.1.mul_right c,?_⟩
  rw [tsum_mul_right,norm_mul]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg c)

lemma Small.sum {ι : Type*} {f : ι → ℕ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Small (f i) u) :
    Small (fun m => ∑ i ∈ s, f i m) (s.card * u) := by
  have he := hasSum_sum (fun i hi => (h i hi).1.hasSum)
  refine ⟨he.summable,?_⟩
  rw [he.tsum_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => u)
    (fun i hi => (h i hi).2)).trans ?_)
  simp

omit [NeZero P] in
lemma Signal.phase (h : Signal X R D) (hs : 1 ≤ S)
    (hp : 8*(P:ℝ) ≤ R) {i j : ℕ} (hi : i ∈ range P) (hj : j ∈ range P) (a : ℝ) :
    Small (fun m => D m * expi (((i:ℝ)-j)*(corner S (m/X)-a))) (1/R) := by
  let t := 2*π*((i:ℝ)-j)/S
  have hS : 0 < S := zero_lt_one.trans_le hs
  have ht : |t| ≤ R := by
    have h1 : (i:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hi).le
    have h2 : (j:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hj).le
    have h3 : |(i:ℝ)-j| ≤ P := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    unfold t
    rw [abs_div,abs_mul,abs_of_pos hS,abs_of_pos (by positivity : 0 < 2*π)]
    exact (div_le_self (by positivity) hs).trans ((mul_le_mul (by linarith [Real.pi_lt_four])
      h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).trans hp)
  have he := (h t ht).mul (expi (((i:ℝ)-j)*(1/4-a)))
  rw [expi_norm,mul_one] at he
  convert he using 1
  funext m
  simp only [mul_assoc,DM.expi,← ph_add]
  unfold corner t
  congr 2
  ring

lemma Signal.cell (h : Signal X R D) (hs : 1 ≤ S) (hp : 8*(P:ℝ) ≤ R) (a : ℝ) :
    Small (fun m => D m * (fejer P (corner S (m/X)-a):ℂ)) (1/R) := by
  let f (i j m : ℕ) := D m * expi (((i:ℝ)-j)*(corner S (m/X)-a))
  have h1 (i : ℕ) (hi : i ∈ range P) := Small.sum (f := f i)
    (s := range P) (fun j hj => h.phase hs hp hi hj a)
  have h2 := (Small.sum (f := fun i m => ∑ j ∈ range P, f i j m)
    (s := range P) h1).mul (((P:ℂ)^2)⁻¹)
  have hP : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  rw [card_range,norm_inv,norm_pow,Complex.norm_natCast,
    show (P:ℝ)*(P*(1/R))*((P:ℝ)^2)⁻¹ = 1/R by field_simp] at h2
  simpa only [fejer_expand,div_eq_mul_inv,← mul_assoc,mul_sum,f] using h2

lemma Signal.test (h : Signal X R D) (hs : 1 ≤ S) (hp : 8*(P:ℝ) ≤ R)
    {F : ℝ → ℝ} (hf : Test S F) :
    Small (fun m => D m * (blur P S F (m/X):ℂ)) ((P:ℝ)/R) := by
  have h0 : 0 ≤ R := le_trans (by positivity) hp
  let g (l : ZMod P) (m : ℕ) :=
    D m * (fejer P (corner S (m/X)-l.val/P):ℂ) * F (mesh S l)
  have hg (l : ZMod P) : Small (g l) (1/R) := by
    refine ((h.cell hs hp (l.val/P)).mul _).mono ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (hf.range _).1]
    exact mul_le_of_le_one_right (by positivity) (hf.range _).2
  have h1 := Small.sum (s := univ) (f := g) fun i _ => hg i
  rw [card_univ,ZMod.card,← div_eq_mul_one_div] at h1
  convert h1 using 1
  funext m
  rw [blur,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i _ => by unfold g;rw [Complex.ofReal_mul];ring

end DM
end
