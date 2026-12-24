import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA

/- The frozen Layout.Bound quantifies c over all reals, independently of
   the layout and of the constant on the right. We first show what this
   entails by testing one fixed off-diagonal pair. -/
noncomputable section
namespace AirCheck
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.Assembly
open MeasureTheory

def xx : Fin 2 → ℝ := ![0,200]

lemma apart : Window.Separated Finset.univ xx := by
  constructor
  · intro i _ j _ ne
    fin_cases i <;> fin_cases j <;> norm_num [xx] at *
  · intro i _ j _ k _ ne a b ha hb _
    have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [lt_abs]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at ne <;> norm_num [xx] <;>
      first | left; linarith | right; linarith

def pal : Window.Palette :=
  ⟨1,by decide,fun _ => 1,measurable_const,1,fun x => ⟨zero_lt_one,le_rfl⟩,
    Measure.dirac 0,inferInstance⟩
def testLayout : Layout Empty Unit where
  d := ⟨false,1,1,by decide,zero_lt_one,le_rfl⟩
  slot := fun i => i.elim
  edge := fun _ => ⟨2,Nat.prime_two⟩
  Legal := fun _ => True

lemma unbounded (f : Fin 2 → Fin 2 → ℝ) (B : ℝ)
    (h : ∀ c : ℝ, Window.off Finset.univ (fun _ => 1 : Fin 2 → ℝ)
      (fun i j => f i j + (Window.width ^ 2 * c - (1 : ℝ)⁻¹ / 4)) ≤ B) : False := by
  have u := h (100 * (B - f 0 1 - f 1 0 + 1) / 2)
  have pairs : (Finset.univ : Finset (Fin 2)).offDiag = {(0,1),(1,0)} := by decide
  rw [Window.off,pairs,Finset.sum_insert (by decide),Finset.sum_singleton] at u
  norm_num [Window.width] at u
  linarith

lemma noBudget {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℝ}
    {G : Gear r} {R : Window.Tracks S θ} {χ : Window.Color} {K : ℝ}
    (h : Budget G R χ K) : False := by
  have hL := h Empty Unit testLayout trivial
  let a : Fin 2 → Window.Style := fun _ => (0,0)
  let f := fun i j => pal.sortedScore 1 R χ 0 0 (xx i) (xx j)
    (Window.mark false false false) 0 (a i,a j)
  have box : ∀ i ∈ (Finset.univ : Finset (Fin 2)), xx i ∈ Set.Icc (0:ℝ) 200 := by
    intro i _
    fin_cases i <;> norm_num [xx]
  exact unbounded f ((K * (1 + G.charge) * (1 + 200 ^ 2)) *
    ∑ _i : Fin 2, (1:ℝ) ^ 2) (fun c => hL pal false 1 200 c 0 0 2 Finset.univ xx
      (fun _ => 1) (fun _ => false) 0 a zero_lt_one (by norm_num [pal]) box apart
      (fun _ => zero_lt_one))
end AirCheck
end

/- The gear quantifier is nonempty. With m = r and v = 1 the gain is
   a difference of two smooth functions of the squared shear at zero. -/
noncomputable section
namespace AirCheck
open Real Filter Topology
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.Assembly

def F (x c t : ℝ) := arcosh (max 1 (cosh x + c / 2 * t)) ^ 2
lemma F0 (x c : ℝ) (hx : 0 < x) : F x c 0 = x ^ 2 := by
  rw [F,mul_zero,add_zero,max_eq_right (Real.one_le_cosh _),Real.arcosh_cosh hx.le]

lemma arcDF {f : ℝ → ℝ} {x c : ℝ} (hx : 0 < x) (f0 : f 0 = cosh x)
    (df : HasDerivAt f (c/2) 0) :
    HasDerivAt (arcosh ∘ f) ((sinh x)⁻¹ * (c/2)) 0 := by
  have pos : 1 < f 0 := by rw [f0];exact Real.one_lt_cosh.mpr hx.ne'
  have h := (Real.hasDerivAt_arcosh pos).comp 0 df
  rwa [f0, ← Real.sinh_arcosh (Real.one_le_cosh x),Real.arcosh_cosh hx.le] at h

lemma squareDF {f : ℝ → ℝ} {x c : ℝ} (fx : f 0 = x)
    (d : HasDerivAt f ((sinh x)⁻¹ * (c/2)) 0) :
    HasDerivAt (fun t => (f t)^2) (x * c / sinh x) 0 := by
  have h := d.pow 2
  rw [fx] at h
  convert h using 1
  norm_num
  ring

lemma DF (x c : ℝ) (hx : 0 < x) : HasDerivAt (F x c) (x * c / sinh x) 0 := by
  let f := fun t : ℝ => cosh x + c / 2 * t
  have df : HasDerivAt f (c/2) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).const_mul (c/2)).const_add (cosh x))
  have f0 : f 0 = cosh x := by simp [f]
  have pos : 1 < f 0 := by rw [f0];exact Real.one_lt_cosh.mpr hx.ne'
  have h0 : (arcosh ∘ f) 0 = x := by rw [Function.comp_apply,f0,arcosh_cosh hx.le]
  apply (squareDF h0 (arcDF hx f0 df)).congr_of_eventuallyEq
  filter_upwards [df.continuousAt.eventually (lt_mem_nhds pos)] with t ht
  change arcosh (max 1 (f t)) ^ 2 = arcosh (f t) ^ 2
  rw [max_eq_right (le_of_lt ht)]

def diff (t : ℝ) := F 1 1 t - F (1/2) (exp (-(1/2))) t
def delta := (1:ℝ) * 1 / sinh 1 - (1/2) * exp (-(1/2)) / sinh (1/2)

lemma delta_pos : 0 < delta := by
  have h : 0 < sinh (1/2) := Real.sinh_pos_iff.mpr (by norm_num)
  have h' : 0 < sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  have he : exp (-(1/2)) * cosh (1/2) < 1 := by
    rw [Real.cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add]
    have hs : exp (-(1/2) + -(1/2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [neg_add_cancel,exp_zero]
    linarith
  have h2 : sinh 1 = 2 * sinh (1 / 2) * cosh (1 / 2) := by
    rw [← Real.sinh_two_mul];norm_num
  unfold delta
  rw [sub_pos,div_lt_div_iff₀ h h',h2]
  nlinarith [mul_lt_mul_of_pos_right he h]

lemma near_zero : ∀ᶠ k : ℝ in 𝓝 0,
    delta / 2 * k ^ 2 ≤ diff (k^2) - 3/4 := by
  have d : HasDerivAt diff delta 0 := (DF 1 1 (by norm_num)).sub
    (DF (1/2) (exp (-(1/2))) (by norm_num))
  have zero : diff 0 = 3/4 := by
    unfold diff;rw [F0 _ _ (by norm_num),F0 _ _ (by norm_num)];norm_num
  have slope := d.tendsto_slope_zero.eventually (lt_mem_nhds
    (show delta/2 < delta by linarith [delta_pos]))
  rw [eventually_nhdsWithin_iff] at slope
  have tend : Tendsto (fun k : ℝ => k^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  filter_upwards [tend.eventually slope] with k hk
  by_cases h : k = 0
  · simp [h,zero]
  have hp : 0 < k^2 := sq_pos_of_ne_zero h
  have hh : delta / 2 < (k^2)⁻¹ * (diff (0 + k^2) - diff 0) := hk hp.ne'
  rw [zero_add,zero,← div_eq_inv_mul] at hh
  exact ((lt_div_iff₀ hp).mp hh).le
end AirCheck
end

noncomputable section
namespace AirCheck
open Real
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.Assembly

lemma normalize (a b c t : ℝ) :
    (exp a + exp b + exp c * t) / (2 * exp ((a + b)/2)) =
    cosh ((b - a)/2) + exp (c - (a + b)/2) / 2 * t := by
  rw [Real.cosh_eq,add_div,add_div]
  have ratio (x y : ℝ) : exp x / (2 * exp y) = exp (x-y) / 2 := by
    rw [exp_sub];ring
  rw [ratio,ratio,show exp c * t / (2 * exp ((a+b)/2)) =
    exp (c - (a+b)/2) / 2 * t by rw [exp_sub];ring]
  rw [show a - (a + b) / 2 = -((b-a)/2) by ring,
    show b - (a + b) / 2 = (b-a)/2 by ring]
  ring
lemma one (k : ℝ) :
    SPD.dsq (SPD.hv 1 0 k) (SPD.hv 0 1 0) =
      2 * arcosh (max 1 (cosh 1 + 1 / 2 * k^2)) ^ 2 := by
  unfold SPD.dsq SPD.hv
  norm_num [sub_eq_add_neg,Real.cosh_eq]
  congr 4
  ring
lemma two (k : ℝ) :
    SPD.dsq (SPD.hv 1 0 k) (SPD.hv 1 1 0) =
      2 * ((1/2)^2 + arcosh (max 1 (cosh (1/2) + exp (-(1/2)) / 2 * k^2)) ^ 2) := by
  have a := normalize 0 1 0 (k^2)
  norm_num at a
  unfold SPD.dsq SPD.hv
  norm_num
  rw [a]
lemma three :
    SPD.dsq (SPD.hv 1 1 0) (SPD.hv 0 1 0) = 1 := by
  have a := normalize (-1) 0 0 0
  norm_num at a
  unfold SPD.dsq SPD.hv
  norm_num
  rw [a,max_eq_right (Real.one_le_cosh _),
    Real.arcosh_cosh (by norm_num)]
  norm_num
end AirCheck
end

noncomputable section
namespace AirCheck
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.Assembly

lemma gain_formula (r k : ℝ) (h : 0 < r) :
    Param.gain r r 1 k = r * (diff (k^2) - 3/4) := by
  simp only [Param.gain,Param.x,Param.y,Param.shear,Param.dsq,Param.row,div_self h.ne',
    zero_add,one,two,three,diff,F]
  ring

lemma gear (z : Archive) : Nonempty (Gear z.rankR) := by
  have pos := z.rankR_pos
  have ge : 1 ≤ z.rankR := by
    unfold Archive.rankR
    exact_mod_cast z.E.r_pos
  refine ⟨⟨z.rankR,ge,1,z.rankR * (delta/2),mul_pos pos (half_pos delta_pos),?_⟩⟩
  filter_upwards [near_zero] with k hk
  rw [gain_formula _ _ pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk pos.le

theorem not_air (z : Archive) : ¬ AirBudget z := by
  intro air
  obtain ⟨G⟩ := gear z
  obtain ⟨_,_,_,h,_⟩ := air G
  exact noBudget h
end AirCheck
end

theorem Conjectures.Bsd.ClosureErAirBudgetCellTests : (Conjectures.Bsd.ErUpperMegaA.Targets.AirBudgetDeliversCellTests) := by
  intro z air
  exact (AirCheck.not_air z air).elim
