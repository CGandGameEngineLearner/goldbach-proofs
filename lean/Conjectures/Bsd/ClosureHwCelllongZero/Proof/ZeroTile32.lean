import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroWalsh32
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Stair31
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open MeasureTheory Finset Real
open FlipHarm.Walsh FlipHarm.Walsh.ClipSteps
open Conjectures.Bsd.SeedTests.Window hiding weight

def env (t : ℝ) := 16 / (1 + |t|)
def billConstant := 4 * ∫ t, weight t * env t ^ 2

lemma env_pos (t : ℝ) : 0 < env t := by unfold env;positivity

lemma cont_weight : Continuous weight := by
  unfold weight
  exact continuous_const.add ((continuous_const.add continuous_id.abs).log
    fun x => ne_of_gt (by change 0 < 2 + |x|; positivity))

lemma env_int : Integrable (fun t => weight t * env t ^ 2) := by
  have h : Integrable (fun t : ℝ => (1+‖t‖)^(-(3/2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have ce : Continuous env := by
    unfold env
    apply Continuous.div continuous_const (continuous_const.add continuous_id.abs)
    intro t
    exact ne_of_gt (by change 0 < 1 + |t|; positivity)
  refine (h.const_mul (4*16^2 : ℝ)).mono'
    (cont_weight.mul (ce.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro t
  have hp : 0 < 1 + |t| := by positivity
  have hl := log_le_sub_one_of_pos (show 0 < √(1 + |t|) by positivity)
  rw [log_sqrt hp.le] at hl
  have hm := log_le_log (show 0 < 2+|t| by positivity)
    (show 2+|t| ≤ 2*(1+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hm
  have hw : weight t ≤ 4 * √(1 + |t|) := by
    unfold weight
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),Real.sqrt_nonneg (1+|t|)]
  have hn : 0 ≤ weight t := zero_le_one.trans (weight_one t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (sq_nonneg _)), Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right hw (sq_nonneg (env t))).trans_eq
  have eq : √(1 + |t|) / (1 + |t|)^2 = (1 + |t|)^(-(3/2:ℝ)) := by
    rw [sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hp]
    norm_num
  rw [←eq,env,div_pow]
  ring

variable {κ : Type*}

/-- The position phase is kept outside this transform. Only its modulus
enters the diagonal estimate, irrespective of the length of the window. -/
structure Tile (κ : Type*) where
  P : Palette
  B : ℝ
  b : ℝ
  a : ℕ → ℝ
  M : ℕ
  k : ℕ → κ
  m : ℝ
  ha : Monotone a
  hend : a M = b
  hb : B ≤ a 0
  hl : 0 ≤ a 0
  hu : b ≤ width

namespace Tile
variable (p : Tile κ)

lemma lo (j : ℕ) (_ : j < p.M) : p.B ≤ p.a j := p.hb.trans (p.ha (Nat.zero_le j))
lemma hi (j : ℕ) (hj : j < p.M) : p.a j ≤ p.b := (p.ha hj.le).trans_eq p.hend
lemma nn (j : ℕ) (_ : j < p.M) : 0 ≤ p.a j := p.hl.trans (p.ha (Nat.zero_le j))

def C := ShortPhase.Cumulative.coeff p.P p.B p.b p.a
def D := ShortPhase.Cumulative.dcoeff p.P p.B p.b p.a
def comb (c : ℝ → ℕ → ℂ) (f : κ → ℝ) (t : ℝ) :=
  ∑ j ∈ range p.M, c t j * ((f (p.k (j+1)) - f (p.k j) : ℝ) : ℂ)
def F (f : κ → ℝ) := ShortPhase.Cumulative.sample p.M p.a p.b (f ∘ p.k) p.P p.B
def G (f : κ → ℝ) := ShortPhase.Cumulative.dsample p.M p.a p.b (f ∘ p.k) p.P p.B
def price (f : κ → ℝ) := p.m^2 * fee (p.F f) (p.G f)

lemma bandC : Band p.M p.C env := by
  refine ⟨fun j _ => ShortPhase.Cumulative.continuous_coeff p.P p.B p.b p.a j,env_pos,?_,env_int⟩
  intro t j hj
  apply (ShortPhase.Cumulative.coeff_le p.P p.B p.b p.a (p.lo j hj) (p.hi j hj) t).trans
  exact div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (by positivity)

lemma bandD : Band p.M p.D env :=
  ⟨fun j _ => ShortPhase.Cumulative.continuous_dcoeff p.P p.B p.b p.a j,env_pos,
    fun t j hj => ShortPhase.Cumulative.dcoeff_le p.P p.B p.b p.a
      (p.lo j hj) (p.hi j hj) (p.nn j hj) p.hu t,env_int⟩

lemma derive (f : κ → ℝ) (t : ℝ) : HasDerivAt (p.F f) (p.G f t) t :=
  ShortPhase.Cumulative.sample_deriv p.M p.a p.b (f ∘ p.k) p.P p.B t

lemma contG (f : κ → ℝ) : Continuous (p.G f) :=
  ShortPhase.Cumulative.dsample_continuous p.M p.a p.b (f ∘ p.k) p.P p.B

lemma comb_cont {c : ℝ → ℕ → ℂ} (hc : Band p.M c env) (f : κ → ℝ) :
    Continuous (p.comb c f) := by
  unfold comb
  exact continuous_finsetSum _ fun j hj => (hc.cont j (mem_range.mp hj)).mul continuous_const

lemma comb_int {c : ℝ → ℕ → ℂ} (hc : Band p.M c env) (f : κ → ℝ) :
    Integrable (fun t => weight t * ‖p.comb c f t‖^2) := by
  let d (j : ℕ) : ℂ := ((f (p.k (j+1)) - f (p.k j) : ℝ) : ℂ)
  let L := ∑ j ∈ range p.M, ‖d j‖
  refine (env_int.mul_const (L^2)).mono'
    (cont_weight.mul ((p.comb_cont hc f).norm.pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro t
  have he : ‖p.comb c f t‖ ≤ env t * L := by
    unfold comb L
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc.bound t j (mem_range.mp hj)) (norm_nonneg _)
  have hw : 0 ≤ weight t := zero_le_one.trans (weight_one t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hw).trans_eq (by ring)

lemma integrable (f : κ → ℝ) :
    Integrable (fun t => weight t * density (p.F f) (p.G f) t) := by
  simp only [density,mul_add]
  exact (p.comb_int p.bandC f).add (p.comb_int p.bandD f)

lemma price_nonneg (f : κ → ℝ) : 0 ≤ p.price f :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun t =>
    mul_nonneg (zero_le_one.trans (weight_one t)) (density_nonneg _ _ _))

variable (u : κ → ℝ) {n : ℕ}

lemma bill_eq (A : Finset (Fin n)) (w : Space n) :
    Tensor.bill u p.price A w = p.m^2 *
      ((∫ t, signal p.M (u ∘ p.k) p.C A w t) + ∫ t, signal p.M (u ∘ p.k) p.D A w t) := by
  rw [← integral_add (signal_at p.bandC (u ∘ p.k) A w) (signal_at p.bandD (u ∘ p.k) A w)]
  unfold Tensor.bill price fee density
  simp only [mul_add]; rfl

lemma bill_int (A : Finset (Fin n)) : Integrable (Tensor.bill u p.price A) (gaussian n) := by
  rw [funext (p.bill_eq u A)]
  exact ((signal_mean p.bandC (u ∘ p.k) A).add (signal_mean p.bandD (u ∘ p.k) A)).const_mul _

lemma bill_mean (A : Finset (Fin n)) :
    Tensor.billMean u p.price A = p.m^2 *
      (mean p.M (u ∘ p.k) p.C A + mean p.M (u ∘ p.k) p.D A) := by
  unfold Tensor.billMean
  simp_rw [p.bill_eq u A]
  rw [integral_const_mul,integral_add (signal_mean p.bandC (u ∘ p.k) A) (signal_mean p.bandD (u ∘ p.k) A)]
  unfold mean
  ring

theorem bill_sum (hr : Monotone (u ∘ p.k)) (h₀ : 0 ≤ u (p.k 0)) (hn : 0 < n) :
    (∑ A : Finset (Fin n), (A.card:ℝ) * Tensor.billMean u p.price A) ≤
      p.m^2 * billConstant := by
  have h := add_le_add (response_fee p.bandC hr h₀ hn) (response_fee p.bandD hr h₀ hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.trans_eq (by unfold billConstant;ring : _ = billConstant)) (sq_nonneg p.m))
  rw [← sum_add_distrib,mul_sum]
  exact le_of_eq (sum_congr rfl fun A _ => by rw [p.bill_mean];ring)
end Tile

end FlipHarm.Conductor.ZeroSquare
end
