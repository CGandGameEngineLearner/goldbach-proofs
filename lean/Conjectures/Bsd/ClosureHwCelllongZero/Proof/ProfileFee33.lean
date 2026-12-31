import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Corr33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Row33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window FlipHarm.Conductor.ZeroSquare
open DirectBank Cumulative MeasureTheory Finset Filter Topology
open FlipHarm.Walsh
variable {ι κ : Type*}

lemma point_fee33 (u : κ → ℝ) (k : κ) :
    Pricing u (fun f => (f k)^2) 2 := by
  refine ⟨fun f => sq_nonneg _,?_,?_⟩
  · intro n _ A
    change Integrable (fun w => (factor (clip (u k)) A w)^2) (gaussian n)
    simpa only [sq] using factor_int (clip_test (u k)) (clip_test (u k)) A
  · intro n hn
    have z := left_cost (fun A : Finset (Fin n) => A.card)
      (spec (clip (u k)) (clip (u k))) (approx_clip hn (u k))
    change (∑ A : Finset (Fin n), (A.card : ℝ) *
      ((∫ w, (factor (clip (u k)) A w)^2 ∂gaussian n) / (Fintype.card (Cube n) : ℝ)^2)) ≤ 2
    simpa only [spec,sq] using z

variable (P : Palette) (a : ι → Style) (M : ℕ) (f : Vertex P ι → ℝ) (i j : ι)

def stepFee33 (k : Slice P) (l : ℕ) := 8 * ((f (i,k,l+1))^2 + (f (i,k,0))^2)
def fee33 := ∑ k : Slice P, ∑ l ∈ range M, (width/M) * stepFee33 P f i k l

lemma fee_price33 (hM : 0 < M) (hn : P.n = 1) :
    Pricing (radius P a M) (fun f => fee33 P M f i) (64*width) := by
  let u := radius P a M
  have h (k : Slice P) (l : ℕ) :
      Pricing u (fun f => (width/M)*stepFee33 P f i k l) ((width/M)*(8*(2+2))) :=
    (((point_fee33 u (i,k,l+1)).add (point_fee33 u (i,k,0))).mul
      (by norm_num : (0:ℝ) ≤ 8)).mul (div_nonneg width_pos.le (Nat.cast_nonneg _))
  have k (r : Slice P) :=
    Pricing.total (range M) (fun l f => (width/M)*stepFee33 P f i r l)
      (fun _ => (width/M)*(8*(2+2))) (fun l _ => h r l)
  have v := Pricing.total (univ : Finset (Slice P))
    (fun r f => ∑ l ∈ range M, (width/M)*stepFee33 P f i r l)
    (fun _ => ∑ _l ∈ range M, (width/M)*(8*(2+2))) (fun r _ => k r)
  have e : (∑ _r : Slice P, ∑ _l ∈ range M, (width/M)*(8*(2+2))) = 64*width := by
    simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Slice,Fintype.card_fin,hn]
    have nz : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
    <;> ring
  rw [e] at v
  exact v

def cover33 (k : Slice P) (l : ℕ) :=
  Set.Ioc (start33 P (a i) k M l) (start33 P (a i) k M (l+1))

def guard33 (y : ℝ) := ∑ k : Slice P, ∑ l ∈ range M,
  (cover33 P a M i k l).indicator (fun _ => stepFee33 P f i k l) y

lemma guard_int33 : Integrable (guard33 P a M f i) := by
  unfold guard33
  refine integrable_finsetSum (univ : Finset (Slice P)) fun k _ =>
    integrable_finsetSum (range M) fun l _ => ?_
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

lemma guard_cost33 : (∫ y, guard33 P a M f i y) ≤ fee33 P M f i := by
  have hi (k : Slice P) (l : ℕ) : Integrable
      ((cover33 P a M i k l).indicator (fun _ => stepFee33 P f i k l)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  unfold guard33 fee33
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  refine sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  refine sum_le_sum fun l _ => ?_
  unfold cover33
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le (start33_mono P (a i) k M (Nat.le_succ l))]
  apply mul_le_mul_of_nonneg_right _ (by unfold stepFee33; positivity)
  have d : tileHi P (a i) k - tileLo P (a i) k ≤ width :=
    (sub_le_self _ (show 0 ≤ tileLo P (a i) k from le_max_right _ _)).trans (min_le_right _ _)
  have e := div_le_div_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) M)
  unfold start33
  push_cast
  linarith only [e]

lemma guard_bound33 (hM : 0 < M) (y : ℝ) :
    (profile P a M i f y)^2 ≤ guard33 P a M f i y := by
  classical
  have pos (k : Slice P) (l : ℕ) : 0 ≤
      (cover33 P a M i k l).indicator (fun _ => stepFee33 P f i k l) y :=
    Set.indicator_nonneg (fun _ _ => by unfold stepFee33; positivity) _
  by_cases hy : y ∈ band
  case neg =>
    rw [profile_out P a M i hy,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun k _ => sum_nonneg fun l _ => pos k l
  obtain ⟨k,hk,_⟩ := tile33_unique P (a i) hy
  have yk : y ∈ Set.Ioc (start33 P (a i) k M 0) (start33 P (a i) k M M) := by
    rwa [start33_zero,start33_last P (a i) k hM]
  obtain ⟨l,hl,yl⟩ := locate M _ (start33_mono P (a i) k M) yk
  unfold guard33
  refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun l _ => pos k l) (mem_univ k))
  refine le_trans ?_ (single_le_sum (fun l _ => pos k l) (mem_range.mpr hl))
  rw [Set.indicator_of_mem (show y ∈ cover33 P a M i k l from yl),
    profile_here P a M i k hk,part,← tile33_f P (a i) k hk]
  let g := fun r : ℕ => f (i,k,r) - f (i,k,0)
  have eq : stair M (start33 P (a i) k M) (tileHi P (a i) k) (fun r => f (i,k,r)) y =
      stair M (start33 P (a i) k M) (tileHi P (a i) k) g y := by
    unfold stair g
    simp only [sub_sub_sub_cancel_right]
  rw [eq,stair_inside M _ _ g (start33_mono P (a i) k M)
    (start33_last P (a i) k hM) (by simp [g]) hl yl,mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P.f_pos _).le (P.f_le _) 2)
    (sq_nonneg _)).trans ?_
  unfold stepFee33 g
  nlinarith only [sq_nonneg (f (i,k,l+1)+f (i,k,0))]

def localPrice33 (m : ι → ℝ) (i : ι) (g : Vertex P ι → ℝ) :=
  (m i)^2 * fee33 P M g i

lemma local_pricing33 (hM : 0 < M) (hn : P.n = 1) (m : ι → ℝ) :
    Pricing (radius P a M) (localPrice33 P M m i) ((m i)^2 * (64*width)) :=
  (fee_price33 P a M i hM hn).mul (sq_nonneg _)

private lemma product_guard33 (a b u v x y : ℝ) (hu : u^2 ≤ x) (hv : v^2 ≤ y) :
    ‖a*b*(u*v)‖ ≤ a^2*x + b^2*y := by
  have ha := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg b)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [ha,hb,sq_nonneg (a*u),sq_nonneg (b*v),
    sq_nonneg (a*u+b*v),sq_nonneg (a*u-b*v)]

private lemma integrated_guard33 (u v U V : ℝ → ℝ) (a b d X Y : ℝ)
    (hU : Integrable U) (hV : Integrable V)
    (hu : ∀ y, (u y)^2 ≤ U y) (hv : ∀ y, (v y)^2 ≤ V y)
    (hx : (∫ y, U y) ≤ X) (hy : (∫ y, V y) ≤ Y) :
    |a*b*(∫ y, u y * v (y+d))| ≤ a^2*X + b^2*Y := by
  have J : Integrable (fun y => V (y+d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hV
  have cost : Integrable (fun y => a^2*U y + b^2*V (y+d)) :=
    (hU.const_mul (a^2)).add (J.const_mul (b^2))
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun y => a*b*(u y*v (y+d))) cost ?_).trans ?_
  · exact Eventually.of_forall fun y => product_guard33 a b _ _ _ _ (hu y) (hv (y+d))
  · rw [integral_add (hU.const_mul (a^2)) (J.const_mul (b^2)),integral_const_mul,
      integral_const_mul, integral_add_right_eq_self V d]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

lemma signal_bound33 (hM : 0 < M) (x m : ι → ℝ) (σ : ι → Bool) (ξ : ℝ) :
    |signal P a M f x m σ i j ξ| ≤ localPrice33 P M m i f + localPrice33 P M m j f := by
  have eq (k : ι) : (signed m σ k)^2 = (m k)^2 := by unfold signed; split <;> ring
  have h := integrated_guard33 (profile P a M i f) (profile P a M j f)
    (guard33 P a M f i) (guard33 P a M f j)
    (signed m σ i) (signed m σ j) (ξ - (x j - x i))
    (fee33 P M f i) (fee33 P M f j)
    (guard_int33 P a M f i) (guard_int33 P a M f j)
    (guard_bound33 P a M f i hM) (guard_bound33 P a M f j hM)
    (guard_cost33 P a M f i) (guard_cost33 P a M f j)
  rw [eq i,eq j] at h
  exact h

end ShortPhase.TileLift
end
