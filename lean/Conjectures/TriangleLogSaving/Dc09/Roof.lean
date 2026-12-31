import Conjectures.TriangleLogSaving.Dc09.Cross
import Conjectures.TriangleLogSaving.Dc09.Opt

noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem roofPlan (g : Region K Z N D X V d δ u) :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ b (2*K+1) = H ∧
    (∑ i ∈ range (2*K+1), ((sector Z N V d i (b i) (b (i+1)-b i)).card:ℝ)) ≤
      normC K N X * (1+100*u) * H^2 / (2*(13*(K:ℝ)/18)) := by
  have hk : 1 ≤ K := le_trans (by decide) g.k
  have kp : (0:ℝ) < K := by positivity
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  let R := ∑ i ∈ range (2*K+1), r K i
  have hR : 13*(K:ℝ)/18 ≤ R ∧ R ≤ K := by
    unfold R
    rw [res K hk]
    have h1 : 1/(18*(K:ℝ)) ≤ 2/9 := by rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith [show 0 ≤ 1/(18*(K:ℝ)) by positivity]
  have rp : 0 < R := by linarith
  have hp : 2/3 ≤ H := by unfold H; linarith [log_two_gt_d9]
  have hq : H ≤ 1 := by unfold H; linarith [log_two_lt_d9]
  have h0 : 0 < H := by linarith
  have up := g.up
  let b := fun j => H/R * ∑ i ∈ range j, r K i
  have fin : b (2*K+1) = H := div_mul_cancel₀ _ rp.ne'
  have mon : MonotoneOn b (Set.Iic (2*K+1)) := by
    intro x _ y hy hxy
    apply mul_le_mul_of_nonneg_left _ (div_nonneg h0.le rp.le)
    apply sum_le_sum_of_subset_of_nonneg (range_mono hxy)
    intro i hi _
    have := mem_range.mp hi
    change y ≤ 2*K+1 at hy
    exact le_trans (by norm_num) (ar hk (show i ≤ 2*K by omega)).2.2.1
  have bz : b 0 = 0 := by simp [b]
  refine ⟨b,bz,fin,?_⟩
  let C := normC K N X * (1+100*u)
  have cp : 0 < C := by
    have sgp : 0 < sg N := by linarith [g.one]
    have xp := g.posX
    have lp : 0 < log Z := by linarith [g.large]
    unfold C normC lengthL
    rw [← g.base]
    positivity
  calc
    _ ≤ ∑ i ∈ range (2*K+1), (C*H^2/(2*R^2))*r K i := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hle : i ≤ 2*K := by omega
      obtain ⟨_,_,rl,rh⟩ := ar hk hle
      have ri : 0 < r K i := by linarith
      have step : b (i+1)-b i = H/R*r K i := by
        simp only [b,sum_range_succ,mul_add,add_sub_cancel_left]
      have hl : 0 ≤ b i := bz ▸ mon (show 0 ≤ 2*K+1 by omega) hi'.le (Nat.zero_le i)
      have hu : b i + (b (i+1)-b i) ≤ H := by
        rw [add_sub_cancel,← fin]
        exact mon (show i+1 ≤ 2*K+1 by omega) (Set.mem_Iic.mpr le_rfl) (by omega)
      have ha : 1 ≤ 10*(K:ℝ)*(b (i+1)-b i) := by
        rw [step,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ rp]
        have h : 2/3 * (1/5:ℝ) ≤ H*r K i := mul_le_mul hp rl (by norm_num) h0.le
        linarith only [hR.2,mul_le_mul_of_nonneg_left h kp.le,kp]
      have hs : b (i+1)-b i ≤ u/2 := by
        rw [step,div_mul_eq_mul_div,div_le_iff₀ rp]
        linarith only [mul_le_mul hq rh ri.le zero_le_one,g.roomK,
          mul_le_mul_of_nonneg_left hR.1 up.le]
      apply (wedge g hle hl hu ha hs).trans
      rw [step]
      unfold C
      field_simp
      exact le_rfl
    _ = C*H^2/(2*R) := by
      rw [← mul_sum]
      change C*H^2/(2*R^2)*R = _
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hR.1])

theorem roof (g : Region K Z N D X V d δ u) {t : ℕ} (ht : hit N K D t) :
    val K N t X ≤ (1+100*u)*opt (K*δ^2) := by
  obtain ⟨b,b0,bn,hb⟩ := roofPlan g
  obtain ⟨h1,h2⟩ := cross g ht b b0 bn
  have hk : 1 ≤ K := le_trans (by decide) g.k
  have kp : (0:ℝ) < K := by positivity
  have up := g.up
  have cp : 0 < normC K N X := by
    have sgp : 0 < sg N := by linarith [g.one]
    have xp := g.posX
    have lp : 0 < log Z := by linarith [g.large]
    unfold normC lengthL
    rw [← g.base]
    positivity
  have hδ : 1 ≤ 10*(K:ℝ)*δ := by
    have h : u^2 ≤ 1 := by nlinarith [g.us]
    linarith only [g.roomD,mul_le_mul_of_nonneg_right h (mul_nonneg g.pos kp.le),
      mul_nonneg g.pos kp.le]
  have hd : 0+δ ≤ H := by unfold H; linarith [g.tiny,log_two_gt_d9]
  have he := wedge g (Nat.zero_le (2*K)) le_rfl hd hδ (by linarith [g.small])
  rw [(re K hk).1] at he
  have ht1 := Nat.cast_le (α := ℝ) |>.mpr h1
  have ht2 := Nat.cast_le (α := ℝ) |>.mpr h2
  push_cast at ht1 ht2
  unfold val opt
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((div_le_iff₀ cp).mpr ?_) ((div_le_iff₀ cp).mpr ?_)
  · have h := (le_div_iff₀ (by norm_num)).mp (ht1.trans he)
    linarith only [mul_le_mul_of_nonneg_right h kp.le]
  · have h := (le_div_iff₀ (by positivity)).mp (ht2.trans hb)
    linarith only [h]

end Dike
