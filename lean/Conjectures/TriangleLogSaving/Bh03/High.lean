import Conjectures.TriangleLogSaving.Bh03.Mask
import Conjectures.TriangleLogSaving.Bh03.Order
import Conjectures.TriangleLogSaving.Bh03.Bad
import Conjectures.TriangleLogSaving.Bh03.Geometry
import Conjectures.TriangleLogSaving.Bh03.LogDiff

noncomputable section
open scoped Classical
open Finset Metric Filter
namespace BH26

variable {P : ℕ → Bool} {θ C α : ℝ}

private theorem high_translate {L t σ q : ℝ} {z : ℂ}
    (hz : z ∈ closedBall ((L:ℂ) + (t:ℂ)*Complex.I) q) :
    ‖z - ((σ:ℂ) + (t:ℂ)*Complex.I)‖ ≤ q + |L-σ| := by
  let c := (L:ℂ) + (t:ℂ)*Complex.I
  let z₀ := (σ:ℂ) + (t:ℂ)*Complex.I
  have he : ‖c-z₀‖ = |L-σ| := by
    rw [show c-z₀ = ((L-σ:ℝ):ℂ) by simp [c,z₀], Complex.norm_real, Real.norm_eq_abs]
  rw [← he, show z-z₀ = (z-c)+(c-z₀) by abel]
  exact (norm_add_le _ _).trans (add_le_add_left (mem_closedBall_iff_norm.mp hz) _)

private theorem high_dir {c : ℂ} {r : ℝ} {E : Finset ℂ} {b H : ℂ → ℂ}
    (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α)
    (hE : ∀ p ∈ E, ¬ Same P p)
    (he : ∀ z ∈ closedBall c r, F P z ≠ 0 → Z z ≠ 0 →
      deriv Z z / Z z - deriv (F P) z / F P z = H z + ∑ p ∈ E, b p / (z - p))
    (z : ℂ) (hz : z ∈ closedBall c r) (hz3 : z.re = 3) :
    Dir (a P) z = H z + ∑ p ∈ E, b p / (z-p) ∧ ∀ p ∈ E, z ≠ p := by
  have hs : 1 < z.re := by rw [hz3]; norm_num
  have hθs : θ < z.re := by linarith only [hs, hθ]
  have hαs := edge.le_one.trans_lt hs
  obtain ⟨hf,hg⟩ := FZ_nonzero hθ hr edge z hs
  constructor
  · rw [← he z hz hf hg, div_sub_div _ _ hg hf, eq_div_iff (mul_ne_zero hg hf)]
    calc
      _ = F P z * Z z * Dir (a P) z := by ring
      _ = _ := (FZ_dirichlet hθ hr edge z hθs hαs).trans (by ring)
  · rintro p hp rfl
    exact hE _ hp (same_order hθ hr edge _ hθs hαs)

/- The product with the normalized polynomial has a holomorphic representative.
Use the divided difference separately at each of the finitely many poles. -/
private theorem high_packet {K A d H h t u : ℝ} {m : ℕ}
    (hu : 0 ≤ u) (hK : 0 < K) (hA : 0 < A)
    (E : Finset ℂ) (b G : ℂ → ℂ) (q : ℕ → ℂ)
    (hq : (∑ j ∈ range (m+1), q j) = 1)
    (hn : (∑ j ∈ range (m+1), ‖q j‖) ≤ K)
    (hb : (∑ p ∈ E, ‖b p‖) ≤ A*(1+u))
    (hw : let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
          ∀ w : ℂ, -d ≤ w.re → w.re ≤ 3-α/2 → |w.im| ≤ H →
            AnalyticAt ℂ G (z₀+w) ∧ ‖G (z₀+w)‖ ≤ A*(1+u) ∧ ‖qpoly q m h w‖ ≤ K ∧
            ∀ p ∈ E, ‖dslope (qpoly q m h) (p-z₀) w‖ ≤ K)
    (hy : let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
          ∀ y : ℝ, |y| ≤ H →
            let w := ((3-α/2:ℝ):ℂ) + y * Complex.I
            Dir (a P) (z₀+w) = G (z₀+w) + ∑ p ∈ E, b p / (z₀+w-p))
    (hz : let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
          ∀ y : ℝ, |y| ≤ H →
            let w := ((3-α/2:ℝ):ℂ) + y * Complex.I
            ∀ p ∈ E, z₀+w ≠ p)
    (hp : let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
          ∀ p ∈ E, qpoly q m h (p-z₀) = 0) :
    Packet P α (K + 2*K*A) d H h u t m := by
  let Q := qpoly q m h
  let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
  let J₀ := fun w : ℂ => Q w * G (z₀+w) + ∑ p ∈ E, b p * dslope Q (p-z₀) w
  refine ⟨q,J₀,hq, hn.trans (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · intro w hw₁ hw₂ hw₃
    obtain ⟨ha,hg,hq',hs⟩ := hw w hw₁ hw₂ hw₃
    have haQ : AnalyticAt ℂ Q w := qpoly_analytic q m h w
    constructor
    · have hag : AnalyticAt ℂ (fun w => G (z₀+w)) w :=
        ha.comp (analyticAt_const.add analyticAt_id)
      exact (haQ.mul hag).add (Finset.analyticAt_fun_sum _ fun p _ =>
        analyticAt_const.mul (haQ.dslope _))
    · refine (norm_add_le _ _).trans ?_
      have h₁ : ‖Q w * G (z₀+w)‖ ≤ K * (A*(1+u)) := by
        rw [norm_mul]
        exact mul_le_mul hq' hg (norm_nonneg _) hK.le
      have h₂ : ‖∑ p ∈ E, b p * dslope Q (p-z₀) w‖ ≤ A*(1+u) * K := by
        refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb hK.le))
        rw [sum_mul]
        refine sum_le_sum fun p hpe => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs p hpe) (norm_nonneg _)
      exact (add_le_add h₁ h₂).trans (by nlinarith only [hK, mul_nonneg hK.le hu])
  · intro y hY w
    change Q w * G (z₀+w) + _ = Q w * Dir (a P) (z₀+w)
    have he : Dir (a P) (z₀+w) = G (z₀+w) + ∑ p ∈ E, b p / (z₀+w-p) := hy y hY
    rw [he, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun p hpe => ?_
    have hne : w ≠ p-z₀ := fun he' => hz y hY p hpe (by change z₀+w = p; rw [he']; abel)
    have hqz : Q (p-z₀) = 0 := hp p hpe
    rw [dslope_of_ne Q hne, slope_def_field, hqz, sub_zero, show w-(p-z₀) = z₀+w-p by abel]
    ring

theorem high_input (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α)
    (hα : 2*θ < α) (hp : Sparse P θ) : HighInput P α := by
  obtain ⟨d,H,L,r,q,R,A,hd,hd',hH,hbox,hr₀,hrq,hqR,hq,hA,hgeo⟩ :=
    high_geo hθ hr edge hα
  obtain ⟨K,hK,hdisk⟩ := disk_logDiff hr₀ hrq hqR
  obtain ⟨B,hB,hS⟩ := hp
  obtain ⟨ε,hε,_,m,_,hgrid⟩ := bad_grid hB hq
  let D := q + |L-α/2|
  have hD : 1 ≤ D := hq.trans (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨h,K',_,hK',hmask⟩ := high_mask hD hε m
  refine ⟨m, K' + 2*K'*(K*A), d, H, h, by positivity, hd, hd', hH, hbox, ?_⟩
  have hT : Tendsto T atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<16))
  filter_upwards [eventually_ge_atTop (0:ℝ), hT.eventually (eventually_ge_atTop q),
    hT.eventually hgrid] with u hu hTq hg
  obtain ⟨S,hcard,hcover⟩ := hS (3*T u) (by linarith only [hq,hTq])
  obtain ⟨G,hG,hgood,hl⟩ := hg S (by linarith only [hcard])
  refine ⟨G, ⟨hG,hgood⟩, ?_⟩
  intro l hlg
  let t := grid (T u) l
  let c := (L:ℂ) + (t:ℂ)*Complex.I
  let z₀ := ((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I
  obtain ⟨ht,ht'⟩ := bad_grid_mem (zero_lt_one.trans_le (hq.trans hTq)) (hG hlg)
  obtain ⟨hc,hθz,hrect,M,hM,hlog,hbound⟩ := hgeo u t hu ht ht'
  obtain ⟨E,b,G₀,hE,hG₀,hb,hG₀',he⟩ := hdisk c M (F P) Z hM
    (fun z hz => (hr.2.2.2 z (hθz z hz)).2.1)
    (fun z hz => (hr.2.2.2 z (hθz z hz)).2.2) hc.1 hc.2 hbound
  have hlog' : K * (1 + Real.log M) ≤ K*A*(1+u) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog hK.le
  have hneq (p : ℂ) (hpe : p ∈ E) : ¬ Same P p := ((hE p).mp hpe).2
  have hsub : E ⊆ S.filter (fun p => |p.im - t| ≤ q) := by
    intro p hpe
    have hpc : p ∈ closedBall c q := ((hE p).mp hpe).1
    have him : |p.im-t| ≤ q := by
      have hi := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hpc)
      simpa [c] using hi
    have hpim : |p.im| ≤ 3*T u := by
      change 0 ≤ t at ht
      change t ≤ 2*T u at ht'
      obtain ⟨ha,hb'⟩ := abs_le.mp him
      exact abs_le.mpr ⟨by linarith only [ha,ht,hTq,hq], by linarith only [hb',ht',hTq]⟩
    exact mem_filter.mpr ⟨hcover p (hθz p (closedBall_subset_closedBall hqR.le hpc))
      hpim (hneq p hpe), him⟩
  obtain ⟨hgap,hcount⟩ := hl l hlg
  have hξ (p : ℂ) (hpe : p ∈ E) : ‖p-z₀‖ ≤ D ∧ ε ≤ |(p-z₀).im| := by
    refine ⟨high_translate ((hE p).mp hpe).1, ?_⟩
    simpa [z₀,t] using hgap p (mem_filter.mp (hsub hpe)).1
  obtain ⟨v,hv,hn,hv',hds⟩ := hmask E (fun p => p-z₀)
    ((card_le_card hsub).trans hcount) hξ
  have hright (y : ℝ) (hy : |y| ≤ H) :
      let w := ((3-α/2:ℝ):ℂ) + y * Complex.I
      Dir (a P) (z₀+w) = G₀ (z₀+w) + ∑ p ∈ E, b p / (z₀+w-p) ∧ ∀ p ∈ E, z₀+w ≠ p := by
    intro w
    have hrw : w.re = 3-α/2 := by simp [w]
    have hiw : |w.im| ≤ H := by simpa [w] using hy
    have hw := hrect w (by linarith only [hrw,hd,edge.le_one]) hrw.le hiw
    exact high_dir hθ hr edge hneq he _ hw (by simp [z₀, w])
  refine high_packet hu hK' (mul_pos hK hA) E b G₀ v hv hn (hb.trans hlog')
    ?_ (fun y hy => (hright y hy).1) (fun y hy => (hright y hy).2)
    (fun p hpe => (hds p hpe).1)
  intro _ w hwl hwr hwi
  have hw := hrect w hwl hwr hwi
  have hwd : ‖w‖ ≤ D := by
    have hw' := high_translate (σ := α/2) (closedBall_subset_closedBall hrq.le hw)
    simpa only [add_sub_cancel_left] using hw'
  exact ⟨hG₀ _ hw, (hG₀' _ hw).trans hlog', hv' w hwd, fun p hpe => (hds p hpe).2 w hwd⟩

end BH26
