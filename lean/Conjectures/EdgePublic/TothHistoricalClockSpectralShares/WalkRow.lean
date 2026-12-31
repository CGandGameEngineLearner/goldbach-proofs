import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkClose

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace HC10
open Path765 Win490 Air495 Usha414
variable {d l n : ℕ} {β η p : ℝ} {f g : Air495.Y → ℝ}

open Finset

def fluct (D : E d l → ℝ) (g h : Y → ℝ) (σ : Perm (X d l)) :=
  ∑ e, D e * (rk d l g (step d l e * σ) - rk d l h σ)

lemma edgecard (d l : ℕ) : (Fintype.card (E d l):ℝ) = (d:ℝ)*V d l := by
  rw [card_E,Nat.cast_mul]

lemma edgepos (hd : 3 ≤ d) (l : ℕ) : 0 < (Fintype.card (E d l) : ℝ) := by
  rw [edgecard]
  have := V_pos d l
  positivity

lemma flatBound (hd : 3 ≤ d) (l : ℕ) (e : E d l) : Hide801.flat d l e ≤ 1 / (V d l:ℝ) := by
  unfold Hide801.flat
  rw [edgecard]
  apply one_div_le_one_div_of_le (Mark783.volP d l)
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast show 1 ≤ d by omega)

lemma fluctEstimate {D : E d l → ℝ} (hD : Hide801.Prob D) {M : ℝ}
    (hm : ∀ e, D e ≤ M * Hide801.flat d l e) (n : ℕ) (f g h : Y → ℝ) (σ : Perm (X d l)) :
    |fluct D g h σ| ≤ M * pointShift d l
      (fun τ => |Hide801.walk D n f τ - rk d l g τ|) σ +
        |Hide801.walk D (n+1) f σ - rk d l h σ| := by
  have eq : fluct D g h σ = (∑ e, D e * rk d l g (step d l e * σ)) - rk d l h σ := by
    simp only [fluct,mul_sub,sum_sub_distrib,←sum_mul,hD.2,one_mul]
  rw [eq]
  refine (abs_sub_le _ (Hide801.walk D (n+1) f σ) _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm,left_walk,← sum_sub_distrib]
  unfold pointShift
  rw [← edgecard,sum_div,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hD.1 e)]
  refine (mul_le_mul_of_nonneg_right (hm e) (abs_nonneg _)).trans_eq ?_
  unfold Hide801.flat
  ring

theorem probFluct (H : Heat d β η p) {D : ∀ l, E d l → ℝ} (hp : ∀ l, Hide801.Prob (D l))
    {M : ℝ} (hM : 0 ≤ M) (hD : ∀ l e, D l e ≤ M * Hide801.flat d l e)
    (n : ℕ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => avg d l β (fun σ => |fluct (D l)
      (power η p f n) (power η p f (n+1)) σ|)) atTop (𝓝 0) := by
  have hb : Tendsto (fun l => M*(1/(V d l : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((Mark783.volInf H.hd).const_div_atTop 1).const_mul M
  have ht m := closeDist H hp hb (fun l e =>
    (hD l e).trans (mul_le_mul_of_nonneg_left (flatBound H.hd l e) hM)) m hf hf'
  have lim := ((((ht n).const_mul 2).add
    ((pointVolTop H.hd H.hb).const_div_atTop 2)).const_mul M).add (ht (n+1))
  simp only [mul_zero,add_zero] at lim
  refine squeeze_zero (fun _ => avg_nonneg _ _ H.hb.le fun _ => abs_nonneg _)
    (fun l => ?_) lim
  refine (avg_mono d l β H.hb.le _ _ (fluctEstimate (hp l) (hD l) n f _ _)).trans ?_
  rw [avg_add,avg_mul_const]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (pointAdded d l H.hd H.hb _ (fun _ => abs_nonneg _) ?_) hM) le_rfl
  intro σ
  exact (abs_sub _ _).trans ((add_le_add (Hide801.walk_le (hp l) hf' n σ)
    ((power_col H (col_of hf.measurable hf') n).2 _ (rank_state σ))).trans (by norm_num))

def swell (t : E d l → ℝ) := ∑ e, (1 + t e)
def tilt (t : E d l → ℝ) (e : E d l) := (1 + t e) / swell t

lemma tiltBound (hd : 3 ≤ d) {M : ℝ} {t : E d l → ℝ} (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) M) :
    Hide801.Prob (tilt t) ∧
    (∀ e, tilt t e ≤ (1+M) * Hide801.flat d l e) ∧
    0 < swell t ∧ swell t / (Fintype.card (E d l):ℝ) ≤ 1+M := by
  have h := edgepos hd l
  have h' : (Fintype.card (E d l):ℝ) ≤ swell t := by
    simpa [swell] using sum_le_sum (s:=univ) (f:=fun _ => (1:ℝ)) (g:=fun e => 1+t e)
      (fun i _ => le_add_of_nonneg_right (ht i).1)
  have hs := h.trans_le h'
  refine ⟨⟨fun e => div_nonneg (add_nonneg zero_le_one (ht e).1) hs.le,?_⟩,?_,hs,?_⟩
  · unfold tilt
    rw [← sum_div]
    exact div_self hs.ne'
  · intro e
    unfold tilt Hide801.flat
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (add_nonneg zero_le_one
      ((ht e).1.trans (ht e).2)) (add_le_add le_rfl (ht e).2) h h'
  · rw [div_le_iff₀ h,mul_comm]
    simpa [swell,mul_add] using sum_le_sum (s:=univ) (f:=fun e => 1+t e) (g:=fun _ => 1+M)
      (fun e _ => add_le_add le_rfl (ht e).2)

def rowErr (t : E d l → ℝ) (g h : Y → ℝ) (σ : Perm (X d l)) :=
  edgeAv d l (fun e => t e * (rk d l g (step d l e * σ) - rk d l h σ))

lemma rowTilt (hd : 3 ≤ d) {M : ℝ} {t : E d l → ℝ} (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) M)
    (g h : Y → ℝ) (σ : Perm (X d l)) :
    |rowErr t g h σ| ≤ (1+M)*|fluct (tilt t) g h σ| + |fluct (Hide801.flat d l) g h σ| := by
  obtain ⟨_,_,hp,hm⟩ := tiltBound hd ht
  have H : rowErr t g h σ = swell t / (Fintype.card (E d l):ℝ) * fluct (tilt t) g h σ -
      fluct (Hide801.flat d l) g h σ := by
    unfold rowErr fluct edgeAv tilt Hide801.flat
    rw [←edgecard,sum_div,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have hn := edgepos hd l
    field_simp
    ring
  rw [H]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (div_nonneg hp.le (by positivity))]
  exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

theorem rowLimit (H : Heat d β η p) {t : ∀ l, E d l → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ht : ∀ l e, t l e ∈ Set.Icc (0:ℝ) M)
    (n : ℕ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => avg d l β (fun σ => |rowErr (t l)
      (power η p f n) (power η p f (n+1)) σ|)) atTop (𝓝 0) := by
  have h₁ := probFluct H (fun l => (tiltBound H.hd (ht l)).1)
    (add_nonneg zero_le_one hM) (fun l => (tiltBound H.hd (ht l)).2.1) n hf hf'
  have h₂ := probFluct H (Hide801.flat_prob H.hd) zero_le_one
    (fun _ _ => by rw [one_mul]) n hf hf'
  have hz := (h₁.const_mul (1+M)).add h₂
  rw [mul_zero,add_zero] at hz
  refine squeeze_zero (fun _ => avg_nonneg _ _ H.hb.le fun _ => abs_nonneg _)
    (fun l => ?_) hz
  rw [← avg_mul_const,← avg_add]
  exact avg_mono d l β H.hb.le _ _ (rowTilt H.hd (ht l) _ _)

lemma allRows (H : Heat d β η p) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ t : E d l → ℝ, (∀ e, t e ∈ Set.Icc (0:ℝ) M) →
      avg d l β (fun σ => |rowErr t (power η p f n) (power η p f (n+1)) σ|) < ε := by
  let P (l) (t : E d l → ℝ) := avg d l β (fun σ => |rowErr t
    (power η p f n) (power η p f (n+1)) σ|) < ε
  have h (l) : ∃ t : E d l → ℝ, (∀ e, t e ∈ Set.Icc (0:ℝ) M) ∧
      (P l t → ∀ u, (∀ e, u e ∈ Set.Icc (0:ℝ) M) → P l u) := by
    by_cases hu : ∀ u, (∀ e, u e ∈ Set.Icc (0:ℝ) M) → P l u
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hM⟩,fun _ => hu⟩
    push Not at hu
    obtain ⟨t,h1,h2⟩ := hu
    exact ⟨t,h1,fun h => (h2 h).elim⟩
  choose t ht ha using h
  exact ((rowLimit H hM ht n hf hf').eventually (gt_mem_nhds he)).mono ha

end HC10
end
