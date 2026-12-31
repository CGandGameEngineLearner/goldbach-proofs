import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVRecover

noncomputable section
open MeasureTheory TothPTL Filter Topology GPath GPathBridge
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

def phase (s : Scene d r) (j : J r) (i : Fin r) (q : ℚ) := max 0 (min (s.tm j i) (q:ℝ))

def actual (s : Scene d r) (j : J r) (ω : s.I.Ω) : Raw d r := fun i q =>
  let t := phase s j i q
  let k := ⌊t/s.β⌋₊
  s.I.π (t - (k:ℝ)*s.β) ω (s.orbit ω k (s.a i))

lemma beta_pos (s : Scene d r) (hv : s.Valid) : 0 < s.β := zero_lt_one.trans_le hv.1
lemma h_pos (s : Scene d r) (hv : s.Valid) : 0 < s.h := zero_lt_one.trans_le hv.2.1

lemma tm_ge (s : Scene d r) (hv : s.Valid) (j : J r) (i : Fin r) : s.β ≤ s.tm j i :=
  le_mul_of_one_le_left (beta_pos s hv).le (by simp)

lemma tm_big (s : Scene d r) (hv : s.Valid) (j : J r) (i : Fin r) : 2*s.h < s.tm j i :=
  hv.2.2.trans_le (tm_ge s hv j i)

lemma umem (u : Q) : (0:ℝ) ≤ u.val ∧ (u.val:ℝ) ≤ 1 :=
  ⟨by exact_mod_cast u.property.1,by exact_mod_cast u.property.2⟩

lemma phase_bounds (s : Scene d r) (j : J r) (i : Fin r) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ s.tm j i) :
    (∀ n, t ≤ phase s j i (nextRat t n) ∧ phase s j i (nextRat t n) ≤ s.tm j i) ∧
    Tendsto (fun n => phase s j i (nextRat t n)) atTop (𝓝 t) := by
  have hlo (n) : t ≤ phase s j i (nextRat t n) := le_max_of_le_right (le_min ht' (nextRat_bounds t n).1.le)
  have hhi (n) := max_le (ht.trans ht') (min_le_left (s.tm j i) (nextRat t n:ℝ))
  refine ⟨fun n => ⟨hlo n,hhi n⟩,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (nextRat_lim t)
    hlo (fun n => max_le (ht.trans (nextRat_bounds t n).1.le) (min_le_right _ _))

private lemma recover_actual (s : Scene d r) (hv : s.Valid) (j : J r) (i : Fin r) (u : Q) :
    let t := (u.val:ℝ)*((j i:ℝ)+1)
    ∀ᵐ ω ∂s.I.μ, recover ((u.val:ℝ)*s.tm j i) (actual s j ω i) =
      s.I.π ((t-⌊t⌋₊)*s.β) ω (s.orbit ω ⌊t⌋₊ (s.a i)) := by
  intro t
  let k := ⌊t⌋₊
  have hb := beta_pos s hv
  have ht : 0 ≤ t := mul_nonneg (umem u).1 (by positivity)
  have het : (u.val:ℝ)*s.tm j i = t*s.β := (mul_assoc _ _ _).symm
  rw [het]
  have ht' : t*s.β ≤ s.tm j i := by
    rw [←het]
    exact mul_le_of_le_one_left (hb.le.trans (tm_ge s hv j i)) (umem u).2
  obtain ⟨hq,hlim⟩ := phase_bounds s j i (mul_nonneg ht hb.le) ht'
  let w (n : ℕ) := phase s j i (nextRat (t*s.β) n)
  let a := (t-(k:ℝ))*s.β
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht)) hb.le
  have ha' : a < s.β := mul_lt_of_lt_one_left hb (by
    dsimp [k]
    linarith only [Nat.lt_floor_add_one t])
  have hu : Tendsto (fun n => w n - (k:ℝ)*s.β) atTop (𝓝 a) := by
    unfold a
    rw [sub_mul]
    exact hlim.sub_const _
  have hlo : ∀ᶠ n in atTop, a ≤ w n - (k:ℝ)*s.β := by
    unfold a
    rw [sub_mul]
    exact Eventually.of_forall fun n => sub_le_sub_right (hq n).1 _
  have hhi : ∀ᶠ n in atTop, w n - (k:ℝ)*s.β < s.β := hu.eventually (gt_mem_nhds ha')
  filter_upwards [right_pi s.I ha ha'.le hu hlo (hhi.mono fun _ h => h.le)] with ω hω
  apply recover_eq
  filter_upwards [hω (s.orbit ω k (s.a i)),hlo,hhi] with n hn hl hh
  have he : ⌊w n/s.β⌋₊ = k := by
    refine Nat.floor_eq_iff (div_nonneg ((mul_nonneg ht hb.le).trans (hq n).1) hb.le) |>.mpr ?_
    rw [le_div_iff₀ hb,div_lt_iff₀ hb,add_mul,one_mul]
    exact ⟨by linarith only [ha,hl],by linarith only [hh]⟩
  change s.I.π (w n - (⌊w n/s.β⌋₊:ℝ)*s.β) ω
    (s.orbit ω ⌊w n/s.β⌋₊ (s.a i)) = _
  rw [he]
  exact hn

lemma track_ae (s : Scene d r) (hv : s.Valid) (j : J r) :
    ∀ᵐ ω ∂s.I.μ, readOut s j (actual s j ω) = s.track j ω := by
  have hc := ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => recover_actual s hv j i u
  filter_upwards [hc] with ω hω
  ext i u k
  simp only [readOut,Scene.track,hω i u]

lemma actual_integral (s : Scene d r) (hv : s.Valid) (T : Finset (Lat d))
    (hb : ∀ i, s.b i ∈ T) {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) :
    (∫ z, test s F z ∂(TothJBE.realMeasure s.I.μ (β:=s.β) s.I.π T s.a s.b)) = s.arg T F := by
  have hfin := TothJBE.isFiniteMeasure_realMeasure s.I.μ (β:=s.β) s.I.π s.I.hπ_meas T s.a s.b hb
  have hi : Integrable (test s F) (TothJBE.realMeasure s.I.μ (β:=s.β) s.I.π T s.a s.b) :=
    Integrable.of_bound (test_meas s hF).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (hF _).2.1 _)
  unfold TothJBE.realMeasure at hi ⊢
  dsimp only at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun j => ?_
  have hm : Measurable fun ω => (j, actual s j ω) :=
    TothJBE.measurable_actual (β:=s.β) s.I.π s.I.hπ_meas s.a j
  refine (integral_map (μ:=s.I.μ.restrict {ω | s.graph T ω j}) hm.aemeasurable
    (test_meas s hF).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [track_ae s hv j] with ω hω
  exact congrArg (F j) hω

end GPathTV
end
