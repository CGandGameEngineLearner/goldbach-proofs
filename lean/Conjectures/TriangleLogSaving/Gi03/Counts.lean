import Conjectures.TriangleLogSaving.Gi03.Move

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB

private lemma count_margin (hp : PosBound) :
    ∃ t : ℝ, 0 < t ∧ 0 < cE-20*t ∧
      5*(cU+20*t) < 6*(cE-20*t) ∧ 25*(cD+20*t) < 8*(cE-20*t) := by
  obtain ⟨he,hu,hd⟩ := hp
  let t := min (cE/40) (min ((6*cE-5*cU)/440) ((8*cE-25*cD)/1320))
  have ht : 0 < t := lt_min (by positivity) (lt_min
    (div_pos (sub_pos.mpr hu) (by norm_num)) (div_pos (sub_pos.mpr hd) (by norm_num)))
  have h₁ : t ≤ cE/40 := min_le_left _ _
  have h₂ : t ≤ (6*cE-5*cU)/440 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : t ≤ (8*cE-25*cD)/1320 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t,ht,by linarith only [he,h₁],by linarith only [hu,h₂],by linarith only [hd,h₃]⟩

private lemma count_growth {a b : ℝ} (h : b < a) :
    ∀ᶠ X : ℕ in atTop, b * (L X + 1) ≤ a * (L X - 1) := by
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop ((a+b)/(a-b)))] with X hx
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hx]

private lemma count_ratio {l z a b e u r s : ℝ} (hl : 1 < l) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : a*z ≤ (l+1)*e) (hu : (l-1)*u ≤ b*z)
    (hm : s*b*(l+1) ≤ r*a*(l-1)) : s*u ≤ r*e := by
  have h₁ : 0 < l-1 := sub_pos.mpr hl
  have h₂ : 0 < l+1 := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  calc
    _ = ((l+1)*s)*((l-1)*u) := by ring
    _ ≤ ((l+1)*s)*(b*z) := mul_le_mul_of_nonneg_left hu (mul_nonneg h₂.le hs)
    _ = (s*b*(l+1))*z := by ring
    _ ≤ (r*a*(l-1))*z := mul_le_mul_of_nonneg_right hm hz
    _ = ((l-1)*r)*(a*z) := by ring
    _ ≤ ((l-1)*r)*((l+1)*e) := mul_le_mul_of_nonneg_left he (mul_nonneg h₁.le hr)
    _ = _ := by ring

private lemma count_size {l m x n z a e : ℝ} (hl : 1 < l) (hm : l ≤ m)
    (hn : n ≤ 2*x) (ha : 0 < a) (he : 0 ≤ e)
    (hz : x ≤ z * (20*l)) (hh : a*z ≤ (l+1)*e) :
    a/80*n ≤ e*m^2 := by
  have hl' : 0 ≤ l := by linarith
  have ht : a*z ≤ (2*l)*e :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) he)
  calc
    _ ≤ a/80*(2*x) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ e*l^2 := by
      linarith only [mul_le_mul_of_nonneg_left hz ha.le,mul_le_mul_of_nonneg_left ht hl']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl' hm 2) he

theorem counts (hp : PosBound) : ∃ c : ℝ, 0 < c ∧ ∃ t : ℝ, 0 < t ∧
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ n ∈ J X Y, ∀ z : ℝ,
      (X:ℝ)/(20*L X) ≤ z →
      |actual (early n) n - cE*z| ≤ t*X/L X →
      |actual (late n) n - cU*z| ≤ t*X/L X →
      |actual (comp n) n - cD*z| ≤ t*X/L X →
      c*n ≤ ((hits (early n) n).card:ℝ)*(Real.log n)^2 ∧
      5*(hits (late n) n).card ≤ 6*(hits (early n) n).card ∧
      25*(hits (comp n) n).card ≤ 8*(hits (early n) n).card := by
  obtain ⟨t,ht,ha,hu,hd⟩ := count_margin hp
  refine ⟨(cE-20*t)/80,div_pos ha (by norm_num),t,ht,?_⟩
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [unweight,count_growth hu,count_growth hd,
    hlog.eventually (eventually_gt_atTop 1),eventually_ge_atTop 1]
    with X hw hU hD hl hx
  intro Y hv n hn z hz he₀ hu₀ hd₀
  have hl' : 0 < L X := zero_lt_one.trans hl
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  have hfloor := (div_le_iff₀ (show 0 < 20*L X by positivity)).mp hz
  have ht' : t*X/L X ≤ 20*t*z := by
    rw [div_le_iff₀ hl']
    linarith only [mul_le_mul_of_nonneg_left hfloor ht.le]
  have he₁ := (hw Y hv n hn (early n) (filter_subset _ _)).2
  have hu₁ := (hw Y hv n hn (late n) (filter_subset _ _)).1
  have hd₁ := (hw Y hv n hn (comp n) ((filter_subset ..).trans (filter_subset ..))).1
  have he₂ : (cE-20*t)*z ≤ (L X+1)*(hits (early n) n).card := by
    linarith only [(abs_le.mp he₀).1, ht', he₁]
  have hu₂ : (L X-1)*(hits (late n) n).card ≤ (cU+20*t)*z := by
    linarith only [(abs_le.mp hu₀).2, ht', hu₁]
  have hd₂ : (L X-1)*(hits (comp n) n).card ≤ (cD+20*t)*z := by
    linarith only [(abs_le.mp hd₀).2, ht', hd₁]
  obtain ⟨h₀,h₁,_,h₂⟩ := Move.from_window hv hn
  have hln : L X ≤ Real.log n := Real.log_le_log
    (by exact_mod_cast (show 0 < X by omega)) (Nat.cast_le.mpr (h₀.trans h₁))
  have hn' : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast h₂.le
  refine ⟨count_size hl hln hn' ha (Nat.cast_nonneg _) hfloor he₂,?_,?_⟩
  · exact_mod_cast count_ratio hl hz' (by norm_num) (by norm_num) he₂ hu₂ hU
  · exact_mod_cast count_ratio hl hz' (by norm_num) (by norm_num) he₂ hd₂ hD

end GIB
end
