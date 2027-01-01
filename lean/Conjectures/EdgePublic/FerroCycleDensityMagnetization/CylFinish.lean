import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylPath

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock EndWindow
open scoped Classical Topology

variable {l k : ℕ} {β m : ℝ}

theorem long_lower (hb : 0 < β) (hg : Mag β m) (k : ℕ) {t : ℝ}
    (ht : t < 2*m) : ∀ᶠ l in atTop, t ≤ longProb l β k := by
  obtain ⟨b,hb',h⟩ := above_lap hb (ht.trans_le (magnet_floor hb hg k))
  filter_upwards [h] with l hl
  have hh := FTOD.jensen l hb (bias b k) (fun σ => bias_pos _ _ σ)
  have hw (σ : G l) : Real.log (bias b k σ) = (-b * V l) * frac l k σ := by
    rw [bias,Real.log_exp,cnt,sum_boole,frac,mul_assoc,
      mul_div_cancel₀ _ (volume_pos l).ne']
  simp only [hw,av_mul,frac_eq,← lap_av] at hh
  have hlog := hh.trans (Real.log_le_log (lap_pos _ hb _ _) hl)
  rw [Real.log_exp,mul_right_comm (-b) t] at hlog
  simp only [neg_mul,neg_le_neg_iff] at hlog
  exact le_of_mul_le_mul_left hlog (mul_pos hb' (volume_pos _))

theorem long_mono (l : ℕ) (hb : 0 < β) : Antitone (longProb l β) := by
  intro k j h
  refine av_mono hb fun σ => ?_
  have hm : Alive σ 0 j → Alive σ 0 k := fun ha i hi hk => ha i hi (hk.trans h)
  split_ifs <;> norm_num; tauto

theorem ordered_limit (hb : 0 < β) (hg : Mag β m) (p : ℕ → ℝ)
    (hp : ∀ k, Tendsto (fun l => longProb l β k) atTop (𝓝 (p k))) :
    Tendsto p atTop (𝓝 (2*m)) := by
  have hi (k : ℕ) : 2*m ≤ p k := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    exact ht.not_ge (ge_of_tendsto (hp k) (long_lower hb hg k ht'))
  have hm : Antitone p := fun k j h =>
    le_of_tendsto_of_tendsto' (hp j) (hp k) fun l => long_mono l hb h
  have hlow : BddBelow (Set.range p) := ⟨2*m, by
    rintro _ ⟨k,rfl⟩
    exact hi k⟩
  have hlim := tendsto_atTop_ciInf hm hlow
  have he := le_antisymm (cutoff_limit hb hg p _ hp hlim) (ge_of_tendsto' hlim hi)
  rwa [he] at hlim

theorem raw_frac (l k : ℕ) (σ : G l) :
    ((univ.filter (fun x => k < ((List.range (V l+1)).filter
      (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0)).card:ℝ)/V l = frac l k σ := by
  have hh (x : X l) : k < Function.minimalPeriod σ x ↔ Alive σ x k := by
    refine ⟨fun h j hj hj' he => ?_,alive_lt⟩
    rw [Perm.coe_pow] at he
    exact h.not_ge ((Function.IsPeriodicPt.minimalPeriod_le hj he).trans hj')
  simp only [frac,head_period,hh]

theorem conclusion (hb : 0 < β) (hg : Mag β m) (hs : Static β) :
    ∃ p : ℕ → ℝ, (∀ k, Tendsto (fun l => av l β (frac l k)) atTop (𝓝 (p k))) ∧
      Tendsto p atTop (𝓝 (2*m)) := by
  choose p hp using frac_limit hb hs
  exact ⟨p,hp,ordered_limit hb hg p (by simpa only [frac_eq] using hp)⟩

end FTOD.CD
