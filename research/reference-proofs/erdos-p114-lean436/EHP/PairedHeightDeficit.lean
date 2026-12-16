module

public import EHP.PositiveHeightCrofton
public import EHP.QuinticAngularSectors
public import EHP.HasseSlice

@[expose] public section
noncomputable section
open Polynomial MeasureTheory Set Finset Complex
open scoped ENNReal

namespace EHP

/-- Count both heights up to `H₂` and either height up to `H₁`. No measurable
choice of the successful sign is required. -/
theorem paired_height_integral_lower (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    {H₂ H₁ : ℝ} (h₂ : 0 ≤ H₂) (h₁ : H₂ ≤ H₁)
    (both : ∀ h ∈ Ioc 0 H₂, 2 ≤ F h + F (-h))
    (one : ∀ h ∈ Ioc H₂ H₁, 1 ≤ F h + F (-h)) :
    ENNReal.ofReal (H₂+H₁) ≤ ∫⁻ h : ℝ, F h := by
  classical
  let J (b : ℝ) := (Ioc (0:ℝ) b).indicator (fun _ => (1:ℝ≥0∞))
  have hJ (b : ℝ) : Measurable (J b) := measurable_const.indicator measurableSet_Ioc
  have intJ (b : ℝ) : (∫⁻ h : ℝ, J b h) = ENNReal.ofReal b := by
    simp [J,lintegral_indicator measurableSet_Ioc,Real.volume_Ioc]
  calc
    _ = ∫⁻ h : ℝ, J H₂ h + J H₁ h := by
      rw [lintegral_add_left (hJ H₂),intJ,intJ,ENNReal.ofReal_add h₂ (h₂.trans h₁)]
    _ ≤ ∫⁻ h in Ioi (0:ℝ), F h + F (-h) := by
      rw [←lintegral_indicator measurableSet_Ioi]
      apply lintegral_mono
      intro h
      by_cases hpos : 0<h
      · rw [indicator_of_mem (show h ∈ Ioi (0:ℝ) from hpos)]
        by_cases hs : h≤H₂
        · have hs₁ : h∈Ioc 0 H₂ := ⟨hpos,hs⟩
          have hs₂ : h∈Ioc 0 H₁ := ⟨hpos,hs.trans h₁⟩
          simpa [J,hs₁,hs₂,one_add_one_eq_two] using both h hs₁
        · have hs₁ : h∉Ioc 0 H₂ := fun hh => hs hh.2
          by_cases hl : h≤H₁
          · have hs₂ : h∈Ioc 0 H₁ := ⟨hpos,hl⟩
            simpa [J,hs₁,hs₂] using one h ⟨lt_of_not_ge hs,hl⟩
          · have hs₂ : h∉Ioc 0 H₁ := fun hh => hl hh.2
            simp [J,hs₁,hs₂]
      · have hneg (b : ℝ) : h∉Ioc 0 b := fun hh => hpos hh.1
        simp [J,hneg]
    _ = _ := by rw [lintegral_add_left hF,lintegral_Ioi_add_comp_neg]

/-- A nonsplit derivative of a slice certifies a loss on the original line.
In particular a successful certificate excludes an identically zero slice. -/
theorem intersection_le_of_bad_hasse_height (p : ℂ[X]) (θ h : ℝ)
    (bad : ∃ d, d+2≤p.natDegree ∧ ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits) :
    polynomialAngularCount p 0 θ h ≤ (p.natDegree-2:ℕ) := by
  obtain ⟨d,hd,hb⟩ := bad
  rw [polynomialAngularCount_zero_eq]
  apply intersection_le_of_nonsplit_hasse p d hd θ h _ hb
  intro hz
  apply hb
  have V := iterated_realSlice_eq_hasse p d (by omega) (exp ((θ:ℂ)*I)) h
  have hp : (d.factorial:ℝ)*(p.natDegree.choose d:ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.factorial_pos d).ne')
      (by exact_mod_cast (Nat.choose_pos (by omega : d≤p.natDegree)).ne')
  rw [hz,iterate_map_zero] at V
  rcases mul_eq_zero.mp V.symm with hh|hh
  · exact (hp (C_eq_zero.mp hh)).elim
  · rw [hh]
    exact Splits.zero

set_option maxHeartbeats 900000 in
/-- In each angular cell the two certified ranges may be different.
The derivative order and the successful sign may both vary pointwise. -/
theorem paired_grid_height_sum_le_lineDeficit
    (p : ℂ[X]) (hp : p.Monic) (hn : 2≤p.natDegree) (hc : IsCentered p)
    (N : ℕ) (hN : 0<N) (H₂ H₁ : ℕ → ℝ) (hH : ∀ i<N, 0≤H₂ i ∧ H₂ i≤H₁ i)
    (bad : ℝ → ℝ → Prop)
    (cert : ∀ θ h, bad θ h → ∃ d, d+2≤p.natDegree ∧ ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits)
    (strips : ∀ i<N, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      (∀ h ∈ Ioc 0 (H₂ i), bad θ h ∧ bad θ (-h)) ∧
      (∀ h ∈ Ioc (H₂ i) (H₁ i), bad θ h ∨ bad θ (-h))) :
    (Real.pi/N)*∑ i ∈ range N, (H₂ i+H₁ i) ≤ lineDeficit p := by
  classical
  let F (θ h : ℝ) : ℝ≥0∞ := if polynomialAngularCount p 0 θ h ≤ (p.natDegree-2:ℕ) then 1 else 0
  have meas (θ : ℝ) : Measurable (F θ) := by
    have hm : Measurable (fun h : ℝ => polynomialAngularCount p 0 θ h) := by
      simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
        (show Measurable (fun h : ℝ => ((0:ℝ),θ,h)) by fun_prop)
    exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
  have total := lineDeficit_ge_intersection_bound p hp (by omega) hc F (by
    filter_upwards with θ
    intro h
    rw [←polynomialAngularCount_zero_eq]
    dsimp only [F]
    split_ifs with hb
    · simpa only [mul_one] using two_le_missing_of_count_bound _ hn _ hb
    · simp)
  have hit {θ h : ℝ} (hb : bad θ h) : F θ h=1 := by
    exact ite_eq_left (intersection_le_of_bad_hasse_height p θ h (cert θ h hb))
  let a := Real.pi/(N:ℝ)
  have ha : 0<a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have cell (i : ℕ) (hi : i<N) (θ : ℝ) (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a)) :
      ENNReal.ofReal (H₂ i+H₁ i) ≤ ∫⁻ h : ℝ, F θ h := by
    obtain ⟨both,one⟩ := strips i hi θ hθ
    apply paired_height_integral_lower (F θ) (meas θ) (hH i hi).1 (hH i hi).2
    · intro h hh
      obtain ⟨hp',hn'⟩ := both h hh
      rw [hit hp',hit hn']
      norm_num
    · intro h hh
      rcases one h hh with h|h
      · rw [hit h]; exact le_self_add
      · rw [hit h]; exact le_add_self
  have integral : ENNReal.ofReal (a*∑ i ∈ range N, (H₂ i+H₁ i)) ≤
      ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, F θ h := by
    conv_rhs => rw [←hNa,lintegral_Icc_integer_multiple _ a ha.le N]
    rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg ha.le
      (add_nonneg (hH i (mem_range.mp hi)).1 ((hH i (mem_range.mp hi)).1.trans (hH i (mem_range.mp hi)).2)))]
    apply sum_le_sum
    intro i hi
    calc
      _ = ∫⁻ x in Icc (0:ℝ) a, ENNReal.ofReal (H₂ i+H₁ i) := by
        rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_mul ha.le,mul_comm]
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        apply cell i (mem_range.mp hi)
        simp only [Set.mem_Icc,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ht ⊢
        exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp (integral.trans total)

end EHP
