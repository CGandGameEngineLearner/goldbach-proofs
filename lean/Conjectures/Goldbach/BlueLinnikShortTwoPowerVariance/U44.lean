import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U43
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger044 for the common LinnikFiveUnconditional environment.

/- RowanCurve -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

lemma factor : (134735/100000:ℝ) ≤ Real.exp (298145/1000000) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 298145/1000000) 7)
  norm_num [sum_range_succ, Nat.factorial]

lemma iterate (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Icc 1 n, ‖s j‖ = 9/10) :
    ∀ m ∈ Icc (-9:ℤ) 9,
    ‖chain (fun j => beta (s j)) d0 n m‖ ≤ Real.exp ((n:ℝ)*(298145/1000000)) * v m := by
  induction n with
  | zero =>
    intro m _
    simp only [chain,d0,Nat.cast_zero,zero_mul,Real.exp_zero,one_mul]
    split_ifs with h
    · rw [h,norm_one,v_zero]
    rw [norm_zero]
    exact v_nonneg _
  | succ n ih =>
    intro m hm
    have ht : ∀ j ∈ Icc 1 n, ‖s j‖ = 9/10 := fun j hj =>
      hs _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, Nat.le_succ_of_le (mem_Icc.mp hj).2⟩)
    refine le_trans (step (hs (n+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)) _
      (Real.exp_pos _).le (ih ht) m hm) ?_
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right factor (v_nonneg m))
      (Real.exp_pos _).le

/- The integral comparison is specialized from GBLin.Pressure.mgf_of_parts
   (BlueLinnikSubpowerTripleVariance.BinaryPressure). -/
private theorem pa_ph_continuous : Continuous GBLin.ph := by
  unfold GBLin.ph
  fun_prop

private theorem pa_TB_continuous (s : ℂ) : Continuous (fun x : ℝ => TB s x) := by
  unfold TB GBLin.ph
  fun_prop
theorem mgf_const (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Icc 1 n, ‖s j‖ = 9/10) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp ((n:ℝ)*(298145/1000000)) := by
  have hph := pa_ph_continuous
  have hF : Continuous (fun t : ℝ => ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t)) :=
    continuous_finsetProd _
      (fun j _ => (pa_TB_continuous (s j)).comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun t : ℝ =>
      Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ (fun j _ =>
      Complex.continuous_re.comp
        (continuous_const.mul (hph.comp (continuous_const.mul continuous_id)))))
  have hmono :
      (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
        ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) (fun t _ => ?_)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j hj => exp_re_le_TB _ _ ((hs j hj).trans_le (by norm_num)))
  have hIc : (((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ) =
      chain (fun j => beta (s j)) d0 n 0 := by
    rw [← intervalIntegral.integral_ofReal, ← integral_prod_E n (fun j => beta (s j))]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_prod]
    exact prod_congr rfl (fun j _ => TB_eq_E _ _)
  have hbound := iterate n s hs 0 (by simp)
  rw [v_zero,mul_one] at hbound
  calc _ ≤ ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := hmono
    _ ≤ ‖(((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖chain (fun j => beta (s j)) d0 n 0‖ := by rw [hIc]
    _ ≤ _ := hbound

end
end Linnik2.Rowan

end

/- RowanNet -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {d : ℕ}

def gain (s z : Fin d → ℂ) : ℝ :=
  (𝔼 a, (s a * z a).re) - 298145/1000000

def dual (z : Fin d → ℂ) (a : Fin d) : ℂ :=
  if z a = 0 then 9/10 else ((9/10 : ℝ) : ℂ) * (conj (z a) / (‖z a‖:ℂ))

lemma dual_bound (z : Fin d → ℂ) (a : Fin d) :
    ‖dual z a‖ = 9 / 10 := by
  unfold dual
  split_ifs with h
  · simp
  rw [norm_mul,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num),Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr h),mul_one]

lemma dual_gain [NeZero d] (z : Fin d → ℂ) :
    gain (dual z) z = (9/10:ℝ) * (𝔼 a, ‖z a‖) - 298145/1000000 := by
  rw [gain, mul_expect]
  congr 1
  refine expect_congr rfl fun a _ => ?_
  unfold dual
  split_ifs with h
  · simp [h]
  have ht : (‖z a‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [mul_assoc,div_mul_eq_mul_div,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_pow,
    sq,mul_div_cancel_right₀ _ ht,←Complex.ofReal_mul,Complex.ofReal_re]

theorem finite (d : ℕ) [NeZero d] :
    ∃ S : Finset (Fin d → ℂ), (∀ s ∈ S, ∀ a, ‖s a‖ = 9/10) ∧
      ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (7165:ℝ)/10000 ≤ (𝔼 a, ‖z a‖) →
        ∃ s ∈ S, (3467:ℝ) / 10000 < gain s z := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {z : Fin d → ℂ | (7165:ℝ)/10000 ≤ (𝔼 a, ‖z a‖)}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {s : Fin d → ℂ // ∀ a, ‖s a‖ = 9/10}
  let U (s : E) := {z : Fin d → ℂ | (3467:ℝ)/10000 < gain s.val z}
  have hU (s : E) : IsOpen (U s) := by
    apply isOpen_lt continuous_const
    change Continuous (fun z => gain s.val z)
    simp only [gain, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin d → ℂ) : z ∈ Metric.closedBall (0 : Fin d → ℂ) 1 ↔ ∀ a, ‖z a‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ s, U s := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨dual z, dual_bound z⟩, ?_⟩
    change (3467:ℝ)/10000 < gain (dual z) z
    have h := show (7165:ℝ)/10000 ≤ (𝔼 a, ‖z a‖) from hz.2
    rw [dual_gain]
    linarith only [h]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact t.property
  intro z hz h
  obtain ⟨s, hs, hz'⟩ := Set.mem_iUnion₂.mp (hS ⟨(hball z).mpr hz, h⟩)
  exact ⟨s.val, mem_image_of_mem _ hs, hz'⟩

end
end Linnik2.Rowan

end

/- RowanMoment -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- Regroup the integral along residue classes, following OrbitPressure. -/
variable {d m : ℕ} [NeZero d] [NeZero m]

private def label (d : ℕ) [NeZero d] (j : ℕ) : Fin d :=
  ⟨(j-1) % d, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem label_idx (a : Fin d) (i : ℕ) :
    label d (a.val + 1 + d*i) = a := by
  apply Fin.ext
  change (a.val + 1 + d*i - 1) % d = a.val
  rw [show a.val + 1 + d*i - 1 = a.val + d*i by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

private theorem expand (d m : ℕ) [NeZero d] [NeZero m] (s : Fin d → ℂ) (t : ℝ) :
    ((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t) =
      (∑ j ∈ Icc 1 (d*m), (s (label d j) * ph (((2^j : ℕ):ℝ)*t)).re) -
      ((d*m:ℕ):ℝ) * (298145/1000000) := by
  have hE (f : Fin d → ℝ) : ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
    rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
    exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)
  rw [gain, mul_sub,hE, Net.sum_classes]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [label_idx]
  have hZ : (m:ℂ) * zz d m a t =
      ∑ i : Fin m, ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t) := by
    unfold zz
    simpa using Fintype.card_mul_expect
      (fun i : Fin m => ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t))
  rw [← Complex.re_sum, ← Finset.mul_sum, ← hZ, mul_left_comm (s a)]
  simp [Complex.mul_re]

def moment (m : ℕ) [NeZero m] (s : Fin d → ℂ) (t : ℝ) : ℝ :=
  Real.exp (((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t))

theorem moment_pos (s : Fin d → ℂ) (t : ℝ) : 0 < moment m s t := Real.exp_pos _

theorem moment_continuous (s : Fin d → ℂ) : Continuous (moment m s) := by
  unfold moment
  simp only [gain, zz, Fintype.expect_eq_sum_div_card, ph]
  fun_prop

theorem moment_le (s : Fin d → ℂ) (hs : ∀ a, ‖s a‖ = 9/10) :
    (∫ t in Set.Ioc (0:ℝ) 1, moment m s t) ≤ 1 := by
  have hm := mgf_const (d*m) (fun j => s (label d j)) (fun _ _ => hs _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hm
  simp_rw [moment, expand d m, Real.exp_sub]
  rw [integral_div, div_le_one (Real.exp_pos _)]
  exact hm

end
end Linnik2.Rowan

end

/- RowanGrid -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- The LongArc grid argument as in OrbitNetBase, for the first absolute moment. -/
open GBLin.LongArc
open scoped ENNReal

def meanAbs (d m : ℕ) [NeZero d] [NeZero m] (t : ℝ) : ℝ :=
  𝔼 a : Fin d, ‖zz d m a t‖

def heat (d m : ℕ) [NeZero d] [NeZero m] : Finset ℕ :=
  (range (LongArc.cells (d*m))).filter
    (fun j => ∃ t ∈ LongArc.cell (d*m) j, (71651:ℝ)/100000 < meanAbs d m t)

def heatSet (d m : ℕ) [NeZero d] [NeZero m] : Set ℝ :=
  ⋃ j ∈ heat d m, LongArc.cell (d*m) j

theorem meanAbs_lipschitz (d m : ℕ) [NeZero d] [NeZero m] (s t : ℝ) :
    |meanAbs d m s - meanAbs d m t| ≤ 8 * (2:ℝ)^(d*m) * |s-t| := by
  unfold meanAbs
  rw [← expect_sub_distrib, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le (zz d m a s) (zz d m a t)).trans (zz_lipschitz d m a s t)

theorem heat_cover (d m : ℕ) [NeZero d] [NeZero m] :
    Set.Ioc (0:ℝ) 1 ∩ {t | (71651:ℝ)/100000 < meanAbs d m t} ⊆ heatSet d m := by
  let L := d*m
  have hL : 0 < L := Nat.mul_pos (NeZero.pos d) (NeZero.pos m)
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  rintro x ⟨⟨hx, hx'⟩, hb⟩
  have hx0 := mul_pos hx h
  have hu : ⌈x * cells L⌉₊ ≤ cells L :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hx')
  have hp : 0 < ⌈x * cells L⌉₊ := Nat.ceil_pos.mpr hx0
  let j := ⌈x * cells L⌉₊ - 1
  have he : (j:ℝ) + 1 = ⌈x * cells L⌉₊ := by
    exact_mod_cast (show j+1 = ⌈x * cells L⌉₊ by unfold j; omega)
  have hc : x ∈ cell L j := by
    rw [cell, Set.mem_Ioc, div_lt_iff₀ h, le_div_iff₀ h, he]
    exact ⟨by linarith [Nat.ceil_lt_add_one hx0.le], Nat.le_ceil _⟩
  have hj : j ∈ heat d m :=
    mem_filter.mpr ⟨mem_range.mpr (by change j < cells L; unfold j; omega), x, hc, hb⟩
  exact Set.mem_biUnion hj hc

theorem heat_inside {d m : ℕ} [NeZero d] [NeZero m] :
    heatSet d m ⊆ Set.Ioc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have h : (0 : ℝ) < cells (d*m) := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  refine ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (j:ℝ)/cells (d*m)) ht.1, ht.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast hj'

theorem heat_disjoint (d m : ℕ) [NeZero d] [NeZero m] :
    Set.PairwiseDisjoint (heat d m : Set ℕ) (cell (d*m)) := by
  intro i _ j _ hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (cell (d*m) i) (cell (d*m) j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact not_le.mpr hj.1 (hi.2.trans (div_le_div_of_nonneg_right h (by positivity)))
  exact (lt_or_gt_of_ne hij).elim aux fun h => (aux h).symm

theorem heat_measurable (d m : ℕ) [NeZero d] [NeZero m] : MeasurableSet (heatSet d m) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

theorem heat_measure (d m : ℕ) [NeZero d] [NeZero m] :
    volume.real (heatSet d m) = (heat d m).card / (cells (d*m):ℝ) := by
  rw [heatSet, measureReal_biUnion_finset (heat_disjoint d m) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  simp only [Measure.real, cell_volume, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(cells (d*m):ℝ)), sum_const, nsmul_eq_mul, mul_one_div]

theorem heat_lower {d m : ℕ} [NeZero d] [NeZero m] (hL : 40 ≤ d*m) {t : ℝ}
    (ht : t ∈ heatSet d m) : (7165:ℝ)/10000 ≤ meanAbs d m t := by
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨s, hs, hx⟩ := (mem_filter.mp hj).2
  have hsmall : 8 * (2:ℝ)^(d*m) * (1 / (cells (d*m):ℝ)) ≤ 1 / 100000 := by
    rw [cells_cast]
    have hl : (40 : ℝ) ≤ (↑(d*m:ℕ):ℝ) := by exact_mod_cast hL
    have hp : (0:ℝ) < (↑(d*m:ℕ):ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hclose := (meanAbs_lipschitz d m s t).trans
    ((mul_le_mul_of_nonneg_left (cell_width hs ht) (by positivity)).trans hsmall)
  linarith only [hx, (abs_le.mp hclose).2]

end
end Linnik2.Rowan

end

/- RowanCover -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open GBLin.LongArc
private theorem cover_measure {d m : ℕ} [NeZero d] [NeZero m] (hL : 40 ≤ d*m)
    (S : Finset (Fin d → ℂ)) (hs : ∀ s ∈ S, ∀ a, ‖s a‖ = 9/10)
    (hcover : ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (7165:ℝ)/10000 ≤ (𝔼 a, ‖z a‖) →
      ∃ s ∈ S, (3467:ℝ)/10000 < gain s z) :
    volume.real (heatSet d m) * Real.exp ((3467/10000) * ((d*m:ℕ):ℝ)) ≤ S.card := by
  let F (t : ℝ) := ∑ s ∈ S, moment m s t
  let T := Real.exp ((3467/10000) * ((d*m:ℕ):ℝ))
  have hcont : Continuous F :=
    continuous_finsetSum _ (fun s _ => moment_continuous s)
  have hi : IntegrableOn F (Set.Ioc (0:ℝ) 1) := hcont.integrableOn_Ioc
  have hn (t : ℝ) : 0 ≤ F t := sum_nonneg fun _ _ => (moment_pos _ _).le
  have ht (t : ℝ) (ht : t ∈ heatSet d m) : T ≤ F t := by
    obtain ⟨s, hs, hu⟩ := hcover (fun a => zz d m a t)
      (fun a => zz_le d m a t) (heat_lower hL ht)
    refine le_trans ?_ (single_le_sum (f := fun s => moment m s t)
      (fun _ _ => (moment_pos _ _).le) hs)
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (3467/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)
  calc
    _ = ∫ _t in heatSet d m, T := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in heatSet d m, F t :=
      setIntegral_mono_on (continuous_const.integrableOn_Ioc.mono_set heat_inside)
        (hi.mono_set heat_inside) (heat_measurable d m) ht
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, F t :=
      setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @heat_inside d m _ _ _)
    _ = ∑ s ∈ S, ∫ t in Set.Ioc (0:ℝ) 1, moment m s t :=
      integral_finsetSum _ (fun s _ => (moment_continuous s).integrableOn_Ioc)
    _ ≤ ∑ _s ∈ S, (1:ℝ) := sum_le_sum fun s hs' => moment_le _ (hs s hs')
    _ = _ := by simp

/-- A fixed number of residue classes costs only a fixed factor. -/
theorem heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], 40 ≤ d*m →
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨S, hs, hcover⟩ := finite d
  refine ⟨(S.card:ℝ) + 1, by positivity, ?_⟩
  intro m _ hL
  have hm := cover_measure hL S hs hcover
  have hC : (0:ℝ) < cells (d*m) := Nat.cast_pos.mpr (cells_pos (by omega))
  rw [heat_measure, div_mul_eq_mul_div, div_le_iff₀ hC] at hm
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)

theorem eventually_heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨C, hC, h⟩ := heat_bound d
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 40] with m hm
  exact h m (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos d)))

end
end Linnik2.Rowan

end

/- RowanThin -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

def spread (X d b : ℕ) [NeZero X] (y : ZMod X) :=
  𝔼 a : Fin d, ‖symb (ray X d (b*2^a.val)) y‖

lemma spread_meanAbs [NeZero X] [NeZero d] [NeZero (span d X)] (b : ℕ) (y : ZMod X) :
    spread X d b y = meanAbs d (span d X) (ang ((b:ZMod X)*y)) := by
  simp only [spread,meanAbs,ray_zz,Complex.norm_conj]

def glow (X d b : ℕ) [NeZero X] :=
  univ.filter fun y : ZMod X => (71651:ℝ)/100000 < spread X d b y

def scopeSet (d m b : ℕ) [NeZero d] [NeZero m] :=
  centres b (d*m) (insert 0 (heat d m))

lemma heat_covering [NeZero X] [NeZero d] [NeZero (span d X)]
    (hb : 0 < b) (hl : 2 ≤ Orbit.steps d X) :
    Covered (gridJ (Orbit.steps d X)) (glow X d b) (scopeSet d (span d X) b) := by
  apply centres_cover hb
  intro y hy
  have he := (mem_filter.mp hy).2
  rw [spread_meanAbs] at he
  let t := ang ((b:ZMod X)*y)
  by_cases ht : t = 0
  · refine ⟨0,mem_insert_self ..,?_⟩
    change tight _ _ t
    simp [tight,ht]
  have h₁ : 0 < t := lt_of_le_of_ne (by unfold t ang; positivity) (Ne.symm ht)
  have h₂ : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt _).le) (by positivity)
  have hu := heat_cover d (span d X) (show t ∈ _ from ⟨⟨h₁,h₂⟩,he⟩)
  obtain ⟨i,hi,hg⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨i,mem_insert_of_mem hi,cells_tight hl hg⟩

def HeatLaw (d : ℕ) [NeZero d] :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * cells (d*m) *
        Real.exp (-(3467/10000)*((d*m:ℕ):ℝ))

lemma scopeSet_bound [NeZero d] [NeZero m] (b : ℕ) (hl : 1 ≤ d*m)
    (hu : ((heat d m).card:ℝ) ≤ C*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ))) :
    ((scopeSet d m b).card:ℝ) ≤ b*(C+1)*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ)) := by
  have hn := (centres_card b (d*m) (insert 0 (heat d m))).trans
    (Nat.mul_le_mul_left b (card_insert_le ..))
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hn) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,extra_slot hl]) (Nat.cast_nonneg _)

lemma scopeSet_thin [NeZero d] (h : HeatLaw d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      Thin X (gridJ (Orbit.steps d X)) (scopeSet d (span d X) b) ε := by
  obtain ⟨C,hC,hu⟩ := h
  have hd := NeZero.pos d
  filter_upwards [steps_thin hd (show 0 < b*(C+1) by positivity) he,
    (span_grows hd).eventually hu] with X hv hs
  intro _
  exact hv _ (scopeSet_bound b (Nat.mul_pos hd (NeZero.pos _)) hs)

def Removed (d h b k : ℕ) (ε : ℝ) :=
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W : ℕ, Encloses W Y → W ∣ X →
      ∀ T : Finset (ZMod X), T ⊆ glow X d b → Outside T W →
        score k h T (P X) ≤ ε

theorem reject [NeZero d] (ha : HeatLaw d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (he : 0 < ε) : Removed d h b k ε := by
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_prime hk hh he
  refine ⟨Y,hY,?_⟩
  have hd := NeZero.pos d
  filter_upwards [hu,scopeSet_thin ha hb hδ,(steps_grow hd).eventually_ge_atTop 2,
    (span_grows hd).eventually_ge_atTop 1] with X hx ht hm hn
  intro _ W hw hwx T hT ho
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hn⟩
  exact hx _ W T _ ht (fun y hy => heat_covering hb hm y (hT hy)) hw hwx ho

theorem wheel_rejected (hE : Removed d h b k ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      score k h (outer (wheel n.factorial) (glow X d b)) (P X) ≤ ε := by
  obtain ⟨Y,_,hu⟩ := hE
  filter_upwards [eventually_ge_atTop Y] with n hn
  filter_upwards [hu] with X hx
  intro _ hw
  exact hx _ (wheel_encloses hn) hw _ (filter_subset ..) (fun y hy => (mem_filter.mp hy).2)

end
end Linnik2.Rowan

end

/- RowanMass -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

lemma wide_ray [NeZero X] [NeZero d] {y : ZMod X} (hy : y ∈ glow X d b) :
    ∃ a : Fin d, (1:ℝ) ≤ 2^40 * ‖symb (ray X d (b * 2^a.val)) y‖^40 := by
  have he := (mem_filter.mp hy).2
  unfold spread at he
  obtain ⟨a,_,ha⟩ := exists_lt_of_lt_expect univ_nonempty he
  have hp : (1:ℝ) ≤ 2*‖symb (ray X d (b*2^a.val)) y‖ := by linarith only [ha]
  refine ⟨a,?_⟩
  simpa only [mul_pow] using (one_le_pow₀ hp (n:=40))

lemma noscore [NeZero X] [NeZero d] {T : Finset (ZMod X)} (ht : T ⊆ glow X d b)
    (f : ZMod X → ℝ) :
    energy T f ≤ 2^40 * ∑ a : Fin d, score d (b*2^a.val) T f := by
  unfold Orbit.energy score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨a,ha⟩ := wide_ray (ht hy)
  let F : Fin d → ℝ := fun j => ‖symb (ray X d (b*2^j.val)) y‖^40 * ‖coeff f y‖^2
  have hu : F a ≤ ∑ i, F i := single_le_sum (fun j _ => by unfold F; positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^40 by positivity))
  unfold F
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ha

def lit (X n d b : ℕ) [NeZero X] :=
  outer (wheel n.factorial) (glow X d b)

lemma join_mass [NeZero X] [NeZero d]
    (h : ∀ a : Fin d, score d (b*2^a.val) (lit X n d b) (P X) ≤ ε/(2^40*d)) :
    energy (lit X n d b) (P X) ≤ ε := by
  refine (noscore (b:=b) (d:=d) (show lit X n d b ⊆ _ from filter_subset ..) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity : (0:ℝ) ≤ 2^40)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_div_cancel₀ _ (by have := NeZero.pos d; positivity)

theorem mass_limit (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (lit X n d b) (P X) ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  have ha : HeatLaw d := eventually_heat_bound d
  have hδ : 0 < ε/(2^40*d) := by positivity
  have hu (a : Fin d) := wheel_rejected (reject ha hd
    (by positivity : 0 < b*2^a.val) hb hδ)
  filter_upwards [eventually_all.mpr hu] with n hn
  filter_upwards [eventually_all.mpr hn] with X hx
  intro _ hw
  exact join_mass fun a => hx a hw

end
end Linnik2.Rowan

end

/- RowanColor -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X]
lemma lit_locked (hw : W ∣ wheel d) (hn : W ∣ wheel n.factorial) (b : ℕ) :
    Locked W (lit X n d b) := by
  intro y hy z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨?_,?_⟩
  · have he : spread X d b (y-z) = spread X d b y := by
      simp only [spread,symb_twist hw hz]
    exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ (mem_filter.mp h₁).2⟩
  · have he : (wheel n.factorial:ZMod X)*z = 0 := by
      obtain ⟨a,ha⟩ := hn
      rw [ha,Nat.cast_mul,mul_comm (W:ZMod X),mul_assoc,mem_ann.mp hz,mul_zero]
    rw [mul_sub,he,sub_zero]
    exact h₂

variable [NeZero W]
lemma lit_mass (l : (ZMod W)ˣ) (hd : 0 < d) (hb : 0 < b)
    (hw : W ∣ wheel d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (lit X n d b) (P X * color l) ≤ ε := by
  have hp := NeZero.pos W
  have hδ : 0 < ε/((W:ℝ)^2*W) := by positivity
  filter_upwards [mass_limit hd hb hδ,eventually_ge_atTop d] with n hn hs
  have hw' : W ∣ wheel n.factorial := hw.trans
    (Nat.mul_dvd_mul_left _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.dvd_factorial hd hs)))
  filter_upwards [hn] with X hx
  intro _ hwx
  have hu := energy_mask (lit_locked hw hw' b) hp (P X) (color_inv l (hw'.trans hwx))
  have hv := (le_div_iff₀ (by positivity : (0:ℝ)<(W:ℝ)^2*W)).mp (hx hwx)
  rw [mul_comm,mul_assoc] at hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (color_bound l)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))).trans hv)

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}
lemma lit_cut (X n d b : ℕ) [NeZero X] :
    cut X (wheel n.factorial) (spread X d b) ((71651:ℝ)/100000) = lit X n d b := by
  ext
  simp [lit,Orbit.outer,glow,Orbit.cut,and_comm]

def SmallMean (o : Run s m l η) (d b : ℕ) (Y₀ : FieldAt) (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models,
    energy (cut x.modulus (wheel n.factorial) (spread x.modulus d b) A) (Y₀ x) ≤ ε

theorem raw_mean [NeZero w] (o : Run s (k+1) l η) (hd : 0 < d) (hb : 0 < b)
    (hw : w ∣ wheel d) (j h : ℕ) :
    SmallMean o d b (rawPrime j h l) ((71651:ℝ)/100000) := by
  intro ε he
  filter_upwards [lit_mass l hd hb hw he] with n hn
  filter_upwards [o.space_tends.eventually hn,o.tends.eventually_ge_atTop n] with x hx hx'
  have hdvd : wheel n.factorial ∣ x.modulus :=
    (wheel_chain hx').trans (dvd_mul_right _ _)
  rw [lit_cut]
  exact (shifted_energy ..).trans (hx hdvd)

end
end Linnik2.Rowan

end

/- RowanPass -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P
open Orbit.Binary
variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable [NeZero X] {F G : ZMod X → ℝ}

lemma pass_one {B : ZMod X → ℝ} (ha : Price (fun y => (B y:ℂ)) 1)
    (hp : ∀ y, 0 ≤ B y) (hu : ∀ y, B y ≤ 1) (W m : ℕ)
    (ht : 0 ≤ A) (hc : 0 < C) (he : 0 ≤ ε)
    (hv : ∀ z, |pair (F-G) (follow z G)| ≤ ε) :
    Orbit.energy (cut X W B C) G ≤ (A/C)^m * size F +
      (Orbit.energy (cut X W B A) F + 4*ε)/C^m := by
  have h : Price (fun y => ((B y^m:ℝ):ℂ)) 1 := by
    simpa only [Complex.ofReal_pow,one_pow] using ha.power m
  rw [div_pow,div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity),mul_comm _ (C^m)]
  refine (lower_power W m hp hc.le G).trans ((shell_price W h
    (fun y => pow_nonneg (hp y) _) he hv).trans ?_)
  rw [←add_assoc,mul_one]
  exact add_le_add_left (upper_power W m hp hu ht F) _

def viewAt (b : ℕ) (y : ZMod X) (a : Fin d) : ℂ :=
  conj (symb (ray X d (button a b)) y)

lemma assay_sum [NeZero d] (b : ℕ) (β : Fin d → ℂ) (y : ZMod X) :
    assay id (fun _ => b) β y =
      (d:ℝ) * (𝔼 a, (β a * viewAt b y a).re) := by
  simpa only [assay,viewAt,reading,id_eq,Fintype.card_fin]
    using (Fintype.card_mul_expect (fun a => (β a * viewAt b y a).re)).symm

lemma upper_read (b : ℕ) {β : Fin d → ℂ} (hβ : ∀ i, ‖β i‖ = 9/10) (y : ZMod X) :
    assay id (fun _ => b) β y ≤ ((9:ℝ)/10*d) * spread X d b y := by
  rw [mul_assoc]
  have h : (d:ℝ) * spread X d b y = ∑ a : Fin d, ‖symb (ray X d (b*2^a.val)) y‖ := by
    simpa only [spread,Fintype.card_fin] using Fintype.card_mul_expect
      (fun a : Fin d => ‖symb (ray X d (b*2^a.val)) y‖)
  rw [h,mul_sum]
  exact sum_le_sum fun i _ => (le_abs_self _).trans ((reading_bound ..).trans_eq (by rw [hβ];rfl))

end
end Linnik2.Rowan

end

/- RowanRead -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P
open Orbit.Binary
variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable [NeZero X] {F G : ZMod X → ℝ}

theorem read_low [NeZero w] (hy : Profile o j h Y₀) (hj : 0 < j) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (hw : w ∣ wheel d) (hc : (71651:ℝ)/100000 < C)
    {β : Fin d → ℂ} (hβ : ∀ i, ‖β i‖ = 9/10) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models,
      Orbit.energy (cut x.modulus (wheel n.factorial) (assay id (fun _ => b) β)
        (9/10*d*C)) (Y₀ x) ≤ ε := by
  obtain ⟨D,hD,hu⟩ := o.raw_moment hj hh (by decide : 2 ≤ 8)
  have ht : scale β (9/10*d*((71651:ℝ)/100000)) < scale β (9/10*d*C) :=
    (scale_lt β).mpr (mul_lt_mul_of_pos_left hc (by positivity))
  have ht₀ := scale_nonneg β (by positivity : (0:ℝ) ≤ 9/10*d*((71651:ℝ)/100000))
  obtain ⟨m,δ,hδ,hs⟩ := slope ht₀ ht hD he
  filter_upwards [raw_mean o hd hb hw j h δ hδ] with n hn
  filter_upwards [hn,hu,test_flow hy hj hh δ hδ] with x hx hx' hv
  have hs' := pass_one (scaled_price id (fun _ => b) β)
    (fun y => (assay_scaled ..).1) (fun y => (assay_scaled ..).2)
    (wheel n.factorial) m ht₀ (ht₀.trans_lt ht) hδ.le hv
  simp only [Orbit.cut,scale_lt] at hs'
  refine hs'.trans (hs _ _ hx' (le_trans ?_ hx))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro y hy'
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy').2
  exact mem_filter.mpr ⟨mem_univ _,h₁,lt_of_mul_lt_mul_left
    (h₂.trans_le (upper_read b hβ y)) (by positivity)⟩

theorem approximate (d : ℕ) [NeZero d] (hac : A < C) :
    ∃ S : Finset (Fin d → ℂ), (∀ s ∈ S, ∀ a, ‖s a‖ = 9/10) ∧
      ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → C ≤ (𝔼 a, ‖z a‖) →
        ∃ s ∈ S, (9/10*A - 298145/1000000:ℝ) < gain s z := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {z : Fin d → ℂ | C ≤ (𝔼 a, ‖z a‖)}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {s : Fin d → ℂ // ∀ a, ‖s a‖ = 9/10}
  let U (s : E) := {z : Fin d → ℂ | (9/10*A - 298145/1000000:ℝ) < gain s.val z}
  have hU (s : E) : IsOpen (U s) := by
    apply isOpen_lt continuous_const
    change Continuous (fun z => gain s.val z)
    simp only [gain, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin d → ℂ) : z ∈ Metric.closedBall (0 : Fin d → ℂ) 1 ↔ ∀ a, ‖z a‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ s, U s := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨dual z, dual_bound z⟩, ?_⟩
    change (9/10*A - 298145/1000000:ℝ) < gain (dual z) z
    have h := show C ≤ (𝔼 a, ‖z a‖) from hz.2
    rw [dual_gain]
    linarith only [h,hac]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact t.property
  intro z hz h
  obtain ⟨s, hs, hz'⟩ := Set.mem_iUnion₂.mp (hS ⟨(hball z).mpr hz, h⟩)
  exact ⟨s.val, mem_image_of_mem _ hs, hz'⟩

end
end Linnik2.Rowan

end

/- RowanLimit -/
section
namespace Linnik2.Rowan
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P
open Orbit.Binary
variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable [NeZero X] {F G : ZMod X → ℝ}

theorem energy_subcover {I : Type} (S : Finset I) (T : I → Finset (ZMod X))
    (U : Finset (ZMod X)) (F : ZMod X → ℝ) (hc : ∀ y ∈ U, ∃ i ∈ S, y ∈ T i) :
    Orbit.energy U F ≤ ∑ i ∈ S, Orbit.energy (T i) F := by
  let f := fun y => ‖coeff F y‖^2
  let g := fun (i : I) y => if y ∈ T i then f y else 0
  have hg (i : I) (y) : 0 ≤ g i y := by unfold g f; split <;> positivity
  calc
    _ ≤ ∑ y ∈ U, ∑ i ∈ S, g i y := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i,hi,ht⟩ := hc y hy
      simpa only [g,ht,ite_true,f] using
        single_le_sum (s:=S) (f:=fun i => g i y) (fun _ _ => hg _ _) hi
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun _ _ _ => hg i _)) ?_
      have hi : (univ : Finset (ZMod X)) ∩ T i = T i := by ext; simp
      simp [g,f,Orbit.energy,hi]

/-- First absolute moment of the dyadic multipliers, uniformly over
arbitrary phases chosen independently at each fixed exponent label. -/
theorem profile_mean [NeZero w] (hy : Profile o j h Y₀) (hj : 0 < j) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (hw : w ∣ wheel d) (hc : (71651:ℝ)/100000 < C) :
    SmallMean o d b Y₀ C := by
  intro ε he
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨A,ha,hac⟩ := exists_between hc
  obtain ⟨S,hs,hcover⟩ := approximate d hac
  let δ := ε/(S.card+1:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [(eventually_all_finset S).mpr
    (fun _ hi => read_low hy hj hh hd hb hw ha (hs _ hi) hδ)] with n hn
  filter_upwards [(eventually_all_finset S).mpr hn] with x hx
  have hu : (S.card:ℝ)*δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine le_trans (energy_subcover S (fun β => Orbit.cut x.modulus (wheel n.factorial)
    (assay id (fun _ => b) β) (9/10*d*A)) _ _ ?_)
    ((sum_le_sum hx).trans ((sum_const _).trans_le (by rw [nsmul_eq_mul]; exact hu)))
  intro y hy'
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy').2
  have hl : C ≤ 𝔼 a : Fin d, ‖viewAt b y a‖ := by
    simpa only [viewAt,button,Complex.norm_conj,spread] using h₂.le
  obtain ⟨β,hi,hβ⟩ := hcover _ (fun a => by
    rw [viewAt,Complex.norm_conj]
    exact symb_bound ..) hl
  refine ⟨β,hi,mem_filter.mpr ⟨mem_univ _,h₁,?_⟩⟩
  rw [assay_sum,mul_comm (9/10:ℝ),mul_assoc]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_iff_right _ |>.mp hβ) (by positivity)

end
end Linnik2.Rowan

end

/- OarRate -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

/-- Quantitative tangent estimate. The single constant controls both
the remainder and the interval of validity. It can be chosen uniformly
over the cyclic groups even when the power sums vary with the order. -/
def Mark (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r a : ℝ) :=
  0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → t*a ≤ 1 →
    Seal S T (1 + (t:ℂ) • Q) (1+t*r+t^2*a)

lemma Mark.relax (h : Mark S T Q r a) (hrs : r ≤ s) (hab : a ≤ b) :
    Mark S T Q s b := by
  refine ⟨h.1.trans hab,fun t ht hu => (h.2 t ht ?_).le ?_⟩
  · exact (mul_le_mul_of_nonneg_left hab ht).trans hu
  gcongr

lemma Mark.base (h : Seal S T Q r) : Mark S T Q r 0 := by
  refine ⟨le_rfl,fun t ht _ => ?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,mul_zero,add_zero] using
    (Finch.unit S T).add (h.scale (t:ℂ))

lemma Mark.add (h : Mark S T Q r a) (g : Mark S T K s b) :
    Mark S T (Q+K) (r+s) (2*(a+b)) := by
  have ha := h.1
  have hb := g.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have h₁ := h.2 (2*t) (by positivity) (by nlinarith)
  have h₂ := g.2 (2*t) (by positivity) (by nlinarith)
  have h₃ := ((h₁.add h₂).scale ((2:ℂ)⁻¹))
  rw [norm_inv,Complex.norm_ofNat] at h₃
  convert h₃ using 1
  · ext x y
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  ring

end
end Linnik2.Finch.Oar

end

/- OarSimple -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma scalar (f g : ZMod N → ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ r) (hg : ∀ y ∈ T, ‖g y‖ ≤ s) :
    Seal S T (fun x y => f x*g y) (r*s) := by
  have hp : Price S (fun (_ _ : Unit) => f) r := by
    refine ⟨hr,fun x hx => ?_⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2
  have hq : Price T (fun (_ _ : Unit) => g) s := by
    refine ⟨hs,fun x hx => ?_⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hg x hx) 2
  have hm : Slice (fun (_ _ _ : Unit) => 1) := by intro v; simp
  have he : (fun x y => f x*g y) =
      symbol (fun (_ _ : Unit) => f) (fun (_ _ : Unit) => g)
        (fun (_ _ _ : Unit) => 1) (fun _ => 1) (fun _ _ => 0) := by
    funext x y
    simp [symbol,accent,expect_eq_sum_div_card]
  rw [he]
  exact atomic hp hq hm (by simp) _

lemma left_seal (T : Set (ZMod N)) (f : ZMod N → ℂ) (hr : 0 ≤ r)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ r) : Seal S T (fun x _ => f x) r := by
  simpa using scalar (T:=T) f (fun _ => 1) hr zero_le_one hf (by simp)

lemma right_seal (S : Set (ZMod N)) (f : ZMod N → ℂ) (hr : 0 ≤ r)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ r) : Seal S T (fun _ y => f y) r := by
  simpa using scalar (S:=S) (fun _ => 1) f zero_le_one hr (by simp) hf

end
end Linnik2.Finch.Oar

end

/- OarMix -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma Mark.scale (h : Mark S T Q r a) (hc : 0 ≤ c) :
    Mark S T ((c:ℂ) • Q) (c*r) ((c+c^2)*a) := by
  have ha := h.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have hl : t*c*a ≤ 1 := by
    refine le_trans ?_ hu
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) ha) ht
  have hh := h.2 (t*c) (by positivity) hl
  rw [Complex.ofReal_mul,←smul_smul] at hh
  apply hh.le
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg t) hc) ha]

omit [Fintype I] in
lemma Mark.finite {u : Finset I} {f : I → ZMod N → ZMod N → ℂ} {g : I → ℝ}
    (h : ∀ i ∈ u, Mark S T (f i) (g i) a) (ha : 0 ≤ a) :
    Mark S T (∑ i ∈ u, f i) (∑ i ∈ u, g i) (4^u.card * a) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,pow_zero,one_mul]
    exact (Mark.base (Finch.zero ..)).relax le_rfl ha
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ]
    have hu := ih fun j hj => h j (mem_insert_of_mem hj)
    apply ((h i (mem_insert_self ..)).add hu).relax le_rfl
    linarith only [le_mul_of_one_le_left ha (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)
      (n:=u.card))]

lemma Mark.mean [Nonempty I] {f : I → ZMod N → ZMod N → ℂ} {g : I → ℝ}
    (h : ∀ i, Mark S T (f i) (g i) a) :
    Mark S T (fun x y => 𝔼 i, f i x y) (𝔼 i, g i) a := by
  have ha := (h (Classical.arbitrary I)).1
  refine ⟨ha,fun t ht hu => ?_⟩
  have hs := seal_sum univ _ _ (fun i _ => (h i).2 t ht hu)
  have hc := hs.scale (((Fintype.card I:ℝ)⁻¹):ℂ)
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hc
  convert hc using 1
  · funext x y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,Finset.sum_apply]
    simp only [sum_add_distrib,sum_const,card_univ,←mul_sum,nsmul_eq_mul,expect_eq_sum_div_card]
    push_cast
    field_simp
  simp only [sum_add_distrib,sum_const,card_univ,←mul_sum,nsmul_eq_mul,expect_eq_sum_div_card]
  field_simp

end
end Linnik2.Finch.Oar

end

/- OarOffset -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma Mark.constant (S T : Set (ZMod N)) (c : ℝ) :
    Mark S T (fun _ _ => (c:ℂ)) c |c| := by
  refine ⟨abs_nonneg _,fun t ht hu => ?_⟩
  have hn : 0 ≤ 1+t*c := by
    nlinarith [neg_le_abs c]
  have hs := (Finch.unit S T).scale (Complex.ofReal (1+t*c))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,mul_one] at hs
  convert hs.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (abs_nonneg c))) using 1
  funext x y
  simp

lemma Mark.shift (h : Mark S T Q r a) (c : ℝ) :
    Mark S T (Q + (fun _ _ => (c:ℂ))) (r+c) (2*(a+|c|)) :=
  h.add (Mark.constant ..)

lemma Mark.tends (h : Mark S T Q r a) : Slope S T Q r := by
  intro b hb
  have ht : Tendsto (fun u : ℝ => u^2*a) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun u : ℝ => u^2*a) by fun_prop).continuousAt (x:=0)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    ht.eventually (ge_mem_nhds (sub_pos.mpr hb))] with u hu hv
  have hm := h.2 (u^2) (sq_nonneg u) hu
  rw [Complex.ofReal_pow] at hm
  apply hm.le
  change u^2*a ≤ b-r at hv
  nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg u)]

lemma Mark.repair {f : ℝ → ZMod N → ZMod N → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ t, 0 ≤ t → t*a ≤ 1 → Seal S T (f t) b)
    (hs : ∀ t : ℝ, 0 ≤ t → t*a ≤ 1 →
      Seal S T (1 + (t:ℂ) • Q + ((t:ℂ)^2) • f t) (1+t*r+t^2*a)) :
    Mark S T Q r (a+b) := by
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have h : t*a ≤ 1 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) ht).trans hu
  have hg := (hs t ht h).add ((hf t ht h).scale (-(t:ℂ)^2))
  rw [neg_smul,add_neg_cancel_right,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hg
  convert hg using 1
  ring

end
end Linnik2.Finch.Oar

end

/- OarPair -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def phase (t x : ℝ) : ℂ :=
  Complex.ofReal (1-t*x^2) + Complex.ofReal (√(2*t)*x) * Complex.I

lemma phase_bound (ht : 0 ≤ t) {x : ℝ} (hx : |x| ≤ a) :
    ‖phase t x‖ ≤ √(1+t^2*a^4) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity),←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hh : x^4 ≤ a^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 2
  simp only [phase, Complex.add_re, Complex.add_im, Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  rw [←sq (√(2*t)*x),mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

lemma phase_dot (ht : 0 ≤ t) (x y : ℝ) :
    (2:ℂ)⁻¹ * (phase t x * phase t (-y) + phase t (-x)*phase t y) =
    1 + (t:ℂ)*Complex.ofReal (-(x-y)^2) + (t:ℂ)^2 * (Complex.ofReal (x^2)*Complex.ofReal (y^2)) := by
  have h : (Complex.ofReal (√(2*t)))^2 = (2:ℂ)*t := by
    rw [←Complex.ofReal_pow,sq_sqrt (by positivity)]
    push_cast
    rfl
  unfold phase
  push_cast
  linear_combination
    - ↑x * ↑y * Complex.I^2 * h - 2 * ↑x * ↑y * ↑t * Complex.I_sq

lemma plusminus {D : ZMod N → ZMod N → ℂ} (hq : Seal S T Q r)
    (hk : Seal S T K r) (he : ∀ x y, (2:ℂ)⁻¹ * (Q x y + K x y) = D x y) :
    Seal S T D r := by
  have h := (hq.add hk).scale ((2:ℂ)⁻¹)
  rw [norm_inv,Complex.norm_ofNat,show (2:ℝ)⁻¹ * (r+r) = r by ring] at h
  have hu : ((2:ℂ)⁻¹ • (Q+K)) = D := funext fun x => funext (he x)
  rw [hu] at h
  exact h

end
end Linnik2.Finch.Oar

end

/- OarSquare -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma phase_seal (f g : ZMod N → ℝ) (hf : ∀ x ∈ S, |f x| ≤ a)
    (hg : ∀ y ∈ T, |g y| ≤ a) (ht : 0 ≤ t) :
    Seal S T (fun x y => phase t (f x)*phase t (g y)) (1+t^2*a^4) := by
  have h := scalar (S:=S) (T:=T) (fun x => phase t (f x)) (fun y => phase t (g y))
    (sqrt_nonneg _) (sqrt_nonneg _) (fun x hx => phase_bound ht (hf _ hx))
    (fun y hy => phase_bound ht (hg _ hy))
  rwa [←sq,sq_sqrt (by positivity)] at h

lemma aligned (f g : ZMod N → ℝ) (hf : ∀ x ∈ S, |f x| ≤ a)
    (hg : ∀ y ∈ T, |g y| ≤ a) :
    Mark S T (fun x y => Complex.ofReal (-(f x-g y)^2)) 0 (a^4+a^4) := by
  apply Mark.repair (f:=fun _ x y => Complex.ofReal (f x^2) * Complex.ofReal (g y^2))
    (by positivity) (by positivity)
  · intro t _ _
    have h (z : ℝ) (hz : |z| ≤ a) : ‖Complex.ofReal (z^2)‖ ≤ a^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [show a^4=a^2*a^2 by ring]
    exact scalar _ _ (sq_nonneg _) (sq_nonneg _) (fun x hx => h _ (hf _ hx))
      (fun y hy => h _ (hg _ hy))
  intro t ht _
  rw [mul_zero,add_zero]
  exact plusminus (phase_seal f (-g) hf (fun y hy => by simpa using hg _ hy) ht)
    (phase_seal (-f) g (fun x hx => by simpa using hf _ hx) hg ht)
    (fun x y => phase_dot ht (f x) (g y))

/-- Add a negative squared distance between the two labelled frequency families. -/
lemma square (f g : ZMod N → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ a)
    (hg : ∀ y ∈ T, ‖g y‖ ≤ a) :
    Mark S T (fun x y => Complex.ofReal (-‖f x-g y‖^2)) 0 (8*a^4) := by
  have h := (aligned (S:=S) (T:=T) (fun x => (f x).re) (fun y => (g y).re)
    (fun x hx => (Complex.abs_re_le_norm _).trans (hf _ hx))
    (fun y hy => (Complex.abs_re_le_norm _).trans (hg _ hy))).add
    (aligned (S:=S) (T:=T) (fun x => (f x).im) (fun y => (g y).im)
      (fun x hx => (Complex.abs_im_le_norm _).trans (hf _ hx))
      (fun y hy => (Complex.abs_im_le_norm _).trans (hg _ hy)))
  convert h using 1
  · funext x y
    simp only [Pi.add_apply,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im]
    push_cast
    ring
  · simp
  ring

end
end Linnik2.Finch.Oar

end

/- OarCharge -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}

def cost (α : L → A → ZMod N → ℂ) (x : ZMod N) := 𝔼 l, ∑ i, ‖α l i x‖^2

omit [NeZero N] in
lemma cost_pos (α : L → A → ZMod N → ℂ) (x : ZMod N) : 0 ≤ cost α x :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def fade (t : ℝ) (α : L → A → ZMod N → ℂ) (x : ZMod N) : ℂ :=
  1 - Complex.ofReal (t*cost α x)

def arm (t : ℝ) (α : L → A → ZMod N → ℂ) (l : L) (i : Option A) (x : ZMod N) :=
  fade t α x * wing (√(2*t)) α l i x

lemma fade_unit (h : t*a ≤ 1) :
    (1-t*a)^2 * (1+2*t*a) ≤ 1 := by
  have hv := mul_nonneg (sq_nonneg (t*a)) (sub_nonneg.mpr h)
  nlinarith only [hv,sq_nonneg (t*a)]

omit [NeZero N] in
lemma arm_price [Nonempty L] (ht : 0 ≤ t) (hm : t*a ≤ 1)
    (hh : ∀ x ∈ S, cost α x ≤ a) :
    Price S (arm t α) 1 := by
  refine ⟨zero_le_one,fun x hx => ?_⟩
  have hc : ‖fade t α x‖^2 = (1-t*cost α x)^2 := by
    rw [fade,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [arm,norm_mul,mul_pow,hc,← mul_sum,← mul_expect,wing,norm_pad,
    sq_sqrt (by positivity : (0:ℝ) ≤ 2*t),expect_add_distrib,expect_const univ_nonempty,
    one_pow]
  exact fade_unit ((mul_le_mul_of_nonneg_left (hh x hx) ht).trans hm)

end
end Linnik2.Finch.Oar

end

/- OarGauge -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def calibrate (A B K : ZMod N → ZMod N → ℂ) (t : ℝ) :=
  (1-(t:ℂ) • A) * (1-(t:ℂ) • B) * (1+(t:ℂ) • K)

def tail (A B K : ZMod N → ZMod N → ℂ) (t : ℝ) :=
  A*B + ((-1:ℂ) • ((A+B)*K)) + (t:ℂ) • (A*B*K)

omit [NeZero N] in
lemma split_eq (A B K : ZMod N → ZMod N → ℂ) (t : ℝ) :
    1+(t:ℂ) • (K-A-B)+((t:ℂ)^2) • tail A B K t =
      calibrate A B K t := by
  funext x y
  simp only [tail,calibrate,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Pi.sub_apply]
  ring

lemma gauge {P R : ZMod N → ZMod N → ℂ} (hp : Seal S T P a)
    (hr : Seal S T R a) (hk : Seal S T K b)
    (ha : 1 ≤ a) (h : ∀ t, 0 ≤ t → t*a ≤ 1 → Seal S T (calibrate P R K t) (1+t*r)) :
    Mark S T (K-P-R) r (a+(a*a+(a+a)*b+a*a*b)) := by
  have ha' := zero_le_one.trans ha
  have hb := hk.1
  refine Mark.repair (f:=tail P R K) ha' (by positivity) ?_ ?_
  · intro t ht hu
    have ht' : t ≤ 1 := (le_mul_of_one_le_right ht ha).trans hu
    have h₁ := ((hp.add hr).times hk).scale (-1:ℂ)
    have h₂ := ((hp.times hr).times hk).scale (t:ℂ)
    rw [norm_neg,norm_one,one_mul] at h₁
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at h₂
    exact ((hp.times hr).add h₁).add (h₂.le (mul_le_of_le_one_left (by positivity) ht'))
  intro t ht hu
  rw [split_eq]
  exact (h t ht hu).le (le_add_of_nonneg_right (by positivity))

end
end Linnik2.Finch.Oar

end

/- OarWave -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}
variable [Nonempty L]

def liftX (α : L → A → ZMod N → ℂ) (x _ : ZMod N) := Complex.ofReal (cost α x)
def liftY (β : L → B → ZMod N → ℂ) (_ y : ZMod N) := Complex.ofReal (cost β y)

lemma arm_eq (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (ht : 0 ≤ t) :
    symbol (arm t α) (arm t β) (pivot D V) (pad (√(2*t)) p) (twig e) =
      calibrate (liftX α) (liftY β) ((2:ℂ) • tang α β D V p e) t := by
  have he := tangent_eq α β D V p e (√(2*t))
  rw [← Complex.ofReal_pow,sq_sqrt (by positivity),mul_comm 2,Complex.ofReal_mul,
    Complex.ofReal_ofNat,←smul_smul] at he
  rw [calibrate,←he]
  funext x y
  simp only [symbol,arm,fade,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,
    liftX,liftY,Complex.ofReal_mul,mul_expect,mul_sum]
  refine expect_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma charge (hα : ∀ x ∈ S, cost α x ≤ a) (hβ : ∀ y ∈ T, cost β y ≤ a)
    (hv : Joint D V) (hp : ∑ i, ‖p i‖^2 ≤ r) (e : L → U → ZMod N)
    (ht : 0 ≤ t) (hm : t*a ≤ 1) :
    Seal S T (calibrate (liftX α) (liftY β) ((2:ℂ) • tang α β D V p e) t) (1+t*r) := by
  have hr := (sum_nonneg fun i _ => sq_nonneg _).trans hp
  rw [←arm_eq _ _ _ _ _ _ ht]
  have hb : ∑ i, ‖pad (√(2*t)) p i‖^2 ≤ (1+t*r)^2 := by
    rw [norm_pad,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hp ht, sq_nonneg (t*r)]
  simpa only [mul_one] using paid (arm_price ht hm hα) (arm_price ht hm hβ)
    hv.slice (by positivity : 0 < 1+t*r) hb (twig e)

end
end Linnik2.Finch.Oar

end

/- OarToll -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}
variable [Nonempty L]

def rate (a : ℝ) := 2 * (fare (√a) (√a) (√a) 1 + 1)
def toll (a : ℝ) := a + (a*a+(a+a)*rate a + a*a*rate a)

lemma bill (ha : 0 ≤ a) (hα : ∀ x ∈ S, cost α x ≤ a) (hβ : ∀ y ∈ T, cost β y ≤ a)
    (hv : Joint D V) (hp : ∑ i, ‖p i‖^2 ≤ a) (e : L → U → ZMod N) :
    Seal S T ((2:ℂ) • tang α β D V p e) (rate a) := by
  have hs : Price S α (√a) := ⟨sqrt_nonneg _,fun x hx => (hα x hx).trans_eq (sq_sqrt ha).symm⟩
  have ht : Price T β (√a) := ⟨sqrt_nonneg _,fun y hy => (hβ y hy).trans_eq (sq_sqrt ha).symm⟩
  have h := perturb hs ht hv (hp.trans_eq (sq_sqrt ha).symm) e 1
  rw [Complex.ofReal_one,one_pow,one_smul,add_comm] at h
  have hg := (h.add ((Finch.unit S T).scale (-1:ℂ))).scale (2:ℂ)
  rw [neg_smul,one_smul,add_neg_cancel_right,Complex.norm_ofNat,norm_neg,norm_one,one_mul] at hg
  exact hg

lemma wave_mark (ha : 1 ≤ a) (hα : ∀ x ∈ S, cost α x ≤ a) (hβ : ∀ y ∈ T, cost β y ≤ a)
    (hv : Joint D V) (hp : ∑ i, ‖p i‖^2 ≤ r) (hr : r ≤ a) (e : L → U → ZMod N) :
    Mark S T ((2:ℂ) • tang α β D V p e - liftX α - liftY β) r (toll a) := by
  have ha' := zero_le_one.trans ha
  have hl : Seal S T (liftX α) a := by
    refine left_seal _ (fun x => Complex.ofReal (cost α x)) ha' fun x hx => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cost_pos ..)]
    exact hα x hx
  have hu : Seal S T (liftY β) a := by
    refine right_seal _ (fun y => Complex.ofReal (cost β y)) ha' fun y hy => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cost_pos ..)]
    exact hβ y hy
  exact gauge hl hu (bill ha' hα hβ hv (hp.trans hr) e) ha
    (fun _ ht hm => charge hα hβ hv hp e ht hm)

end
end Linnik2.Finch.Oar

end

/- OarGram -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {D : A → U → ℂ} {V : B → U → ℂ}

def col (D : A → U → ℂ) (j k : U) := ∑ i, D i j * conj (D i k)
def both (D : A → U → ℂ) (V : B → U → ℂ) (j k : U) := col D j k + col V j k

omit [Fintype U] in
lemma col_conj (D : A → U → ℂ) (j k : U) : conj (col D j k) = col D k j := by
  simp only [col,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype U] in
lemma both_flip (D : A → U → ℂ) (V : B → U → ℂ) (j k : U) :
    ‖both D V j k‖ = ‖both D V k j‖ := by
  rw [←RCLike.norm_conj, both,map_add,col_conj,col_conj]
  rfl

lemma col_form (D : A → U → ℂ) (y : U → ℂ) :
    ∑ i, ‖∑ j, D i j * y j‖^2 = ∑ j, ∑ k, (col D j k * (y j * conj (y k))).re := by
  rw [sum_comm (f:=fun j k => (col D j k * (y j * conj (y k))).re)]
  simp only [col,square_real,map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring_nf

lemma both_le (D : A → U → ℂ) (V : B → U → ℂ) (y : U → ℂ) :
    (∑ i, ‖∑ j, D i j * y j‖^2) + (∑ i, ‖∑ j, V i j * y j‖^2) ≤
      ∑ j, (∑ k, ‖both D V j k‖)*‖y j‖^2 := by
  have h : ∀ j k, (both D V j k * (y j * conj (y k))).re ≤
      (‖both D V j k‖*‖y j‖^2 + ‖both D V k j‖*‖y k‖^2)/2 := by
    intro j k
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,RCLike.norm_conj,←both_flip D V j k]
    nlinarith only [mul_nonneg (norm_nonneg (both D V j k)) (sq_nonneg (‖y j‖-‖y k‖))]
  rw [col_form,col_form,←sum_add_distrib]
  simp only [←sum_add_distrib,←Complex.add_re,←add_mul]
  apply le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => h j k)
  simp only [←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun j k => ‖both D V k j‖*‖y k‖^2)]
  simp only [sum_mul]
  exact le_of_eq (by ring)

end
end Linnik2.Finch.Oar

end

/- OarJoint -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {D : A → U → ℂ} {V : B → U → ℂ} {p : U → ℂ}

def weight (D : A → U → ℂ) (V : B → U → ℂ) (j : U) := ∑ k, ‖both D V j k‖
def rebalance (D : A → U → ℂ) (p : U → ℂ) (i : A) (j : U) := D i j / p j

lemma rebalance_joint (h : ∀ j, weight D V j ≤ ‖p j‖^2) :
    Joint (rebalance D p) (rebalance V p) := by
  intro y
  have hb := both_le D V (fun j => y j / p j)
  simp only [rebalance,div_mul_eq_mul_div]
  simp only [← mul_div_assoc] at hb
  refine hb.trans (sum_le_sum fun j _ => ?_)
  apply (mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)).trans
  rw [←mul_pow,←norm_mul]
  by_cases hq : p j = 0
  · simp [hq]
  rw [mul_div_cancel₀ _ hq]

omit [Fintype U] in
lemma col_diag (D : A → U → ℂ) (j : U) :
    col D j j = Complex.ofReal (∑ i, ‖D i j‖^2) := by
  simp only [col,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

omit [Fintype U] in
lemma both_diag (D : A → U → ℂ) (V : B → U → ℂ) (j : U) :
    ‖both D V j j‖ = (∑ i, ‖D i j‖^2) + (∑ i, ‖V i j‖^2) := by
  rw [both,col_diag,col_diag,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

lemma rebalance_exact (h : ∀ j, weight D V j ≤ ‖p j‖^2) :
    (∀ i j, rebalance D p i j * p j = D i j) ∧
    (∀ i j, rebalance V p i j * p j = V i j) := by
  have hh (j : U) (hj : p j = 0) :
      (∑ i, ‖D i j‖^2) + (∑ i, ‖V i j‖^2) ≤ 0 := by
    have hs := h j
    rw [hj,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hs
    rw [←both_diag]
    exact (single_le_sum (f:=fun k => ‖both D V j k‖) (fun _ _ => norm_nonneg _)
      (mem_univ j)).trans hs
  have hc {I : Type} [Fintype I] (M : I → U → ℂ)
      (hm : ∀ j, p j = 0 → (∑ i, ‖M i j‖^2) ≤ 0) (i : I) (j : U) :
      rebalance M p i j * p j = M i j := by
    by_cases hj : p j = 0
    · have hu := (single_le_sum (f:=fun i => ‖M i j‖^2) (fun _ _ => sq_nonneg _)
        (mem_univ i)).trans (hm j hj)
      have hv : M i j = 0 := norm_eq_zero.mp (by nlinarith)
      rw [hj,mul_zero,hv]
    exact div_mul_cancel₀ _ hj
  exact ⟨hc D (fun j hj => le_trans (le_add_of_nonneg_right (by positivity)) (hh j hj)),
    hc V (fun j hj => le_trans (le_add_of_nonneg_left (by positivity)) (hh j hj))⟩

end
end Linnik2.Finch.Oar

end

/- OarJointMark -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}
variable [Nonempty L]

def beam (α : L → A → ZMod N → ℂ) (D : A → U → ℂ)
    (e : L → U → ZMod N) (l : L) (x z : ZMod N) :=
  ∑ i, α l i x * ∑ j, D i j * stdAddChar (z * e l j)

omit [Fintype L] [Nonempty L] in
lemma stem_eq (h : ∀ i j, rebalance D p i j * p j = D i j)
    (α : L → A → ZMod N → ℂ) (e : L → U → ZMod N)
    (l : L) (x z : ZMod N) :
    stem α (rebalance D p) p e l x z = beam α D e l x z := by
  simp only [stem,beam,←mul_assoc,h]

def wake (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (e : L → U → ZMod N)
    (x y : ZMod N) :=
   𝔼 l, (beam α D e l x (x-y) + beam β V e l y (x-y))

lemma joint_mark (ha : 1 ≤ a) (hα : ∀ x ∈ S, cost α x ≤ a) (hβ : ∀ y ∈ T, cost β y ≤ a)
    (hw : ∑ i, weight D V i ≤ a) (e : L → U → ZMod N) :
    Mark S T ((2:ℂ) • wake α β D V e - liftX α - liftY β) (∑ i, weight D V i) (toll a) := by
  let p : U → ℂ := fun j => Complex.ofReal (√(weight D V j))
  have hg (j : U) : ‖p j‖^2 = weight D V j := by
    simp only [p,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact sq_sqrt (sum_nonneg fun _ _ => norm_nonneg _)
  have hp (j : U) := (hg j).ge
  have h := wave_mark ha hα hβ (rebalance_joint hp) (le_of_eq (sum_congr rfl
    (fun i _ => hg i))) hw e
  have he : tang α β (rebalance D p) (rebalance V p) p e = wake α β D V e := by
    funext x y
    simp only [tang,wake,stem_eq (rebalance_exact hp).1,stem_eq (rebalance_exact hp).2]
  rwa [he] at h

end
end Linnik2.Finch.Oar

end

/- OarFront -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}
variable {D : A → U → ℂ} {V : B → U → ℂ}
variable [Nonempty L]

def flip (α : L → A → ZMod N → ℂ) (l : L) (i : A) (x : ZMod N) := conj (α l i x)
def mirror (D : A → U → ℂ) (i : A) (u : U) := conj (D i u)

omit [NeZero N] [Nonempty L] in
lemma flip_cost (α : L → A → ZMod N → ℂ) : cost (flip α) = cost α := by
  funext x
  simp only [cost,flip,RCLike.norm_conj]

omit [Fintype U] in
lemma mirror_col (D : A → U → ℂ) (j k : U) : col (mirror D) j k = conj (col D j k) := by
  simp only [col,mirror,map_sum,map_mul]

lemma mirror_weight (D : A → U → ℂ) (V : B → U → ℂ) :
    weight (mirror D) (mirror V) = weight D V := by
  funext j
  simp only [weight,both,mirror_col,←map_add,RCLike.norm_conj]

omit [Fintype L] [Nonempty L] in
lemma flip_beam (α : L → A → ZMod N → ℂ) (D : A → U → ℂ)
    (e : L → U → ZMod N) (l : L) (x z : ZMod N) :
    beam (flip α) (mirror D) (-e) l x z = conj (beam α D e l x z) := by
  have hn (v : ZMod N) : stdAddChar (-v) = conj (stdAddChar v) := by
    rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  simp only [beam,flip,mirror,Pi.neg_apply,mul_neg,map_sum,map_mul,hn]

omit [Nonempty L] in
lemma flip_wake (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (D : A → U → ℂ) (V : B → U → ℂ) (e : L → U → ZMod N) (x y : ZMod N) :
    wake (flip α) (flip β) (mirror D) (mirror V) (-e) x y =
      conj (wake α β D V e x y) := by
  simp only [wake,flip_beam,conj_avg,map_add]

lemma real_mark (ha : 1 ≤ a) (hα : ∀ x ∈ S, cost α x ≤ a) (hβ : ∀ y ∈ T, cost β y ≤ a)
    (hw : ∑ i, weight D V i ≤ a) (e : L → U → ZMod N) :
    Mark S T (fun x y => Complex.ofReal (2 * (wake α β D V e x y).re - cost α x - cost β y))
      (∑ i, weight D V i) (3 * toll a) := by
  have h := joint_mark ha hα hβ hw e
  have h' := joint_mark ha (α:=flip α) (β:=flip β)
    (by rwa [flip_cost]) (by rwa [flip_cost])
    (D:=mirror D) (V:=mirror V) (by rwa [mirror_weight]) (-e)
  rw [mirror_weight] at h'
  convert (h.add h').scale (by norm_num : (0:ℝ) ≤ 1/2) using 1
  · funext x y
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,flip_wake,liftX,liftY,
      flip_cost,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_one,Complex.re_eq_add_conj]
    ring
  · ring
  ring

end
end Linnik2.Finch.Oar

end

/- OarSlice -/
section
namespace Linnik2.Finch.Oar
open Function Finset Real Filter ZMod Cairn Mesa Sprig
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {D : A → U → ℂ} {V : B → U → ℂ} {Z : U → ℂ}

def phaseCol (D : A → U → ℂ) (Z : U → ℂ) (i : A) (j : U) := D i j * Z j

omit [Fintype U] in
lemma phase_col (D : A → U → ℂ) (Z : U → ℂ) (j k : U) :
    col (phaseCol D Z) j k = col D j k * (Z j * conj (Z k)) := by
  simp only [col,phaseCol,map_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma phase_weight (D : A → U → ℂ) (V : B → U → ℂ) (hZ : ∀ j, ‖Z j‖ = 1) :
    weight (phaseCol D Z) (phaseCol V Z) = weight D V := by
  funext j
  simp only [weight,both,phase_col,←add_mul,norm_mul,RCLike.norm_conj,hZ,mul_one]

def front (f : ZMod N → A → ℂ) (_ : Unit) (i : A) (x : ZMod N) := -conj (f x i)
def spend (f : A → ℂ) := ∑ i, ‖f i‖^2
def contact (f : A → ℂ) (D : A → U → ℂ) (u : U → ℂ) :=
  ∑ i, conj (f i) * ∑ j, D i j * u j
def part (f : A → ℂ) (D : A → U → ℂ) (u : U → ℂ) :=
  spend f + 2*(contact f D u).re
def lane (Z : U → ℂ) (e : U → ZMod N) (z : ZMod N) (j : U) :=
  Z j * stdAddChar (z * e j)

omit [NeZero N] in
lemma front_cost (f : ZMod N → A → ℂ) (x : ZMod N) :
    cost (front f) x = spend (f x) := by
  simp [cost,front,spend]

lemma front_beam (f : ZMod N → A → ℂ) (D : A → U → ℂ)
    (Z : U → ℂ) (e : U → ZMod N) (x z : ZMod N) (l : Unit) :
    beam (front f) (phaseCol D Z) (fun _ => e) l x z = -contact (f x) D (lane Z e z) := by
  simp only [beam,front,phaseCol,contact,lane,mul_assoc,neg_mul,sum_neg_distrib]

theorem parts (ha : 1 ≤ a) {f : ZMod N → A → ℂ} {g : ZMod N → B → ℂ}
    (hf : ∀ x ∈ S, spend (f x) ≤ a) (hg : ∀ y ∈ T, spend (g y) ≤ a)
    (hw : ∑ i, weight D V i ≤ a) (hZ : ∀ j, ‖Z j‖ = 1) (e : U → ZMod N) :
    Mark S T (fun x y => Complex.ofReal (-(part (f x) D (lane Z e (x-y)) +
        part (g y) V (lane Z e (x-y))))) (∑ i, weight D V i) (3 * toll a) := by
  have h := real_mark ha (α:=front f) (β:=front g) (D:=phaseCol D Z) (V:=phaseCol V Z)
    (fun x hx => by rw [front_cost]; exact hf x hx)
    (fun y hy => by rw [front_cost]; exact hg y hy)
    (by rwa [phase_weight _ _ hZ]) (fun _ => e)
  rw [phase_weight _ _ hZ] at h
  convert h using 1
  funext x y
  simp only [front_cost,wake,front_beam,expect_const univ_nonempty,Complex.add_re,
    Complex.neg_re,part]
  congr 1
  ring

end
end Linnik2.Finch.Oar

end

/- AshTag -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

structure Chord where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

structure Tag where
  y : ℤ
  z : ℤ
  p : Chord
  q : Chord
  deriving DecidableEq

namespace Chord

def nil : Chord := ⟨0,0,0,0,0⟩
def minus (u v : Chord) : Chord := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d,u.e-v.e⟩
def neg (u : Chord) : Chord := ⟨-u.a,-u.b,-u.c,-u.d,-u.e⟩
def tail (u : Chord) : Chord := ⟨u.b,u.c,u.d,u.e,0⟩
def key (u : Chord) := u.a+11*(u.b+11*(u.c+11*(u.d+11*u.e)))

end Chord

namespace Tag

def neutral : Tag := ⟨0,0,Chord.nil,Chord.nil⟩
def py : Tag := ⟨1,0,⟨-1,0,0,0,0⟩,Chord.nil⟩
def qz : Tag := ⟨0,1,Chord.nil,⟨-1,0,0,0,0⟩⟩

def minus (u v : Tag) : Tag := ⟨u.y-v.y,u.z-v.z,u.p.minus v.p,u.q.minus v.q⟩
def neg (u : Tag) : Tag := ⟨-u.y,-u.z,u.p.neg,u.q.neg⟩
def key (u : Tag) := u.y+100*(u.z+100*(u.p.key+200000*u.q.key))

def ready (u : Tag) : Prop := 2 ∣ u.y ∧ 2 ∣ u.z ∧ u.p.a = 0 ∧ u.q.a = 0
instance (u : Tag) : Decidable (ready u) := by unfold ready; infer_instance
def half (u : Tag) : Tag := ⟨u.y/2,u.z/2,u.p.tail,u.q.tail⟩
def step (u : Tag) := if ready u then half u else u
def roll (u : Tag) : ℕ → Tag
  | 0 => u
  | n+1 => (step u).roll n

def face (u : Tag) := if u.key < 0 then u.neg else u
def canon (u : Tag) := (roll u 4).face
def hush (u : Tag) : Prop := u.y = u.z ∧ u.y ≠ 0
instance (u : Tag) : Decidable (hush u) := by unfold hush; infer_instance

end Tag

abbrev Poly := List (Tag × ℤ)

def cash (F : Tag → ℝ) (l : Poly) : ℝ :=
  (l.map fun t => (t.2:ℝ) * F t.1).sum

def fixed (u : Tag × ℤ) : Tag × ℤ :=
  if u.1.hush then (Tag.neutral,0) else (u.1.canon,u.2)

def target (k : ℤ) : Poly := [(Tag.py,k),(Tag.qz,k)]

end
end Linnik2.Finch.Ash

end

/- AshData -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Coeff := List ℤ
abbrev Panel := List (Tag × Coeff)
abbrev Strip := List (Tag × Coeff × Coeff)

def dot : Coeff → Coeff → ℤ
  | x::xs, y::ys => x*y+dot xs ys
  | _, _ => 0

def pairs (A B : Panel) (k : ℤ) : Poly :=
  A.flatMap fun u => B.map fun v => (u.1.minus v.1, k * dot u.2 v.2)

def row (A : Panel) := pairs A A 1
def left (Z : Strip) : Panel := Z.map fun u => (u.1,u.2.1)
def right (Z : Strip) : Panel := Z.map fun u => (u.1,u.2.2)

def bill (Z : Strip) : ℤ :=
  (Z.map fun u => (Z.map fun v => |dot u.2.1 v.2.1 + dot u.2.2 v.2.2|).sum).sum

structure Data where
  x : Panel
  y : Panel
  z : Strip
  w : List Panel

def Data.poly (D : Data) :=
  (row D.x ++ pairs (left D.z) D.x 2) ++
  (row D.y ++ pairs (right D.z) D.y 2) ++ D.w.flatMap row

def Data.check (D : Data) : Bool :=
  D.x.all (fun u => u.1.y == u.1.z) && D.y.all (fun u => u.1.z == 0) &&
    D.z.all (fun u => u.1.y == 0) &&
    D.w.all (fun A => A.all (fun u => u.1.y == u.1.z || u.1.z == 0))

def join (u : Tag × ℤ) : Poly → Poly
  | [] => [u]
  | v :: vs => if u.1 = v.1 then (u.1,u.2+v.2)::vs else u::v::vs

def blend (l : Poly) := l.foldr join []
def weave : ℕ → Poly → Poly → Poly
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | m+1, u::l, v::r =>
    if u.1.key ≤ v.1.key then u::weave m l (v::r) else v::weave m (u::l) r

def blocks (n : ℕ) : List Poly → List Poly
  | l::r::more => weave n l r :: blocks n more
  | a => a

def chain : ℕ → List Poly → List Poly
  | 0, a => a
  | n+1, a => blocks (2^(n+1)) (chain n a)

def natural (l : Poly) := (chain 13 (l.map fun x => [x])).flatten
def canon (l : Poly) := blend (natural (l.map fixed))
def faceValue (u : Tag × ℤ) := if u.1 = Tag.neutral then u.2 else |u.2|
def total (l : Poly) : ℤ := ((canon l).map faceValue).sum
def charge (D : Data) (k : ℤ) := bill D.z + total (target k ++ D.poly)

theorem trivial_check : total (target 314) = 628 := by decide +kernel

end
end Linnik2.Finch.Ash

end

/- AshGold -/
section
namespace Linnik2.Finch.Ash.AshGold
noncomputable section

def a0 : Panel :=
  [(⟨-8,-8,⟨0,0,0,1,0⟩,⟨0,0,0,1,0⟩⟩,[630390,151107,-1783820,563223,-254131,-318894,-1881588]),
  (⟨-4,-4,⟨0,0,1,0,0⟩,⟨0,0,1,0,0⟩⟩,[-179700,-85739,-298148,3449057,-3357986,-8360628,-11143353]),
  (⟨-2,-2,⟨0,1,0,0,0⟩,⟨0,1,0,0,0⟩⟩,[-213337,-111805,-245818,8074178,8849380,2204299,-5042529]),
  (⟨-1,-1,⟨1,0,0,0,0⟩,⟨1,0,0,0,0⟩⟩,[621968,-1037144,-473910,713823,1757002,-251298,-1163404]),
  (⟨0,0,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[975024,0,0,0,6997986,0,-18973882]),
  (⟨1,1,⟨-1,0,0,0,0⟩,⟨-1,0,0,0,0⟩⟩,[621968,1037144,473910,-713823,1757002,251298,-1163404]),
  (⟨2,2,⟨0,-1,0,0,0⟩,⟨0,-1,0,0,0⟩⟩,[-213337,111805,245818,-8074178,8849380,-2204299,-5042529]),
  (⟨4,4,⟨0,0,-1,0,0⟩,⟨0,0,-1,0,0⟩⟩,[-179700,85739,298148,-3449057,-3357986,8360628,-11143353]),
  (⟨8,8,⟨0,0,0,-1,0⟩,⟨0,0,0,-1,0⟩⟩,[630390,-151107,1783820,-563223,-254131,318894,-1881588])]

def a1 : Panel :=
  [(⟨-16,0,⟨0,0,0,2,0⟩,⟨0,0,0,0,0⟩⟩,[-190243,399439,-221450,150603,104066,-77966,-153098,252146,194519,114000,-473619,85218,252016]),
  (⟨-8,0,⟨0,0,2,0,0⟩,⟨0,0,0,0,0⟩⟩,[83246,172865,-121101,329879,-667242,-494346,1389444,-837480,-733583,-435061,235193,397815,163360]),
  (⟨-8,0,⟨0,0,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[-73637,-48510,-143762,-254905,196659,711766,-1626810,2458941,1361146,2357817,-4282272,1867952,3923623]),
  (⟨-6,0,⟨0,-1,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[4017,-385579,-554250,580586,32388,302934,920015,322666,204762,-377800,1083108,-155289,-361961]),
  (⟨-6,0,⟨0,1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-60259,344743,734195,11005,213300,-216461,-1258943,-491661,28649,199463,-1612875,-534252,-383266]),
  (⟨-5,0,⟨1,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[232791,321879,-417461,-592503,35375,-150067,352607,-894151,435924,-43476,-97877,92304,168530]),
  (⟨-4,0,⟨0,0,-1,1,0⟩,⟨0,0,0,0,0⟩⟩,[-36355,-231501,803879,-1084453,639910,-1343108,63792,1025053,912919,-1582927,-482968,-1397300,360719]),
  (⟨-4,0,⟨0,2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[166054,123745,-590986,783595,1229630,-1406970,-1823653,509631,520648,-303785,330506,-824837,68899]),
  (⟨-4,0,⟨0,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-71205,-88508,-66995,45209,-1213443,326219,1511773,-833639,-4925309,3428838,-1762524,7902845,9853679]),
  (⟨-3,0,⟨-1,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[60829,104439,446753,-705798,449360,1035829,-615466,739480,-406857,623495,124499,-232326,61378]),
  (⟨-3,0,⟨1,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-111377,-144030,-210237,886920,-901127,-1007802,744147,-78938,994943,-231013,127355,-167216,-346567]),
  (⟨-2,0,⟨0,-1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[30193,-292611,386225,-312594,-40516,-65684,-642589,-1616792,1510671,2440615,-2502813,-853767,79171]),
  (⟨-2,0,⟨0,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-64526,210098,-150640,114130,92378,915439,-110064,1672265,-1297168,-4644627,7640881,6111329,10272293]),
  (⟨-1,0,⟨-1,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[156297,-445856,321491,62871,-1342150,-199145,-1201864,536758,2549392,-146890,1235305,-163035,771516]),
  (⟨-1,0,⟨1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-151229,-1445,-200831,351,1241795,-520819,-119962,-2837170,-618680,-1575078,-273531,1420957,1998910]),
  (⟨0,0,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-7960,0,31626,0,-119273,0,0,515758,-2302453,0,1961783,0,-66786475]),
  (⟨1,0,⟨1,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[156297,445856,321491,-62871,-1342150,199145,1201864,536758,2549392,146890,1235305,163035,771516]),
  (⟨1,0,⟨-1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-151229,1445,-200831,-351,1241795,520819,119962,-2837170,-618680,1575078,-273531,-1420957,1998910]),
  (⟨2,0,⟨0,1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[30193,292611,386225,312594,-40516,65684,642589,-1616792,1510671,-2440615,-2502813,853767,79171]),
  (⟨2,0,⟨0,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-64526,-210098,-150640,-114130,92378,-915439,110064,1672265,-1297168,4644627,7640881,-6111329,10272293]),
  (⟨3,0,⟨1,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[60829,-104439,446753,705798,449360,-1035829,615466,739480,-406857,-623495,124499,232326,61378]),
  (⟨3,0,⟨-1,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-111377,144030,-210237,-886920,-901127,1007802,-744147,-78938,994943,231013,127355,167216,-346567]),
  (⟨4,0,⟨0,0,1,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-36355,231501,803879,1084453,639910,1343108,-63792,1025053,912919,1582927,-482968,1397300,360719]),
  (⟨4,0,⟨0,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-71205,88508,-66995,-45209,-1213443,-326219,-1511773,-833639,-4925309,-3428838,-1762524,-7902845,9853679]),
  (⟨4,0,⟨0,-2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[166054,-123745,-590986,-783595,1229630,1406970,1823653,509631,520648,303785,330506,824837,68899]),
  (⟨5,0,⟨-1,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[232791,-321879,-417461,592503,35375,150067,-352607,-894151,435924,43476,-97877,-92304,168530]),
  (⟨6,0,⟨0,1,0,-1,0⟩,⟨0,0,0,0,0⟩⟩,[4017,385579,-554250,-580586,32388,-302934,-920015,322666,204762,377800,1083108,155289,-361961]),
  (⟨6,0,⟨0,-1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-60259,-344743,734195,-11005,213300,216461,1258943,-491661,28649,-199463,-1612875,534252,-383266]),
  (⟨8,0,⟨0,0,0,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-73637,48510,-143762,254905,196659,-711766,1626810,2458941,1361146,-2357817,-4282272,-1867952,3923623]),
  (⟨8,0,⟨0,0,-2,0,0⟩,⟨0,0,0,0,0⟩⟩,[83246,-172865,-121101,-329879,-667242,494346,-1389444,-837480,-733583,435061,235193,-397815,163360]),
  (⟨16,0,⟨0,0,0,-2,0⟩,⟨0,0,0,0,0⟩⟩,[-190243,-399439,-221450,-150603,104066,77966,153098,252146,194519,-114000,-473619,-85218,252016])]

def a2 : Strip :=
  [(⟨0,-8,⟨0,0,0,0,0⟩,⟨0,0,0,1,0⟩⟩,[-769876,-427899,3389213,1311134,-875188,-901206,-1733303],[-66791,-220187,-452411,-340992,-265114,1441558,630901,1701731,1181306,-3245166,-4742141,-3015625,2246248]),
  (⟨0,-4,⟨0,0,0,0,0⟩,⟨0,0,1,0,0⟩⟩,[390525,-19536,48604,-4907899,8096477,17144499,13433023],[193691,92060,242496,-73790,446389,-396271,1088233,305870,-3537384,-663077,-2667945,-6446676,9757407]),
  (⟨0,-2,⟨0,0,0,0,0⟩,⟨0,1,0,0,0⟩⟩,[455607,-11188,29883,-15188868,-13365604,-6395229,2596753],[-24815,122879,279526,707814,92191,1938437,-10492,-58665,810270,1797290,6064625,-5756156,9440442]),
  (⟨0,-1,⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩⟩,[-790203,2044545,575440,1051039,1019910,-393761,-402486],[-5728,222307,-155304,-467846,-294821,-700936,1358883,-2490414,2971113,2553659,456101,-1830863,1036801]),
  (⟨0,1,⟨0,0,0,0,0⟩,⟨-1,0,0,0,0⟩⟩,[-790203,-2044545,-575440,-1051039,1019910,393761,-402486],[-5728,-222307,-155304,467846,-294821,700936,-1358883,-2490414,2971113,-2553659,456101,1830863,1036801]),
  (⟨0,2,⟨0,0,0,0,0⟩,⟨0,-1,0,0,0⟩⟩,[455607,11188,-29883,15188868,-13365604,6395229,2596753],[-24815,-122879,279526,-707814,92191,-1938437,10492,-58665,810270,-1797290,6064625,5756156,9440442]),
  (⟨0,4,⟨0,0,0,0,0⟩,⟨0,0,-1,0,0⟩⟩,[390525,19536,-48604,4907899,8096477,-17144499,13433023],[193691,-92060,242496,73790,446389,396271,-1088233,305870,-3537384,663077,-2667945,6446676,9757407]),
  (⟨0,8,⟨0,0,0,0,0⟩,⟨0,0,0,-1,0⟩⟩,[-769876,427899,-3389213,-1311134,-875188,901206,-1733303],[-66791,220187,-452411,340992,-265114,-1441558,-630901,1701731,1181306,3245166,-4742141,3015625,2246248])]

def a3 : Panel :=
  [(⟨-8,-8,⟨0,0,0,1,0⟩,⟨0,0,0,1,0⟩⟩,[-164630,-576064,-543358,-188617,-215533,560889,-924781,-1001451,-265875,-965150]),
  (⟨-4,-4,⟨0,0,1,0,0⟩,⟨0,0,1,0,0⟩⟩,[70313,311276,-446327,479966,-484646,-220960,724641,-2665725,4119935,-2156722]),
  (⟨-2,-2,⟨0,1,0,0,0⟩,⟨0,1,0,0,0⟩⟩,[-14181,162198,444992,-535111,583966,927196,-768867,930020,3410601,-5832015]),
  (⟨-1,-1,⟨1,0,0,0,0⟩,⟨1,0,0,0,0⟩⟩,[-12922,352996,65856,-584173,1212933,-787226,-860183,-1454061,115764,299607]),
  (⟨0,0,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[0,-154504,0,-415865,-2,-107585,-1923400,-3847318,-86,-8019997]),
  (⟨1,1,⟨-1,0,0,0,0⟩,⟨-1,0,0,0,0⟩⟩,[12922,352996,-65856,-584173,-1212932,-787228,-860183,-1454059,-115757,299613]),
  (⟨2,2,⟨0,-1,0,0,0⟩,⟨0,-1,0,0,0⟩⟩,[14181,162198,-444991,-535112,-583969,927195,-768867,930021,-3410725,-5831936]),
  (⟨4,4,⟨0,0,-1,0,0⟩,⟨0,0,-1,0,0⟩⟩,[-70313,311276,446326,479966,484645,-220958,724641,-2665725,-4119981,-2156628]),
  (⟨8,8,⟨0,0,0,-1,0⟩,⟨0,0,0,-1,0⟩⟩,[164630,-576064,543358,-188616,215531,560890,-924781,-1001452,265855,-965156]),
  (⟨-8,0,⟨0,0,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[220902,559119,955218,-721915,-133878,-1358106,66049,1107728,882282,-69294]),
  (⟨-8,0,⟨0,0,2,0,0⟩,⟨0,0,0,0,0⟩⟩,[113123,234019,321059,838360,-110301,932043,557143,-1061431,987399,256040]),
  (⟨-6,0,⟨0,1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-300106,-336203,910099,-390865,140673,-162113,148439,444146,-2023806,1789452]),
  (⟨-6,0,⟨0,-1,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[292131,286369,-740875,597949,-39102,-712457,473968,-5685,862898,289985]),
  (⟨-4,0,⟨0,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[55181,341322,489445,202662,-21012,1277357,-2840314,1989209,-6851475,1220626]),
  (⟨-4,0,⟨0,2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-28228,-68823,546703,-606012,1397047,-272486,1195731,1529327,2008343,-814630]),
  (⟨-4,0,⟨0,0,-1,1,0⟩,⟨0,0,0,0,0⟩⟩,[-173186,-490769,-716762,-443935,107501,-320718,871859,-253806,-738769,141167]),
  (⟨-3,0,⟨1,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[292730,-191324,-222534,1034137,-358386,619683,-93631,2836,564580,358960]),
  (⟨-3,0,⟨-1,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-246741,-196429,388767,-756031,156477,-413938,-463324,542888,-768798,-94868]),
  (⟨-2,0,⟨0,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[351097,126471,-741190,-818937,746024,1195554,-135098,-2556546,-4524700,5903052]),
  (⟨-2,0,⟨2,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-17644,-90692,74795,565123,-456855,-1560172,-465267,-1131545,228311,657008]),
  (⟨-2,0,⟨0,-1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-337151,-69704,-708982,542265,-1367523,-508956,916068,1130117,-899007,-1126516]),
  (⟨-1,0,⟨1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[139999,135171,754480,-209303,-2186438,1548285,2611804,375160,144008,-2031780]),
  (⟨-1,0,⟨-1,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-253165,-240813,-527589,626485,410712,-371554,-1348542,1014195,902079,45139]),
  (⟨1,0,⟨-1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-139999,135171,-754481,-209304,2186435,1548289,2611804,375157,-144049,-2031783]),
  (⟨1,0,⟨1,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[253165,-240813,527589,626486,-410711,-371554,-1348542,1014195,-902079,45161]),
  (⟨2,0,⟨0,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-351097,126471,741190,-818936,-746026,1195552,-135099,-2556545,4524828,5902951]),
  (⟨2,0,⟨-2,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[17644,-90692,-74795,565123,456857,-1560171,-465266,-1131546,-228299,657012]),
  (⟨2,0,⟨0,1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[337151,-69704,708982,542266,1367524,-508952,916068,1130115,898983,-1126539]),
  (⟨3,0,⟨1,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[246741,-196429,-388766,-756032,-156476,-413938,-463324,542889,768796,-94885]),
  (⟨3,0,⟨-1,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-292730,-191324,222533,1034137,358385,619684,-93631,2836,-564573,358972]),
  (⟨4,0,⟨0,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-55181,341322,-489446,202662,21011,1277356,-2840314,1989209,6851502,1220468]),
  (⟨4,0,⟨0,-2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[28228,-68823,-546702,-606012,-1397046,-272490,1195731,1529330,-2008359,-814581]),
  (⟨4,0,⟨0,0,1,-1,0⟩,⟨0,0,0,0,0⟩⟩,[173186,-490769,716763,-443934,-107501,-320718,871859,-253806,738773,141151]),
  (⟨6,0,⟨0,1,0,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-292131,286369,740874,597950,39104,-712456,473968,-5685,-862893,290006]),
  (⟨6,0,⟨0,-1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[300106,-336204,-910098,-390866,-140672,-162114,148439,444146,2023845,1789405]),
  (⟨8,0,⟨0,0,0,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-220902,559119,-955217,-721916,133881,-1358107,66049,1107728,-882283,-69275]),
  (⟨8,0,⟨0,0,-2,0,0⟩,⟨0,0,0,0,0⟩⟩,[-113123,234019,-321061,838359,110299,932043,557143,-1061431,-987394,256063])]

def a4 : Panel :=
  [(⟨-2,-2,⟨0,0,1,0,0⟩,⟨0,1,0,0,0⟩⟩,[4579237,-4546133,-9755916]),
  (⟨0,0,⟨0,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-2268807,3694592,-17911964]),
  (⟨0,0,⟨2,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[4858010,2531712,-2963657]),
  (⟨0,0,⟨0,-1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[807395,-5484927,-10603345]),
  (⟨1,1,⟨1,0,0,0,0⟩,⟨-1,0,0,0,0⟩⟩,[3244415,4770928,-7123114]),
  (⟨2,2,⟨0,0,0,0,0⟩,⟨0,-1,0,0,0⟩⟩,[555766,477524,-27158069]),
  (⟨4,4,⟨0,-1,0,0,0⟩,⟨0,0,-1,0,0⟩⟩,[-4625408,-297771,-12445050]),
  (⟨-6,0,⟨0,0,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[-618296,1550097,756596]),
  (⟨-4,0,⟨0,1,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[35035,-1143169,-2385054]),
  (⟨-4,0,⟨0,-1,0,1,0⟩,⟨0,0,0,0,0⟩⟩,[-627480,-1660452,-1397943]),
  (⟨-3,0,⟨1,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[234400,366821,-958060]),
  (⟨-2,0,⟨0,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-5934724,7406885,6879974]),
  (⟨-2,0,⟨0,2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-693678,-1319903,289397]),
  (⟨-1,0,⟨1,1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[1576029,2998565,-657504]),
  (⟨-1,0,⟨-1,0,1,0,0⟩,⟨0,0,0,0,0⟩⟩,[134765,-2342730,-1507767]),
  (⟨1,0,⟨1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-5709538,-5656511,1569647]),
  (⟨2,0,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[230533,-2053354,31850930]),
  (⟨3,0,⟨-1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[-279947,917184,1946637]),
  (⟨3,0,⟨1,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[1168080,-2771594,1860080]),
  (⟨4,0,⟨0,-1,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[5511919,3130201,8967391]),
  (⟨4,0,⟨0,1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[794828,-947880,-272733]),
  (⟨6,0,⟨0,0,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-401355,947039,1675113]),
  (⟨6,0,⟨0,-2,0,0,0⟩,⟨0,0,0,0,0⟩⟩,[1951830,-753807,384099]),
  (⟨6,0,⟨0,0,1,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-519088,1369621,681040]),
  (⟨8,0,⟨0,1,0,-1,0⟩,⟨0,0,0,0,0⟩⟩,[-872618,1040708,299422]),
  (⟨8,0,⟨0,-1,-1,0,0⟩,⟨0,0,0,0,0⟩⟩,[-689937,-1960588,-1627261])]

def entry : Data := ⟨a0,a1,a2,[a3,a4]⟩

theorem coherent : entry.check = true := by decide +kernel
theorem columns : bill entry.z = 2913346146989820 := by decide +kernel
theorem balance : total (target 10000000000000000 ++ entry.poly) = 10593971061268829 := by decide +kernel

end
end Linnik2.Finch.Ash.AshGold

end

/- AshBlend -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {l r : Poly}

lemma cash_nil (F : Tag → ℝ) : cash F [] = 0 := by simp [cash]

lemma cash_cons (F : Tag → ℝ) (u : Tag × ℤ) (l : Poly) :
    cash F (u::l) = (u.2:ℝ)*F u.1 + cash F l := by simp [cash]

lemma cash_append (F : Tag → ℝ) (l r : Poly) :
    cash F (l ++ r) = cash F l + cash F r := by simp [cash]

lemma cash_join (F : Tag → ℝ) (u : Tag × ℤ) (l : Poly) :
    cash F (join u l) = (u.2:ℝ)*F u.1 + cash F l := by
  cases l with
  | nil => rw [join,cash_cons]
  | cons v t =>
    rw [join]
    split
    · next h => rw [cash_cons,cash_cons,h,Int.cast_add,add_mul,add_assoc]
    rw [cash_cons]

lemma cash_blend (F : Tag → ℝ) (l : Poly) : cash F (blend l) = cash F l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [show blend (u::l) = join u (blend l) by rfl,cash_join,ih,cash_cons]

lemma cash_weave (F : Tag → ℝ) (n : ℕ) (l r : Poly) :
    cash F (weave n l r) = cash F l + cash F r := by
  induction n generalizing l r with
  | zero => rw [weave,cash_append]
  | succ n ih =>
    cases l with
    | nil => rw [weave,cash_nil,zero_add]
    | cons u l =>
      cases r with
      | nil => simp [weave,cash_nil]
      | cons v r =>
        rw [weave]
        split
        · rw [cash_cons,ih,←add_assoc,cash_cons F u]
        rw [cash_cons,ih,add_left_comm,cash_cons F v]

lemma cash_blocks (F : Tag → ℝ) (n : ℕ) (A : List Poly) :
    cash F (blocks n A).flatten = cash F A.flatten := by
  induction A using blocks.induct with
  | case1 l r more ih =>
    rw [blocks,List.flatten_cons,List.flatten_cons,List.flatten_cons,cash_append,
      cash_weave,ih,cash_append,cash_append,add_assoc]
  | case2 a h =>
    cases a with
    | nil => rfl
    | cons l a =>
      cases a with
      | nil => rfl
      | cons r t => exact (h l r t rfl).elim

lemma cash_chain (F : Tag → ℝ) (n : ℕ) (A : List Poly) :
    cash F (chain n A).flatten = cash F A.flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,cash_blocks,ih]

lemma cash_canon (F : Tag → ℝ) (l : Poly) : cash F (canon l) = cash F (l.map fixed) := by
  rw [canon,cash_blend,natural,cash_chain]
  generalize l.map fixed = r
  have h : (r.map fun x => [x]).flatten = r := by induction r <;> simp_all
  rw [h]

end
end Linnik2.Finch.Ash

end

/- AshPay -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Measure (N : ℕ) := Tag → ZMod N → ZMod N → ℝ

def takeC (f : ZMod N → ZMod N → ℝ) (x y : ZMod N) : ℂ := f x y
def pay (F : Measure N) (l : Poly) (x y : ZMod N) :=
  Complex.ofReal (cash (fun u => F u x y) l)

def tolls : Poly → ℝ
  | [] => 0
  | u :: l => 2*(|(u.2:ℝ)| + tolls l)

omit [NeZero N] in
lemma pay_cons (F : Measure N) (u : Tag × ℤ) (l : Poly) :
    pay F (u::l) = (u.2:ℂ) • takeC (F u.1) + pay F l := by
  funext x y
  simp [pay,cash_cons,takeC]

omit [NeZero N] in
lemma pay_add (F : Measure N) (l r : Poly) :
    pay F (l++r) = pay F l + pay F r := by
  funext x y
  simp [pay,cash_append]

lemma good_entry {F : Measure N} (h : ∀ u, Seal S T (takeC (F u)) 1)
    (he : ∀ x y, F Tag.neutral x y = 1) (u : Tag × ℤ) :
    Mark S T ((u.2:ℂ) • takeC (F u.1)) (faceValue u:ℝ) |(u.2:ℝ)| := by
  rw [faceValue]
  split
  · next hu =>
    convert Mark.constant S T (u.2:ℝ) using 1
    funext x y
    simp [takeC,hu,he]
  have hh := (h u.1).scale (u.2:ℂ)
  rw [mul_one,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    Complex.ofReal_intCast] at hh
  rw [Int.cast_abs]
  exact (Mark.base hh).relax le_rfl (abs_nonneg _)

lemma good (l : Poly) {F : Measure N} (h : ∀ u, Seal S T (takeC (F u)) 1)
    (he : ∀ x y, F Tag.neutral x y = 1) :
    Mark S T (pay F l) ((l.map faceValue).sum:ℝ) (tolls l) := by
  induction l with
  | nil =>
    have hz : pay F [] = 0 := by funext x y; simp [pay,cash_nil]
    rw [hz,List.map_nil,List.sum_nil,Int.cast_zero,tolls]
    exact Mark.base (Finch.zero ..)
  | cons u l ih =>
    rw [pay_cons,List.map_cons,List.sum_cons,Int.cast_add,tolls]
    exact (good_entry h he u).add ih

end
end Linnik2.Finch.Ash

end

/- AshGate -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

def need (l : Poly) := (l.map fun u => u.1.y.natAbs).sum
def budget (l : Poly) := (l.map fun u => |(u.2:ℝ)|).sum

structure Gate (S T : Set (ZMod N)) (F : Measure N) (m : ℕ) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  bound : ∀ u, Seal S T (takeC (F u)) 1
  one : ∀ x y, F Tag.neutral x y = 1
  neg : ∀ u : Tag, F u.neg = F u
  small : ∀ u : Tag, u.hush → u.y.natAbs ≤ m → Seal S T (takeC (F u)) δ
  step : ∀ u : Tag, u.ready → Seal S T (takeC (F u)-takeC (F u.half)) δ

lemma Gate.roll (h : Gate S T F m δ) (u : Tag) (n : ℕ) :
    Seal S T (takeC (F u)-takeC (F (u.roll n))) (n*δ) := by
  induction n generalizing u with
  | zero =>
    rw [Tag.roll,sub_self,Nat.cast_zero,zero_mul]
    exact Finch.zero ..
  | succ n ih =>
    rw [Tag.roll,Nat.cast_succ,add_mul,one_mul,add_comm]
    have hs : Seal S T (takeC (F u)-takeC (F u.step)) δ := by
      rw [Tag.step]
      split
      · exact h.step u ‹_›
      rw [sub_self]
      exact (Finch.zero ..).le h.nn
    simpa only [sub_add_sub_cancel] using hs.add (ih u.step)

lemma Gate.face (h : Gate S T F m δ) (u : Tag) : F u.face = F u := by
  rw [Tag.face]
  split
  · exact h.neg u
  rfl

lemma Gate.single (h : Gate S T F m δ) (u : Tag × ℤ) (hu : u.1.y.natAbs ≤ m) :
    Seal S T ((u.2:ℂ) • takeC (F u.1) - ((fixed u).2:ℂ) • takeC (F (fixed u).1))
      (|(u.2:ℝ)| *(4*δ)) := by
  have hn : ‖(u.2:ℂ)‖ = |(u.2:ℝ)| := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [fixed]
  split
  · next hx =>
    have hs := ((h.small u.1 hx hu).le (by linarith [h.nn] : δ ≤ 4*δ)).scale (u.2:ℂ)
    rw [hn] at hs
    simpa using hs
  change Seal S T ((u.2:ℂ) • takeC (F u.1) - (u.2:ℂ) • takeC (F u.1.canon)) _
  rw [Tag.canon,h.face,←smul_sub]
  simpa only [Nat.cast_ofNat,hn] using (h.roll u.1 4).scale (u.2:ℂ)

end
end Linnik2.Finch.Ash

end

/- AshFin -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma dot_formula (a b : Coeff) (hn : a.length ≤ n) :
    dot a b = ∑ i : Fin n, a.getD i 0 * b.getD i 0 := by
  induction n generalizing a b with
  | zero =>
    have he : a = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he]
    cases b <;> simp [dot]
  | succ n ih =>
    cases a with
    | nil => cases b <;> simp [dot]
    | cons x a =>
      cases b with
      | nil => simp [dot]
      | cons y b =>
        rw [Fin.sum_univ_succ,dot,ih a b (by simpa using hn)]
        simp

lemma sum_list {I R : Type} [AddCommMonoid R] (a : List I) (f : I → R) :
    (a.map f).sum = ∑ i : Fin a.length, f (a.get i) := by
  rw [←List.sum_ofFn]
  change _ = (List.ofFn (f ∘ a.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

lemma panel_cap (A : Panel) : ∃ m, ∀ a ∈ A, a.2.length ≤ m := by
  refine ⟨(A.map fun a => a.2.length).sum,fun a ha => ?_⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)

def entry (a : Coeff) (i : Fin n) : ℂ := (a.getD i 0:ℤ)

lemma dot_entry (a b : Coeff) (ha : a.length ≤ n) :
    (dot a b : ℂ) = ∑ i : Fin n, entry a i * conj (entry b i) := by
  rw [dot_formula _ _ ha]
  simp [entry]

end
end Linnik2.Finch.Ash

end

/- AshPanel -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def vector (n : ℕ) (F : Tag → ℂ) (A : Panel) (i : Fin n) :=
  ∑ j : Fin A.length, entry (A.get j).2 i * F (A.get j).1

def Exact (F : Tag → ℂ) := ∀ t u : Tag, F (t.minus u) = F t * conj (F u)
def Wide (A : Panel) (n : ℕ) := ∀ a ∈ A, a.2.length ≤ n

lemma cash_flat {I : Type} (F : Tag → ℝ) (g : I → Poly) (l : List I) :
    cash F (l.flatMap g) = ∑ i : Fin l.length, cash F (g (l.get i)) := by
  rw [← sum_list l (fun x => cash F (g x))]
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.flatMap_cons,cash_append,ih,List.map_cons,List.sum_cons]

lemma cash_pairs (F : Tag → ℝ) (A B : Panel) (k : ℤ) :
    cash F (pairs A B k) = ∑ i : Fin A.length, ∑ j : Fin B.length,
      ((k:ℝ)*(dot (A.get i).2 (B.get j).2:ℝ))*F ((A.get i).1.minus (B.get j).1) := by
  rw [pairs,cash_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [cash,List.map_map,sum_list]
  simp

lemma panel_pairs {F : Tag → ℂ} (hF : Exact F)
    {A : Panel} (ha : Wide A n) (B : Panel) (k : ℤ) :
    cash (fun u => (F u).re) (pairs A B k) =
      (k:ℝ)*(∑ i, vector n F A i * conj (vector n F B i)).re := by
  rw [cash_pairs]
  simp only [vector,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (f:=fun i j => ∑ r : Fin B.length, entry (A.get j).2 i *
    F (A.get j).1 * (conj (entry (B.get r).2 i) * conj (F (B.get r).1)))]
  rw [Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_assoc,hF,← Complex.re_ofReal_mul]
  congr 2
  rw [Complex.ofReal_intCast,dot_entry _ _ (ha _ (List.get_mem A j)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma panel_norm {F : Tag → ℂ} (hF : Exact F) {A : Panel} (ha : Wide A n) :
    cash (fun u => (F u).re) (row A) = spend (vector n F A) := by
  rw [row,panel_pairs hF ha,Int.cast_one,one_mul,Complex.re_sum]
  simp only [spend,square_real]

end
end Linnik2.Finch.Ash

end

/- AshStrip -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Pick := Coeff × Coeff → Coeff

def choose (Z : Strip) (s : Pick) : Panel := Z.map fun u => (u.1, s u.2)

def feed (n : ℕ) (Z : Strip) (s : Pick) (i : Fin n) (j : Fin Z.length) :=
  entry (s (Z.get j).2) i

lemma feed_vector (n : ℕ) (Z : Strip) (s : Pick) (F : Tag → ℂ) (i : Fin n) :
    vector n F (choose Z s) i = ∑ j, feed n Z s i j * F (Z.get j).1 := by
  unfold vector feed
  rw [←sum_list (choose Z s) (fun u => entry u.2 i * F u.1), choose,List.map_map,sum_list]
  rfl

lemma feed_col {Z : Strip} {s : Pick} (h : Wide (choose Z s) n) (i j : Fin Z.length) :
    col (feed n Z s) i j = (dot (s (Z.get i).2) (s (Z.get j).2) : ℂ) := by
  exact (dot_entry _ _ (h _ (List.mem_map_of_mem (List.get_mem Z i)))).symm

lemma feed_bill {Z : Strip} (hl : Wide (left Z) n) (hr : Wide (right Z) n) :
    ∑ i, weight (feed n Z Prod.fst) (feed n Z Prod.snd) i = (bill Z : ℝ) := by
  rw [bill,sum_list,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_list,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [both,feed_col (s:=Prod.fst) hl,feed_col (s:=Prod.snd) hr,←Int.cast_add,
    ←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,Int.cast_abs]

lemma feed_part {F : Tag → ℂ} (hF : Exact F)
    {A : Panel} (ha : Wide A n) {Z : Strip} {s : Pick} (hs : Wide (choose Z s) n) :
    cash (fun u => (F u).re) (row A ++ pairs (choose Z s) A 2) =
      part (vector n F A) (feed n Z s) (fun j => F (Z.get j).1) := by
  rw [cash_append,panel_norm hF ha,panel_pairs hF hs,Int.cast_ofNat,part,contact]
  simp only [feed_vector,mul_comm _ (conj (vector n F A _))]

end
end Linnik2.Finch.Ash

end

/- AshLayer -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

structure Layer (H : ZMod N → ZMod N → Tag → ℂ) : Prop where
  exact : ∀ x y, Exact (H x y)
  unit : ∀ x y u, ‖H x y u‖ = 1
  first : ∀ x y u, u.y = u.z → H x y u = H x 0 u
  second : ∀ x y u, u.z = 0 → H x y u = H 0 y u
  third : ∃ f : Tag → ZMod N, ∀ x y u, u.y = 0 →
    H x y u = H 0 0 u * stdAddChar ((x-y)*f u)

def bound (n : ℕ) (A : Panel) :=
  ∑ i : Fin n, ∑ j : Fin A.length, ‖entry (A.get j).2 i‖

def meter (H : ZMod N → ZMod N → Tag → ℂ) : Measure N :=
  fun u x y => (H x y u).re

lemma bound_nn (n : ℕ) (A : Panel) : 0 ≤ bound n A := by
  unfold bound
  positivity

lemma Layer.point (h : Layer H) (A : Panel) (x y : ZMod N) (i : Fin n) :
    ‖vector n (H x y) A i‖ ≤ bound n A := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,h.unit,mul_one]
  exact single_le_sum (f:=fun i : Fin n => ∑ j : Fin A.length, ‖entry (A.get j).2 i‖)
    (fun _ _ => by positivity) (mem_univ _)

lemma Layer.spend (h : Layer H) (A : Panel) (x y : ZMod N) (n : ℕ) :
    Oar.spend (vector n (H x y) A) ≤ n * bound n A ^ 2 := by
  simpa [Oar.spend] using sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    pow_le_pow_left₀ (norm_nonneg _) (h.point A x y i) 2)

lemma Layer.irregular (h : Layer H) (ha : ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0)
    (x y : ZMod N) (i : Fin n) :
    vector n (H x 0) A i - (vector n (H 0 0) A i - vector n (H 0 y) A i) =
      vector n (H x y) A i := by
  simp only [vector,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases ha _ (List.get_mem A j) with hj|hj
  · rw [h.first x y _ hj,h.first 0 y _ hj,sub_self,sub_zero]
  rw [h.second x y _ hj,h.second x 0 _ hj,sub_sub_cancel]

end
end Linnik2.Finch.Ash

end

theorem Linnik2.linear_smul {F M X Y : Type*} [SMul M X] [SMul M Y]
    [FunLike F X Y] [MulActionHomClass F M X Y] (f : F) (c : M) (x : X) :
    f (c • x) = c • f x := map_smul f c x

theorem Linnik2.square_sub {R : Type*} [CommRing R] (x y : R) :
    (x-y)^2 = x^2-2*x*y+y^2 := sub_sq x y

/- AshMixed -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

/-- A price, uniform in the order and all phases in the layer. -/
def Valid (l : Poly) (r : ℝ) :=
  ∃ a : ℝ, ∀ {N : ℕ} [NeZero N] (S T : Set (ZMod N))
    {H : ZMod N → ZMod N → Tag → ℂ}, Layer H → Mark S T (-(pay (meter H) l)) r a

lemma Valid.add {l k : Poly} (hl : Valid l r) (hk : Valid k s) :
    Valid (l ++ k) (r+s) := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hk
  refine ⟨2*(a+b),?_⟩
  intro N _ S T H h
  rw [pay_add,neg_add]
  exact (ha S T h).add (hb S T h)

lemma Valid.nil : Valid [] 0 := by
  refine ⟨0,?_⟩
  intro N _ S T H _
  have hz : pay (meter H) [] = 0 := by funext x y; simp [pay,cash_nil]
  rw [hz,neg_zero]
  exact Mark.base (Finch.zero ..)

lemma mixed (ha : ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0) :
    Valid (row A) 0 := by
  obtain ⟨m,hm⟩ := panel_cap A
  let b := bound m A
  have hb : 0 ≤ b := bound_nn _ _
  refine ⟨4^(univ : Finset (Fin m)).card*(8*(b+b)^4),?_⟩
  intro N _ S T H h
  let f (i : Fin m) (x : ZMod N) := vector m (H x 0) A i
  let g (i : Fin m) (y : ZMod N) := vector m (H 0 0) A i - vector m (H 0 y) A i
  have hf (i : Fin m) (x : ZMod N) (_ : x ∈ S) : ‖f i x‖ ≤ b+b :=
    (h.point A x 0 i).trans (le_add_of_nonneg_right hb)
  have hg (i : Fin m) (y : ZMod N) (_ : y ∈ T) : ‖g i y‖ ≤ b+b :=
    (norm_sub_le ..).trans (add_le_add (h.point _ _ _ _) (h.point _ _ _ _))
  have hs := Mark.finite (u:=univ) (f:=fun i x y => Complex.ofReal (-‖f i x-g i y‖^2))
    (g:=fun _ => 0) (fun i _ => Oar.square _ _ (hf i) (hg i)) (by positivity)
  rw [sum_const_zero] at hs
  convert hs using 1
  funext x y
  simp only [pay,meter,Pi.neg_apply,panel_norm (h.exact x y) (show Wide A m from hm),
    Finset.sum_apply,f,g,h.irregular ha,Oar.spend,Complex.ofReal_sum,Complex.ofReal_neg,
    sum_neg_distrib]

lemma many_mixed (w : List Panel)
    (hw : ∀ A ∈ w, ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0) :
    Valid (w.flatMap row) 0 := by
  induction w with
  | nil => exact Valid.nil
  | cons A l ih =>
    rw [List.flatMap_cons]
    simpa only [add_zero] using (mixed (hw A (List.mem_cons_self ..))).add
      (ih fun u hu => hw u (List.mem_cons_of_mem _ hu))

end
end Linnik2.Finch.Ash

end

/- AshBank -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

lemma vector_eq {F G : Tag → ℂ} (h : ∀ a ∈ A, F a.1 = G a.1) (n : ℕ) :
    vector n F A = vector n G A := by
  funext i
  exact sum_congr rfl fun j _ => by rw [h _ (List.get_mem A j)]

lemma enough (X Y : Panel) (Z : Strip) :
    ∃ n, Wide X n ∧ Wide Y n ∧ Wide (left Z) n ∧ Wide (right Z) n := by
  obtain ⟨n,h⟩ := panel_cap (X ++ Y ++ left Z ++ right Z)
  refine ⟨n,?_⟩
  unfold Wide
  simp only [List.forall_mem_append] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def bank (X Y : Panel) (Z : Strip) :=
  (row X ++ pairs (left Z) X 2) ++ (row Y ++ pairs (right Z) Y 2)

lemma bank_valid {X Y : Panel} {Z : Strip} (hx : ∀ a ∈ X, a.1.y = a.1.z)
    (hy : ∀ a ∈ Y, a.1.z = 0) (hz : ∀ a ∈ Z, a.1.y = 0) :
    Valid (bank X Y Z) (bill Z:ℝ) := by
  obtain ⟨n,hX,hY,hl,hr⟩ := enough X Y Z
  let a := max (max (1:ℝ) (bill Z)) (max (n*bound n X^2) (n*bound n Y^2))
  have ha : 1 ≤ a := le_max_of_le_left (le_max_left ..)
  have hw : ∑ i, weight (feed n Z Prod.fst) (feed n Z Prod.snd) i ≤ a := by
    rw [feed_bill hl hr]
    exact le_max_of_le_left (le_max_right ..)
  refine ⟨3 * toll a,?_⟩
  intro N _ S T H h
  obtain ⟨f,hf⟩ := h.third
  have hs := Oar.parts ha (S:=S) (T:=T)
    (f:=fun x => vector n (H x 0) X) (g:=fun y => vector n (H 0 y) Y)
    (fun x _ => (h.spend X x 0 n).trans (le_max_of_le_right (le_max_left ..)))
    (fun y _ => (h.spend Y 0 y n).trans (le_max_of_le_right (le_max_right ..)))
    hw (Z:=fun j => H 0 0 (Z.get j).1) (fun j => h.unit ..) (fun j => f (Z.get j).1)
  rw [feed_bill hl hr] at hs
  convert hs using 1
  funext x y
  have h₁ : vector n (H x y) X = vector n (H x 0) X :=
    vector_eq (fun u hu => h.first x y _ (hx u hu)) n
  have h₂ : vector n (H x y) Y = vector n (H 0 y) Y :=
    vector_eq (fun u hu => h.second x y _ (hy u hu)) n
  have h₃ : (fun j => H x y (Z.get j).1) =
      lane (fun j => H 0 0 (Z.get j).1) (fun j => f (Z.get j).1) (x-y) := by
    funext j
    exact hf x y _ (hz _ (List.get_mem _ j))
  change -(Complex.ofReal (cash (fun u => (H x y u).re) (bank X Y Z))) = _
  rw [bank,cash_append]
  unfold left right
  rw [←Complex.ofReal_neg]
  change Complex.ofReal (-(cash _ (row X ++ pairs (choose Z Prod.fst) X 2) +
    cash _ (row Y ++ pairs (choose Z Prod.snd) Y 2))) = _
  rw [feed_part (h.exact x y) hX hl,feed_part (h.exact x y) hY hr,h₁,h₂,h₃]

lemma checked (hc : D.check = true) :
    Valid D.poly (bill D.z:ℝ) := by
  simp only [Data.check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true] at hc
  simpa only [Data.poly,bank,add_zero] using (bank_valid hc.1.1.1 hc.1.1.2 hc.1.2).add (many_mixed D.w hc.2)

end
end Linnik2.Finch.Ash

end

/- AshDue -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

lemma Gate.errors (h : Gate S T F m δ) (l : Poly) (hl : need l ≤ m) :
    Seal S T (pay F l - pay F (l.map fixed)) (budget l * (4*δ)) := by
  induction l with
  | nil =>
    rw [List.map_nil,sub_self]
    simpa [budget] using Finch.zero S T
  | cons u l ih =>
    rw [show need (u::l) = u.1.y.natAbs + need l by simp [need] ] at hl
    rw [List.map_cons,pay_cons,pay_cons,add_sub_add_comm,
      show budget (u::l) = |(u.2:ℝ)| + budget l by simp [budget],add_mul]
    exact (h.single u (by omega)).add (ih (by omega))

lemma Gate.price (h : Gate S T F m δ) (l : Poly) (hl : need l ≤ m) :
    Mark S T (pay F l) ((total l:ℝ)+budget l*(4*δ)) (2*(tolls (canon l)+0)) := by
  have he : pay F (canon l) = pay F (l.map fixed) := by
    funext x y
    simp only [pay,cash_canon]
  have h₀ := good (canon l) h.bound h.one
  rw [he] at h₀
  have hs := h₀.add (Mark.base (h.errors l hl))
  rw [add_sub_cancel] at hs
  exact hs

def mix (f : I → Measure N) : Measure N := fun u x y => 𝔼 i, f i u x y

omit [NeZero N] in
lemma pay_mix (f : I → Measure N) (l : Poly) (x y : ZMod N) :
    pay (mix f) l x y = 𝔼 i, pay (f i) l x y := by
  induction l with
  | nil => simp [pay,cash_nil]
  | cons u l ih =>
    simp only [pay_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,expect_add_distrib,←mul_expect,ih]
    simp only [takeC,mix,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]

lemma Valid.mix {l : Poly} (hl : Valid l r) :
    ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N] (S T : Set (ZMod N))
      (H : I → ZMod N → ZMod N → Tag → ℂ), (∀ i, Layer (H i)) →
      Mark S T (-pay (Ash.mix (fun i => meter (H i))) l) r a := by
  obtain ⟨a,ha⟩ := hl
  refine ⟨a,?_⟩
  intro I _ _ N _ S T H h
  have hh := Mark.mean (f:=fun i => -pay (meter (H i)) l) (g:=fun _ => r)
    (fun i => ha S T (h i))
  rw [expect_const univ_nonempty] at hh
  convert hh using 1
  funext x y
  simp only [pay_mix,Pi.neg_apply,expect_neg_distrib]

end
end Linnik2.Finch.Ash

end

/- AshQuote -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

def offer (F : Measure N) (x y : ZMod N) : ℂ := Complex.ofReal (F Tag.py x y + F Tag.qz x y)

def Quote (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I]
    {N : ℕ} [NeZero N] (S T : Set (ZMod N)) (H : I → ZMod N → ZMod N → Tag → ℂ),
    (∀ i, Layer (H i)) → Gate S T (mix (fun i => meter (H i))) m δ →
    Mark S T (offer (mix (fun i => meter (H i)))) r a

omit [NeZero N] in
lemma offer_eq (F : Measure N) {k : ℤ} (hk : 0 < (k:ℝ)) :
    (((k:ℝ)⁻¹:ℝ):ℂ) • pay F (target k) = offer F := by
  funext x y
  simp only [offer,pay,target,cash_cons,cash_nil,add_zero,Pi.smul_apply,smul_eq_mul,
    ← Complex.ofReal_mul,←mul_add,inv_mul_cancel_left₀ hk.ne']

lemma allowance (b : ℝ) (h : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ s+b*(4*δ) ≤ r := by
  have hh : Tendsto (fun x : ℝ => s+b*(4*x)) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun x : ℝ => s+b*(4*x)) by fun_prop).continuousAt
      (x:=0) |>.tendsto
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hx.and
    ((hh.eventually (ge_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists

theorem quote_ok {D : Data} (hc : D.check = true) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (charge D k:ℝ) < k*r) : Quote r := by
  let l := target k ++ D.poly
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  obtain ⟨a,ha⟩ := (checked hc).mix
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(a+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T H hH hG
  have hm := (ha S T H hH).add (hG.price l le_rfl)
  unfold l at hm
  rw [pay_add,add_comm (pay _ (target _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [charge,Int.cast_add,add_assoc] at hg
  exact hg

end
end Linnik2.Finch.Ash

end

/- AshResult -/
section
namespace Linnik2.Finch.Ash
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

theorem assayed (hr : (13507317208258649 : ℝ) / 10000000000000000 < r) :
    Quote r := by
  apply quote_ok AshGold.coherent (k:=10000000000000000) (by norm_num)
  rw [charge,AshGold.columns,AshGold.balance]
  norm_num
  linarith only [hr]

theorem offer1350732 : Quote (1350732 / 1000000) :=
  assayed (by norm_num)

end
end Linnik2.Finch.Ash

end

/- LiltChord -/
section
namespace Linnik2.Finch.Lilt
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ash Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → ℂ} {j k M X h : ℕ}

def play (P : ℕ → ℂ) (j : ℕ) (v : Chord) :=
  P j ^ v.a * P (j+1) ^ v.b * P (j+2) ^ v.c * P (j+3) ^ v.d * P (j+4) ^ v.e

lemma play_unit (hp : ∀ j, ‖P j‖ = 1) (j : ℕ) (v : Chord) :
    ‖play P j v‖ = 1 := by
  simp [play,norm_zpow,hp]

lemma play_neg (hp : ∀ j, ‖P j‖ = 1) (j : ℕ) (v : Chord) :
    play P j v.neg = conj (play P j v) := by
  simp only [play,Chord.neg,zpow_neg,←mul_inv]
  exact Complex.inv_eq_conj (play_unit hp j v)

lemma play_minus (hp : ∀ j, ‖P j‖ = 1) (j : ℕ) (u v : Chord) :
    play P j (u.minus v) = play P j u * conj (play P j v) := by
  have hn (k : ℕ) : P k ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  rw [←play_neg hp]
  simp only [play,Chord.minus,Chord.neg,zpow_sub₀ (hn _),zpow_neg]
  ring

lemma play_tail (P : ℕ → ℂ) (j : ℕ) {u : Chord} (h : u.a = 0) :
    play P j u = play P (j+1) u.tail := by
  simp [play,Chord.tail,h]

def tag (P R : ℕ → ℂ) (j : ℕ) (u : Tag) := play P j u.p * play R j u.q

lemma tag_unit (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ) (u : Tag) :
    ‖tag P R j u‖ = 1 := by
  rw [tag,norm_mul,play_unit hp,play_unit hr,mul_one]

lemma tag_neutral (P R : ℕ → ℂ) (j : ℕ) : tag P R j Tag.neutral = 1 := by
  simp [tag,play,Tag.neutral,Chord.nil]

end
end Linnik2.Finch.Lilt

end

/- LiltTune -/
section
namespace Linnik2.Finch.Lilt
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ash Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → ℂ} {j k M X h : ℕ}

def key (j : ℕ) (x y : ZMod N) (u : Tag) :=
  (y * (u.y:ZMod N) + (x-y) * (u.z:ZMod N)) * (2:ZMod N)^(j+1)

def tune (P R : ℕ → ℂ) (j : ℕ) (x y : ZMod N) (u : Tag) :=
  tag P R j u * stdAddChar (key j x y u)

lemma tune_exact (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ)
    (x y : ZMod N) : Exact (tune P R j x y) := by
  intro u v
  have he : key j x y (u.minus v) = key j x y u + -key j x y v := by
    simp only [key,Tag.minus,Int.cast_sub]
    ring
  rw [tune,he,AddChar.map_add_eq_mul,char_neg]
  simp only [tune,tag,Tag.minus,play_minus hp,play_minus hr,map_mul]
  ring

lemma tune_layer (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ) :
    Layer (tune (N:=N) P R j) := by
  refine ⟨tune_exact hp hr j,?_,?_,?_,?_⟩
  · intro x y u
    simp [tune,tag_unit hp hr,stdAddChar_apply]
  · intro x y u hu
    simp only [tune,key,hu]
    congr 2
    ring
  · intro x y u hu
    simp [tune,key,hu]
  refine ⟨fun u => (u.z:ZMod N) * 2^(j+1),?_⟩
  intro x y u hu
  simp [tune,key,hu,mul_assoc]

lemma tune_neg (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ)
    (x y : ZMod N) (u : Tag) : tune P R j x y u.neg = conj (tune P R j x y u) := by
  have he : key j x y u.neg = -key j x y u := by
    simp only [key,Tag.neg,Int.cast_neg]
    ring
  rw [tune,he,char_neg]
  simp only [tune,tag,Tag.neg,play_neg hp,play_neg hr,map_mul]

end
end Linnik2.Finch.Lilt

end

/- LiltRepeat -/
section
namespace Linnik2.Finch.Lilt
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ash Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → ℂ} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → ℂ}

def repeatAt (p : Fin D → ℂ) (k : ℕ) := p ⟨k % D,Nat.mod_lt _ (NeZero.pos _)⟩

lemma repeat_unit (hp : ∀ j, ‖p j‖ = 1) (k : ℕ) : ‖repeatAt p k‖ = 1 := hp _

lemma repeat_shift (p : Fin D → ℂ) (i : Fin D) (k j : ℕ) :
    repeatAt p (i.val+D*k+j) = repeatAt p (i.val+j) := by
  rw [Nat.add_right_comm]
  simp [repeatAt,Nat.add_mul_mod_self_left]

lemma repeat_tag (p q' : Fin D → ℂ) (i : Fin D) (k : ℕ) (u : Tag) :
    tag (repeatAt p) (repeatAt q') (i.val+D*k) u =
    tag (repeatAt p) (repeatAt q') i.val u := by
  have h (p : Fin D → ℂ) : repeatAt p (i.val+D*k) = repeatAt p i.val := repeat_shift p i k 0
  simp only [tag,play,repeat_shift,h]

lemma split_sum (D M : ℕ) (f : ℕ → ℂ) :
    (𝔼 j : Fin (M*D), f j.val) = 𝔼 i : Fin D, 𝔼 j : Fin M, f (i.val+D*j.val) := by
  have hs : (∑ j : Fin (M*D), f j.val) = ∑ i : Fin D, ∑ j : Fin M, f (i.val+D*j.val) := by
    rw [sum_comm,←Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,hs,←sum_div,div_div,Nat.cast_mul]

omit [NeZero D] in
lemma pos_equiv (a : ℕ) (i : Fin D) (x : ZMod N) :
    (𝔼 j : Fin (span D N), stdAddChar (x*(a:ZMod N)*2^(i.val+D*j.val+1))) =
      conj (symb (ray N D (a*2^i.val)) x) := by
  simp only [symb,expect_eq_sum_div_card,card_univ,map_div₀,map_sum,map_natCast,
    char_neg,starRingEnd_self_apply]
  refine congrArg (fun z : ℂ => z / (Fintype.card (Fin (span D N)) : ℂ)) ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [ray,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
  refine congrArg (fun v : ZMod N => stdAddChar v) ?_
  ring

end
end Linnik2.Finch.Lilt

end

/- LiltUnit -/
section
namespace Linnik2.Finch.Lilt
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ash Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → ℂ} {j k M X h : ℕ}

lemma pure_seal (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ) (u : Tag) :
    Seal S T (fun x y => tune P R j x y u) 1 := by
  let f (x : ZMod N) := tag P R j u * stdAddChar (x * (u.z:ZMod N) * 2^(j+1))
  let g (y : ZMod N) := stdAddChar (y * ((u.y:ZMod N) - (u.z:ZMod N)) * 2^(j+1))
  have hs := Oar.scalar (S:=S) (T:=T) f g zero_le_one zero_le_one
    (by simp [f,tag_unit hp hr,stdAddChar_apply]) (by simp [g,stdAddChar_apply])
  rw [mul_one] at hs
  convert hs using 1
  funext x y
  rw [tune]
  unfold f g
  rw [mul_assoc,← AddChar.map_add_eq_mul]
  congr 2
  unfold key
  ring

lemma real_seal (hp : ∀ j, ‖P j‖ = 1) (hr : ∀ j, ‖R j‖ = 1) (j : ℕ) (u : Tag) :
    Seal S T (takeC (meter (tune P R j) u)) 1 := by
  have h := ((pure_seal (S:=S) (T:=T) hp hr j u).add
    (pure_seal hp hr j u.neg)).scale ((2:ℂ)⁻¹)
  rw [norm_inv,Complex.norm_ofNat,show (2:ℝ)⁻¹*(1+1)=1 by norm_num] at h
  convert h using 1
  funext x y
  simp only [takeC,meter,Pi.smul_apply,Pi.add_apply,tune_neg hp hr,smul_eq_mul,Complex.re_eq_add_conj]
  ring

lemma average [Nonempty I] (f : I → ZMod N → ZMod N → ℂ) (h : ∀ i, Seal S T (f i) r) :
    Seal S T (fun x y => 𝔼 i, f i x y) r := by
  have hs := seal_sum univ f (fun _ => r) (fun i _ => h i)
  have hc := hs.scale (Fintype.card I:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at hc
  convert hc using 1
  funext x y
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,expect_eq_sum_div_card,card_univ,
    div_eq_inv_mul]

end
end Linnik2.Finch.Lilt

end
