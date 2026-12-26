import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Cells

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open scoped Classical

variable {n : ℕ}

private def coordShare (P : V (n+1) → ℝ) (i : Fin (n+1)) (z : V (n+1)) : ℝ :=
  if z ∉ T (n+1) ∧ gap < z i then P z ^ 2 / (large z).card else 0

private lemma coordShare_int {P : V (n+1) → ℝ} (hp : Continuous P) (i : Fin (n+1)) :
    IntegrableOn (coordShare P i) (ambient (n+1)) volume := by
  have hc : Measurable (fun z : V (n+1) => ((large z).card : ℝ)) :=
    (show Measurable (fun a : ℕ => (a : ℝ)) from measurable_from_top).comp count_meas
  have hm : Measurable (coordShare P i) := by
    unfold coordShare
    apply Measurable.ite _ ((hp.measurable.pow_const 2).div hc) measurable_const
    exact T_meas.compl.inter (measurableSet_lt (show Measurable (fun _ : V (n+1) => gap) from measurable_const) (measurable_pi_apply i))
  have hi : IntegrableOn (fun z => P z ^ 2) (ambient (n+1)) volume :=
    (hp.pow 2).continuousOn.integrableOn_compact (Bgp212Simplex.compact_simplex _ _)
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards with z
  unfold coordShare
  split
  · rename_i h
    have hcard : 0 < (large z).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (Nat.one_le_cast.mpr hcard)
  · rw [norm_zero]
    exact sq_nonneg _

theorem badShare_int {P : V (n+1) → ℝ} (hp : Continuous P) :
    IntegrableOn (badShare P) (ambient (n+1)) volume :=
  coordShare_int hp (Fin.last n)

private lemma coordShare_eq {P : V (n+1) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) (i : Fin (n+1)) :
    (∫ z in ambient (n+1), coordShare P i z) =
    ∫ z in ambient (n+1), badShare P z := by
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap (Fin.last n) i
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) σ.symm
  have he : ∀ z : V (n+1), e z = z ∘ σ := by
    intro z
    ext j
    obtain ⟨k,rfl⟩ := σ.symm.surjective j
    change e z (σ.symm k) = z (σ (σ.symm k))
    rw [σ.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin (n+1) => ℝ) σ.symm z k
  have mp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ σ.symm
  have pre : e ⁻¹' ambient (n+1) = ambient (n+1) := by
    ext z
    rw [mem_preimage,he]
    change ((∀ j, 0 ≤ z (σ j)) ∧ total (z ∘ σ) ≤ top) ↔ (∀ j, 0 ≤ z j) ∧ total z ≤ top
    rw [σ.forall_congr_right (q:=fun j => 0 ≤ z j),
      show total (z ∘ σ) = total z from Equiv.sum_comp σ z]
  have rel (z : V (n+1)) : badShare P (e z) = coordShare P i z := by
    have hc : (large (z ∘ σ)).card = (large z).card := by
      rw [card_sum,card_sum]
      exact Equiv.sum_comp σ (fun k => if gap < z k then (1:ℕ) else 0)
    have hl : (z ∘ σ) (Fin.last n) = z i := by simp [σ]
    simp only [badShare,coordShare,he,T_perm,hl,hc,hs]
  have h := mp.setIntegral_preimage_emb e.measurableEmbedding (badShare P) (ambient (n+1))
  rw [pre] at h
  simp only [rel] at h
  exact h

private lemma coordShare_sum (P : V (n+1) → ℝ) (z : V (n+1)) :
    (∑ i, coordShare P i z) ≤ P z ^ 2 - (T (n+1)).indicator (fun x => P x^2) z := by
  by_cases ht : z ∈ T (n+1)
  · simp [coordShare,ht]
  rw [indicator_of_notMem ht,sub_zero]
  simp only [coordShare,ht,not_false_eq_true,true_and]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change ((large z).card : ℝ) * (P z ^ 2 / (large z).card) ≤ P z ^ 2
  by_cases hc : (large z).card = 0
  · simp only [hc,Nat.cast_zero,zero_mul]
    exact sq_nonneg _
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hc)]

theorem last_average {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    ((n:ℝ)+1) * (∫ z in ambient (n+1), badShare P z) ≤ Ifree P - I P := by
  have hi : IntegrableOn (fun z => P z ^ 2) (ambient (n+1)) volume :=
    (hp.pow 2).continuousOn.integrableOn_compact (Bgp212Simplex.compact_simplex _ _)
  have hT : T (n+1) ⊆ ambient (n+1) := by
    intro z hz
    exact ⟨fun i => (hz.1 i).1,hz.2.1.2.le⟩
  calc
    _ = ∑ i, ∫ z in ambient (n+1), coordShare P i z := by
      simp_rw [coordShare_eq hs]
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_add,
        Nat.cast_one]
    _ = ∫ z in ambient (n+1), ∑ i, coordShare P i z :=
      (integral_finsetSum _ (fun i _ => coordShare_int hp i)).symm
    _ ≤ ∫ z in ambient (n+1), P z ^ 2 - (T (n+1)).indicator (fun x => P x^2) z :=
      integral_mono (integrable_finsetSum _ (fun i _ => coordShare_int hp i))
        (by simpa only [Pi.sub_def] using (Integrable.sub hi (Integrable.indicator hi T_meas))) (coordShare_sum P)
    _ = Ifree P - I P := by
      rw [integral_sub hi (hi.indicator T_meas),setIntegral_indicator T_meas,
        inter_eq_self_of_subset_right hT]
      rfl



end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

lemma base_compact (n : ℕ) : IsCompact (base n) := Bgp212Simplex.compact_simplex _ _
lemma ambient_compact (n : ℕ) : IsCompact (ambient n) := Bgp212Simplex.compact_simplex _ _
lemma base_le {x : V n} (hx : x ∈ base n) :
    0 ≤ total x ∧ total x ≤ marginal ∧ marginal < top :=
  ⟨Finset.sum_nonneg (fun i _ => hx.1 i),hx.2,by norm_num [marginal,top]⟩
lemma valid_in {x : V n} (hx : x ∈ base n) (hv : valid x) : x ∈ T n := by
  obtain ⟨h0,h1,h2⟩ := base_le hx
  refine ⟨fun i => ⟨hx.1 i,?_⟩,⟨h0,h1.trans_lt h2⟩,hv.2⟩
  exact (Finset.single_le_sum (f:=x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans
    (h1.trans (by norm_num [marginal]))
lemma freeQ_cont {P : V (n+1) → ℝ} (hp : Continuous P) : Continuous (freeQ P) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x y => P (append x y)) (hp.comp (continuous_append continuous_fst continuous_snd))
    (continuous_const.sub total_cont)
lemma loss_local (x : V n) : loss x = localLoss (large x) x := by
  classical
  unfold loss localLoss
  have hd : Classical.propDecidable (valid x) = (inferInstance : Decidable ((large x).card < 8 ∧ mass (large x) x ≤ cap (large x).card)) := Subsingleton.elim _ _
  rw [hd]
  rfl
lemma localLoss_range (s : FinMask212 n) {x : V n} (hx : x ∈ base n) :
    0 ≤ localLoss s x ∧ localLoss s x ≤ 3 := by
  obtain ⟨h0,h1,h2⟩ := base_le hx
  unfold localLoss
  split
  next h =>
    have hw : 0 ≤ wS s x := le_min (by linarith) (le_max_of_le_left (by norm_num [gap]))
    have hb : (s.card:ℝ)+1 ≤ 8 := by
      have hc : s.card ≤ 7 := Nat.le_of_lt_succ h.1
      exact_mod_cast (show s.card+1 ≤ 8 by omega)
    have hz : 0 ≤ top - total x - wS s x := sub_nonneg.mpr (min_le_left _ _)
    exact ⟨mul_nonneg (by positivity) hz,
      (mul_le_mul_of_nonneg_right hb hz).trans (by unfold top; linarith)⟩
  · norm_num
lemma width_meas : Measurable (width (n:=n)) := by
  have hc : Measurable (fun m => cap (m+1)) := measurable_from_top
  exact (measurable_const.sub total_cont.measurable).min
    (measurable_const.max ((hc.comp count_meas).sub big_meas))
lemma loss_meas : Measurable (loss (n:=n)) := by
  have hv : MeasurableSet {x : V n | valid x} :=
    (measurableSet_lt count_meas measurable_const).inter
      (measurableSet_le big_meas ((show Measurable cap from measurable_from_top).comp count_meas))
  have hc : Measurable (fun m : ℕ => (m:ℝ)+1) := measurable_from_top
  exact Measurable.ite hv ((hc.comp count_meas).mul
    ((measurable_const.sub total_cont.measurable).sub width_meas)) measurable_const
lemma localLoss_meas (s : FinMask212 n) : Measurable (localLoss s) := by
  have hw : Continuous (wS s) := (continuous_const.sub total_cont).min
    (continuous_const.max (continuous_const.sub (mass_cont s)))
  unfold localLoss
  by_cases h : s.card < 8
  · simp only [h,true_and]
    exact Measurable.ite (measurableSet_le (mass_cont s).measurable measurable_const)
      (measurable_const.mul ((measurable_const.sub total_cont.measurable).sub hw.measurable))
      measurable_const
  · simp only [h,false_and,ite_false]; exact measurable_const
lemma weighted_int {P : V (n+1) → ℝ} (hp : Continuous P) {w : V n → ℝ}
    (hw : Measurable w) (hr : ∀ x ∈ base n, 0 ≤ w x ∧ w x ≤ 3) :
    IntegrableOn (fun x => w x * freeQ P x ^ 2) (base n) volume := by
  have hq : Continuous (fun x => freeQ P x ^ 2) := (freeQ_cont hp).pow 2
  apply Integrable.mono' (((hq.continuousOn.integrableOn_compact
    (base_compact n)).const_mul (3:ℝ)) : Integrable _ (volume.restrict (base n)))
    (hw.mul hq.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (base_compact n).measurableSet] with x hx
  have h := hr x hx
  change ‖w x * freeQ P x ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg h.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)

lemma badShare_nonneg (P : V (n+1) → ℝ) (z : V (n+1)) : 0 ≤ badShare P z := by
  unfold badShare
  split <;> positivity
def spread (P : V (n+1) → ℝ) (z : ℝ × V n) :=
  (ambient (n+1)).indicator (badShare P) (append z.2 z.1)
lemma spread_nonneg (P : V (n+1) → ℝ) (z : ℝ × V n) : 0 ≤ spread P z :=
  indicator_nonneg (fun x _ => badShare_nonneg P x) _
lemma spread_fubini {P : V (n+1) → ℝ} (hp : Continuous P) :
    Integrable (spread P) ((volume : Measure ℝ).prod (volume : Measure (V n))) ∧
    (∫ z in ambient (n+1), badShare P z) = ∫ x : V n, ∫ y : ℝ, spread P (y,x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove _ (Fin.last n)).symm _
  have hf : spread P = (ambient (n+1)).indicator (badShare P) ∘ e := by
    funext z
    have h : e z = append z.2 z.1 := by
      change (Fin.last n).insertNth (α:=fun _ => ℝ) z.1 z.2 = _
      rw [Fin.insertNth_last]
      rfl
    rw [Function.comp_apply,h]; rfl
  have hi : Integrable (spread P) ((volume : Measure ℝ).prod (volume : Measure (V n))) := by
    rw [hf]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr
      ((badShare_int hp).integrable_indicator (ambient_compact _).measurableSet)
  refine ⟨hi,?_⟩
  rw [← integral_prod_symm _ hi,hf,← integral_indicator (ambient_compact _).measurableSet]
  exact (he.integral_comp' _).symm

lemma square_loss {f : ℝ → ℝ} (hf : Continuous f) {u v m : ℝ} (hu : u ≤ v) (hm : 0 < m) :
    (∫ y in (0:ℝ)..v, f y)^2 ≤
      (∫ y in (0:ℝ)..u, f y)^2 + m*(v-u)*(∫ y in (0:ℝ)..v, f y)^2 +
        ∫ y in u..v, f y^2/m := by
  let z := ∫ y in (0:ℝ)..v, f y
  have he : ∀ y, 2*z*f y ≤ f y^2/m + m*z^2 := by
    intro y
    rw [← sub_le_iff_le_add, le_div_iff₀ hm]
    nlinarith [sq_nonneg (f y-m*z)]
  have hp := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun y => 2*z*f y) (g:=fun y => f y^2/m + m*z^2) hu
    ((continuous_const.mul hf).intervalIntegrable _ _)
    ((((hf.pow 2).div_const m).add continuous_const).intervalIntegrable _ _) (fun y _ => he y)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f:=fun y => f y^2/m) (g:=fun _ => m*z^2) (((hf.pow 2).div_const m).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at hp
  have hf' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u v)
  rw [show (∫ y in u..v, f y) = z - ∫ y in (0:ℝ)..u, f y by unfold z; linarith] at hp
  change z^2 ≤ (∫ y in (0:ℝ)..u, f y)^2 + m*(v-u)*z^2 + _
  nlinarith [sq_nonneg (z - ∫ y in (0:ℝ)..u, f y)]



end Bgp212
end
end

section
noncomputable section
namespace Bgp212.C3
open MeasureTheory Set Bgp212Simplex
open Moments (roomZ uZ HZ triangleSumZ triangleSumZ_eval roomZ_cast uZ_cast)
variable {n : ℕ}

/-- The uncut simplex as the zero-mask cell. -/
lemma zero_cell (n : ℕ) (R : ℝ) : cell (∅ : FinMask212 n) 0 R = simplex n R := by
  ext x
  simp [cell,mass]

lemma whole_cell (n : ℕ) (R C d : ℝ) :
    cell (Finset.univ : FinMask212 n) C (R-d) =
      cell (∅ : FinMask212 n) 0 (R - max d (R-C)) := by
  rw [zero_cell]
  ext x
  simp only [cell,simplex,mem_ofPred_eq,mass,le_sub_iff_add_le]
  rw [add_comm _ (max _ _), ← le_sub_iff_add_le (a:=max d (R-C)), max_le_iff]
  constructor
  · rintro ⟨⟨hp,ht⟩,hc⟩
    exact ⟨hp,by linarith, by linarith⟩
  · rintro ⟨hp,h,h'⟩
    exact ⟨⟨hp,by linarith⟩,by linarith⟩

def triZ (s t u : FinMask212 n) (d C : ℤ) (p : Fin n → ℕ) (e : ℕ) : ℤ :=
  if u.card < n then
    triangleSumZ 90 u (roomZ s t) d C (uZ s t) p e
  else
    triangleSumZ 90 ∅ (roomZ s t) (max d (roomZ s t - C)) 0 (uZ s t) p e

def zone (s t u : FinMask212 n) (d C : ℤ) : Set (V n) :=
  cell u C (roomU s t - d)

lemma compact_zone (s t u : FinMask212 n) (d C : ℤ) : IsCompact (zone s t u d C) :=
  compact_cell _ _ _

def basis (s t : FinMask212 n) (p : Fin n → ℕ) (e : ℕ) (x : V n) : ℝ :=
  mon p (x + shiftU s t) * vSlack s t x ^ e

lemma basis_cont (s t : FinMask212 n) (p : Fin n → ℕ) (e : ℕ) : Continuous (basis s t p e) :=
  ((mon_cont p).comp (continuous_id.add continuous_const)).mul
    ((show Continuous (vSlack s t) from continuous_const.sub total_cont).pow e)

theorem triZ_eval (hn : 0 < n) (s t u : FinMask212 n) (d C : ℤ) (p : Fin n → ℕ) (e : ℕ)
    (h : n + (∑ i, p i) + e ≤ 90) :
    (triZ s t u d C p e : ℝ) = f90 * ∫ x in zone s t u d C, basis s t p e x := by
  rw [triZ,zone]
  split
  next hu =>
    rw [triangleSumZ_eval _ hu _ _ _ _ _ h, roomZ_cast, uZ_cast]
    rfl
  next hu =>
    have hh : u = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      have hc : u.card ≤ n := by simpa using Finset.card_le_univ u
      omega
    rw [triangleSumZ_eval _ (by simpa) _ _ _ _ _ h,
      Int.cast_zero, Int.cast_max, Int.cast_sub, roomZ_cast, uZ_cast,hh, whole_cell]
    rfl

/-- A linear weight in unshifted coordinates. -/
def factor (m : FinMask212 n) (Z : ℤ) (x : V n) : ℝ := (Z : ℝ) - mass m x
lemma factor_cont (m : FinMask212 n) (Z : ℤ) : Continuous (factor m Z) :=
  continuous_const.sub (mass_cont m)

def linZ (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ) (p : Fin n → ℕ) (e : ℕ) : ℤ :=
  (Z + ∑ i ∈ m, uZ s t i) * triZ s t u d C p e -
    ∑ i ∈ m, triZ s t u d C (p + Pi.single i 1) e

lemma lin_point (s t m : FinMask212 n) (Z : ℤ) (p : Fin n → ℕ) (e : ℕ) (x : V n) :
    factor m Z x * basis s t p e x =
    ((Z:ℝ) + ∑ i ∈ m, (uZ s t i:ℝ)) * basis s t p e x -
      ∑ i ∈ m, basis s t (p + Pi.single i 1) e x := by
  have hv (i : Fin n) : (uZ s t i : ℝ) = shiftU s t i := congrFun (uZ_cast s t) i
  simp only [factor, mass, basis, ← mon_mul, mon_single, pow_one, Pi.add_apply,hv]
  rw [← Finset.sum_mul, ← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem linZ_eval (hn : 0 < n) (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ)
    (p : Fin n → ℕ) (e : ℕ) (h : n + (∑ i, p i) + e + 1 ≤ 90) :
    (linZ s t u d C m Z p e : ℝ) =
      f90 * ∫ x in zone s t u d C, factor m Z x * basis s t p e x := by
  have hi (q : Fin n → ℕ) : IntegrableOn (basis s t q e) (zone s t u d C) :=
    (basis_cont _ _ _ _).continuousOn.integrableOn_compact (compact_zone _ _ _ _ _)
  have he (i : Fin n) : n + (∑ j : Fin n, (p + Pi.single i 1 : Fin n → ℕ) j) + e ≤ 90 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
    rw [Finset.sum_ite_eq' _ i (fun _ => (1:ℕ)),ite_eq_left (Finset.mem_univ _)]
    omega
  simp_rw [lin_point]
  rw [linZ,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_sum,Int.cast_sum,
    triZ_eval hn _ _ _ _ _ _ _ (by omega),
    integral_sub,
    integral_const_mul,integral_finsetSum m,mul_sub,
    Finset.mul_sum]
  · simp_rw [fun i => triZ_eval hn s t u d C _ e (he i)]
    ring
  all_goals first
    | exact (hi p).const_mul _
    | exact integrable_finsetSum m (fun i _ => hi (p+Pi.single i 1))
    | exact fun i _ => hi (p+Pi.single i 1)

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

lemma width_nonneg {x : V n} (hx : x ∈ base n) : 0 ≤ width x :=
  le_min (sub_nonneg.mpr ((base_le hx).2.1.trans (base_le hx).2.2.le))
    (le_max_of_le_left (by norm_num [gap]))
lemma width_le (x : V n) : width x ≤ top - total x := min_le_left _ _
lemma base_T (n : ℕ) : base n ∩ T n = B n ∩ T n := by
  ext x
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun i => (h.2.1 i).1,h.1⟩,h.2⟩⟩

lemma spread_tail (P : V (n+1) → ℝ) {x : V n} (hx : x ∈ base n) {y : ℝ}
    (hy : y ∈ Ioc (width x) (top-total x)) :
    spread P (y,x) = P (append x y)^2 / (((large x).card:ℝ)+1) := by
  have hb : maxCap x < y := (min_lt_iff.mp hy.1).resolve_left (not_lt.mpr hy.2)
  have hg : gap < y := lt_of_le_of_lt (le_max_left _ _) hb
  have ha : append x y ∈ ambient (n+1) := by
    refine ⟨?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [append_last]; exact (width_nonneg hx).trans hy.1.le
      | cast i => rw [append_castSucc]; exact hx.1 i
    · change total (append x y) ≤ top
      rw [total_append]
      linarith [hy.2]
  have hn : append x y ∉ T (n+1) := fun h =>
    not_le.mpr hb ((append_mem_iff x y).mp h).2.2.2
  change (ambient (n+1)).indicator (badShare P) (append x y) = _
  rw [indicator_of_mem ha,badShare,ite_eq_left ⟨hn,by rwa [append_last]⟩,
    card_append,ite_eq_left hg,Nat.cast_add,Nat.cast_one]

lemma tail_le (P : V (n+1) → ℝ) {x : V n} (hx : x ∈ base n)
    (hi : Integrable (fun y => spread P (y,x)) volume) :
    (∫ y in width x..top-total x, P (append x y)^2 / (((large x).card:ℝ)+1))
      ≤ ∫ y, spread P (y,x) := by
  rw [intervalIntegral.integral_of_le (width_le x)]
  calc
    _ = ∫ y in Ioc (width x) (top-total x), spread P (y,x) :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hy => (spread_tail P hx hy).symm)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => spread_nonneg P _)

lemma energy_point {P : V (n+1) → ℝ} (hp : Continuous P) {x : V n} (hx : x ∈ base n)
    (hi : Integrable (fun y => spread P (y,x)) volume) :
    freeQ P x ^ 2 ≤ (T n).indicator (fun x => Q P x ^ 2) x +
      loss x * freeQ P x ^ 2 + ∫ y, spread P (y,x) := by
  by_cases hv : valid x
  · rw [indicator_of_mem (valid_in hx hv),loss,ite_eq_left hv,Q,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (width_nonneg hx)]
    have hc : Continuous (fun y => P (append x y)) :=
      hp.comp (continuous_append continuous_const continuous_id)
    exact (square_loss hc (width_le x)
      (by positivity : (0:ℝ) < ((large x).card:ℝ)+1)).trans
      (add_le_add le_rfl (tail_le P hx hi))
  · rw [loss,ite_eq_right hv,one_mul]
    have hq : 0 ≤ (T n).indicator (fun x => Q P x ^ 2) x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hr : 0 ≤ ∫ y, spread P (y,x) := integral_nonneg fun _ => spread_nonneg P _
    linarith

lemma loss_int {P : V (n+1) → ℝ} (hp : Continuous P) :
    IntegrableOn (fun x => loss x * freeQ P x ^ 2) (base n) volume := by
  apply weighted_int hp loss_meas
  intro x hx
  rw [loss_local]
  exact localLoss_range _ hx

theorem free_ineq {P : V (n+1) → ℝ} (hp : Continuous P) :
    Jfree P ≤ M P + Loss P + ∫ z in ambient (n+1), badShare P z := by
  obtain ⟨hg,he⟩ := spread_fubini hp
  let q := (T n).indicator (fun x => Q P x ^ 2)
  let l := fun x => loss x * freeQ P x ^ 2
  let g := fun x => ∫ y, spread P (y,x)
  have hq : IntegrableOn q (base n) volume := by
    apply (integrable_indicator_iff T_meas).mpr
    unfold IntegrableOn
    rw [Measure.restrict_restrict T_meas,inter_comm,base_T]
    exact SubP.Q_sq_integrable hp
  have hl : IntegrableOn l (base n) volume := loss_int hp
  have hgi : Integrable g volume := hg.integral_prod_right
  have hj : IntegrableOn (fun x => freeQ P x ^ 2) (base n) volume :=
    ((freeQ_cont hp).pow 2).continuousOn.integrableOn_compact (base_compact _)
  have hM : M P = ∫ x in base n, q x := by
    unfold M q
    rw [setIntegral_indicator T_meas,base_T]
  have hbound : (∫ x in base n, g x) ≤ ∫ z in ambient (n+1), badShare P z := by
    rw [he]
    exact setIntegral_le_integral hgi (Filter.Eventually.of_forall
      (fun x => integral_nonneg (fun _ => spread_nonneg P _)))
  calc
    Jfree P ≤ ∫ x in base n, (q x + l x) + g x := by
      apply integral_mono_ae hj ((hq.add hl).add hgi.integrableOn)
      filter_upwards [ae_restrict_mem (μ:=volume) (base_compact n).measurableSet,
        ae_restrict_of_ae hg.prod_left_ae] with x hx hi
      exact energy_point hp hx hi
    _ = M P + Loss P + ∫ x in base n, g x := by
      rw [integral_add (f:=fun x => q x + l x) (hq.add hl) hgi.integrableOn,
        integral_add hq hl, hM]
      rfl
    _ ≤ _ := add_le_add le_rfl hbound

theorem lower_energy {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    ((n:ℝ)+1) * (Jfree P-Loss P) - Ifree P ≤ ((n:ℝ)+1)*M P - I P := by
  have h := mul_le_mul_of_nonneg_left (free_ineq hp) (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
  linarith only [h,last_average hp hs]



end Bgp212
end
end

section
noncomputable section
namespace Bgp212.C3
open MeasureTheory Set Bgp212Simplex
open MonoSym (words mem_words)
variable {n : ℕ}

def weightedTerm (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ) (a : BiTerm) : ℤ :=
  a.coeff * ∑ p ∈ words n a.shape, linZ s t u d C m Z p a.p

def weighted (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ) (P : List BiTerm) : ℤ :=
  (P.map (weightedTerm s t u d C m Z)).sum

lemma term_eval (hn : 0 < n) (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ)
    (a : BiTerm) (ha : n + a.degree + 1 ≤ 90) :
    (weightedTerm s t u d C m Z a : ℝ) = f90 *
      ∫ x in zone s t u d C, factor m Z x * a.eval (x+shiftU s t) (vSlack s t x) 1 := by
  have he (x : V n) : factor m Z x * a.eval (x+shiftU s t) (vSlack s t x) 1 =
      (a.coeff:ℝ) * (symm a.shape (x+shiftU s t) * (factor m Z x * vSlack s t x ^ a.p)) := by
    simp only [BiTerm.eval,one_pow]
    ring
  simp_rw [he]
  have hv : Continuous (vSlack s t) := continuous_const.sub total_cont
  rw [weightedTerm,Int.cast_mul,Int.cast_sum,integral_const_mul,
    symm_integral (compact_zone _ _ _ _ _) a.shape _ (fun x => factor m Z x * vSlack s t x ^ a.p)
      ((factor_cont _ _).mul (hv.pow _)),mul_left_comm f90]
  apply congrArg ((a.coeff:ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := deg_word (mem_words.mp hp)
  unfold BiTerm.degree at ha
  rw [linZ_eval hn _ _ _ _ _ _ _ _ _ (by omega)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

lemma tri_cont (s t : FinMask212 n) (P : List BiTerm) : Continuous (triEval s t P) :=
  run_cont _ _ (show Continuous (vSlack s t) from continuous_const.sub total_cont) continuous_const

lemma weighted_eval (hn : 0 < n) (s t u : FinMask212 n) (d C : ℤ) (m : FinMask212 n) (Z : ℤ)
    (P : List BiTerm) (hp : ∀ a ∈ P, n + a.degree + 1 ≤ 90) :
    (weighted s t u d C m Z P : ℝ) = f90 *
      ∫ x in zone s t u d C, factor m Z x * triEval s t P x := by
  have hv : Continuous (vSlack s t) := continuous_const.sub total_cont
  induction P with
  | nil => simp [weighted,triEval,run]
  | cons a P ih =>
    have he (x : V n) : triEval s t (a::P) x =
        a.eval (x+shiftU s t) (vSlack s t x) 1 + triEval s t P x := rfl
    have hc := compact_zone s t u d C
    have hf := factor_cont m Z
    have hw : Continuous (fun x => a.eval (x+shiftU s t) (vSlack s t x) 1) :=
      a.eval_cont _ hv continuous_const
    simp_rw [he,mul_add]
    change ((weightedTerm s t u d C m Z a + weighted s t u d C m Z P : ℤ) : ℝ) = _
    rw [Int.cast_add,term_eval hn _ _ _ _ _ _ _ _ (hp a (by simp)),
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)),
      integral_add, mul_add]
    · exact (hf.mul hw).continuousOn.integrableOn_compact hc
    · exact (hf.mul (tri_cont s t P)).continuousOn.integrableOn_compact hc

def sq : List BiTerm := deltaV corpus.flatten

lemma sq_degree (a : BiTerm) (h : a ∈ sq) : 44 + a.degree + 1 ≤ 90 := by
  have hh := degree_V corpus_all a h
  omega

def pol (s t : FinMask212 44) := triEval s t sq

theorem term_weighted (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) :
    (weighted s t u d C m Z sq : ℝ) = f90 *
      ∫ x in zone s t u d C, factor m Z x * pol s t x :=
  weighted_eval (by decide) s t u d C m Z sq sq_degree

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212
open Set MeasureTheory
variable {n : ℕ}

def hit (P : V (n+1) → ℝ) (s t : FinMask212 n) : V n → ℝ :=
  (lossDomain s t).indicator (fun x => localLoss s x * freeQ P x ^ 2)
def level (P : V (n+1) → ℝ) (s : FinMask212 n) (b : ℕ) (x : V n) :=
  ∑ t ∈ sᶜ.powersetCard b, hit P s t x
def partialLoss (P : V (n+1) → ℝ) (s : FinMask212 n) (x : V n) :=
  if s.card = 1 then level P s 0 x - level P s 1 x + level P s 2 x else level P s 0 x
def cost (P : V (n+1) → ℝ) (x : V n) :=
  ∑ a ∈ Finset.range 9, ∑ s ∈ (Finset.univ : FinMask212 n).powersetCard a, partialLoss P s x

lemma bonf_nonneg (m : ℕ) : (0:ℝ) ≤ 1 - m + (m.choose 2 : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ k 1,Nat.choose_one_right,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (k.choose 2)]
lemma hit_meas (s t : FinMask212 n) : MeasurableSet (lossDomain s t) :=
  (base_compact n).measurableSet.inter ((large_subset_meas s).inter (large_subset_meas t))
lemma hit_int {P : V (n+1) → ℝ} (hp : Continuous P) (s t : FinMask212 n) :
    Integrable (hit P s t) volume :=
  (integrable_indicator_iff (hit_meas s t)).mpr
    ((weighted_int hp (localLoss_meas s) (fun _ hx => localLoss_range _ hx)).mono_set
      (fun _ hx => hx.1))
lemma level_int {P : V (n+1) → ℝ} (hp : Continuous P) (s : FinMask212 n) (b : ℕ) :
    Integrable (level P s b) volume := integrable_finsetSum _ (fun _ _ => hit_int hp _ _)
lemma partial_int {P : V (n+1) → ℝ} (hp : Continuous P) (s : FinMask212 n) :
    Integrable (partialLoss P s) volume := by
  by_cases h : s.card = 1
  · have he : partialLoss P s = level P s 0 - level P s 1 + level P s 2 := by
      ext x; simp [partialLoss,h]
    rw [he]
    exact ((level_int hp _ _).sub (level_int hp _ _)).add (level_int hp _ _)
  · have he : partialLoss P s = level P s 0 := by ext x; simp [partialLoss,h]
    rw [he]
    exact level_int hp _ _
lemma cost_int {P : V (n+1) → ℝ} (hp : Continuous P) :
    Integrable (cost P) volume :=
  integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => partial_int hp _))
lemma level_count (P : V (n+1) → ℝ) (s : FinMask212 n) (b : ℕ) {x : V n} (hx : x ∈ base n)
    (hs : s ⊆ large x) :
    level P s b x =
      ((large x \ s).card.choose b : ℝ) * (localLoss s x * freeQ P x ^ 2) := by
  classical
  have hf : (sᶜ.powersetCard b).filter (fun t => t ⊆ large x) =
      (large x \ s).powersetCard b := by
    ext t
    rw [Finset.mem_filter, Finset.mem_powersetCard,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h₁,hb⟩,h₂⟩
      exact ⟨fun _ hi => Finset.mem_sdiff.mpr ⟨h₂ hi, Finset.mem_compl.mp (h₁ hi)⟩,hb⟩
    · rintro ⟨h,hb⟩
      exact ⟨⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (h hi)).2,hb⟩,
        fun i hi => (Finset.mem_sdiff.mp (h hi)).1⟩
  have hh (t : FinMask212 n) : hit P s t x =
      if t ⊆ large x then localLoss s x * freeQ P x ^ 2 else 0 := by
    by_cases h : t ⊆ large x
    · rw [hit,indicator_of_mem (show x ∈ lossDomain s t from ⟨hx,hs,h⟩),ite_eq_left h]
    · rw [hit,indicator_of_notMem (show x ∉ lossDomain s t from fun ht => h ht.2.2),ite_eq_right h]
  unfold level
  simp_rw [hh]
  rw [← Finset.sum_filter,hf,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]

lemma partial_nonneg (P : V (n+1) → ℝ) (s : FinMask212 n) (x : V n) : 0 ≤ partialLoss P s x := by
  by_cases h : x ∈ base n ∧ s ⊆ large x
  · obtain ⟨hx,hs⟩ := h
    have h0 := mul_nonneg (localLoss_range s hx).1 (sq_nonneg (freeQ P x))
    rw [partialLoss,level_count P s _ hx hs,level_count P s _ hx hs,
      level_count P s _ hx hs,Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one]
    split
    · rw [←sub_mul,←add_mul]
      exact mul_nonneg (bonf_nonneg _) h0
    · rwa [one_mul]
  · have hz (b : ℕ) : level P s b x = 0 := by
      apply Finset.sum_eq_zero
      exact fun t _ => indicator_of_notMem
        (show x ∉ lossDomain s t from fun ht => h ⟨ht.1,ht.2.1⟩) _
    simp [partialLoss,hz]

lemma partial_full (P : V (n+1) → ℝ) {x : V n} (hx : x ∈ base n) :
    partialLoss P (large x) x = loss x * freeQ P x ^ 2 := by
  rw [loss_local]
  simp [partialLoss,level_count P (large x) _ hx (Finset.Subset.refl _)]
lemma cost_lower (P : V (n+1) → ℝ) (x : V n) :
    (base n).indicator (fun z => loss z * freeQ P z ^ 2) x ≤ cost P x := by
  have h (a : ℕ) (s : FinMask212 n) (ha : a < 9) (hs : s.card = a) : partialLoss P s x ≤ cost P x :=
    (Finset.single_le_sum (s:=(Finset.univ : FinMask212 n).powersetCard a)
      (f:=fun s => partialLoss P s x) (fun _ _ => partial_nonneg P _ _)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩)).trans
      (Finset.single_le_sum (s:=Finset.range 9)
        (f:=fun a => ∑ s ∈ (Finset.univ : FinMask212 n).powersetCard a, partialLoss P s x)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => partial_nonneg P _ _))
        (Finset.mem_range.mpr ha))
  by_cases hx : x ∈ base n
  · rw [indicator_of_mem hx]
    by_cases hv : (large x).card < 8
    · rw [← partial_full P hx]
      exact h _ _ (by omega) rfl
    · obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (le_of_not_gt hv)
      have hw : loss x = 1 := by unfold loss; exact ite_eq_right (fun h => hv h.1)
      have hl : localLoss s x = 1 := by simp [localLoss,he]
      have hh := h 8 s (by decide) he
      rw [partialLoss,ite_eq_right (show s.card ≠ 1 by omega),level_count P s 0 hx hs,
        Nat.choose_zero_right,Nat.cast_one,one_mul,hl] at hh
      rwa [hw]
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => partial_nonneg P _ _))

theorem loss_le_cost {P : V (n+1) → ℝ} (hp : Continuous P) :
    Loss P ≤ ∫ x, cost P x := by
  rw [Loss,← integral_indicator (base_compact _).measurableSet]
  exact integral_mono ((loss_int hp).integrable_indicator (base_compact _).measurableSet)
    (cost_int hp) (cost_lower P)

end Bgp212
end
end

section
noncomputable section
namespace Bgp212.C3
open MeasureTheory Set Bgp212Simplex
variable {n : ℕ}

lemma loss_domain (s t : FinMask212 n) :
    lossDomain s t = strata (B n) ∅ (s ∪ t) := by
  ext x
  constructor
  · rintro ⟨⟨hp,ht⟩,hs,hy⟩
    change total x ≤ marginal at ht
    refine ⟨⟨ht,(box_iff x).2 (fun i => ⟨hp i,?_⟩),
      ⟨Finset.sum_nonneg fun i _ => hp i,ht.trans_lt (by norm_num [top,marginal])⟩,
      Finset.empty_subset _,by simp [mass,cap]⟩,Finset.union_subset hs hy⟩
    exact (Finset.single_le_sum (f:=x) (fun j _ => hp j) (Finset.mem_univ i)).trans
      (ht.trans (by norm_num [marginal]))
  · rintro ⟨⟨ht,hb,_⟩,hu⟩
    exact ⟨⟨fun i => ((box_iff _).1 hb i).1,ht⟩,
      Finset.subset_union_left.trans hu,Finset.subset_union_right.trans hu⟩

lemma loss_change (s t : FinMask212 n) (hst : Disjoint s t) (f : V n → ℝ) :
    (∫ x in lossDomain s t, f x) = (5000^n : ℝ)⁻¹ *
      ∫ x in simplex n (roomU s t - 80), f ((5000:ℝ)⁻¹ • (x + shiftU s t)) := by
  have h := scaled_change ∅ (s∪t) 0 (room ∅ (s∪t) marginal)
    (fun x => f ((5000:ℝ)⁻¹ • x))
  have he : shiftU ∅ (s∪t) = shiftU s t := by ext i; simp [shiftU]
  have hr : roomU ∅ (s∪t) = roomU s t := by
    simp [roomU,Finset.card_union_of_disjoint hst]
  rw [mul_zero,scale_roomM,hr,he,zero_cell n (roomU s t - 80)] at h
  simp only [inv_smul_smul₀ (show (5000:ℝ) ≠ 0 by norm_num)] at h
  rw [loss_domain,shift_integral (W:=marginal) (Or.inr ⟨rfl,rfl⟩) ∅ (s∪t) (by simp),
    show ceiling (∅ : FinMask212 n) = 0 by simp [ceiling,cap]]
  exact h

lemma scaled_free (P : V (n+1) → ℝ) (X : V n) :
    (5000:ℝ)*freeQ P ((5000:ℝ)⁻¹ • X) =
      ∫ y in (0:ℝ)..(1325-total X), rescale P (append X y) := by
  let u := (5000:ℝ)⁻¹ • X
  have he : (5000:ℝ) • u = X := smul_inv_smul₀ (by norm_num) _
  have hx (y : ℝ) : rescale P (append X (5000*y)) = P (append u y) := by
    rw [← he,scale_append,rescale_eval]
  have ht : (5000:ℝ) * (top-total u) = 1325-total X := by
    rw [mul_sub, ← scale_total,he]
    norm_num [top]
  have hi := intervalIntegral.integral_comp_mul_left (a:=0) (b:=top-total u)
    (fun y => rescale P (append X y)) (by norm_num : (5000:ℝ) ≠ 0)
  simp only [hx,ht,mul_zero,smul_eq_mul] at hi
  change 5000 * (∫ y in (0:ℝ)..(top - total u), P (append u y)) = _
  rw [hi,mul_inv_cancel_left₀ (by norm_num : (5000:ℝ) ≠ 0)]

lemma pol_eval (s t : FinMask212 44) (hst : Disjoint s t) (x : V 44) :
    pol s t x = ((D:ℝ)*5000)^2 *
      freeQ witnessP ((5000:ℝ)⁻¹ • (x + shiftU s t))^2 := by
  have he : (rescale witnessP : V (44+1) → ℝ) = polyU corpus.flatten :=
    rescale_witness.trans (funext (polyU_flatten corpus)).symm
  have hf := scaled_free witnessP (x + shiftU s t)
  rw [he] at hf
  rw [pol,triEval,sq,deltaV,run_square,compilePoly_correct .full _ corpus_all (x + shiftU s t) (vSlack s t x) 1
    (slack_value hst x)]
  simp only [stop,slack_value hst x]
  rw [← hf]
  ring

def price (s t : FinMask212 n) (x : V n) : ℝ :=
  if s.card < 8 ∧ mass s x ≤ H s.card then
    ((s.card:ℝ)+1) * (vSlack s t x - min (vSlack s t x) (max 82 (wSlack s x)))
  else 5000

lemma scaled_loss (s t : FinMask212 n) (hst : Disjoint s t) (x : V n) :
    5000 * localLoss s ((5000:ℝ)⁻¹ • (x + shiftU s t)) = price s t x := by
  let y := (5000:ℝ)⁻¹ • (x + shiftU s t)
  have he : (5000:ℝ) • y = x + shiftU s t := smul_inv_smul₀ (by norm_num) _
  have hA := scale_mass s y 5000
  rw [he,mass_shiftU] at hA
  have hc : mass s y ≤ cap s.card ↔ mass s x ≤ H s.card := by
    unfold H L
    constructor <;> intro <;> linarith
  have hV : (5000:ℝ) * (top-total y) = vSlack s t x := by
    rw [mul_sub,← scale_total,he,slack_value hst]
    norm_num [top]
  have hW := scale_width s y
  rw [he,width_shiftU hst] at hW
  change 5000 * localLoss s y = _
  simp only [localLoss,price,hc]
  split
  · rw [mul_left_comm, mul_sub, hV, ← hW]
  · norm_num

lemma physical_scale (s t : FinMask212 44) (hst : Disjoint s t) :
    lossCell witnessP s t * ((D:ℝ)^2 * 5000^47) =
      ∫ x in simplex 44 (roomU s t - 80), price s t x * pol s t x := by
  rw [lossCell,loss_change s t hst,mul_assoc,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pol_eval _ _ hst,← scaled_loss _ _ hst]
  ring

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

def pick (P : V (n+1) → ℝ) (a b : ℕ) := lossCell P (head n a) (tail n a b)
def tariff (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ a ∈ Finset.range 9, (n.choose a : ℝ) *
    (if a = 1 then f a 0 - ((n-a).choose 1 : ℝ)*f a 1 +
      ((n-a).choose 2 : ℝ)*f a 2 else f a 0)
lemma freeQ_perm {P : V (n+1) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (x : V n) :
    freeQ P (x ∘ σ) = freeQ P x := by
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  simp only [freeQ,ht,append_comp,hs]
lemma base_perm (σ : Equiv.Perm (Fin n)) (x : V n) : x ∘ σ ∈ base n ↔ x ∈ base n := by
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  change (∀ i, 0 ≤ (x ∘ σ) i) ∧ total (x ∘ σ) ≤ marginal ↔
    (∀ i, 0 ≤ x i) ∧ total x ≤ marginal
  rw [ht]
  exact and_congr (σ.forall_congr_right (q:=fun i => 0 ≤ x i)) Iff.rfl
lemma hit_perm {P : V (n+1) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) (x : V n) :
    hit P s t (x ∘ σ) = hit P (s.map σ.toEmbedding) (t.map σ.toEmbedding) x := by
  classical
  have ht : total (x ∘ σ) = total x := Equiv.sum_comp σ x
  simp only [hit,indicator_apply,lossDomain,mem_ofPred_eq,base_perm,large_comp,freeQ_perm hs,
    localLoss,wS,mass_comp,ht,Finset.card_map]
lemma lossCell_comp {P : V (n+1) → ℝ}
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) :
    lossCell P s t = lossCell P (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he : ∀ x : V n, e x = x ∘ σ := by
    intro x
    ext i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    change e x (σ.symm j) = x (σ (σ.symm j))
    rw [σ.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => ℝ) σ.symm x j
  have hp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ σ.symm
  have h := hp.integral_comp' (hit P s t)
  simp only [he, hit_perm hs] at h
  simp only [hit, integral_indicator (hit_meas _ _)] at h
  exact h.symm
lemma level_eval {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (s : FinMask212 n) (b : ℕ) :
    (∫ x, level P s b x) = ((n-s.card).choose b : ℝ)*pick P s.card b := by
  unfold level
  rw [integral_finsetSum _ (fun t _ => hit_int hp s t)]
  have he : ∀ t ∈ sᶜ.powersetCard b, (∫ x, hit P s t x) = pick P s.card b := by
    intro t ht
    obtain ⟨ht,hb⟩ := Finset.mem_powersetCard.mp ht
    have hd : Disjoint s t := Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp (ht hj)) hi)
    have hl : s.card+b ≤ n := by
      rw [← hb,← Finset.card_union_of_disjoint hd]
      simpa using Finset.card_le_univ (s ∪ t)
    obtain ⟨σ,h₁,h₂⟩ := same_card_relabel hd (head_disj n s.card b)
      (head_card (by omega)).symm (hb.trans (tail_card hl).symm)
    rw [hit,integral_indicator (hit_meas s t)]
    exact (lossCell_comp hs σ s t).trans (by rw [h₁,h₂]; rfl)
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_compl,Fintype.card_fin,nsmul_eq_mul]

lemma partial_eval {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x)
    (s : FinMask212 n) :
    (∫ x, partialLoss P s x) =
      if s.card = 1 then pick P s.card 0 - ((n-s.card).choose 1 : ℝ)*pick P s.card 1 +
        ((n-s.card).choose 2 : ℝ)*pick P s.card 2 else pick P s.card 0 := by
  unfold partialLoss
  by_cases h : s.card = 1
  · simp only [h,ite_true]
    rw [integral_add (f:=fun x => level P s 0 x - level P s 1 x)
        ((level_int hp s 0).sub (level_int hp s 1)) (level_int hp s 2),
      integral_sub (level_int hp s 0) (level_int hp s 1)]
    simp only [level_eval hp hs,h,Nat.choose_zero_right,Nat.cast_one,one_mul]
  · simp only [h,ite_false,level_eval hp hs,Nat.choose_zero_right,Nat.cast_one,one_mul]

theorem cost_eval {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    (∫ x, cost P x) = tariff n (pick P) := by
  unfold cost tariff
  rw [integral_finsetSum _ (fun a _ =>
    integrable_finsetSum ((Finset.univ : FinMask212 n).powersetCard a) (fun s _ => partial_int hp s))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun s _ => partial_int hp s)]
  have h : ∀ s ∈ (Finset.univ : FinMask212 n).powersetCard a, (∫ x, partialLoss P s x) =
      if a = 1 then pick P a 0 - ((n-a).choose 1 : ℝ)*pick P a 1 +
        ((n-a).choose 2 : ℝ)*pick P a 2 else pick P a 0 := by
    intro s h
    simp only [partial_eval hp hs,(Finset.mem_powersetCard.mp h).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem lower_tariff {P : V (n+1) → ℝ} (hp : Continuous P)
    (hs : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ x, P (x ∘ σ) = P x) :
    ((n:ℝ)+1)*(Jfree P-tariff n (pick P))-Ifree P ≤ ((n:ℝ)+1)*M P-I P := by
  have h := loss_le_cost hp
  rw [cost_eval hp hs] at h
  apply le_trans _ (lower_energy hp hs)
  gcongr

end Bgp212
end
end

section
noncomputable section
namespace Bgp212.C3
open Set MeasureTheory Bgp212Simplex
open Moments (HZ HZ_cast roomZ roomZ_cast)

def domain (s t : FinMask212 44) := simplex 44 (roomU s t - 80)

/-- An affine factor restricted to one triangle. -/
def part (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) : V 44 → ℝ :=
  (zone s t u d C).indicator (fun x => factor m Z x * pol s t x)

lemma zone_subset (s t u : FinMask212 44) (d C : ℤ) (hd : 80 ≤ d) :
    zone s t u d C ⊆ domain s t := by
  intro x hx
  have h : (80:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨hx.1.1, hx.1.2.trans (sub_le_sub_left h _)⟩

lemma part_int (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) :
    IntegrableOn (part s t u d C m Z) (domain s t) := by
  have hp : Continuous (pol s t) := tri_cont s t sq
  have hc := compact_zone s t u d C
  have hi : IntegrableOn (fun x => factor m Z x * pol s t x) (zone s t u d C) :=
    ((factor_cont _ _).mul hp).continuousOn.integrableOn_compact hc
  exact (hi.integrable_indicator hc.measurableSet).integrableOn

lemma part_integral (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) (hd : 80 ≤ d) :
    (weighted s t u d C m Z sq : ℝ) =
      f90 * ∫ x in domain s t, part s t u d C m Z x := by
  rw [term_weighted,part,setIntegral_indicator (compact_zone _ _ _ _ _).measurableSet,
    inter_eq_self_of_subset_right (zone_subset _ _ _ _ _ hd)]

lemma part_eval (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ)
    {x : V 44} (hx : x ∈ domain s t) :
    part s t u d C m Z x =
      (if (d:ℝ) ≤ vSlack s t x ∧ mass u x ≤ (C:ℝ) then (Z:ℝ) - mass m x else 0) *
      pol s t x := by
  have hm : x ∈ zone s t u d C ↔ (d:ℝ) ≤ vSlack s t x ∧ mass u x ≤ (C:ℝ) := by
    change ((∀ i, 0 ≤ x i) ∧ total x ≤ roomU s t - d) ∧ _ ↔ _
    unfold vSlack
    constructor
    · rintro ⟨⟨_,h⟩,hu⟩
      exact ⟨by linarith,hu⟩
    · rintro ⟨h,hu⟩
      exact ⟨⟨hx.1,by linarith⟩,hu⟩
  unfold part
  by_cases h : x ∈ zone s t u d C
  · rw [indicator_of_mem h,ite_eq_left (hm.mp h)]
    rfl
  · rw [indicator_of_notMem h,ite_eq_right (mt hm.mpr h),zero_mul]

/-- Remainder of a clipped interval, written as affine pieces. -/
lemma length_identity (v w : ℝ) (ca : Prop) [Decidable ca] (hw : 82 ≤ w → ca) :
    (if ca then v - min v (max 82 w) else 0) =
      (if 82 ≤ v ∧ ca then v-82 else 0) -
      (if 82 ≤ v ∧ 82 ≤ w then w-82 else 0) +
      (if 82 ≤ v ∧ w ≤ v then v-w else 0) -
      (if 82 ≤ v then v-w else 0) := by
  by_cases hv : 82 ≤ v
  · by_cases h : 82 ≤ w
    · simp only [hv,h,hw h,and_self,true_and,ite_true,max_eq_right h]
      by_cases hwv : w ≤ v
      · rw [ite_eq_left hwv,min_eq_right hwv]
        ring
      · rw [ite_eq_right hwv,min_eq_left (le_of_not_ge hwv)]
        ring
    · have h' := le_of_not_ge h
      simp only [hv,h,true_and,ite_true,ite_false,h'.trans hv,max_eq_left h',min_eq_right hv]
      ring
  · have h := (le_of_not_ge hv).trans (le_max_left (82:ℝ) w)
    simp [hv,min_eq_left h]

def boundB (s t : FinMask212 44) := roomZ s t - 82 - HZ (s.card+1)

def pieces (s t : FinMask212 44) (x : V 44) : ℝ :=
  part s t s 82 (HZ s.card) Finset.univ (roomZ s t - 82) x -
  part s t s 82 (HZ (s.card+1)) s (HZ (s.card+1)) x +
  part s t sᶜ 82 (boundB s t) sᶜ (boundB s t) x -
  part s t ∅ 82 0 sᶜ (boundB s t) x

lemma pieces_point (s t : FinMask212 44) {x : V 44} (hx : x ∈ domain s t) :
    pieces s t x =
      (if mass s x ≤ H s.card then
        vSlack s t x - min (vSlack s t x) (max 82 (wSlack s x))
        else 0) * pol s t x := by
  have hf : mass Finset.univ x = total x := rfl
  have he : mass (∅ : FinMask212 44) x = 0 := by simp [mass]
  have hb : mass s x + mass sᶜ x = total x := Finset.sum_add_sum_compl s x
  have h1 : mass s x ≤ H (s.card+1) ↔ 82 ≤ wSlack s x := by
    unfold wSlack; constructor <;> intro <;> linarith
  have h2 : mass sᶜ x ≤ (boundB s t : ℝ) ↔ wSlack s x ≤ vSlack s t x := by
    unfold wSlack vSlack boundB
    rw [Int.cast_sub,Int.cast_sub,roomZ_cast,Int.cast_ofNat,HZ_cast]
    constructor <;> intro <;> linarith
  have hz : (boundB s t:ℝ) - mass sᶜ x = vSlack s t x - wSlack s x := by
    unfold wSlack vSlack boundB
    rw [Int.cast_sub,Int.cast_sub,roomZ_cast,Int.cast_ofNat,HZ_cast]
    linarith
  have hv : roomU s t - 82 - total x = vSlack s t x - 82 := by unfold vSlack; ring
  have hw : H (s.card+1) - mass s x = wSlack s x - 82 := by unfold wSlack; ring
  have hco : 82 ≤ wSlack s x → mass s x ≤ H s.card := fun h => H_step (h1.mpr h)
  simp only [pieces,fun u d C m Z => part_eval s t u d C m Z hx, Int.cast_ofNat,Int.cast_zero,
    Int.cast_sub,roomZ_cast,HZ_cast,hf,he,h1,h2,hz,hv,hw,le_refl,and_true]
  rw [length_identity _ _ _ hco,sub_mul,add_mul,sub_mul]

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open Moments (HZ HZ_cast roomZ)
namespace C3

def piecesZ (s t : FinMask212 44) : ℤ :=
  weighted s t s 82 (HZ s.card) Finset.univ (roomZ s t - 82) sq -
  weighted s t s 82 (HZ (s.card+1)) s (HZ (s.card+1)) sq +
  weighted s t sᶜ 82 (boundB s t) sᶜ (boundB s t) sq -
  weighted s t ∅ 82 0 sᶜ (boundB s t) sq

lemma pieces_int (s t : FinMask212 44) : IntegrableOn (pieces s t) (domain s t) :=
  (((part_int _ _ _ _ _ _ _).sub (part_int _ _ _ _ _ _ _)).add
    (part_int _ _ _ _ _ _ _)).sub (part_int _ _ _ _ _ _ _)

lemma pieces_eval (s t : FinMask212 44) :
    (piecesZ s t : ℝ) = f90 * ∫ x in domain s t, pieces s t x := by
  have ha := part_int s t s 82 (HZ s.card) Finset.univ (roomZ s t - 82)
  have hb := part_int s t s 82 (HZ (s.card+1)) s (HZ (s.card+1))
  have hc := part_int s t sᶜ 82 (boundB s t) sᶜ (boundB s t)
  have hd := part_int s t ∅ 82 0 sᶜ (boundB s t)
  simp only [piecesZ,Int.cast_sub,Int.cast_add,fun u C m Z => part_integral s t u 82 C m Z (by decide)]
  unfold pieces
  rw [integral_sub,integral_add,integral_sub ha hb,mul_sub,mul_add,mul_sub]
  all_goals first | exact (ha.sub hb).add hc | exact hd | exact ha.sub hb | exact hc

def mainPart (s t : FinMask212 44) := part s t ∅ 80 0 ∅ 5000
def corePart (s t : FinMask212 44) := part s t s 80 (HZ s.card) ∅ 5000

lemma main_eval (s t : FinMask212 44) {x : V 44} (hx : x ∈ domain s t) :
    mainPart s t x = 5000 * pol s t x := by
  have h : 80 ≤ vSlack s t x := by
    have h' : total x ≤ roomU s t - 80 := hx.2
    unfold vSlack
    linarith
  rw [mainPart,part_eval _ _ _ _ _ _ _ hx]
  simp [h,mass]

lemma price_good (s t : FinMask212 44) (hs : s.card < 8) {x : V 44} (hx : x ∈ domain s t) :
    price s t x * pol s t x =
      mainPart s t x - corePart s t x + ((s.card:ℝ)+1) * pieces s t x := by
  have h : 80 ≤ vSlack s t x := by
    have h' : total x ≤ roomU s t - 80 := hx.2
    unfold vSlack
    linarith
  rw [main_eval _ _ hx,corePart,part_eval _ _ _ _ _ _ _ hx,pieces_point _ _ hx]
  have he : mass (∅ : FinMask212 44) x = 0 := by simp [mass]
  simp only [price,hs,true_and,Int.cast_ofNat,HZ_cast,h,he,sub_zero]
  split <;> ring

end C3

open C3 (mainPart corePart pieces price pol domain weighted piecesZ)

/-- Unweighted integer numerator. The caller applies cardinalities and signs. -/
def lowerCellZ (s t : FinMask212 44) : ℤ :=
  let full := weighted s t ∅ 80 0 ∅ 5000 C3.sq
  if s.card < 8 then
    full - weighted s t s 80 (HZ s.card) ∅ 5000 C3.sq + ((s.card:ℤ)+1) * piecesZ s t
  else full

theorem lowerCellZ_integral (s t : FinMask212 44) :
    (lowerCellZ s t : ℝ) =
      f90 * ∫ x in domain s t, price s t x * pol s t x := by
  have he : (weighted s t ∅ 80 0 ∅ 5000 C3.sq : ℝ) =
      f90 * ∫ x in domain s t, mainPart s t x := C3.part_integral _ _ _ _ _ _ _ (by decide)
  have hm := (Bgp212Simplex.compact_simplex 44 (roomU s t - 80)).measurableSet
  unfold lowerCellZ
  dsimp only
  split
  next hs =>
    have he' : (weighted s t s 80 (HZ s.card) ∅ 5000 C3.sq : ℝ) =
        f90 * ∫ x in domain s t, corePart s t x := C3.part_integral _ _ _ _ _ _ _ (by decide)
    have ha : IntegrableOn (mainPart s t) (domain s t) := C3.part_int _ _ _ _ _ _ _
    have hb : IntegrableOn (corePart s t) (domain s t) := C3.part_int _ _ _ _ _ _ _
    have hw := (C3.pieces_int s t).const_mul ((s.card:ℝ)+1)
    have eq : (∫ x in domain s t, price s t x * pol s t x) =
        ∫ x in domain s t, mainPart s t x - corePart s t x +
          ((s.card:ℝ)+1) * pieces s t x :=
      setIntegral_congr_fun hm (fun _ hx => C3.price_good s t hs hx)
    rw [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
      he,he',C3.pieces_eval,eq,integral_add,integral_sub ha hb,integral_const_mul]
    · ring
    · exact ha.sub hb
    · exact hw
  next hs =>
    rw [he]
    congr 1
    refine setIntegral_congr_fun hm (fun x hx => ?_)
    rw [C3.main_eval s t hx]
    simp [price,hs]

theorem lossCell_eval_all (s t : FinMask212 44) (hst : Disjoint s t) :
    lossCell witnessP s t = (lowerCellZ s t : ℝ) / (f90 * (D:ℝ)^2 * 5000^47) := by
  have hd : (D:ℝ) ≠ 0 := by norm_num [D]
  have hf : f90 ≠ 0 := by unfold f90; positivity
  rw [eq_div_iff (by positivity),lowerCellZ_integral]
  change _ = f90 * (∫ x in Bgp212Simplex.simplex 44 (roomU s t - 80), price s t x * pol s t x)
  rw [← C3.physical_scale _ _ hst]
  ring

theorem lossCell_eval (s t : FinMask212 44) (_hs : s.card ≤ 8) (_ht : t.card ≤ 2) (hst : Disjoint s t) :
    lossCell witnessP s t = (lowerCellZ s t : ℝ) / (f90 * (D:ℝ)^2 * 5000^47) :=
  lossCell_eval_all s t hst

end Bgp212
end
end
