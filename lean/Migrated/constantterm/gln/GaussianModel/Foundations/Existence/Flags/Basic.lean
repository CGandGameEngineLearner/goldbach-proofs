-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Existence.Flags.Defs

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y y' z z' v w : Flag α} {a a' b b' c c' s t : ℝ} {A : α}

theorem const_le_iff : const a ≤ y ↔ y a = ⊤ :=
  ⟨fun h => by simpa [const_apply] using h a, fun h => le_def.2 fun t => by rw [const_apply]; split_ifs with l; exacts [h ▸ y.antitone l, bot_le]⟩

theorem le_const_iff : y ≤ const b ↔ ∀ t > b, y t = ⊥ := forall_congr' fun t => by
  show y t ≤ const b t ↔ _; rw [const_apply]; split_ifs with l; exacts [by simp [l.not_gt], by simp [not_le.1 l]]

theorem lawSupportedIn_Icc_iff₃ : y.LawSupportedIn (Icc a b) ↔ const a ≤ y ∧ y ≤ const b := by rw [lawSupportedIn_Icc_iff, const_le_iff, le_const_iff]

@[gcongr] theorem const_mono (h : a ≤ b) : (const a : Flag α) ≤ const b := by simp [const_le_iff, const_apply, h]

theorem step_eq_top (h : 0 ≤ y) (l : t ≤ 0) : y t = ⊤ := const_le_iff.1 ((const_mono l).trans h)

theorem le_of_pos_steps (h : 0 ≤ z) (l : ∀ t > 0, y t ≤ z t) : y ≤ z := fun t => (le_or_gt t 0).elim (fun k => le_top.trans (step_eq_top h k).ge) (l t)

theorem ext_pos (h : 0 ≤ y) (k : 0 ≤ z) (e : ∀ t > 0, y t = z t) : y = z :=
  (le_of_pos_steps k fun t p => (e t p).le).antisymm (le_of_pos_steps h fun t p => (e t p).ge)

@[gcongr] theorem fsmul_mono (c : ℝ) (h : y ≤ z) : c • y ≤ c • z := comp_mono _ h

@[gcongr] theorem shift_mono (h : y ≤ z) (l : a ≤ b) : y.shift a ≤ z.shift b := (comp_mono _ h).trans (comp_le_comp _ _ _ (by simpa))

@[simp] theorem fsmul_const (h : 0 ≤ c) : c • (const a : Flag α) = const (c * a) := by rw [smul_eq _ h, const_comp]

theorem fsmul_nonneg (c : ℝ) (h : 0 ≤ y) : 0 ≤ c • y := by simpa using fsmul_mono c h

theorem lawSupportedIn_const : (const a : Flag α).LawSupportedIn (Icc a a) := lawSupportedIn_Icc_iff₃.2 ⟨le_rfl, le_rfl⟩

theorem lawSupportedIn_Icc_smul (h : y.LawSupportedIn (Icc a b)) (p : 0 ≤ c) : (c • y).LawSupportedIn (Icc (c * a) (c * b)) := by
  simp only [lawSupportedIn_Icc_iff₃, ← fsmul_const p] at *; exact ⟨fsmul_mono _ h.1, fsmul_mono _ h.2⟩

theorem lawSupportedIn_inf (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a b)) : (y ⊓ z).LawSupportedIn (Icc a b) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨le_inf h.1 k.1, inf_le_of_left_le h.2⟩

theorem lawSupportedIn_sup (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a b)) : (y ⊔ z).LawSupportedIn (Icc a b) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨le_sup_of_le_left h.1, sup_le h.2 k.2⟩

theorem lawSupportedIn_Icc_add [CompleteSpace α] (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a' b')) : (y + z).LawSupportedIn (Icc (a + a') (b + b')) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨by simpa using add_le_add h.1 k.1, by simpa using add_le_add h.2 k.2⟩

namespace Bdd
theorem eventually (h : Bdd y) : ∀ᶠ c in atTop, y.LawSupportedIn (Icc (-c) c) :=
  let ⟨a, b, h⟩ := h; (eventually_ge_atTop (max (-a) b)).mono fun _ _ => h.mono (by grind)

theorem common (h : Bdd y) (k : Bdd z) : ∃ c, y.LawSupportedIn (Icc (-c) c) ∧ z.LawSupportedIn (Icc (-c) c) := (h.eventually.and k.eventually).exists
protected theorem const (c : ℝ) : Bdd (const c : Flag α) := ⟨_, _, lawSupportedIn_const⟩
protected theorem zero : Bdd (0 : Flag α) := .const 0
protected theorem ind (A : α) : Bdd (ind A) := ⟨_, Nullstellensatz.IsWeight.ind A⟩
protected theorem map (h : Bdd y) (f : Map α β) : Bdd (y.map f) := let ⟨_, _, h⟩ := h; ⟨_, _, h.map f⟩
protected theorem comp (h : Bdd y) {φ} (k : Score φ) : Bdd (y.comp φ k) := let ⟨_, _, h⟩ := h; ⟨_, _, h.comp k measurableSet_Icc k.mono.mapsTo_Icc⟩
protected theorem smul (h : Bdd y) (c : ℝ) : Bdd (c • y) := h.comp _
protected theorem shift (h : Bdd y) (c : ℝ) : Bdd (y.shift c) := h.comp _
protected theorem inf (h : Bdd y) (k : Bdd z) : Bdd (y ⊓ z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_inf h k⟩
protected theorem sup (h : Bdd y) (k : Bdd z) : Bdd (y ⊔ z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_sup h k⟩
protected theorem add [CompleteSpace α] (h : Bdd y) (k : Bdd z) : Bdd (y + z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_Icc_add h k⟩

theorem integrable (h : Bdd y) {f : ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f y.law := let ⟨_, _, h⟩ := h; h.integrable c

theorem isWeight (h : Bdd y) (p : 0 ≤ y) : IsWeight y := let ⟨_, b, h⟩ := h; ⟨b, lawSupportedIn_Icc_iff₃.2 ⟨p, (lawSupportedIn_Icc_iff₃.1 h).2⟩⟩
end Bdd

theorem weight_bdd (h : IsWeight y) : Bdd y := ⟨0, h⟩
theorem weight_nonneg (h : IsWeight y) : 0 ≤ y := (lawSupportedIn_Icc_iff₃.1 h.choose_spec).1
theorem weight_smul (h : IsWeight y) (c : ℝ) : IsWeight (c • y) := ((weight_bdd h).smul c).isWeight (fsmul_nonneg c (weight_nonneg h))
theorem dist_eq_mean (y z : Flag α) : dist y z = (y ⊔ z).mean - (y ⊓ z).mean := (y.integrates_dist z).unique (integrates_rk_sub ..) fun _ => dist_eq_rk ..

theorem dist_le_of_between (h : v ≤ y) (h' : v ≤ z) (k : y ≤ w) (k' : z ≤ w) : dist y z ≤ w.mean - v.mean := by
  rw [dist_eq_mean]; gcongr; exacts [sup_le k k', le_inf h h']

theorem dist_add_add [CompleteSpace α] (y z y' z' : Flag α) : dist (y + z) (y' + z') ≤ dist y y' + dist z z' :=
  (dist_triangle _ (y' + z) _).trans (add_le_add (dist_add_le ..) (by simpa only [add_comm y'] using dist_add_le z z' y'))

instance instContinuousAddFlag [CompleteSpace α] : ContinuousAdd (Flag α) :=
  ⟨(LipschitzWith.uncurry (f := fun y z : Flag α => y + z) (fun z => .mk_one (dist_add_le · · z)) fun y => .mk_one fun z z' => by
    simpa using dist_add_add y z y z').continuous⟩

theorem pair_sub_mono (h : y ≤ y') (k : z ≤ z') : pair y' z - pair y z ≤ pair y' z' - pair y z' := by
  have := ((y.integrates_pair z').sub (y.integrates_pair z)).le ((y'.integrates_pair z').sub (y'.integrates_pair z)) fun t => by
    linarith [Nullstellensatz.Shadow.meanOn_sub_mono h (le_def.1 k t)]
  linarith

theorem abs_pair_sub (h : z.LawSupportedIn (Icc (-c) c)) (y y' : Flag α) : |pair y z - pair y' z| ≤ c * dist y y' := by
  have (y y' : Flag α) : pair y z - pair y' z ≤ c * dist y y' := by
    have p := pair_sub_mono (inf_le_left (a := y) (b := y')) (lawSupportedIn_Icc_iff₃.1 h).2
    have q := pair_sub_mono (inf_le_right (a := y) (b := y')) (lawSupportedIn_Icc_iff₃.1 h).1
    simp only [pair_const_right, dist_eq_inf] at *; linarith
  exact abs_sub_le_iff.2 ⟨this .., dist_comm y y' ▸ this ..⟩

@[fun_prop] theorem continuous_mean : Continuous (mean : Flag α → ℝ) := (LipschitzWith.mk_one abs_mean_sub_le).continuous

theorem dist_fsmul_fsmul (y : Flag α) (c c' : ℝ) : dist (c • y) (c' • y) = |max c 0 - max c' 0| * ∫ x, |x| ∂y.law := by
  simp only [dist_def, Flag.smul_def, integral_joint_comp_self y _ _ fun p => |p.1 - p.2|, ← sub_mul, abs_mul, integral_const_mul]

instance : ContinuousSMul ℝ (Flag α) := ⟨continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 <| by
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  have (c : ℝ) (y z : Flag α) : dist (c • y) (c • z) = max c 0 * dist y z := by rw [← y.dist_smul z (le_max_right ..)]; simp [Flag.smul_def]
  simp only [this, dist_fsmul_fsmul]; exact Continuous.tendsto' (by fun_prop) _ _ (by simp)⟩

theorem times_smul [CompleteSpace α] (h : IsWeight y) (k : IsWeight z) (p : 0 < c) : times (c • y) z = c • times y z :=
  Nullstellensatz.times_eq (weight_smul h c) k (fun a a0 b b0 => by
    rw [Flag.smul_apply _ p, Flag.smul_apply _ p]; exact Nullstellensatz.inf_le_times h k (by positivity) b0 (le_of_eq (by ring)))
    (by rw [mean_smul _ p.le, pair_smul_left _ _ p.le, Nullstellensatz.mean_times h k])

theorem smul_times_smul [CompleteSpace α] (h : IsWeight y) (k : IsWeight z) (p : 0 < c) (q : 0 < c') : times (c • y) (c' • z) = (c * c') • times y z := by
  rw [times_smul h (weight_smul k _) p, Nullstellensatz.times_comm h (weight_smul k _), times_smul k h q, Nullstellensatz.times_comm k h, Flag.smul_smul _ p.le q.le]

open Real Nullstellensatz.Shadow

theorem flagExp_eq_comp (h : y.LawSupportedIn (Icc a b)) : flagExp y = y.comp _ (score_exp_min_sub b 0) :=
  comp_congr (S := Icc a b ∩ Iic _) (Eventually.and h (Classical.epsilon_spec (p := fun b => y.LawSupportedIn (Iic b)) ⟨b, h.mono Icc_subset_Iic_self⟩))
    fun x m => by rw [min_eq_left m.1.2, min_eq_left m.2]

theorem isWeight_flagExp (y : Flag α) : IsWeight (flagExp y) :=
  ⟨_, y.lawSupportedIn_comp _ measurableSet_Icc fun _ => ⟨exp_nonneg _, exp_monotone (sub_le_sub_right (min_le_right ..) _)⟩⟩

theorem flagExp_nonneg (y : Flag α) : 0 ≤ flagExp y := weight_nonneg (isWeight_flagExp y)

theorem Bdd.flagExp_apply_exp (h : Bdd y) (t : ℝ) : flagExp y (exp t) = y t := by
  obtain ⟨c, h, l⟩ := (h.eventually.and (eventually_ge_atTop t)).exists
  rw [flagExp_eq_comp h]; exact y.comp_apply _ (by simp [l])

theorem Bdd.flagExp_apply (h : Bdd y) (p : 0 < t) : flagExp y t = y (log t) := by rw [← h.flagExp_apply_exp, exp_log p]

theorem Bdd.eq_flagExp (h : Bdd y) (p : 0 ≤ z) (e : ∀ t, z (exp t) = y t) : z = flagExp y := ext_pos p (flagExp_nonneg y) fun t p => by rw [h.flagExp_apply p, ← e, exp_log p]

@[simp] theorem flagExp_const (c : ℝ) : flagExp (const c : Flag α) = const (exp c) := ((Bdd.const c).eq_flagExp (const_mono (exp_nonneg c)) (by simp [const_apply])).symm

end GaussianFoundations.Existence.Flags
