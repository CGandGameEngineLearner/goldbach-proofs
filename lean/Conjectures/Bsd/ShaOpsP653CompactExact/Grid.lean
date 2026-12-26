import Mathlib
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2

/-!
Finite flags for exact supports. Adapted from OpenAI, openai/math,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/Flags/{Levels, LevelsLaw, LevelsApprox, Simple}.lean.
Apache License 2.0. License copy at
https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Reworked for the declared FlagTheory, packed namespace, finite-cut API
and definition of exact support. Additional basic interface lemmas below.
-/

noncomputable section
namespace Conjectures.Bsd
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR ShaOpsExactSupportsV2
open Set Filter Topology MeasureTheory
open ShaAvImpossibleV1.AR.CutTheory
open ShaAvImpossibleV1.AR.LawTheory

namespace ShaAvImpossibleV1
section
variable {X : Type*} [Flags X]

def Simple (x : X) : Prop := (Set.range (cut x)).Finite

theorem antitone_cut (x : X) : Antitone (cut x) := (isFil_cut x).anti

theorem cut_ext {x y : X} (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

theorem cut_assemble {f : ℝ → Obj X} (h : IsFil f) : cut (assemble X f) = f := by
  unfold assemble
  rw [dite_eq_left h]
  exact (exists_cut f h).choose_spec

theorem cut_anchor (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  unfold anchor
  rw [cut_shift, cut_zero]
  simp only [sub_nonpos]

theorem anchor_le_iff {x : X} {a : ℝ} : anchor a ≤ x ↔ cut x a = ⊤ := by
  rw [le_iff_cut]
  constructor
  · exact fun h => top_unique (by simpa [cut_anchor] using h a)
  · intro h t
    rw [cut_anchor]
    split
    · rename_i k
      exact h ▸ antitone_cut x k
    · exact bot_le

theorem le_anchor_iff {x : X} {a : ℝ} : x ≤ anchor a ↔ ∀ t, a < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · exact fun h t k => bot_unique (by simpa [cut_anchor, k.not_ge] using h t)
  · intro h t
    rw [cut_anchor]
    split
    · exact le_top
    · rename_i k
      exact (h t (lt_of_not_ge k)).le

end
/-- Telescoping along a finite chain. -/
lemma sum_steps {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma sum_rises {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (.last _) - f 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_steps f)
namespace Levels

instance : CoeFun Levels (fun g => Fin (g.n+1) → ℝ) := ⟨val⟩

variable (g : Levels)

def lo := g 0
@[simp] lemma val_zero : g 0 = g.lo := rfl
@[simp] lemma val_last : g (.last _) = g.hi := rfl

lemma lo_le (i) : g.lo ≤ g i := g.strictMono.monotone (Fin.zero_le _)

lemma le_hi (i) : g i ≤ g.hi := g.strictMono.monotone (Fin.le_last _)

lemma lo_le_hi : g.lo ≤ g.hi := g.lo_le _

def jump (i : Fin g.n) : ℝ := g i.succ - g i.castSucc

lemma lt_succ (i : Fin g.n) : g i.castSucc < g i.succ :=
  g.strictMono Fin.castSucc_lt_succ

lemma jump_pos (i) : 0 < g.jump i := sub_pos.mpr (g.lt_succ i)

lemma sum_jump : ∑ i, g.jump i = g.hi - g.lo := sum_rises g.val

lemma exists_Ioc {t} (hl : g.lo < t) (hr : t ≤ g.hi) :
    ∃ i : Fin g.n, g i.castSucc < t ∧ t ≤ g i.succ := by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive := fun j => g j < t) hl h (.last _))

lemma exists_Ico {t} (hl : g.lo ≤ t) (hr : t < g.hi) :
    ∃ i : Fin g.n, g i.castSucc ≤ t ∧ t < g i.succ := by
  by_contra! h
  exact hr.not_ge (Fin.induction (motive := fun j => g j ≤ t) hl h (.last _))

lemma cases {P : ℝ → Prop} (t : ℝ)
    (lo : ∀ {t}, t ≤ g.lo → P t)
    (hi : ∀ {t}, g.hi < t → P t)
    (gap : ∀ {t} (i : Fin g.n), g i.castSucc < t → t ≤ g i.succ → P t) : P t := by
  rcases le_or_gt t g.lo with h|h
  · exact lo h
  rcases lt_or_ge g.hi t with k|k
  · exact hi k
  obtain ⟨i,u,v⟩ := g.exists_Ioc h k
  exact gap i u v

lemma succ_le {i : Fin g.n} {j} (h : g i.castSucc < g j) : g i.succ ≤ g j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)

variable {X : Type 1} [Flags X]

/-- Extend a list of cuts, one per gap, to all thresholds. -/
def extend {L : Type*} [CompleteLattice L] (f : Fin g.n → L) (t : ℝ) : L :=
  ⨆ i, ⨆ (_ : t ≤ g i), Fin.cons (α := fun _ => L) ⊤ f i

/-- Make a step flag from an antitone list of cuts. -/
def flag (f : Fin g.n → Obj X) : X := assemble X (g.extend f)

abbrev flagF {L : Type 1} [RankLat L] [FTh L] (f : Fin g.n → L) : F L :=
  g.flag f

/-- List of cuts at the right endpoints. -/
def sample (x : X) (i : Fin g.n) : Obj X := cut x (g i.succ)

/-- Clip scores to the grid interval and round down to grid points. -/
def round (x : X) : X := g.flag (g.sample x)

lemma sample_anti (x : X) : Antitone (g.sample x) :=
  fun _ _ h => antitone_cut x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

section
variable {L : Type*} [CompleteLattice L] (f : Fin g.n → L)

lemma extend_anti : Antitone (g.extend f) :=
  fun _ _ h => iSup_mono fun _ => iSup_le fun k => le_iSup_of_le (h.trans k) le_rfl

lemma extend_eq {s t : ℝ} (h : ∀ i, s ≤ g i ↔ t ≤ g i) :
    g.extend f s = g.extend f t := by simp_rw [extend, h]

lemma extend_lo {t} (ht : t ≤ g.lo) : g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp

lemma extend_hi {t} (ht : g.hi < t) : g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i => iSup_le fun k => (ht.not_ge (k.trans (g.le_hi i))).elim

variable {f}

lemma extend_gap (h : Antitone f) (i : Fin g.n) {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    g.extend f t = f i := by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le
  intro j
  apply iSup_le
  intro k
  have ij : i.succ ≤ j := g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j => simpa using h (Fin.succ_le_succ_iff.mp ij)
end

lemma eventually_left (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g i ↔ t ≤ g i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g i) with h|h
  · exact (eventually_mem_nhdsWithin).mono fun _ k => iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge

end Levels
end ShaAvImpossibleV1
namespace ShaOpsExactSupportsV2.SupportsExact
variable {X : Type 1} [Flags X] [FlagTheory.{1}]
variable {g} {x : X}

lemma mono {g' : Levels} (h : SupportsExact g x) (h' : range g ⊆ range g') :
    SupportsExact g' x := by
  intro s t hst
  apply h
  intro i
  obtain ⟨j, he⟩ := h' (mem_range_self i)
  rw [← he]
  exact hst j

lemma gap (h : SupportsExact g x) (i : Fin g.n)
    {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    cut x t = cut x (g i.succ) :=
  h fun _ => ⟨fun k => g.succ_le (l.trans_le k), r.trans⟩


lemma lo (h : SupportsExact g x) {t} (ht : t ≤ g.lo) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot g.lo).mono fun _ hs =>
        h fun i => iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (tendsto_cut_bot x)

lemma hi (h : SupportsExact g x) {t} (ht : g.hi < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop g.hi).mono fun _ hs =>
        h fun i => iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
          (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (tendsto_cut_top x)

lemma cap (h : SupportsExact g x) : InCap g.lo g.hi x :=
  ⟨anchor_le_iff.mpr (h.lo le_rfl), le_anchor_iff.mpr (fun _ => h.hi)⟩

lemma cases_cut {P : Obj X → Prop} (h : SupportsExact g x)
    (top : P ⊤) (bot : P ⊥) (sample : ∀ i : Fin g.n, P (cut x (g i.succ))) (t : ℝ) :
    P (cut x t) := by
  cases t using g.cases with
  | lo k => rwa [h.lo k]
  | hi k => rwa [h.hi k]
  | gap i l r => rw [h.gap i l r]; exact sample i

lemma simple (h : SupportsExact g x) : Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i, rfl⟩)))

lemma le {y : X} (hx : SupportsExact g x) (hy : SupportsExact g y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) ≤ cut y (g i.succ)) : x ≤ y := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k => rw [hx.lo k, hy.lo k]
  | hi k => rw [hx.hi k, hy.hi k]
  | gap i l r => rw [hx.gap i l r, hy.gap i l r]; exact h i

lemma ext {y : X} (hx : SupportsExact g x) (hy : SupportsExact g y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) = cut y (g i.succ)) : x = y :=
  le_antisymm (hx.le hy (fun i => (h i).le)) (hy.le hx (fun i => (h i).ge))

end ShaOpsExactSupportsV2.SupportsExact
namespace ShaAvImpossibleV1.Levels
variable (g : Levels) {X : Type 1} [Flags X] [FlagTheory.{1}]
variable {f : Fin g.n → Obj X}

lemma cut_flag_eq (f : Fin g.n → Obj X) : cut (g.flag f) = g.extend f :=
  cut_assemble <| isFil_bounded _ (g.extend_anti f)
    (fun t => tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h => (g.extend_eq f h).symm))
    _ _ (fun _ => g.extend_lo f) (fun _ => g.extend_hi f)

lemma supports_flag (f : Fin g.n → Obj X) : SupportsExact g (g.flag f) := by
  intro s t h
  rw [cut_flag_eq, g.extend_eq f h]

lemma cut_flag (h : Antitone f) (i : Fin g.n) : cut (g.flag f) (g i.succ) = f i := by
  rw [cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl

lemma supports_round (x : X) : SupportsExact g (g.round x) := g.supports_flag _

lemma cut_round (x : X) (i : Fin g.n) : cut (g.round x) (g i.succ) = cut x (g i.succ) :=
  g.cut_flag (g.sample_anti x) i

end ShaAvImpossibleV1.Levels
namespace ShaOpsExactSupportsV2
variable {X : Type 1} [Flags X] [FlagTheory.{1}]
lemma SupportsExact.round {g : Levels} {x : X} (h : SupportsExact g x) : g.round x = x :=
  (g.supports_round x).ext h (g.cut_round x)


end ShaOpsExactSupportsV2
end Conjectures.Bsd
end

/- Approximation on a grid. Arithmetic mesh and rounding lemmas adapted from
OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
lean/OAI/NumberTheory/ShaFiniteness/{Flags/LevelsApprox,Ops/CutMatchApprox}.lean.
Instead of constructing flats and comparing the law of the rounding error,
we will control it uniformly by two one-sided truncations. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Set Filter Topology MeasureTheory
open AR.CutTheory AR.LawTheory

namespace Levels
lemma exists_range {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) : ∃ g : Levels, range g = S := by
  let := hs.fintype
  have := hn.coe_sort
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n, fun i => e i, e.strictMono⟩, subset_antisymm (range_subset_iff.mpr
    (fun i => (e i).property)) (fun x hx => ⟨e.symm ⟨x,hx⟩, ?_⟩)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

variable (g : Levels)

/-- Maximum gap, or zero in the singleton case. -/
def mesh : ℝ := sSup (insert 0 (range g.jump))

lemma mesh_nonneg : 0 ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)

lemma jump_le (i) : g.jump i ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))

lemma mesh_le {r} (hr : 0 ≤ r) (h : ∀ i, g.jump i ≤ r) : g.mesh ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨i,rfl⟩)
  · exact hr
  · exact h i

/-- Arithmetic grid, with given left endpoint and step. -/
def uniform (n : ℕ) (a d : ℝ) (hd : 0 < d) : Levels where
  n := n
  val i := a + i.val * d
  strictMono := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a

section
variable (n : ℕ) (a d : ℝ) (hd : 0 < d)

lemma uniform_val (i) : uniform n a d hd i = a + i.val * d := rfl

@[simp] lemma uniform_lo : (uniform n a d hd).lo = a := by rw [lo, uniform_val]; simp

@[simp] lemma uniform_hi : (uniform n a d hd).hi = a + n * d := rfl

@[simp] lemma uniform_jump (i) : (uniform n a d hd).jump i = d := by
  simp only [jump, uniform_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end

lemma exists_uniform {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε ∧ ∀ i, g.jump i = g.mesh := by
  rcases h.eq_or_lt with rfl|hab
  · let g := uniform 0 a ε he
    exact ⟨g, uniform_lo .., by simp [g], g.mesh_le he.le (fun _ => (uniform_jump ..).le),
      fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/ε)
  have ha : 0 < b-a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b-a)/n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun _ => (uniform_jump ..).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, uniform_lo .., ?_, hm.trans hme.le, fun i =>
    le_antisymm (g.jump_le i) (hm.trans (uniform_jump ..).ge)⟩
  change a + (n : ℝ) * ((b-a)/n) = b
  field_simp
  ring

lemma exists_fine {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε := by
  obtain ⟨g,ga,gb,hg,_⟩ := exists_uniform h he
  exact ⟨g,ga,gb,hg⟩

lemma exists_approx (n : ℕ) :
    ∃ g : Levels, g.lo = -n ∧ g.hi = n ∧ g.mesh ≤ 1 / (n + 1 : ℝ) :=
  exists_fine ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)

/-- A sequence of grids approximating all flags by rounding. -/
def approx (n : ℕ) : Levels := (exists_approx n).choose

@[simp] lemma approx_lo (n : ℕ) : (approx n).lo = -n := (exists_approx n).choose_spec.1

@[simp] lemma approx_hi (n : ℕ) : (approx n).hi = n := (exists_approx n).choose_spec.2.1

lemma approx_mesh (n : ℕ) : (approx n).mesh ≤ 1 / (n + 1 : ℝ) :=
  (exists_approx n).choose_spec.2.2

lemma tendsto_approx_mesh : Tendsto (fun n => (approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : Type 1} [Flags X] [FlagTheory.{1}]

lemma round_clip (x : X) : g.round (clip x g.lo g.hi) = g.round x := by
  apply (g.supports_round _).ext (g.supports_round _)
  intro i
  rw [cut_round, cut_round, cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))), ite_eq_left (g.le_hi _)]

lemma round_le {x : X} (h : anchor g.lo ≤ x) : g.round x ≤ x := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k =>
    rw [anchor_le_iff.mp ((anchor_mono k).trans h)]
    exact le_top
  | hi k => rw [(g.supports_round x).hi k]; exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    exact antitone_cut x r

lemma le_shift_round {x : X} (h : x ≤ anchor g.hi) : x ≤ shift (g.round x) g.mesh := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  obtain ⟨t, rfl⟩ := (Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  cases t using g.cases with
  | lo k => rw [(g.supports_round x).lo k]; exact le_top
  | hi k =>
    rw [le_anchor_iff.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    apply antitone_cut
    have h := g.jump_le i
    unfold jump at h
    linarith

lemma dist_round {x : X} (h : InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X) * g.mesh := by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm, dist_to_shift, abs_of_nonneg g.mesh_nonneg]

lemma dist_round_clip (x : X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X) * g.mesh := by
  simpa only [round_clip] using g.dist_round (inCap_clip x g.lo_le_hi)

lemma tendsto_round_of_clip {ι : Type*} {l : Filter ι} {s : ι → Levels}
    (hm : Tendsto (fun i => (s i).mesh) l (𝓝 0)) {x : ι → X} {a : X}
    (h : Tendsto (fun i => clip (x i) (s i).lo (s i).hi) l (𝓝 a)) :
    Tendsto (fun i => (s i).round (x i)) l (𝓝 a) := by
  apply h.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using hm.const_mul (√(rate X))


lemma exists_avoiding (a b : ℝ) {S : Set ℝ} (h : S.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, g.lo ≤ a ∧ b ≤ g.hi ∧ g.mesh ≤ ε ∧ ∀ i, g i ∉ S := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  let E := ⋃ i : ℕ, (fun y : ℝ => y - i * ε) '' S
  have hE : E.Countable := countable_iUnion (fun _ => h.image _)
  obtain ⟨x, hx, hx'⟩ :=
    (Measure.dense_of_ae (hE.ae_notMem volume)).exists_between
      (show b - n * ε < a by linarith [(div_lt_iff₀ he).mp hn])
  refine ⟨uniform n x ε he, (uniform_lo ..).trans_le hx'.2.le, ?_,
    mesh_le _ he.le (fun i => (uniform_jump ..).le), fun i hi => hx ?_⟩
  · rw [uniform_hi]; exact (sub_lt_iff_lt_add.mp hx'.1).le
  · exact mem_iUnion.mpr ⟨i.val, _, hi, add_sub_cancel_right ..⟩

lemma dist_round_unit {x : X} {g : Levels}
    (h : InCap g.lo g.hi x) (hr : rate X = 1) :
    dist (g.round x) x ≤ g.mesh := by
  simpa only [hr, Real.sqrt_one, one_mul] using g.dist_round h

section CommonLaw
variable {Y : Type 1} [Flags Y]

theorem dist_congr_of_displ {x x' : X} {y y' : Y}
    (h : displ x x' = displ y y') : dist x x' = dist y y' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← (area_eq_iff (BT.tight x)).mpr (BT.tight x'),
    ← (area_eq_iff (BT.tight y)).mpr (BT.tight y'), ← displ_area, ← displ_area, h]

theorem dist_cap_congr {x : X} {y : Y} (h : displ 0 x = displ 0 y) (t : ℝ) :
    dist x (x ⊓ anchor t) = dist y (y ⊓ anchor t) ∧
    dist x (x ⊔ anchor t) = dist y (y ⊔ anchor t) := by
  have k : displ x (anchor t) = displ y (anchor t) := by
    rw [anchor, anchor, displ_shift_right, displ_shift_right, ← displ_rev 0 x, ← displ_rev 0 y, h]
  constructor
  · apply dist_congr_of_displ
    rw [inf_comm, inf_comm y]
    simpa only [shift_zero] using ((displ_inf x (anchor t) 0).trans
      (by rw [k, ← displ_inf, shift_zero]))
  · apply dist_congr_of_displ
    rw [sup_comm, sup_comm y]
    simpa only [shift_zero] using ((displ_sup x (anchor t) 0).trans
      (by rw [k, ← displ_sup, shift_zero]))

theorem cap_error_bound (x : X) (a b : ℝ) :
    dist (clip x a b) x ≤ dist x (x ⊓ anchor b) + dist x (x ⊔ anchor a) := by
  apply (dist_triangle _ (x ⊔ anchor a) _).trans
  rw [dist_comm _ x]
  apply add_le_add_left
  have p := dist_sq_sort x (anchor a) (x ⊓ anchor b) (anchor a)
  rw [dist_self, zero_pow (by decide : 2 ≠ 0), add_zero, dist_comm _ ((x ⊓ anchor b) ⊔ _)] at p
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans p) dist_nonneg

def err (g : Levels) (x : X) : ℝ :=
  √(rate X) * g.mesh + (dist x (x ⊓ anchor g.hi) + dist x (x ⊔ anchor g.lo))

lemma le_err (g : Levels) {x : X} {y : Y} (h : displ 0 x = displ 0 y) :
    dist (g.round x) x ≤ g.err y := by
  have eq : rate X = rate Y := by
    rw [← displ_mass 0 (x : X), ← displ_mass 0 (y : Y), h]
  have bound := (dist_triangle (g.round x) (clip x g.lo g.hi) x).trans
    (add_le_add (g.dist_round_clip x) (cap_error_bound x g.lo g.hi))
  rwa [eq, (dist_cap_congr h g.hi).1, (dist_cap_congr h g.lo).2] at bound

lemma tendsto_err (x : X) : Tendsto (fun n => (approx n).err x) atTop (𝓝 0) := by
  have mesh : Tendsto (fun n => √(rate X) * (approx n).mesh) atTop (𝓝 0) := by
    simpa using tendsto_approx_mesh.const_mul (√(rate X))
  suffices h : Tendsto (fun n : ℕ =>
      dist x (x ⊓ anchor n) + dist x (x ⊔ anchor (-n))) atTop (𝓝 0) by
    simpa only [err, approx_hi, approx_lo, add_zero] using mesh.add h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,⟨a,b,ha,hb⟩,hz⟩ :=
    Metric.mem_closure_iff.mp (BT.tight x) (ε/4) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n l u
  have k : anchor (-(n : ℝ)) ≤ z := (anchor_mono (neg_le.mp l)).trans ha
  have j : z ≤ anchor n := hb.trans (anchor_mono u)
  have p := dist_sq_sort x (anchor n) z (anchor n)
  have q := dist_sq_sort x (anchor (-(n : ℝ))) z (anchor (-(n : ℝ)))
  rw [inf_eq_left.mpr j, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero] at p
  rw [sup_eq_left.mpr k, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero] at q
  have hp := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans p) dist_nonneg
  have hq := le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans q) dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact (add_le_add (dist_triangle_right _ _ z) (dist_triangle_right _ _ z)).trans_lt
    (by linarith)

lemma tendsto_round_approx (x : X) : Tendsto (fun n => (approx n).round x) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => (approx n).le_err (x := x) (y := x) rfl)
      (tendsto_err x)

end CommonLaw
end Levels
open AR.ScoreTheory

@[simp] theorem ind_bot {X : Type*} [Flags X] : ind (⊥ : Obj X) = (0 : X) := by
  apply cut_ext
  intro t
  simp [cut_ind, cut_zero]

@[simp] theorem ind_top {X : Type*} [Flags X] : ind (⊤ : Obj X) = anchor 1 := by
  apply cut_ext
  intro t
  rw [cut_ind, cut_anchor]
  split_ifs <;> first | rfl | linarith

namespace Levels
variable (g : Levels)
lemma iUnion_Ioc :
    (⋃ i : Fin g.n, Ioc (g i.castSucc) (g i.succ)) = Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _ => Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h => mem_iUnion.mpr (g.exists_Ioc h.1 h.2)

lemma integral_eq {f : ℝ → ℝ} {a : Fin g.n → ℝ}
    (h : ∀ (i : Fin g.n), ∀ t ∈ Ioc (g i.castSucc) (g i.succ), f t = a i) :
    (∫ t in Ioc g.lo g.hi, f t) = ∑ i, g.jump i * a i := by
  rw [← g.iUnion_Ioc, integral_iUnion_fintype (fun _ => measurableSet_Ioc)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _ => a i) _
          from fun t ht => h i t ht),
      setIntegral_const, Real.volume_real_Ioc, ← jump, max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h => Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h i t ht).symm)

end Levels
end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaOpsExactSupportsV2.SupportsExact
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR ShaAvImpossibleV1.AR.CutTheory
open ShaAvImpossibleV1.AR.ScoreTheory Set MeasureTheory

variable {X : Type 1} [Flags X] [FlagTheory.{1}] {g : Levels} {x : X}

/-- Subtract the layer of the bottom anchor. This reduces the whole
pairing to one finite interval, whether or not the grid straddles zero. -/
lemma pair_eq (h : SupportsExact g x) (y : X) :
    pair x y = g.lo * len y + ∑ i, g.jump i * pair (ind (cut x (g i.succ))) y := by
  let f : Obj X → ℝ := fun u => pair (ind u) y
  have dif : (fun t => layer f x t - layer f (anchor g.lo) t) =
      (Ioc g.lo g.hi).indicator (fun t => f (cut x t)) := by
    ext t
    simp only [layer, sub_sub_sub_cancel_right, cut_anchor]
    by_cases lt : t ≤ g.lo
    · rw [indicator_of_notMem (by simp [lt.not_gt]), h.lo lt, ite_eq_left lt, sub_self]
    rw [ite_eq_right lt]
    by_cases le : t ≤ g.hi
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨not_le.mp lt,le⟩)]
      simp [f, pair_zero_left]
    · rw [indicator_of_notMem (by simp [le]), h.hi (not_le.mp le), sub_self]
  have e := integral_sub (@integrable_layer_pair X inferInstance inferInstance x y) (@integrable_layer_pair X inferInstance inferInstance (anchor g.lo) y)
  change (∫ t, layer f x t - layer f (anchor g.lo) t) = _ at e
  rw [dif,integral_indicator measurableSet_Ioc,@integral_layer_pair X inferInstance inferInstance,@integral_layer_pair X inferInstance inferInstance,
    pair_anchor_left] at e
  rw [add_comm, ← sub_eq_iff_eq_add, ← e]
  apply g.integral_eq
  intro i t ht
  rw [h.gap i ht.1 ht.2]

lemma len_eq (h : SupportsExact g x) :
    len x = g.lo * rate X + ∑ i, g.jump i * len (cut x (g i.succ)) := by
  simpa only [pair_anchor, one_mul, len_anchor, mul_one, len_ind] using h.pair_eq (anchor 1)

lemma pair_ind_eq (h : SupportsExact g x) (a : Obj X) :
    pair x (ind a) = g.lo * len a + ∑ i, g.jump i * len (cut x (g i.succ) ⊓ a) := by
  simp only [h.pair_eq, len_ind, pair_ind]
end Conjectures.Bsd.ShaOpsExactSupportsV2.SupportsExact
end

/- Adapted from OpenAI, openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/Ops/{CutMatch,CutMatchApprox}.lean.
Modifications for explicit exact supports, declared theories, typed
interfaces and a truncation bound in place of the scoring representation. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Filter Topology Set MeasureTheory
open AR.CutTheory AR.LawTheory
namespace Levels

variable (g g' : Levels)

lemma exists_common_refinement :
    ∃ h : Levels, range g ⊆ range h ∧ range g' ⊆ range h := by
  obtain ⟨h, hh⟩ := exists_range ((finite_range g).union (finite_range g'))
    ((range_nonempty g).inl)
  exact ⟨h, hh ▸ subset_union_left, hh ▸ subset_union_right⟩

def translated (a : ℝ) : Levels where
  n := g.n
  val i := g i + a
  strictMono _ _ h := add_lt_add_left (g.strictMono h) a

def dilated {a : ℝ} (ha : 0 < a) : Levels where
  n := g.n
  val i := g i * a
  strictMono _ _ h := mul_lt_mul_of_pos_right (g.strictMono h) ha

variable {g} {X : Type 1} [Flags X] [FlagTheory.{1}] {x : X}

lemma supports_zero (hg : 0 ∈ range g) : SupportsExact g (0 : X) := by
  intro s t h
  obtain ⟨i, hi⟩ := hg
  simp only [cut_zero, ← hi, h]


end Levels
end Conjectures.Bsd.ShaAvImpossibleV1
namespace Conjectures.Bsd.ShaOpsExactSupportsV2.SupportsExact
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
variable {g : Levels} {X : Type 1} [Flags X] [FlagTheory.{1}] {x : X}
lemma sup {y : X} (hx : SupportsExact g x) (hy : SupportsExact g y) :
    SupportsExact g (x ⊔ y) := by
  intro a b h
  rw [CutTheory.cut_sup, CutTheory.cut_sup, hx h, hy h]

lemma inf {y : X} (hx : SupportsExact g x) (hy : SupportsExact g y) :
    SupportsExact g (x ⊓ y) := by
  intro a b h
  rw [CutTheory.cut_inf, CutTheory.cut_inf, hx h, hy h]

lemma translated (hx : SupportsExact g x) (a : ℝ) :
    SupportsExact (g.translated a) (shift x a) := by
  intro _ _ h
  rw [cut_shift, cut_shift]
  apply hx
  intro i
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact h i

lemma dilated (hx : SupportsExact g x) {a : ℝ} (ha : 0 < a) :
    SupportsExact (g.dilated ha) (dil a x) := by
  intro _ _ h
  rw [cut_dil ha, cut_dil ha]
  apply hx
  intro i
  rw [div_le_iff₀ ha, div_le_iff₀ ha]
  exact h i


end Conjectures.Bsd.ShaOpsExactSupportsV2.SupportsExact
namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Filter Topology Set MeasureTheory
open AR.CutTheory AR.LawTheory
variable {ι : Type*}

/-- Matching cuts to the limit lattice for a family of flag spaces. -/
structure CutMatch (l : Filter ι) (X : ι → Type 1) (Y : Type 1)
    [∀ i, Flags (X i)] [Flags Y] where
  Rel : ((i : ι) → Obj (X i)) → Obj Y → Prop
  bot : Rel (fun _ => ⊥) ⊥
  top : Rel (fun _ => ⊤) ⊤
  sup {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊔ B i) (a ⊔ b)
  inf {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊓ B i) (a ⊓ b)
  trace {A a} : Rel A a → Tendsto (fun i => len (A i)) l (𝓝 (len a))

namespace CutMatch
variable [FlagTheory.{1}]

variable {l : Filter ι} {X : ι → Type 1} {Y : Type 1}
  [∀ i, Flags (X i)] [Flags Y]
  (M : CutMatch l X Y)

include M in
lemma tendsto_rate : Tendsto (fun i => rate (X i)) l (𝓝 (rate Y)) := by
  simp_rw [← total_obj]
  exact M.trace M.top

structure Step (x : ∀ i, X i) (a : Y) : Prop where
  match_cut (t : ℝ) : M.Rel (fun i => cut (x i) t) (cut a t)
  grid : ∃ g : Levels, (∀ i, SupportsExact g (x i)) ∧ SupportsExact g a

/-- Extension by uniform approximation. -/
def Lim (x : ∀ i, X i) (a : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y b, M.Step y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε

lemma step_zero : M.Step (fun _ => 0) 0 where
  match_cut t := by
    rcases le_or_gt t 0 with h|h
    · simp only [cut_zero, ite_eq_left h]
      exact M.top
    · simp only [cut_zero, ite_eq_right h.not_ge]
      exact M.bot
  grid := by
    obtain ⟨g, hg⟩ := Levels.exists_range (finite_singleton (0 : ℝ)) (singleton_nonempty _)
    have hz : 0 ∈ range g := hg ▸ mem_singleton _
    exact ⟨g, fun _ => Levels.supports_zero hz, Levels.supports_zero hz⟩

lemma step_round {x : ∀ i, X i} {a : Y} (g : Levels)
    (h : ∀ j : Fin g.n, M.Rel (fun i => cut (x i) (g j.succ)) (cut a (g j.succ))) :
    M.Step (fun i => g.round (x i)) (g.round a) where
  match_cut t := by
    cases t using g.cases with
    | lo ht => simp only [(g.supports_round _).lo ht]; exact M.top
    | hi ht => simp only [(g.supports_round _).hi ht]; exact M.bot
    | gap i l r =>
      simp only [(g.supports_round _).gap i l r, g.cut_round]
      exact h i
  grid := ⟨g, fun i => g.supports_round _, g.supports_round _⟩

variable {M} {x y : ∀ i, X i} {a b : Y}

namespace Step

lemma shift (h : M.Step x a) (t : ℝ) :
    M.Step (fun i => shift (x i) t) (shift a t) where
  match_cut t := by simp only [cut_shift]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).translated t, ha.translated t⟩

lemma dil (h : M.Step x a) {t : ℝ} (ht : 0 < t) :
    M.Step (fun i => dil t (x i)) (dil t a) where
  match_cut _ := by simp only [cut_dil ht]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).dilated ht, ha.dilated ht⟩

lemma sup (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊔ y i) (a ⊔ b) where
  match_cut _ := by simp only [cut_sup]; exact M.sup (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := gx.exists_common_refinement gy
    exact ⟨_, fun i => ((hx i).mono u).sup ((hy i).mono v), (ha.mono u).sup (hb.mono v)⟩

lemma inf (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊓ y i) (a ⊓ b) where
  match_cut _ := by simp only [cut_inf]; exact M.inf (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := gx.exists_common_refinement gy
    exact ⟨_, fun i => ((hx i).mono u).inf ((hy i).mono v), (ha.mono u).inf (hb.mono v)⟩

lemma trace (h : M.Step x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.len_eq, (hx _).len_eq]
  exact (M.tendsto_rate.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (h.match_cut _)).const_mul _

lemma tendsto_pair_ind (h : M.Step x a) {B b} (k : M.Rel B b) :
    Tendsto (fun i => pair (x i) (ind (B i))) l (𝓝 (pair a (ind b))) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_ind_eq, (hx _).pair_ind_eq]
  exact ((M.trace k).const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (M.inf (h.match_cut _) k)).const_mul _

lemma tendsto_pair (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_eq, (hx _).pair_eq, AR.pair_comm (ind _)]
  exact (k.trace.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (k.tendsto_pair_ind (h.match_cut _)).const_mul _

lemma tendsto_dist (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  have t := (((h.tendsto_pair h).add (k.tendsto_pair k)).sub
    ((h.tendsto_pair k).const_mul 2)).sqrt
  simpa only [pair_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] using t

lemma lim (h : M.Step x a) : M.Lim x a :=
  fun _ he => ⟨_,_,h, fun _ => (dist_self _).trans_lt he, (dist_self _).trans_lt he⟩

end Step

lemma lim_zero (M : CutMatch l X Y) : M.Lim (fun _ => 0) 0 := M.step_zero.lim

lemma lim_of_approx (M : CutMatch l X Y) (h : ∀ ε : ℝ, 0 < ε →
    ∃ y b, M.Lim y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε) :
    M.Lim x a := by
  intro ε hε
  obtain ⟨y,b,r,dy,db⟩ := h _ (half_pos hε)
  obtain ⟨z,c,k,dz,dc⟩ := r _ (half_pos hε)
  refine ⟨_,_,k,fun i => ?_,?_⟩
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (dz i) (dy i)).trans_eq (add_halves ε))
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add dc db).trans_eq (add_halves ε))

namespace Lim

lemma shift (h : M.Lim x a) (t) : M.Lim (fun i => shift (x i) t) (shift a t) := by
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h ε he
  exact ⟨_,_,k.shift t,fun i => (dist_shift ..).trans_lt (u i), (dist_shift ..).trans_lt v⟩

lemma dil (h : M.Lim x a) (t) : M.Lim (fun i => dil t (x i)) (dil t a) := by
  rcases le_or_gt t 0 with ht|ht
  · simp only [dil_nonpos ht]
    exact M.lim_zero
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h _ (div_pos he ht)
  exact ⟨_,_,k.dil ht,
    fun i => (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp (u i)),
    (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp v)⟩

lemma sup (h : M.Lim x a) (k : M.Lim y b) :
    M.Lim (fun i => x i ⊔ y i) (a ⊔ b) := by
  intro ε he
  obtain ⟨_,_,u,p,q⟩ := h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩ := k _ (half_pos he)
  exact ⟨_,_,u.sup v,
    fun i => (dist_sup_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_sup_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

lemma inf (h : M.Lim x a) (k : M.Lim y b) :
    M.Lim (fun i => x i ⊓ y i) (a ⊓ b) := by
  intro ε he
  obtain ⟨_,_,u,p,q⟩ := h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩ := k _ (half_pos he)
  exact ⟨_,_,u.inf v,
    fun i => (dist_inf_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_inf_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

lemma tendsto_dist (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x',a',u,p,q⟩ := h _ e
  obtain ⟨y',b',v,r,s⟩ := k _ e
  filter_upwards [Metric.tendsto_nhds.mp (u.tendsto_dist v) _ e] with i hi
  apply (dist_triangle4 _ _ _ _).trans_lt
  exact (add_lt_add (add_lt_add
    ((dist_comm ..).trans_lt ((dist_dist_dist_le ..).trans_lt (add_lt_add (p i) (r i)))) hi)
    ((dist_dist_dist_le ..).trans_lt (add_lt_add q s))).trans_eq (by ring)

lemma tendsto_size (h : M.Lim x a) :
    Tendsto (fun i => size (x i)) l (𝓝 (size a)) :=
  h.tendsto_dist M.lim_zero

lemma tendsto_pair (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  simp_rw [pair_eq]
  exact (((h.tendsto_size.pow 2).add (k.tendsto_size.pow 2)).sub ((h.tendsto_dist k).pow 2)).div_const _

lemma trace (h : M.Lim x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  have k : M.Lim (fun _ => anchor 1) (anchor 1) := M.lim_zero.shift 1
  simpa only [pair_anchor, one_mul] using h.tendsto_pair k

end Lim
end CutMatch
namespace CutMatch

variable {ι : Type*} {l : Filter ι} {X : ι → Type 1} {Y : Type 1}
  [∀ i, Flags (X i)] [Flags Y]
  [FlagTheory.{1}] (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}

lemma lim_of_common_law
    (h : ∀ t, M.Rel (fun i => cut (x i) t) (cut y t))
    (k : ∀ i, displ 0 (x i) = displ 0 y) :
    M.Lim x y := by
  intro ε he
  obtain ⟨n, hn⟩ := ((Levels.tendsto_err y).eventually (gt_mem_nhds he)).exists
  exact ⟨_,_, M.step_round (Levels.approx n) (fun _ => h _),
    fun i => ((Levels.approx n).le_err (k i)).trans_lt hn,
    ((Levels.approx n).le_err (x := y) (y := y) rfl).trans_lt hn⟩

lemma lim_of_cap {a b : ℝ}
    (r : ∀ i, rate (X i) = 1) (s : rate Y = 1)
    (p : ∀ i, InCap a b (x i)) (q : InCap a b y)
    (h : ∀ t, ContinuousAt (cut y) t → M.Rel (fun i => cut (x i) t) (cut y t)) :
    M.Lim x y := by
  intro ε he
  obtain ⟨g,l,u,m,c⟩ := Levels.exists_avoiding a b (countable_cut y) (half_pos he)
  have lt := m.trans_lt (half_lt_self he)
  exact ⟨_,_, M.step_round g (fun j => h _ (not_not.mp (c _))),
    fun i => (Levels.dist_round_unit ((p i).mono l u) (r i)).trans_lt lt,
    (Levels.dist_round_unit (q.mono l u) s).trans_lt lt⟩

end CutMatch
end Conjectures.Bsd.ShaAvImpossibleV1
end
