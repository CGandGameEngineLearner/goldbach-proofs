import Conjectures.Bsd.ClosureExportShaPackF

/-!
Proof of Conjectures.Bsd.ShaPackF.CutMatch.LimitTheory.{1, 0}.
Ported from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Ops/CutMatch.lean
  OAI/NumberTheory/ShaFiniteness/Ops/CutMatchApprox.lean
  OAI/NumberTheory/ShaFiniteness/Ops/MeterLimit.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaCutmatchLimitTheoryAux

universe u v

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackF

private lemma exists_common_refinement (g g' : Levels) :
    ∃ h : Levels, range g ⊆ range h ∧ range g' ⊆ range h := by
  obtain ⟨h, hh⟩ := Levels.exists_range ((finite_range g).union (finite_range g'))
    ((range_nonempty g).inl)
  exact ⟨h, hh ▸ subset_union_left, hh ▸ subset_union_right⟩

private def levelsTranslated (g : Levels) (a : ℝ) : Levels where
  n := g.n
  val i := g i + a
  strictMono _ _ h := add_lt_add_left (g.strictMono h) a

private def levelsDilated (g : Levels) {a : ℝ} (ha : 0 < a) : Levels where
  n := g.n
  val i := g i * a
  strictMono _ _ h := mul_lt_mul_of_pos_right (g.strictMono h) ha

private lemma supports_zero {X : Type u} [Flags X] {g : Levels} (hg : 0 ∈ range g) :
    g.Supports (0 : X) := by
  intro s t h
  obtain ⟨i, hi⟩ := hg
  simp only [cut_zero, ← hi, h]

private lemma supports_translated {X : Type u} [Flags X] {g : Levels} {x : X}
    (hx : g.Supports x) (a : ℝ) :
    (levelsTranslated g a).Supports (shift x a) := by
  intro s t h
  rw [cut_shift, cut_shift]
  apply hx
  intro i
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact h i

private lemma supports_dilated {X : Type u} [Flags X] {g : Levels} {x : X}
    (hx : g.Supports x) {a : ℝ} (ha : 0 < a) :
    (levelsDilated g ha).Supports (dil a x) := by
  intro s t h
  rw [cut_dil ha, cut_dil ha]
  apply hx
  intro i
  rw [div_le_iff₀ ha, div_le_iff₀ ha]
  exact h i

private lemma supports_inf {X : Type u} [Flags X] {g : Levels} {x y : X}
    (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊓ y) := by
  intro s t h
  rw [cut_inf, cut_inf, hx h, hy h]

private lemma supports_sup {X : Type u} [Flags X] {g : Levels} {x y : X}
    (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊔ y) := by
  intro s t h
  rw [cut_sup, cut_sup, hx h, hy h]

private lemma displ_round_aux {X : Type u} [Flags X] (g : Levels) (x : X) :
    displ (g.round x) x = (displ 0 x).map (fun t => t - g.snap t) := by
  obtain ⟨S, h, hy, hx⟩ := exists_maxFlat_pair (g.round x) x
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω => ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω => ω x - ω (g.round x)) = displ (g.round x) x := by
    simpa using k.map_diff hy hx
  have hm : Measurable (fun t => t - g.snap t) := measurable_id.sub g.monotone_snap.measurable
  rw [← ey, ← ex, Measure.map_map hm (measurable_pi_apply _)]
  apply Measure.map_congr
  filter_upwards [g.round_score k hx hy] with ω he
  rw [he]
  rfl

private lemma dist_round_congr {X Y : Type u} [Flags X] [Flags Y]
    (g : Levels) {x : X} {y : Y} (h : displ 0 x = displ 0 y) :
    dist (g.round x) x = dist (g.round y) y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [← displ_second (bt_tight _) (bt_tight _), displ_round_aux, h]

private lemma exists_avoiding_aux (a b : ℝ) {S : Set ℝ} (h : S.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, g.lo ≤ a ∧ b ≤ g.hi ∧ g.mesh ≤ ε ∧ ∀ i, g i ∉ S := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  let E : Set ℝ := ⋃ i : ℕ, (fun y : ℝ => y - i * ε) '' S
  have hE : E.Countable := countable_iUnion (fun _ => h.image _)
  obtain ⟨x, hx, hx'⟩ :=
    (Measure.dense_of_ae (hE.ae_notMem volume)).exists_between
      (show b - n * ε < a by linarith [(div_lt_iff₀ he).mp hn])
  refine ⟨Levels.uniform n x ε he, (Levels.uniform_lo ..).trans_le hx'.2.le, ?_,
    Levels.mesh_le _ he.le (fun _ => (Levels.uniform_jump ..).le), fun i hi => hx ?_⟩
  · rw [Levels.uniform_hi]
    exact (sub_lt_iff_lt_add.mp hx'.1).le
  · exact mem_iUnion.mpr ⟨i.val, _, hi, add_sub_cancel_right ..⟩

private lemma dist_round_unit {X : Type u} [Flags X] {x : X} {g : Levels}
    (h : InCap g.lo g.hi x) (hr : rate X = 1) :
    dist (g.round x) x ≤ g.mesh := by
  simpa only [hr, Real.sqrt_one, one_mul] using g.dist_round h

section CutMatchOps

variable {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
  [∀ i, Flags (X i)] [Flags Y]

private lemma tendsto_rate (M : CutMatch l X Y) :
    Tendsto (fun i => rate (X i)) l (𝓝 (rate Y)) := by
  simp_rw [← total_obj]
  exact M.trace M.top

private lemma step_zero (M : CutMatch l X Y) : M.Step (fun _ => 0) 0 where
  match_cut t := by
    rcases le_or_gt t 0 with h | h
    · simp only [cut_zero, ite_eq_left h]
      exact M.top
    · simp only [cut_zero, ite_eq_right h.not_ge]
      exact M.bot
  grid := by
    obtain ⟨g, hg⟩ := Levels.exists_range (finite_singleton (0 : ℝ)) (singleton_nonempty _)
    have hz : 0 ∈ range g := hg ▸ mem_singleton _
    exact ⟨g, fun _ => supports_zero hz, supports_zero hz⟩

private lemma step_round_aux (M : CutMatch l X Y) {x : ∀ i, X i} {a : Y} (g : Levels)
    (h : ∀ j : Fin g.n, M.Rel (fun i => cut (x i) (g j.succ)) (cut a (g j.succ))) :
    M.Step (fun i => g.round (x i)) (g.round a) where
  match_cut t :=
    g.cases (P := fun s => M.Rel (fun i => cut (g.round (x i)) s) (cut (g.round a) s)) t
      (lo := fun ht => by
        simp only [(g.supports_round _).lo ht]
        exact M.top)
      (hi := fun ht => by
        simp only [(g.supports_round _).hi ht]
        exact M.bot)
      (gap := fun i hl hr => by
        simp only [(g.supports_round _).gap i hl hr, g.cut_round]
        exact h i)
  grid := ⟨g, fun i => g.supports_round (x i), g.supports_round a⟩

private lemma step_shift {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Step x a) (t : ℝ) :
    M.Step (fun i => shift (x i) t) (shift a t) where
  match_cut s := by
    simp only [cut_shift]
    exact h.match_cut (s - t)
  grid :=
    let ⟨g, hx, ha⟩ := h.grid
    ⟨levelsTranslated g t, fun i => supports_translated (hx i) t, supports_translated ha t⟩

private lemma step_dil {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Step x a) {t : ℝ} (ht : 0 < t) :
    M.Step (fun i => dil t (x i)) (dil t a) where
  match_cut s := by
    simp only [cut_dil ht]
    exact h.match_cut (s / t)
  grid :=
    let ⟨g, hx, ha⟩ := h.grid
    ⟨levelsDilated g ht, fun i => supports_dilated (hx i) ht, supports_dilated ha ht⟩

private lemma step_sup {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊔ y i) (a ⊔ b) where
  match_cut s := by
    simp only [cut_sup]
    exact M.sup (h.match_cut s) (k.match_cut s)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨g, u, v⟩ := exists_common_refinement gx gy
    exact ⟨g, fun i => supports_sup ((hx i).mono u) ((hy i).mono v),
      supports_sup (ha.mono u) (hb.mono v)⟩

private lemma step_inf {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊓ y i) (a ⊓ b) where
  match_cut s := by
    simp only [cut_inf]
    exact M.inf (h.match_cut s) (k.match_cut s)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨g, u, v⟩ := exists_common_refinement gx gy
    exact ⟨g, fun i => supports_inf ((hx i).mono u) ((hy i).mono v),
      supports_inf (ha.mono u) (hb.mono v)⟩

private lemma step_trace {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Step x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.len_eq, (hx _).len_eq]
  exact ((tendsto_rate M).const_mul _).add <| tendsto_finsetSum _ fun j _ =>
    (M.trace (h.match_cut (g j.succ))).const_mul _

private lemma step_tendsto_pair_ind {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Step x a) {B : ∀ i, Obj (X i)} {b : Obj Y} (k : M.Rel B b) :
    Tendsto (fun i => pair (x i) (ind (B i))) l (𝓝 (pair a (ind b))) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_ind_eq, (hx _).pair_ind_eq]
  exact ((M.trace k).const_mul _).add <| tendsto_finsetSum _ fun j _ =>
    (M.trace (M.inf (h.match_cut (g j.succ)) k)).const_mul _

private lemma step_tendsto_pair {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_eq, (hx _).pair_eq, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm (ind _)]
  exact ((step_trace k).const_mul _).add <| tendsto_finsetSum _ fun j _ =>
    (step_tendsto_pair_ind k (h.match_cut (g j.succ))).const_mul _

private lemma step_tendsto_dist_aux {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  have t := (((step_tendsto_pair h h).add (step_tendsto_pair k k)).sub
    ((step_tendsto_pair h k).const_mul 2)).sqrt
  simpa only [pair_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] using t

private lemma step_lim {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Step x a) : M.Lim x a :=
  fun _ he => ⟨x, a, h, fun _ => (dist_self _).trans_lt he, (dist_self _).trans_lt he⟩

private lemma lim_zero (M : CutMatch l X Y) : M.Lim (fun _ => 0) 0 :=
  step_lim (step_zero M)

private lemma lim_shift_aux {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => shift (x i) t) (shift a t) := by
  intro ε he
  obtain ⟨y, b, k, u, v⟩ := h ε he
  exact ⟨fun i => shift (y i) t, shift b t, step_shift k t,
    fun i => (dist_shift ..).trans_lt (u i), (dist_shift ..).trans_lt v⟩

private lemma lim_dil_aux {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => dil t (x i)) (dil t a) := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [dil_nonpos ht]
    exact lim_zero M
  intro ε he
  obtain ⟨y, b, k, u, v⟩ := h (ε / t) (div_pos he ht)
  exact ⟨fun i => dil t (y i), dil t b, step_dil k ht,
    fun i => (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp (u i)),
    (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp v)⟩

private lemma lim_sup_aux {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊔ y i) (a ⊔ b) := by
  intro ε he
  obtain ⟨x', a', u, p, q⟩ := h (ε / 2) (half_pos he)
  obtain ⟨y', b', v, r, s⟩ := k (ε / 2) (half_pos he)
  exact ⟨fun i => x' i ⊔ y' i, a' ⊔ b', step_sup u v,
    fun i => (dist_sup_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_sup_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

private lemma lim_inf_aux {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊓ y i) (a ⊓ b) := by
  intro ε he
  obtain ⟨x', a', u, p, q⟩ := h (ε / 2) (half_pos he)
  obtain ⟨y', b', v, r, s⟩ := k (ε / 2) (half_pos he)
  exact ⟨fun i => x' i ⊓ y' i, a' ⊓ b', step_inf u v,
    fun i => (dist_inf_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_inf_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

private lemma lim_tendsto_dist_aux {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', a', u, p, q⟩ := h (ε / 5) e
  obtain ⟨y', b', v, r, s⟩ := k (ε / 5) e
  filter_upwards [Metric.tendsto_nhds.mp (step_tendsto_dist_aux u v) (ε / 5) e] with i hi
  apply (dist_triangle4 _ _ _ _).trans_lt
  exact (add_lt_add (add_lt_add
    ((dist_comm ..).trans_lt ((dist_dist_dist_le ..).trans_lt (add_lt_add (p i) (r i)))) hi)
    ((dist_dist_dist_le ..).trans_lt (add_lt_add q s))).trans_eq (by ring)

private lemma lim_tendsto_size {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Lim x a) : Tendsto (fun i => size (x i)) l (𝓝 (size a)) :=
  lim_tendsto_dist_aux h (lim_zero M)

private lemma lim_tendsto_pair_aux {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
    (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  simp_rw [pair_eq]
  exact (((lim_tendsto_size h).pow 2).add ((lim_tendsto_size k).pow 2)).sub
    ((lim_tendsto_dist_aux h k).pow 2) |>.div_const _

private lemma lim_trace_aux {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
    (h : M.Lim x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  have k : M.Lim (fun _ => anchor 1) (anchor 1) := lim_shift_aux (lim_zero M) 1
  simpa only [pair_anchor, one_mul] using lim_tendsto_pair_aux h k

private lemma lim_of_common_law_aux (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}
    (h : ∀ t, M.Rel (fun i => cut (x i) t) (cut y t))
    (k : ∀ i, displ 0 (x i) = displ 0 y) : M.Lim x y := by
  intro ε he
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (Levels.tendsto_round_approx y) ε he).exists
  exact ⟨fun i => (Levels.approx n).round (x i), (Levels.approx n).round y,
    step_round_aux M (Levels.approx n) (fun _ => h _),
    fun i => (dist_round_congr (Levels.approx n) (k i)).trans_lt hn, hn⟩

private lemma lim_of_cap_aux (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}
    {a b : ℝ} (r : ∀ i, rate (X i) = 1) (s : rate Y = 1)
    (p : ∀ i, InCap a b (x i)) (q : InCap a b y)
    (h : ∀ t, ContinuousAt (cut y) t → M.Rel (fun i => cut (x i) t) (cut y t)) :
    M.Lim x y := by
  intro ε he
  obtain ⟨g, hl, hu, hm, hc⟩ := exists_avoiding_aux a b (countable_cut y) (half_pos he)
  have lt : g.mesh < ε := hm.trans_lt (half_lt_self he)
  exact ⟨fun i => g.round (x i), g.round y,
    step_round_aux M g (fun j => h (g j.succ) (not_not.mp (hc j.succ))),
    fun i => (dist_round_unit ((p i).mono hl hu) (r i)).trans_lt lt,
    (dist_round_unit (q.mono hl hu) s).trans_lt lt⟩

private lemma rel_le_aux [l.NeBot] (M : CutMatch l X Y)
    {A : ∀ i, Obj (X i)} {a : Obj Y} {B : ∀ i, Obj (X i)} {b : Obj Y}
    (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i ≤ B i) : a ≤ b :=
  inf_eq_left.mp (eq_of_len_eq inf_le_left <|
    tendsto_nhds_unique ((M.trace (M.inf h k)).congr
      (fun i => congrArg len (inf_eq_left.mpr (u i)))) (M.trace h))

private lemma rel_eq_aux [l.NeBot] (M : CutMatch l X Y)
    {A : ∀ i, Obj (X i)} {a : Obj Y} {B : ∀ i, Obj (X i)} {b : Obj Y}
    (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i = B i) : a = b :=
  le_antisymm (rel_le_aux M h k (fun i => (u i).le)) (rel_le_aux M k h (fun i => (u i).ge))

private lemma exists_common_law_aux [l.NeBot] (M : CutMatch l X Y) (x : ∀ i, X i)
    (r : ∀ i, rate (X i) = rate Y) (μ : Measure ℝ) (k : ∀ i, displ 0 (x i) = μ)
    (h : ∀ t, ∃ a, M.Rel (fun i => cut (x i) t) a) :
    ∃ y, M.Lim x y ∧ (∀ t, M.Rel (fun i => cut (x i) t) (cut y t)) ∧ displ 0 y = μ := by
  choose A hA using h
  have anti : Antitone A :=
    fun s t hst => rel_le_aux M (hA t) (hA s) fun i => antitone_cut (x i) hst
  let ⟨i⟩ := Filter.nonempty_of_neBot l
  have tr (t : ℝ) : len (A t) = len (cut (x i) t) :=
    tendsto_nhds_unique (M.trace (hA t)) (tendsto_const_nhds.congr fun j => by
      rw [← tail_displ, ← tail_displ, k j, k i])
  have fil : IsFil A := by
    refine ⟨anti, fun t => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp (cut_left (x i) t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dist_comm, dist_comm (A s), dist_rank_of_le (antitone_cut (x i) hs),
        dist_rank_of_le (anti hs), tr s, tr t]
    · have e : tailLen A = tailLen (cut (x i)) :=
        funext fun t => by simp only [tailLen, tr t, total_obj, r i]
      rw [e]
      exact (isFil_cut (x i)).tail
  obtain ⟨y, rfl⟩ := exists_cut (X := Y) A fil
  have law : displ 0 y = μ := by
    rw [← k i]
    apply Measure.ext_of_Ici
    intro t
    have e := congrArg ENNReal.ofReal
      (((tail_displ y t).trans (tr t)).trans (tail_displ (x i) t).symm)
    rwa [ofReal_measureReal, ofReal_measureReal] at e
  exact ⟨y, lim_of_common_law_aux M hA (fun j => (k j).trans law.symm), hA, law⟩

end CutMatchOps

end Conjectures.Bsd.ShaCutmatchLimitTheoryAux

theorem Conjectures.Bsd.ClosureShaCutmatchLimitTheory :
    Conjectures.Bsd.ShaPackF.CutMatch.LimitTheory.{1, 0} := by
  exact {
    step_round := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.step_round_aux
    step_tendsto_dist := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.step_tendsto_dist_aux
    lim_shift := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_shift_aux
    lim_dil := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_dil_aux
    lim_sup := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_sup_aux
    lim_inf := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_inf_aux
    lim_tendsto_dist := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_tendsto_dist_aux
    lim_tendsto_pair := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_tendsto_pair_aux
    lim_trace := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_trace_aux
    displ_round := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.displ_round_aux
    exists_avoiding := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.exists_avoiding_aux
    lim_of_common_law := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_of_common_law_aux
    lim_of_cap := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.lim_of_cap_aux
    rel_le := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.rel_le_aux
    rel_eq := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.rel_eq_aux
    exists_common_law := Conjectures.Bsd.ShaCutmatchLimitTheoryAux.exists_common_law_aux
  }
