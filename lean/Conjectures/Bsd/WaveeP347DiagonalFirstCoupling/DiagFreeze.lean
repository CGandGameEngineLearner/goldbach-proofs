import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.DiagCheap

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open scoped Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.LowerWaveEV1

/-! ## 0. Small HMat & WallProfile helpers -/

lemma hmat_add_pull {ι κ : Type} (A B : HMat ι) (M : QMat ι κ) :
    (A + B).pull M = A.pull M + B.pull M := by
  apply HMat.ext
  change M.adj * (A.mat + B.mat) * M = M.adj * A.mat * M + M.adj * B.mat * M
  rw [QMat.mul_add, QMat.add_mul]

lemma hmat_add_restr {ι : Type} (A B : HMat ι) (s : Finset ι) :
    (A + B).restr s = A.restr s + B.restr s := by
  apply HMat.ext
  change QMat.pick s * (A.mat + B.mat) * (QMat.pick s).adj =
    QMat.pick s * A.mat * (QMat.pick s).adj + QMat.pick s * B.mat * (QMat.pick s).adj
  rw [QMat.mul_add, QMat.add_mul]

lemma wallProfile_nonneg {C : Sheet} [C.Length] {J : Type} {W : WallRep C J} {D : WallDom}
    {A : HMat ℕ} {v : QRow ℕ} {a c : ℝ} (pr : WallProfile W D A v a c) (dc : D.Closed) :
    0 ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have h1 := pr (n : ℝ) (dc.rat (RatReal.natCast n))
  have hpos : 0 < a + (n : ℝ) := by linarith
  have hnn : 0 ≤ (W.X (A + (n : ℝ) • v.sq)).rk := Ob.rk_nonneg _
  rw [h1, max_eq_left hpos.le] at hnn
  exact nonneg_of_mul_nonneg_left hnn hpos

/-! ## 1. Chart freeze walls & strips (`C06/Diagonal/Freeze.lean`) -/

def chartWall (g : Chart) (i j : ℕ) : Wall ℤ := ⟨g.delta j, 0, eps i⟩

lemma chart_dom_closed (g : Chart) (p : Finset ℕ) : (g.dom p).Closed :=
  WallDom.rat_closed (g.l ∪ p)

lemma chart_dom_leftClosed (g : Chart) (p : Finset ℕ) :
    (g.dom p).MarkClosed (WallDom.rat g.l).Valid :=
  WallDom.markClosed_rat Finset.subset_union_left

lemma scope_wall_step {g : Chart} {p : Finset ℕ} (hp : g.Scope p) (i : ℕ) {j : ℕ} (hj : j ∈ g.l) :
    (g.dom p).Step (chartWall g i j) :=
  ⟨WallDom.ray_mono (Finset.union_subset_union_right hp.lower)
      (Conjectures.Bsd.WaveeP347DiagonalChartRefl.delta_ray g hj),
    eps_rat i, (eps_pos i).le⟩

def chartStrip (g : Chart) (A : HMat ℕ) : Widths := fun i => thin g.l i + A

lemma chartStrip_valid (g : Chart) {p : Finset ℕ} {A : HMat ℕ}
    (ha : (WallDom.rat p).Valid A) (i : ℕ) :
    (g.dom p).Valid (chartStrip g A i) :=
  WallDom.valid_add (WallDom.valid_mono Finset.subset_union_left (WallDom.valid_thin g.l i))
    (WallDom.valid_mono Finset.subset_union_right ha)

/-! ## 2. Inductive freezing of left axes -/

structure Frozen {C : Sheet} [C.Length] (g : Chart) (p : Finset ℕ) (i : ℕ) (s : Finset ℕ)
    (b : HMat ℕ) (c : ℝ) (W D : WallRep C ℤ) (q : HMat ℕ → C.Arr) : Prop where
  laws : D.Laws (g.dom p)
  cover : D.Cover (g.dom p)
  hom : W.Hom (g.dom p) D q
  rank {A : HMat ℕ} : (g.dom p).Valid A →
    (D.X A).rk = scale (g.l \ s) i * c *
      ((b + A.pull g.J).restr ((g.l \ s) ∪ p)).detP
  mono {A : HMat ℕ} : (WallDom.rat p).Valid A → (q (chartStrip g A i)).Mono
  kills {j : ℕ} : j ∈ s → D.Kills (g.dom p) (chartWall g i j)
  mark {T : SeedC06.Tower} [T.BasicLaws] [C.Linear KB] {m : MarkMap T C} :
    DiagActs (g.l ∪ p) g.l W m →
    ∃ n, DiagActs (g.l ∪ p) g.l D n ∧ m.Intertwine (g.dom p) (WallDom.rat g.l).Valid n q
  lift {C' : Sheet} (F : C.Map C') [F.Total] [F.PP]
      {V : WallRep C' ℤ} {f : HMat ℕ → C'.Arr} :
    V.Laws (g.dom p) → (∀ j ∈ g.l, V.Kills (g.dom p) (chartWall g i j)) →
    (W.map F).Hom (g.dom p) V f →
    ∃ a, (D.map F).Hom (g.dom p) V a ∧
      ∀ ⦃A⦄, (g.dom p).Valid A → (a A).comp (F.arr (q A)) = f A

namespace Frozen

variable {C : Sheet} [C.Length] {g : Chart} {p s : Finset ℕ} {i j : ℕ} {A b : HMat ℕ} {c : ℝ}
  {W D : WallRep C ℤ} {q : HMat ℕ → C.Arr}

theorem empty (hp : g.Scope p) (hb : (WallDom.rat p).Valid b)
    (std : DiagShifted W (g.l ∪ p) (scale g.l i * c) b) :
    Frozen g p i ∅ b c W W (fun A => (W.X A).id) where
  laws := std.laws
  cover := std.cover
  hom := WallHom.id (WallLaws.typed std.laws)
  rank {A} ha := by
    rw [std.rk ha, Finset.sdiff_empty]
    have hon : (b + A).On (g.l ∪ p) :=
      (WallDom.valid_add (WallDom.valid_mono Finset.subset_union_right hb) ha).1
    rw [← Conjectures.Bsd.WaveeP347DiagonalChartRefl.det_pull_refl g hp hon]
    have hrefl : chartRefl g = g.J := rfl
    rw [hrefl, hmat_add_pull, g.pull_J (WallDom.valid_mono hp.upper hb).1]
  mono _ := Ob.mono_id _
  kills hj := by simp at hj
  mark hm := ⟨_, hm, MarkIntertwine.id (WallMarkLaws.typed hm.laws)⟩
  lift := by
    intro _ F _ _ _ f _ _ hf
    refine ⟨_, hf, fun A ha => ?_⟩
    rw [map_arr_idT F]
    exact Arr.comp_id (hf.on ha).src

private lemma profile (h : Frozen g p i s b c W D q) (hp : g.Scope p)
    (hj : j ∈ g.l \ s) (ha : (g.dom p).Valid A) :
    ∃ a, WallProfile D (g.dom p) A (chartWall g i j).v a
      (scale (g.l \ s) i * c *
        ((b + A.pull g.J).restr ((g.l \ insert j s) ∪ p)).detP) := by
  have hm := (Finset.mem_sdiff.mp hj).1
  have hn := Finset.disjoint_left.mp hp.disj hm
  obtain ⟨a, e⟩ := Conjectures.Bsd.WaveeP347DiagonalChartRefl.coord_profile_det
    (Finset.mem_union_left p hj) (b + A.pull g.J)
  have erase : ((g.l \ s) ∪ p).erase j = (g.l \ insert j s) ∪ p := by
    ext x
    by_cases hx : x = j <;> simp [hx, hn]
  refine ⟨a, fun t ht => ?_⟩
  rw [h.rank ((chart_dom_closed g p).step' ha (scope_wall_step hp i hm).ray ht)]
  dsimp only [chartWall]
  rw [hmat_add_pull, HMat.smul_pull, ← QMat.sq_mul, g.delta_J hm, ← add_assoc, e,
    erase, ← mul_assoc]

private lemma insertOne [C.Ranked] [C.Coker] (h : Frozen g p i s b c W D q)
    (hp : g.Scope p) (hb : (WallDom.rat p).Valid b) (hs : s ⊆ g.l) (hj : j ∈ g.l \ s) :
    ∃ D' q', Frozen g p i (insert j s) b c W D' q' := by
  have dc := chart_dom_closed g p
  have hm := (Finset.mem_sdiff.mp hj).1
  have step := scope_wall_step hp i hm
  have growth : WallGrows D (g.dom p) (chartWall g i j).v := by
    intro A ha
    obtain ⟨_, pr⟩ := profile h hp hj ha
    exact pr.growsAt dc
  obtain ⟨D', w, fz, l⟩ := exists_freeze growth dc h.laws h.cover step
  refine ⟨D', fun A => (w A).comp (q A), l,
    freeze_cover fz dc step h.laws l h.cover,
    WallHom.trans h.hom fz.toHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro A ha
    obtain ⟨_, pr⟩ := profile h hp hj ha
    have hc_nn := wallProfile_nonneg pr dc
    refine (Freeze.len fz dc step h.laws h.cover (WallLaws.typed l) hc_nn ha pr).trans ?_
    have card : (g.l \ s).card = (g.l \ insert j s).card + 1 := by
      have e : (g.l \ insert j s) = (g.l \ s).erase j := by
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [e, Finset.card_erase_add_one hj]
    dsimp only [scale, chartWall]
    have hpos := eps_pos i
    rw [card, pow_succ]
    field_simp
  · intro A ha
    have hv := chartStrip_valid g ha i
    refine (Freeze.mono_of_bot fz dc step (WallLaws.typed h.laws) hv ?_).comp (h.mono ha)
      ((h.hom.on hv).tgt.trans (fz.toHom.on hv).src.symm)
    rw [← Ob.rk_eq_zero, h.rank (dc.back hv step)]
    dsimp only [chartWall, chartStrip, Wall.wt]
    have hz := Conjectures.Bsd.WaveeP347DiagonalChartRefl.thin_back_det_zero g i hm
      (Finset.mem_union_left p hj) (WallDom.valid_mono hp.upper ha).1
      (WallDom.valid_mono hp.upper hb).1
    have hrefl : g.J = chartRefl g := rfl
    have hdel : g.delta j = chartDelta g j := rfl
    rw [hrefl, hdel, hz, mul_zero]
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact fz.kills
    · exact freeze_keeps fz dc step h.laws l (scope_wall_step hp i (hs hk)) (h.kills hk)
  · intro T _ _ m act
    obtain ⟨n, act', e⟩ := h.mark act
    obtain ⟨n', ml, e', cv, lin⟩ :=
      freeze_mark fz dc step h.laws l (chart_dom_leftClosed g p) act'.laws
    exact ⟨n', ⟨ml, lin act'.linear, cv act'.cover⟩, MarkIntertwine.trans e e'⟩
  · intro C' F _ _ V z lv kills hom
    obtain ⟨a, ah, ea⟩ := h.lift F lv kills hom
    obtain ⟨a', ah', ea'⟩ := freeze_lift (Freeze.map F fz dc (WallLaws.typed h.laws)
      (WallLaws.typed l)) dc step (WallLaws.map F h.laws dc) (WallLaws.map F l dc)
      lv (kills j hm) ah
    refine ⟨a', ah', fun A ha => ?_⟩
    rw [map_arr_compT F ((h.hom.on ha).tgt.trans (fz.toHom.on ha).src.symm),
      ← Arr.comp_assoc, ea' ha, ea ha]

theorem exists_frozen [C.Ranked] [C.Coker] (hp : g.Scope p) (hb : (WallDom.rat p).Valid b)
    (std : DiagShifted W (g.l ∪ p) (scale g.l i * c) b) (hs : s ⊆ g.l) :
    ∃ D q, Frozen g p i s b c W D q := by
  induction s using Finset.induction with
  | empty => exact ⟨_, _, empty hp hb std⟩
  | insert j s hj ih =>
    obtain ⟨hj', hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨_, _, h⟩ := ih hs'
    exact insertOne h hp hb hs' (Finset.mem_sdiff.mpr ⟨hj', hj⟩)

end Frozen

/-! ## 3. Batch of frozen diagonal systems -/

structure Batch {C : Sheet} [C.Length] (g : Chart) (p : Finset ℕ) (W : ℕ → WallRep C ℤ) where
  scope : g.Scope p
  b : HMat ℕ
  valid : (WallDom.rat p).Valid b
  c : ℝ
  std (i : ℕ) : DiagShifted (W i) (g.l ∪ p) (scale g.l i * c) b
  D : ℕ → WallRep C ℤ
  q : ℕ → HMat ℕ → C.Arr
  frozen (i : ℕ) : Frozen g p i g.l b c (W i) (D i) (q i)

namespace Batch

variable {C : Sheet} [C.Length] {g : Chart} {p : Finset ℕ} {W : ℕ → WallRep C ℤ}

theorem build [C.Ranked] [C.Coker] (hp : g.Scope p) {b : HMat ℕ}
    (hb : (WallDom.rat p).Valid b) {c : ℝ}
    (std : ∀ i, DiagShifted (W i) (g.l ∪ p) (scale g.l i * c) b) :
    Nonempty (Batch g p W) := by
  choose D q fz using fun i => Frozen.exists_frozen hp hb (std i) (Finset.Subset.refl g.l)
  exact ⟨⟨hp, b, hb, c, std, D, q, fz⟩⟩

theorem build_std [C.Ranked] [C.Coker] (hp : g.Scope p)
    (std : ∀ i, (W i).IsRat (g.l ∪ p) (scale g.l i)) :
    Nonempty (Batch g p W) := by
  refine build hp (WallDom.valid_zero p) (c := 1) fun i =>
    ⟨(std i).laws, (std i).cover, fun ha => ?_⟩
  rw [(std i).rk ha, mul_one, zero_add]

variable (B : Batch g p W) {A : HMat ℕ}

theorem rank (i : ℕ) (ha : (g.dom p).Valid A) :
    ((B.D i).X A).rk = B.c * ((B.b + A.pull g.fold).restr p).detP := by
  rw [(B.frozen i).rank ha, sdiff_self, Finset.bot_eq_empty, Finset.empty_union,
    hmat_add_restr, g.restr_pull_J B.scope.upper, ← hmat_add_restr]
  simp [scale]

theorem strip_rank (i : ℕ) (ha : (WallDom.rat p).Valid A) :
    ((W i).X (chartStrip g A i)).rk = B.c * ((B.b + A).restr p).detP := by
  rw [(B.std i).rk (chartStrip_valid g ha i), chartStrip, add_left_comm,
    mul_comm (scale g.l i) B.c, mul_assoc B.c,
    scale_mul_detP_thin_add B.scope.disj (WallDom.valid_add B.valid ha).1 i]

theorem mono [C.Ranked] (a : Leg g) {t : ℚ} (ht : 0 ≤ t)
    (i : ℕ) (ha : (g.dom p).Valid A) :
    ((B.D i).d (a.wall t i) A).Mono := by
  have step := a.step B.scope ht i
  obtain ⟨u, e⟩ := Conjectures.Bsd.WaveeP347DiagonalChartRefl.coord_profile_det
    (B.scope.lower a.mem) (B.b + A.pull g.fold)
  have prof : WallProfile (B.D i) (g.dom p) A (a.wall t i).v u
      (B.c * ((B.b + A.pull g.fold).restr (p.erase a.k)).detP) := by
    intro s hs
    rw [B.rank i ((chart_dom_closed g p).step' ha step.ray hs)]
    dsimp only [Leg.wall]
    rw [hmat_add_pull, HMat.smul_pull, ← QMat.sq_mul, a.collapse, ← add_assoc, e, ← mul_assoc]
  exact wallMono (prof.growsAt (chart_dom_closed g p))
    (chart_dom_closed g p) (B.frozen i).laws (B.frozen i).cover ha step

/-- Marker on frozen diagonal systems, compatible with input marker. -/
structure Ink {T : SeedC06.Tower} [C.Linear KB] (m : ℕ → MarkMap T C) where
  n : ℕ → MarkMap T C
  orig (i : ℕ) : DiagActs (g.l ∪ p) g.l (W i) (m i)
  acts (i : ℕ) : DiagActs (g.l ∪ p) g.l (B.D i) (n i)
  comm (i : ℕ) : (m i).Intertwine (g.dom p) (WallDom.rat g.l).Valid (n i) (B.q i)

theorem ink {T : SeedC06.Tower} [T.BasicLaws] [C.Linear KB] {m : ℕ → MarkMap T C}
    (ha : ∀ i, DiagActs (g.l ∪ p) g.l (W i) (m i)) :
    Nonempty (B.Ink m) := by
  choose n acts comm using fun i => (B.frozen i).mark (ha i)
  exact ⟨⟨n, ha, acts, comm⟩⟩

end Batch

end Conjectures.Bsd.DiagFirst
