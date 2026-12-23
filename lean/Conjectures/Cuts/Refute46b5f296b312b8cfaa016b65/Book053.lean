import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book048
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book049
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing Transcript Finset
open scoped Classical

namespace Branches

abbrev Slot (m a n : ℕ) := (B m × B a) × B n

abbrev format (m a n b : ℕ) := Fmt.pi (fun _ : Slot m a n => Format.addr b)

variable {I J A : Type} [Fintype A] {b : ℕ}
    (row : I ↪ J) (hb : Fintype.card A ≤ 2 ^ b)

def selector : Transcript.Selector (I → A) (J → B b) where
  write f := Function.extend row (fun i => Fin.castLE hb (Fintype.equivFin A (f i))) (fun _ => 0)
  read x :=
    if h : (∀ i, (x (row i)).val < Fintype.card A) ∧ (∀ j ∉ Set.range row, x j = 0) then
      some (fun i => (Fintype.equivFin A).symm ⟨(x (row i)).val, h.1 i⟩) else none
  valid x f := by
    constructor
    · split
      · rename_i h
        intro he
        cases Option.some.inj he
        funext j
        by_cases hj : j ∈ Set.range row
        · obtain ⟨i, rfl⟩ := hj
          rw [row.injective.extend_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Function.extend_apply' _ _ _ hj, h.2 j hj]
      · simp
    · rintro rfl
      split
      · congr 1
        funext i
        apply (Fintype.equivFin A).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [row.injective.extend_apply, Fin.val_castLE]
      · rename_i h
        exfalso
        apply h
        exact ⟨fun i => by rw [row.injective.extend_apply]; exact (Fintype.equivFin A (f i)).isLt,
          fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem write_at (f : I → A) (i : I) :
    (selector row hb).write f (row i) = Fin.castLE hb (Fintype.equivFin A (f i)) :=
  by simp only [selector, row.injective.extend_apply]

theorem write_pad (f : I → A) (j : J) (hj : j ∉ Set.range row) :
    (selector row hb).write f j = 0 := by simp only [selector, Function.extend_apply' _ _ _ hj]

def valid (N : ℕ) (mark : Bool) (x : B b) : Prop :=
  if mark then x.val < N else x = 0

theorem valid_iff (mask : J → Bool) (hm : ∀ j, mask j = true ↔ j ∈ Set.range row)
    (x : J → B b) :
    ((selector row hb).read x).isSome ↔ ∀ j, valid (Fintype.card A) (mask j) (x j) := by
  unfold selector
  dsimp only
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro j
    unfold valid
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := (hm j).mp hj
      exact h.1 i
    · exact h.2 j (mt (hm j).mpr hj)
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hx
    apply h
    constructor
    · intro i
      simpa only [valid, ite_eq_left ((hm _).mpr ⟨i, rfl⟩)] using hx (row i)
    · intro j hj
      simpa only [valid, ite_eq_right (mt (hm j).mp hj)] using hx j

def test (F : Type) [Field F] (N : ℕ) (mark : Bool) (x : B b) : F :=
  if valid N mark x then 1 else 0

theorem guard [Fintype J] (F : Type) [Field F] (mask : J → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range row) (x : J → B b) :
    (∏ j, test F (Fintype.card A) (mask j) (x j)) = ((selector row hb).read x).elim 0 (fun _ => 1) := by
  have hv := valid_iff row hb mask hm x
  cases hr : (selector row hb).read x with
  | some f =>
    have ht := hv.mp (by simp [hr])
    simp [test, ht]
  | none =>
    have ht := mt hv.mpr (show ¬((selector row hb).read x).isSome by simp [hr])
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

variable {F : Type} [Field F] (P : Gadget F)

abbrev Tag := Fin P.copies × ↥P.shapes

def read (x : B b) : ChoiceTag P :=
  if h : x.val < Fintype.card (Tag P) then some ((Fintype.equivFin (Tag P)).symm ⟨x.val, h⟩) else none

theorem read_write (hb : Fintype.card (Tag P) ≤ 2 ^ b) (f : I → Tag P) (i : I) :
    read P ((selector row hb).write f (row i)) = some (f i) := by
  rw [write_at]
  unfold read
  simp only [Fin.val_castLE, Fin.is_lt, dite_eq_left, Fin.eta, Equiv.symm_apply_apply]

end Branches

namespace Scheme.Posting
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

def placeGroup : G.V × Cell a ↪ B S.m × B a := p.host.prodMap (cellIndex a).toEmbedding

def seats : m.items ↪ Branches.Slot S.m a (h - a + S.e) :=
  (p.chart hu a ha g m ctl).marked.trans ((p.placeGroup a).prodMap (.refl _))

theorem seats_iff (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (live : ∀ v j, mask (p.placeGroup a v, j) = (Match.rows (p.records a ha g m.color v)).control.1 j)
    (pad : ∀ v ∉ Set.range (p.placeGroup a), ∀ j, mask (v, j) = false)
    (j : Branches.Slot S.m a (h - a + S.e)) :
    mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl) := by
  let c := p.chart hu a ha g m ctl
  rcases j with ⟨v, j⟩
  constructor
  · intro hm
    have hv : v ∈ Set.range (p.placeGroup a) := by
      by_contra hn
      rw [pad v hn j] at hm
      cases hm
    obtain ⟨w, rfl⟩ := hv
    rw [live] at hm
    obtain ⟨i, hi⟩ := (c.marks (w, j)).mp hm
    exact ⟨i, congrArg (fun t => (p.placeGroup a t.1, t.2)) hi⟩
  · rintro ⟨i, hi⟩
    rw [← hi]
    change mask (p.placeGroup a (c.marked i).1, (c.marked i).2) = true
    rw [live]
    exact (c.marks _).mpr ⟨i, rfl⟩

variable (P : Gadget F) {b : ℕ} (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def branches : Transcript.Selector (g.Choice m P) (Branches.format S.m a (h - a + S.e) b).obj :=
  Branches.selector (p.seats hu a ha g m ctl) hb

theorem read_branch (i : g.Choice m P) (j : m.items) :
    Branches.read P ((p.branches hu a ha g m ctl P hb).write i (p.seats hu a ha g m ctl j)) =
      some (i j) :=
  Branches.read_write _ P hb i j

theorem guard_branch (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl))
    (word : (Branches.format S.m a (h - a + S.e) b).obj) :
    (∏ j, Branches.test F (Fintype.card (Branches.Tag P)) (mask j) (word j)) =
      ((p.branches hu a ha g m ctl P hb).read word).elim 0 (fun _ => 1) :=
  Branches.guard _ hb F mask hm word

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

abbrev Occurrence := u.H.V × Cell (h - a)
abbrev CheckRow (o : u.Occurrence) := History.Subround.CheckRow u.g u.m o

def checkName (o : u.Occurrence) : u.CheckRow o ↪ Lex (Bool × B S.e) where
  toFun j := toLex (j.val.2, u.q.stub j.val.1.val j.val.2)
  inj' := by
    rintro ⟨⟨e, s⟩, he⟩ ⟨⟨f, t⟩, hf⟩ h
    obtain ⟨rfl, hk⟩ := Prod.mk.inj (toLex.injective h)
    have hv := Prod.mk.inj (he.trans hf.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (u.q.separate _ _ _ hv.1 hv.2 hk)) rfl)

theorem check_size (o : u.Occurrence) : Fintype.card (u.CheckRow o) ≤ 2 ^ (S.e + 1) := by
  let f := (u.checkName o).trans ofLex.toEmbedding
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ'] using
    Fintype.card_le_of_injective f f.injective

def checkOrder (o : u.Occurrence) : Fin (Fintype.card (u.CheckRow o)) ≃ u.CheckRow o :=
  let s := univ.map (u.checkName o)
  let f : u.CheckRow o ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => (u.checkName o).injective (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  (s.orderIsoOfFin (by simp [s])).toEquiv.trans f.symm

theorem check_index (o : u.Occurrence) (i : u.CheckRow o) :
    ((u.checkOrder o).symm i).val =
      @List.idxOf _ instBEqOfDecidableEq (u.checkName o i) (univ.map (u.checkName o)).sort := by
  let s := univ.map (u.checkName o)
  have hc : s.card = Fintype.card (u.CheckRow o) := by simp [s]
  exact orderIsoOfFin_symm_apply s hc ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩

def loop (e : u.H.E) : Bool :=
  decide (u.g.route u.m u.col (u.H.src e) (u.H.ix e) = u.g.route u.m u.col (u.H.dst e) (u.H.ix e))

def checkTips {o : u.Occurrence} (i : u.CheckRow o) := u.q.tip u.g u.m u.col i.val.1.val

def checkPtr {o : u.Occurrence} (i : u.CheckRow o) :=
  check (b := P.b) (u.checkTips i) (u.loop i.val.1.val) i.val.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}
  (same : u.Same v n) (hn : 4 ≤ n)
  {x : u.Occurrence} {y : v.Occurrence}
  (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
  (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)

include same hn hx hy hs

private theorem check_match (i : u.CheckRow x) :
    ∃ j : v.CheckRow y, u.checkName x i = v.checkName y j ∧
      i.val.2 = j.val.2 ∧ u.checkTips i = v.checkTips j ∧
      u.loop i.val.1.val = v.loop j.val.1.val := by
  obtain ⟨⟨e, b⟩, hi⟩ := i
  let r := u.c.row e.val
  let w := same.agree.restrict hn
  have he : u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val) = u.v :=
    (congrArg (fun t : u.Occurrence => u.g.route u.m u.col t.1 t.2) hi).trans hx
  have win : r.1 ∈ u.env.issuers := by
    have h := u.q.window_end u.g u.m u.col e.val b
    have ht : (u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val)).1 = u.v.1 :=
      congrArg Prod.fst he
    exact (congrArg (fun v => u.H.src e.val ∈ u.q.neighborhood v) ht).mp h
  obtain ⟨p, _, rel⟩ := Window.Related.issuers (β := v.env) win
  have unt : Match.untouched v.env.data (p, r.2) = true :=
    (w.untouched rel r.2).symm.trans ((u.c.untouched_iff r).mpr ⟨e, rfl⟩)
  obtain ⟨f, hf⟩ := (v.c.untouched_iff (p, r.2)).mp unt
  have tip (s : Bool) : u.q.tip u.g u.m u.col e.val s = v.q.tip v.g v.m v.col f.val s := by
    have h := w.tip rel (by decide) u.col r.2 s
    have h' : u.env.tip u.col r.1 r.2 s = v.env.tip v.col (v.c.row f.val).1 (v.c.row f.val).2 s := by
      rw [hf, ← same.layout]
      exact h
    exact (u.p.tip_eq u.hu a u.ha u.g u.m u.ctl u.col e.val s).trans
      (h'.trans (v.p.tip_eq v.hu a v.ha v.g v.m v.ctl v.col f.val s).symm)
  have loc (s : Bool) : Window.Names u.env v.env
      (u.c.site (u.g.route u.m u.col (Scheme.side u.H e.val s) (u.H.ix e.val)))
      (v.c.site (v.g.route v.m v.col (Scheme.side v.H f.val s) (v.H.ix f.val))) := by
    have h' : Window.Names u.env v.env (oldAt u.env.nav u.env.data u.col r s)
        (oldAt v.env.nav v.env.data v.col (v.c.row f.val) s) := by
      rw [hf, ← same.layout]
      exact w.oldAt rel u.col r.2 s
    exact (u.p.oldAt_eq u.hu a u.ha u.g u.m u.ctl u.i e.val s) ▸
      (v.p.oldAt_eq v.hu a v.ha v.g v.m v.ctl v.i f.val s) ▸ h'
  have center : Window.Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨Window.related_root.widen (by decide), same.key⟩
  have hf' := v.c.site.injective ((w.identical (loc b) center).mp (congrArg u.c.site he))
  have hh : (Scheme.side v.H f.val b, v.H.ix f.val) = y := by
    have hstamp := (congrArg Prod.fst (tip b)).symm.trans
      ((congrArg (u.q.stamp u.g u.m u.col) hi).trans hs)
    have ha : v.H.anchor v.g v.m v.col (Navigation.stubAtom v.g v.m f.val b) =
        v.H.anchor v.g v.m v.col (.inr (.inr y)) := hf'.trans hy.symm
    have ha' := v.q.atom_unique v.g v.m v.col ha (congrArg (checker (w := S.e)) hstamp)
    exact Sum.inr.inj (Sum.inr.inj ha')
  refine ⟨⟨(f, b), hh⟩, ?_, rfl, funext tip, ?_⟩
  · exact congrArg (fun t : Tip S.d S.e (h - a) => toLex (b, t.2)) (tip b)
  · have heq := w.identical (loc false) (loc true)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at heq
    exact decide_eq_decide.mpr heq

private theorem check_names : univ.map (u.checkName x) = univ.map (v.checkName y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    obtain ⟨j, hj, _⟩ := check_match same hn hx hy hs i
    exact mem_map.mpr ⟨j, mem_univ _, hj.symm⟩
  · intro ht
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    obtain ⟨i, hi, _⟩ := check_match same.symm hn hy hx hs.symm j
    exact mem_map.mpr ⟨i, mem_univ _, hi.symm⟩

theorem Same.checkCount : Fintype.card (u.CheckRow x) = Fintype.card (v.CheckRow y) := by
  simpa only [card_map, card_univ] using congrArg Finset.card (check_names same hn hx hy hs)

theorem Same.check_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    let t := u.checkOrder x i
    let t' := v.checkOrder y j
    t.val.2 = t'.val.2 ∧ u.checkTips t = v.checkTips t' ∧ u.loop t.val.1.val = v.loop t'.val.1.val := by
  obtain ⟨t, ht, hh⟩ := check_match same hn hx hy hs (u.checkOrder x i)
  have hij : (v.checkOrder y).symm t = j := by
    apply Fin.ext
    rw [v.check_index, ← check_names same hn hx hy hs, ← ht, ← u.check_index, Equiv.symm_apply_apply, he]
  rwa [(v.checkOrder y).symm_apply_eq.mp hij] at hh

theorem Same.checkPtr_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    u.checkPtr (u.checkOrder x i) = v.checkPtr (v.checkOrder y j) := by
  obtain ⟨a, b, c⟩ := same.check_eq hn hx hy hs i j he
  simp only [checkPtr, a, b, c]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Match Window Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

private theorem locate_party (i : u.m.items) (j : Fin 6) :
    let r := u.c.marked i
    readPath u.env.nav r.1 (localParties u.env.nav u.env.data u.col r.1 r.2 j) =
      u.c.site (u.g.party u.m u.col i j) := u.c.gadget u.col i j

private theorem local_tips (i : u.m.items) :
    u.q.tips u.g u.m u.col i = u.env.tips u.col (u.c.marked i).1 (u.c.marked i).2 :=
  u.p.tips_eq u.hu a u.ha u.g u.m u.ctl u.col i

variable {u} {v : State S P a h z Δ D k B'}

private theorem Same.center (e : u.Same v n) : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
  ⟨related_root.widen (by decide), e.key⟩

theorem Same.gadget (e : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩))) :
    u.i i = v.i j ∧ r = t ∧ u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col j ∧
      ∀ t, Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
        (v.c.site (v.g.party v.m v.col j t)) := by
  have he : r = t := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj hk).2))).2
  subst t
  let row := u.c.marked i
  have hr : row.1 ∈ u.env.issuers := by
    change u.H.src i.val ∈ u.q.neighborhood u.v.1
    have ht : u.H.src i.val ∈ u.q.neighborhood (u.g.party u.m u.col i r).1 :=
      u.q.window_party u.g u.m u.col i r
    rwa [hu] at ht
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) hr
  have a := e.agree.restrict hn
  obtain ⟨hd, _, hs⟩ := a.records hw (by decide)
  have hm : (rows (u.env.data row.1)).control.1 row.2 = true := (u.c.marks row).mpr ⟨i, rfl⟩
  rw [hd] at hm
  obtain ⟨f, hf⟩ := (v.c.marks (w, row.2)).mp hm
  have selector : u.i i = v.i f := by
    have he := congrArg (fun t => t.2 row.2) hs
    change u.selector row = v.selector (w, row.2) at he
    rw [← hf] at he
    exact Option.some.inj ((u.selected i).symm.trans (he.trans (v.selected f)))
  have tips : u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col f := by
    rw [local_tips, local_tips, hf, e.layout]
    exact a.tips hw (by decide) _ _
  have dest (t : Fin 6) : Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
      (v.c.site (v.g.party v.m v.col f t)) := by
    rw [← u.locate_party, ← v.locate_party, hf, e.layout]
    exact a.gadget hw _ _ _
  have hl : v.g.party v.m v.col f r = v.v :=
    v.c.site.injective ((a.identical (dest r) e.center).mp (congrArg u.c.site hu))
  have hkey : v.q.atomKey v.g v.m v.col (.inr (.inl ⟨f, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, r⟩)) := by
    refine (v.q.atom_party v.g v.m v.col f r).trans (Eq.trans ?_
      ((u.q.atom_party u.g u.m u.col i r).symm.trans hk))
    exact congrArg₂ (fun c t => Navigation.Emission.party c t r) e.layout.symm tips.symm
  have eq : f = j := by
    have he := v.q.atom_unique v.g v.m v.col (i := .inr (.inl ⟨f, r⟩)) (j := .inr (.inl ⟨j, r⟩))
      (hl.trans hv.symm) hkey
    exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj he))
  subst j
  exact ⟨selector, rfl, tips, dest⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Branches

open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u b : ℕ} {L : Set (Table F)}

abbrev Marked (J : Type) [Fintype J] (b : ℕ) := Fmt.pi (fun _ : J => Side.Entry b)

def charge (b : ℕ) := 32 * 2 ^ (2 * b + 2)

private theorem one (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Side.Entry b) (Side.Entry b) id (fun q => test F N q.1 q.2) (charge b) := by
  intro a c i j
  let : DecidableEq (Side.Entry b).obj := Classical.typeDecidableEq _
  let k (x : Val a) (y : Val c) :=
    let q := view (Side.Entry b) i x
    if q = view (Side.Entry b) j y then test F N q.1 q.2 else 0
  obtain ⟨s, hs, hb⟩ := Net.dense a c k
  obtain ⟨t, ht, hw⟩ := hs.includeWide (L := L) hu
  refine ⟨t, ht.trans ?_, hw⟩
  have hi := Fintype.card_congr i
  have hj := Fintype.card_congr j
  rw [card_slots] at hi hj
  have he : (Side.Entry b).width = 1 + b := by simp [Side.Entry]
  change Fintype.card (Side.Entry b).pins = _ at he
  rw [show wd a + wd c = 2 * b + 2 by omega] at hb
  unfold charge
  omega

theorem check {J : Type} [Fintype J] (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Marked J b) (Marked J b) id (fun x => ∏ j, test F N (x j).1 (x j).2)
      (Fintype.card J * charge b) := by
  have hw := Kernel.family (fun _ : J => one (L := L) (b := b) hu N)
  rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hw
  unfold Action
  convert hw using 1
  funext x y
  by_cases h : x = y
  · subst y; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [id_eq, ite_eq_right h]
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Branches
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Packing History.Subround Navigation.Emission Spectral.Tensor
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private def rolePtr {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) (r : History.Role P) : r.Port → Bool × Navigation.SpanKey d w l P.b
  | .inl p => (true, demand (tips p.val.1 p.val.2) p.val.2)
  | .inr p => pointer col tips (.inl (p.val.1, p.val.2.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.val.1)).trans
        (P.cost _ r.1.2.property).le))) (loop p.val.1) (r.side p)

private def roleLoop (i : u.m.items) (q : Fin 8) :=
  decide (u.g.party u.m u.col i (sixPair q).1 = u.g.party u.m u.col i (sixPair q).2)

private theorem role_key (i : u.m.items) (j : Fin 6)
    (hv : u.g.party u.m u.col i j = u.v) (q : (role u.g u.m P u.i i j).Port) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i j hv q) =
      rolePtr u.col (u.q.tips u.g u.m u.col i) (u.roleLoop i) (u.i i, j) q := by
  cases q with
  | inl q =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      ((match_demand u.g u.m P u.i i j q).trans hv)
  | inr q =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (match_site u.g u.m P u.i u.v i j hv q)).trans ?_
    simp only [rolePtr, roleLoop, roleEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private theorem checker_key (o : u.Occurrence) (hv : u.g.route u.m u.col o.1 o.2 = u.v)
    (i : Fin (Fintype.card (u.CheckRow o))) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v o hv (u.checkOrder o) (i, t)) =
      u.checkPtr (u.checkOrder o i) t := by
  cases t with
  | none =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_demand u.g u.m P u.i u.v o hv (u.checkOrder o i))
  | some t =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_site u.g u.m P u.i u.v o hv (u.checkOrder o i) t)).trans ?_
    simp only [checkPtr, check, checkTips, loop, checkEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    apply congrArg (fun d => pointer false (fun _ => u.checkTips (u.checkOrder o i))
      (.inr t) d (u.checkOrder o i).val.2)
    exact decide_eq_decide.mpr Iff.rfl

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.check_key (same : u.Same v n) (hn : 4 ≤ n) {x : u.Occurrence} {y : v.Occurrence}
    (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
    (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)
    (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v x hx (u.checkOrder x) (i, t)) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (checkLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v y hy (v.checkOrder y) (j, t)) := by
  rw [checker_key, checker_key, same.checkPtr_eq hn hx hy hs i j he]

private theorem rolePtr_eq {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) {r s : History.Role P} (h : r = s)
    {q : r.Port} {t : s.Port} (he : HEq q t) :
    rolePtr col tips loop r q = rolePtr col tips loop s t := by
  subst s
  rw [eq_of_heq he]

theorem Same.match_key (same : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩)))
    (q : (role u.g u.m P u.i i r).Port) (w : (role v.g v.m P v.i j t).Port) (he : HEq q w) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i r hu q) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (matchLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v j t hv w) := by
  obtain ⟨hi, hj, ht, hl⟩ := same.gadget hn hu hv hk
  have loop : u.roleLoop i = v.roleLoop j := by
    funext a
    have h := (same.agree.restrict hn).identical (hl (sixPair a).1) (hl (sixPair a).2)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at h
    exact decide_eq_decide.mpr h
  rw [role_key, role_key, loop, ht, same.layout]
  exact rolePtr_eq _ _ _ (Prod.ext hi hj) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def oldTag (w : u.G.diagram.V) :=
  ((u.r (u.p.vertex w).1).2 (u.p.vertex w).2.1, (u.p.vertex w).2.2)

private theorem tag_value (w : u.G.diagram.V) :
    let t := u.H.units.place w
    u.oldTag w = ((u.env.extra t.1).1 (cellIndex _ t.2), 0) := by
  let r := u.G.units.place w
  rw [oldTag, u.p.vertex_eq]
  change ((u.r (u.p.host r.1)).2 (u.p.block r.2), 0) =
    ((u.r (u.p.host r.1)).2 (u.p.block ((splitCell a u.ha).symm
      (ancestor u.ha r.2, (cellIndex _).symm (cellIndex _ (suffix a r.2))))), 0)
  rw [Equiv.symm_apply_apply, show (ancestor u.ha r.2, suffix a r.2) = splitCell a u.ha r.2 from rfl,
    Equiv.symm_apply_apply]

variable {u} {v : State S P a h z Δ D k B'}

theorem related_occurrence {l : u.H.V × Cell (h - a)} {r : v.H.V × Cell (h - a)}
    (hu : u.g.route u.m u.col l.1 l.2 = u.v) (hv : v.g.route v.m v.col r.1 r.2 = v.v)
    (he : u.q.stamp u.g u.m u.col l = v.q.stamp v.g v.m v.col r) :
    Window.Related u.env v.env 1 l.1 r.1 ∧ l.2 = r.2 := by
  refine ⟨?_, (cellIndex _).injective (Prod.mk.inj he).2⟩
  have he₁ := u.q.recover_reverse u.g u.m u.col l.1 l.2
  have he₂ := v.q.recover_reverse v.g v.m v.col r.1 r.2
  let j := (u.q.stamp u.g u.m u.col l).1
  have h₁ : j.elim u.env.root (u.env.nav u.env.root) = l.1 := by
    exact (congrArg (fun v => u.q.recover v.1 j) hu.symm).trans he₁
  have h₂ : j.elim v.env.root (v.env.nav v.env.root) = r.1 := by
    change v.q.recover v.v.1 ((u.q.stamp u.g u.m u.col l).1) = _
    rw [he]
    exact (congrArg (fun w => v.q.recover w.1 (v.q.stamp v.g v.m v.col r).1) hv.symm).trans he₂
  rw [←h₁, ←h₂]
  cases j
  · exact Window.related_root.widen (by decide)
  · exact Window.related_root.next _

theorem Same.oldTag (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j)) :
    u.oldTag i = v.oldTag j := by
  obtain ⟨hr, hb⟩ := related_occurrence (l := u.H.units.place i) (r := v.H.units.place j)
    hu hv (congrArg Prod.fst hk)
  have h := (e.agree.records hr (by omega)).2.2
  rw [tag_value, tag_value, h, hb]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def checkTag (o : u.Occurrence) : B (S.e + 2) :=
  ⟨Fintype.card (u.CheckRow o), (u.check_size o).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def kind : u.H.Atom u.g u.m → History.Kind S P (S.e + 2)
  | .inl v => .inl (u.oldTag v)
  | .inr (.inl ⟨i, j⟩) => .inr (.inl (u.i i, j))
  | .inr (.inr v) => .inr (.inr (u.checkTag v))

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring History History.Subround Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ)

def inherited := ∑ i : (Receipt P u.H u.g u.m u.i u.v), Kind.carried S P ((S.e + 2)) o (u.kind i.val)

theorem inherited_le (mass : u.H.V × Cell (h - a) → ℝ) (hm : ∀ p, 0 ≤ mass p)
    (hc : ∀ v, 0 < u.G.diagram.arity v →
      (Dense.used (o (u.oldTag v).1).val : ℝ) ≤ mass (u.H.units.place v)) :
    (u.inherited o : ℝ) ≤ push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v := by
  apply u.H.carried_size u.g u.m u.col u.v u.q.one mass hm
  rintro ⟨v | (j | q), hv⟩
  · exact hc v (u.H.receipts_live _ _ _ _ _ hv)
  · simp [kind, HostNet.previous]
  · simp [kind, HostNet.previous]

theorem stored {m e d s n l : ℕ} (p : Packed (Receipt P u.H u.g u.m u.i u.v) (Hidden u.g u.m P u.i u.v) e (S.ℓ + Kind.width S P ((S.e + 2))) s n)
    (ha : ∀ i, p.tag i = Kind.names S P ((S.e + 2)) o (u.kind i.val)) (ix : (Receipt P u.H u.g u.m u.i u.v) ↪ B m) (f : (Hidden u.g u.m P u.i u.v) ↪ B e)
    (hl : Post.bookkeeping m e s n S.ℓ (Kind.width S P ((S.e + 2))) + u.inherited o ≤ l)
    (v : (Post.record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode ix f)) :
    Dense.unpack l v.2.2 = p.encode ix f ∧
    Dense.used (Post.order d e n l ((Post.record d e n (.addr l)).serial v)).val ≤
      (Post.headerFmt d e n).width + Post.bookkeeping m e s n S.ℓ (Kind.width S P ((S.e + 2))) + u.inherited o :=
  Post.stored_length S P o p ix f _ (funext ha) le_rfl hl v hv

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.kind (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j) :
    u.kind i = v.kind j := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (e.oldTag hn hu hv hk)
  · obtain ⟨h₁, h₂, _⟩ := e.gadget hn hu hv hk
    exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h₁ h₂)
  · have he := e.checkCount hn hu hv (congrArg Prod.fst hk)
    exact congrArg (fun p => Sum.inr (Sum.inr p)) (show u.checkTag i = v.checkTag j from Fin.ext he)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History.Subround Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}

def Navigation.Emission.oldPointer {h b : ℕ} (S : Scheme F) (label : B S.ℓ × B S.k)
    (t : Stamp S.d h) (j : B S.e) : Bool × Navigation.SpanKey S.d S.e h b :=
  let A := S.decode label.1
  if A.peer label.2 j = none then (false, exterior t j)
  else (true, demand (t, j) (A.direction label.2 j))

namespace State

variable {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private theorem origin_key (w : u.G.diagram.V) (j : B S.e)
    {t : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    (ht : u.p.Origin a u.ha u.g u.m u.i u.v w j t) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v t =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j := by
  have peer : (S.decode (u.oldTag w).1).peer (u.oldTag w).2 j = none ↔
      S.peer u.r (u.p.vertex w, j) = none := by simp [oldTag, Scheme.peer, Scheme.pattern]
  unfold oldPointer
  cases ht with
  | outside q hq he =>
    have h := q.property.2
    rw [hq] at h
    rw [ite_eq_left (peer.mpr h)]
    erw [u.q.portKey_exterior P u.g u.m u.i u.p.toPresentation u.v q he, hq]
    rfl
  | inside e t he hs =>
    have h : S.peer u.r (u.p.vertex w, j) ≠ none := by
      rw [← he]
      unfold Scheme.Posting.span Scheme.peer
      rw [u.p.link]
      simp
    have d : (S.decode (u.oldTag w).1).direction (u.oldTag w).2 j = t := by
      change S.direction u.r (u.p.vertex w, j) = t
      rw [← he]
      exact u.p.dir e t
    have entry : u.q.stub e t = j := congrArg Prod.snd he
    rw [ite_eq_right (mt peer.mp h), d]
    erw [u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v e t hs]
    change (true, demand (u.q.stamp u.g u.m u.col (Scheme.side u.H e t, u.H.ix e), u.q.stub e t) t) = _
    erw [entry, u.p.station_place a u.ha w he]

theorem oldMap_key (w : u.G.diagram.V)
    (hw : u.H.anchor u.g u.m u.col (.inl w) = u.v) (j : B S.e)
    (hj : 0 < S.width u.r (u.p.vertex w, j)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz).slot j hj) =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j :=
  u.origin_key w j (u.p.station_origin a u.ha u.g u.m u.i u.v w hw j hj)

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.oldMap_key (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j))
    (s : B S.e) (hi : 0 < S.width u.r (u.p.vertex i, s)) (hj : 0 < S.width v.r (v.p.vertex j, s)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v i hu u.hz).slot s hi) =
    v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
      ((v.p.oldMap a v.ha v.g v.m v.i v.v j hv v.hz).slot s hj) := by
  have hs : u.q.stamp u.g u.m u.col (u.H.units.place i) =
      v.q.stamp v.g v.m v.col (v.H.units.place j) := congrArg Prod.fst hk
  rw [u.oldMap_key, v.oldMap_key, e.oldTag hn hu hv hk, hs]

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev borderKey (i : u.p.toPresentation.BorderSpan) :=
  Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q (.inl i)

abbrev relativePointer (i : u.p.toPresentation.BorderSpan) :=
  (u.q.stamp u.g u.m u.col (u.H.units.place i.val.1), i.val.2)

abbrev predecessor (i : u.p.toPresentation.BorderSpan) :=
  ((u.relativePointer i).1.1, (u.p.vertex i.val.1).2.1, i.val.2)

private theorem group_node (p : List (B S.d)) : (u.env.node p).2 = u.v.1.2 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {i : u.p.toPresentation.BorderSpan} {j : v.p.toPresentation.BorderSpan}

theorem relativePointer_eq (he : u.borderKey i = v.borderKey j) :
    u.relativePointer i = v.relativePointer j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact Prod.ext (congrArg (fun x => x.1.1) hk) hs

theorem Same.exterior (e : u.Same v n) (hn : 4 ≤ n)
    (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j) :
    u.p.toPresentation.borderWidth i = v.p.toPresentation.borderWidth j ∧
      S.direction u.r (u.p.vertex i.val.1, i.val.2) = S.direction v.r (v.p.vertex j.val.1, j.val.2) := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  have ht := e.oldTag hn hu hv (congrArg Prod.fst hk)
  exact ⟨congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).width t.2 s) ht hs,
    congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).direction t.2 s) ht hs⟩

variable (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
  (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j)
include hu hv he

theorem predecessor_eq (hg : u.v.1.2 = v.v.1.2) (hb : u.p.block = v.p.block) :
    u.predecessor i = v.predecessor j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (relativePointer_eq he)
  obtain ⟨⟨p, _, hp, hp'⟩, ht⟩ := related_occurrence hu hv hk
  have ha : (u.H.units.place i.val.1).1.2 = (v.H.units.place j.val.1).1.2 :=
    (congrArg Prod.snd hp).symm.trans ((u.group_node p).trans
      (hg.trans ((v.group_node p).symm.trans (congrArg Prod.snd hp'))))
  have hc : (u.G.units.place i.val.1).2 = (v.G.units.place j.val.1).2 :=
    (splitCell a u.ha).injective (Prod.ext ha ht)
  have hh := congrArg Prod.fst hk
  refine Prod.ext hh (Prod.ext ?_ hs)
  change (u.p.vertex i.val.1).2.1 = (v.p.vertex j.val.1).2.1
  rw [u.p.vertex_eq, v.p.vertex_eq, hb, hc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Packing
open scoped Classical

namespace Window

private theorem node_append {V X : Type} {d h e ℓ : ℕ} (α : Env V X d h e ℓ) (p q : List (B d)) :
    α.node (q ++ p) = ({ α with root := α.node p } : Env V X d h e ℓ).node q := by
  simp only [Env.node, visit, List.foldr_append]

theorem Agree.reroot {V W X : Type} {d h e ℓ n m : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}
    {v : V} {w : W} (h : Agree α β (m + n)) (hr : Related α β n v w) :
    Agree { α with root := v } { β with root := w } m := by
  obtain ⟨p, hp, rfl, rfl⟩ := hr
  have bound (q : List (B d)) (hq : q.length ≤ m) : (q ++ p).length ≤ m + n := by
    rw [List.length_append]; exact Nat.add_le_add hq hp
  constructor
  · intro q r hq hr
    simpa only [node_append] using h.same _ _ (bound q hq) (bound r hr)
  · intro q hq
    simpa only [node_append] using h.data _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.recv _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.extra _ (bound q hq)

end Window

namespace State
open Window Navigation.Emission

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev endAt (t : u.g.Supply u.m P u.i) (s : Bool) :=
  cond s (u.g.contact u.m u.col t).2 (u.g.contact u.m u.col t).1

abbrev nameAt (t : u.g.Supply u.m P u.i) (s : Bool) := u.q.supplyKey u.g u.m u.col P u.i t s

private theorem in_window (t : u.g.Supply u.m P u.i) (s : Bool) (he : u.endAt t s = u.v) :
    (u.c.event P u.i t).1.1 ∈ u.env.issuers := by
  have hw := u.q.window_supply u.g u.m u.col P u.i t s
  change _ ∈ u.q.neighborhood (u.endAt t s).1 at hw
  rw [he] at hw
  rcases t with ⟨t, j, i⟩ | ⟨t, i⟩ <;> exact hw

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}

private theorem Same.matched (e : u.Same v n) (hn : 4 ≤ n)
    (s : u.g.Supply u.m P u.i) (b : Bool) (hs : u.endAt s b = u.v) :
    ∃ t : v.g.Supply v.m P v.i, v.endAt t b = v.v ∧ ∀ c,
      u.nameAt s c = v.nameAt t c ∧ Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
  let A := e.agree.restrict hn
  let j := u.c.event P u.i s
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) (u.in_window s b hs)
  let j' := ((w, j.1.2), j.2)
  have enable := A.enabled hw (fun x i => profileOf P (x.2 i)) j.1.2 j.2
  have ok := (u.c.enabled_iff P u.i (profileOf P ∘ u.selector) u.code j).mpr ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (v.c.enabled_iff P v.i (profileOf P ∘ v.selector) v.code j').mp (enable.symm.trans ok)
  have keys (c) : u.nameAt s c = v.nameAt t c := by
    have H := A.supplies hw (by decide) u.col j.1.2 j.2
    change u.env.supplies u.col j = v.env.supplies u.col j' at H
    refine (u.p.supply_key u.hu a u.ha u.g u.m u.ctl u.i s c).trans ?_
    refine Eq.trans ?_ (v.p.supply_key v.hu a v.ha v.g v.m v.ctl v.i t c).symm
    change supply u.col (u.env.supplies u.col j) j.2 c =
      supply v.col (v.env.supplies v.col (v.c.event P v.i t)) (v.c.event P v.i t).2 c
    rw [ht, H, e.layout]
  have sites (c) : Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
    have hu := u.p.newAt_eq u.hu a u.ha u.g u.m u.ctl u.i s c
    have hv := v.p.newAt_eq v.hu a v.ha v.g v.m v.ctl v.i t c
    change newAt u.env.nav u.env.data u.col j c = u.c.site (u.endAt s c) at hu
    change newAt v.env.nav v.env.data v.col (v.c.event P v.i t) c = v.c.site (v.endAt t c) at hv
    rw [← hu, ← hv, ht, ← e.layout]
    exact A.newAt hw u.col j.1.2 j.2 c
  have root : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  exact ⟨t, v.c.site.injective ((A.identical (sites b) root).mp (congrArg u.c.site hs)),
    fun c => ⟨keys c, sites c⟩⟩

abbrev recenter (u : State S P a h z Δ D k B') (x : Site (u.G.V × Cell a) (h - a)) :=
  { u with v := x }

theorem Same.supply_remote (e : u.Same v n) (hn : 8 ≤ n)
    {s : u.g.Supply u.m P u.i} {t : v.g.Supply v.m P v.i} {b : Bool}
    (hs : u.endAt s b = u.v) (ht : v.endAt t b = v.v) (he : u.nameAt s b = v.nameAt t b) :
    u.nameAt s (!b) = v.nameAt t (!b) ∧
      Related u.env v.env 4 (u.endAt s (!b)).1 (v.endAt t (!b)).1 ∧
      (u.recenter (u.endAt s (!b))).Same (v.recenter (v.endAt t (!b))) 4 := by
  obtain ⟨q, hq, h⟩ := e.matched (by omega) s b hs
  have ha : v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i q b) =
      v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i t b) := by
    have eq := Navigation.supply_anchor (G := v.H) v.g v.m v.col P v.i
    exact (eq q b).trans ((hq.trans ht.symm).trans (eq t b).symm)
  have hqt := v.q.supply_unique v.g v.m v.col P v.i ha ((h b).1.symm.trans he)
  have : q = t := congrArg Prod.fst hqt
  subst q
  obtain ⟨hk, hr, hi⟩ := h (!b)
  exact ⟨hk, hr, (e.agree.restrict hn).reroot (m := 4) hr, e.layout, hi⟩

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State

open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev Faces := Face u.g u.m P u.i u.p.toPresentation
abbrev faceName := Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q
abbrev faceWidth := visibleWidth u.g u.m P u.i u.p.toPresentation z
abbrev localFaces := Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v

variable {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
    {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

abbrev Assignment (hle : Δ ≤ D) (Z : Scheme F) :=
  Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle) Z

variable {hle : Δ ≤ D}

def Ranked {Z : Scheme F} (A : u.Assignment hle Z) : Prop :=
  ∀ w t, (A.seat w t).val = Navigation.index (u.recenter w).lists.2.2 (u.faceName t.val)

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  (e : u.Same v n) (hn : 8 ≤ n) (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (sizeA : u.Faces → B ℓ) (sizeB : v.Faces → B ℓ)
  (hsize : ∀ i j, u.faceWidth i = v.faceWidth j → sizeA i = sizeB j)
  (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
    Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
    α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
  (ha : u.Ranked α) (hb : v.Ranked β)

include ha hb in
private theorem seats {x : Site (u.G.V × Cell a) (h - a)} {y : Site (v.G.V × Cell a) (h - a)}
    (hlist : (u.recenter x).lists = (v.recenter y).lists)
    (i : (u.recenter x).localFaces) (j : (v.recenter y).localFaces)
    (hij : u.faceName i.val = v.faceName j.val) : α.seat x i = β.seat y j := by
  apply Fin.ext
  have hl := congrArg (fun t : Window.Lists S.d S.e (h - a) P.b => t.2.2) hlist
  have hi := ha x i
  have hj := hb y j
  exact hi.trans ((congrArg₂ Navigation.index hl hij).trans hj.symm)

private theorem face_mem (u : State S P a h z Δ D k B') (t : Navigation.SpanKey S.d S.e (h - a) P.b) :
    t ∈ u.lists.2.2 ↔ ∃ i : u.localFaces, u.faceName i.val = t := by
  change t ∈ Finset.univ.map (Navigation.visibleNames P u.H u.g u.m u.i u.p.toPresentation u.v u.q) ↔ _
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rfl

include e hn ha hb in
theorem match_seat (i : u.localFaces) :
    ∃ j : v.localFaces, u.faceName i.val = v.faceName j.val ∧ α.seat u.v i = β.seat v.v j := by
  have hl := e.lists (by omega)
  have hm := (face_mem u _).mpr ⟨i, rfl⟩
  rw [hl] at hm
  obtain ⟨j, hj⟩ := (face_mem v _).mp hm
  exact ⟨j, hj.symm, seats α β ha hb (x := u.v) (y := v.v) hl i j hj.symm⟩

include e hn hsize hindex ha hb

theorem Same.header {i : u.localFaces} {j : v.localFaces}
    (he : u.faceName i.val = v.faceName j.val) : α.header sizeA i.val = β.header sizeB j.val := by
  rcases i with ⟨i | ⟨i, b⟩, hi⟩ <;> rcases j with ⟨j | ⟨j, c⟩, hj⟩
  · obtain ⟨hw, hd⟩ := e.exterior (by omega) hi hj he
    exact Prod.ext (hsize (.inl i) (.inl j) hw) (Prod.ext hd rfl)
  · cases he
  · cases he
  · have key : u.nameAt i.val b = v.nameAt j.val c := Sum.inr.inj he
    have dir := congrArg Prod.fst key
    change b = c at dir
    subst c
    obtain ⟨hk, hr, h⟩ := e.supply_remote hn hi hj key
    have hs := h.lists le_rfl
    let x := u.endAt i.val (!b)
    let y := v.endAt j.val (!b)
    have seat : α.unitSeat i (!b) = β.unitSeat j (!b) := by
      have he : u.faceName (.inr (i, !b)) = v.faceName (.inr (j, !b)) := congrArg Sum.inr hk
      exact seats α β ha hb (x := x) (y := y) hs ⟨.inr (i, !b), rfl⟩ ⟨.inr (j, !b), rfl⟩ he
    have idx := hindex x y hr h.key
    change u.endAt i.val b = u.v at hi
    change v.endAt j.val b = v.v at hj
    have heq : α.index ((u.endAt i.val b).1.1, (u.endAt i.val b).2) (x.1.1, x.2) =
        β.index ((v.endAt j.val b).1.1, (v.endAt j.val b).2) (y.1.1, y.2) := by
      rw [hi, hj]
      exact idx
    exact Prod.ext (hsize (.inr (i, b)) (.inr (j, b)) rfl) (Prod.ext rfl (Prod.ext rfl (Prod.ext heq seat)))

theorem Same.fields : α.fields sizeA u.v = β.fields sizeB v.v := by
  funext r
  unfold Allocation.fields
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat e hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (e.header hn α β sizeA sizeB hsize hindex ha hb hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => β.header sizeB t.val) (fun _ => Post.unused) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat e.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def atomMap (j : u.H.Atom u.g u.m) (hj : u.H.anchor u.g u.m u.col j = u.v) :
    AtomMap u.g u.m P u.H.units u.hz u.i u.p.toPresentation u.v (History.kind S P z u.hz (u.kind j)) j :=
  match j, hj with
  | .inl w, hw => u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz
  | .inr (.inl ⟨t, i⟩), ht => matchMap u.g u.m P u.H.units u.i u.p.toPresentation u.v t i ht u.hz
  | .inr (.inr w), hw => checkMap u.g u.m P u.H.units u.i u.p.toPresentation u.v w hw (u.checkOrder w) u.hz

def bundle : Bundle P u.H u.g u.m u.i u.p.toPresentation u.hz u.v (S.e + 2) where
  label t := u.kind t.val
  arg t := u.atomMap t.val ((anchor_eq _).trans (includeAtom u.hz t).property)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k e l s d : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

structure Room (e : ℕ) : Prop where
  budget : Navigation.Budget P u.H Δ k B' e
  contacts : ∀ t, P.b * z ≤ u.H.tetherLoad (u.H.far t)
  floor : ∀ t, z ≤ u.p.toPresentation.borderWidth t

def hiddenSize (old new : B d) (q : Hidden u.g u.m P u.i u.v) : B d :=
  if (u.q.hiddenKey u.g u.m P u.i q.val).isRight then new else old

theorem hiddenSize_spec (old new : B d) (len : B d → ℕ)
    (ho : len old = P.b * z) (hn : len new = z) (q : Hidden u.g u.m P u.i u.v) :
    len (u.hiddenSize old new q) = segmentWidth u.g u.m P u.i z q.val := by
  rcases q with ⟨q|q|q, _⟩
  · exact ho
  · exact ho
  · exact hn

namespace Room
variable {u} (R : u.Room e)

include R in
theorem recenter (x : Site (u.G.V × Cell a) (h - a)) : (u.recenter x).Room e :=
  ⟨R.budget, R.contacts, R.floor⟩

abbrev atoms := u.q.atoms u.g u.m u.i R.budget R.contacts u.v
abbrev hidden := u.q.hidden u.g u.m u.i R.budget u.v
abbrev visible := u.q.visible u.g u.m u.i u.p.toPresentation R.budget R.floor u.v
end Room

def packedCode (R : u.Room e) (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) : (History.code e e l s d).obj :=
  (u.bundle.packed names index R.visible (u.hiddenSize old new)).encode R.atoms R.hidden

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {z : ℕ} {hz : 0 < z}

namespace History

structure Book (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z) where
  ord : B S.ℓ ≃ B S.ℓ
  s : ℕ
  index : ∀ j : Kind S P (S.e + 2), (kind S P z hz j).Span ↪ B s
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  old : len (put (P.b * z)) = P.b * z
  unit : len (put z) = z

namespace Book
variable (b : Book S P z hz)

abbrev names := Kind.names S P (S.e + 2) b.ord
abbrev menu := History.menu (kind S P z hz) b.names b.index b.len
abbrev scheme (m d h e cap : ℕ) := Post.scheme m d h e (.addr cap) b.menu (Dense.unpack (m := e) cap)
abbrev overhead (e : ℕ) := Post.bookkeeping e e b.s b.d S.ℓ (Kind.width S P (S.e + 2))

end Book
end History

namespace State
variable {a h Δ D k e m' d' h' : ℕ} {B' : ℝ} {hle : Δ ≤ D}
    (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e)

abbrev codeAt := u.packedCode r b.names b.index (b.put (P.b * z)) (b.put z)

def data (cap : ℕ) : B cap := Dense.encode cap (u.codeAt b r)

theorem unpack_data (cap : ℕ) (h : b.overhead e + u.inherited b.ord ≤ cap) :
    Dense.unpack cap (u.data b r cap) = u.codeAt b r := by
  apply Dense.unpack_encode
  exact (Post.packed_length S P b.ord _ _ _ _ rfl).trans h

abbrev sizes (j : Face u.g u.m P u.i u.p.toPresentation) :=
  b.put (visibleWidth u.g u.m P u.i u.p.toPresentation z j)

def payload (cap : ℕ) (v : Site u.H.V (h - a)) : B cap :=
  (u.recenter v).data b (r.recenter v) cap

variable (cap : ℕ)
    (A : Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle)
      (b.scheme m' d' h' e cap))

def localRecord : (Post.record d' e b.d (.addr cap)).obj :=
  (true, A.fields (u.sizes b) u.v, u.data b r cap)

abbrev records := A.records (u.sizes b) (u.payload b r cap)

theorem record_at (v : Site u.H.V (h - a)) :
    u.records b r cap A (A.vertex v).1 (A.vertex v).2.1 =
      (u.recenter v).localRecord b (r.recenter v) cap A := A.record_at _ _ _

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Book
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev spanBits := S.e + 2 + Nat.clog 2 (P.b + 1)

private theorem role_card (t : Role P) : Fintype.card t.Port ≤ 4 * (P.b + 1) := by
  have hd : Fintype.card t.Demand ≤ 4 :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hs : Fintype.card t.Supply ≤ ∑ j, t.1.2.val j :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hb := P.cost t.1.2.val t.1.2.property
  change Fintype.card (t.Demand ⊕ t.Supply) ≤ _
  rw [Fintype.card_sum]
  omega

private theorem exists_index (j : Kind S P (S.e + 2)) :
    Nonempty ((kind S P z hz j).Span ↪ B (spanBits S P)) := by
  have h : 2 ^ (S.e + 2) * (P.b + 1) ≤ 2 ^ spanBits S P := by
    rw [spanBits, pow_add 2 (S.e + 2)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hf : 4 ≤ 2 ^ (S.e + 2) := by
    rw [pow_add]
    have hpos : 0 < 2 ^ S.e := by positivity
    omega
  rcases j with t|t|q
  · exact ⟨Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (by unfold spanBits; omega))⟩
  · change Nonempty (t.Port ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (role_card P t).trans ((Nat.mul_le_mul_right _ hf).trans h)
  · change Nonempty (Fin q.val × Option (Fin P.b) ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ q.isLt.le).trans h

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem exists_lengths (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 (P.b * z)) = P.b * z ∧ f.2 (f.1 z) = z ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert z (insert (P.b * z) W))
  have hc : U.card ≤ W.card + 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let e := i.trans (Equiv.swap (i a) 0).toEmbedding
  have he : e a = 0 := Equiv.swap_apply_left _ _
  let len := Function.extend e Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then e ⟨j, h⟩ else 0
  have hu (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dite_eq_left h, len, e.injective.extend_apply]
  have h0 : len 0 = 0 := by
    rw [← he]
    exact e.injective.extend_apply _ _ a
  exact ⟨(put, len), h0, hu _ (by simp [U]), hu _ (by simp [U]), fun j hj => hu j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S P z hz where
  ord := ord
  s := spanBits S P
  index j := Classical.choice (exists_index S P z hz j)
  d := lenBits W
  len := (exists_lengths P z W).choose.2
  put := (exists_lengths P z W).choose.1
  zero := (exists_lengths P z W).choose_spec.1
  old := (exists_lengths P z W).choose_spec.2.1
  unit := (exists_lengths P z W).choose_spec.2.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S P z hz ord W
    b.len (b.put j) = j :=
  (exists_lengths P z W).choose_spec.2.2.2 _ hj

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Book
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

private theorem pair_eq {m n : ℕ} {A : Type} (h : m = n)
    (i : Fin m × A) (j : Fin n × A) (e : HEq i j) : i.1.val = j.1.val ∧ i.2 = j.2 := by
  subst n
  rw [eq_of_heq e]
  exact ⟨rfl, rfl⟩

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.atom_slot (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j)
    (x : (History.kind S P z u.hz (u.kind i)).Span)
    (y : (History.kind S P z v.hz (v.kind j)).Span)
    (he : HEq x y) (hx : 0 < (History.kind S P z u.hz (u.kind i)).width x)
    (hy : 0 < (History.kind S P z v.hz (v.kind j)).width y) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v ((u.atomMap i hu).slot x hx) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v ((v.atomMap j hv).slot y hy) := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · change B S.e at x y
    have eq : x = y := eq_of_heq he
    subst y
    exact e.oldMap_key hn hu hv hk x hx hy
  · exact e.match_key hn hu hv hk x y he
  · have hs := congrArg Prod.fst hk
    have hc := e.checkCount hn hu hv hs
    change Fin (Fintype.card (u.CheckRow i)) × Option (Fin P.b) at x
    change Fin (Fintype.card (v.CheckRow j)) × Option (Fin P.b) at y
    obtain ⟨b, l⟩ := x
    obtain ⟨c, r⟩ := y
    obtain ⟨h₁, h₂⟩ := pair_eq hc (b, l) (c, r) he
    change l = r at h₂
    subst r
    exact e.check_key hn hu hv hs b c h₁ l

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround Navigation Finset
open scoped Classical

private theorem compact_extend {A T K Z : Type} [Fintype A] [Fintype T] [Encodable K] {e : ℕ}
    {f : A ↪ K} {g : T ↪ K} {hf : Fintype.card A ≤ 2 ^ e} {hg : Fintype.card T ≤ 2 ^ e}
    (h : univ.map f = univ.map g) (a : A → Z) (t : T → Z) (base : B e → Z)
    (he : ∀ i j, f i = g j → a i = t j) :
    Function.extend (compact f hf) a base = Function.extend (compact g hg) t base := by
  funext x
  by_cases hx : x ∈ Set.range (compact f hf)
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, _, hj⟩ := mem_map.mp (h ▸ mem_map_of_mem f (mem_univ i))
    rw [(compact f hf).injective.extend_apply, compact_eq (hg := hg) h hj.symm,
      (compact g hg).injective.extend_apply]
    exact he i j hj.symm
  have hy : x ∉ Set.range (compact g hg) := by
    rintro ⟨j, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_map.mp (h.symm ▸ mem_map_of_mem g (mem_univ j))
    exact hx ⟨i, compact_eq h hi⟩
  rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hy]

private theorem extend_slot {F L X Y Z : Type} {s : ℕ} (a : L → History.Atom F)
    (index : ∀ i, (a i).Span ↪ B s) {i j : L} (e : i = j)
    (f : ∀ x, 0 < (a i).width x → X) (g : ∀ y, 0 < (a j).width y → Y)
    (p : X → Z) (q : Y → Z) (x : X) (y : Y) (he : p x = q y)
    (hs : ∀ b c, HEq b c → ∀ h h', p (f b h) = q (g c h')) (t : B s) :
    p (Function.extend (index i) (fun b => if h : 0 < (a i).width b then f b h else x) (fun _ => x) t) =
    q (Function.extend (index j) (fun c => if h : 0 < (a j).width c then g c h else y) (fun _ => y) t) := by
  subst j
  by_cases h : t ∈ Set.range (index i)
  · obtain ⟨b, rfl⟩ := h
    simp only [(index i).injective.extend_apply]
    by_cases hb : 0 < (a i).width b
    · rw [dite_eq_left hb, dite_eq_left hb]
      exact hs _ _ HEq.rfl _ _
    · simpa only [dite_eq_right hb] using he
  simpa only [Function.extend_apply' _ _ _ h] using he

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n e l s d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}

private theorem compact_val {A K : Type} [Fintype A] [Encodable K]
    (f : A ↪ K) (h : Fintype.card A ≤ 2 ^ e) (x : A) :
    (compact f h x).val = Navigation.index (univ.map f) (f x) := rfl

theorem visible_index (R : u.Room e) (x : Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v) :
    (R.visible x).val = Navigation.index u.lists.2.2 (u.q.faceKey P u.H u.g u.m u.i u.p.toPresentation x.val) := by
  unfold Room.visible Navigation.visible lists Scheme.Posting.dictionaries
  erw [@compact_val]
  congr 3
  exact Subsingleton.elim _ _

private theorem Same.link (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    {x : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    {y : PortMap.Port v.g v.m P v.H.units v.i v.p.toPresentation v.v}
    (he : u.q.portKey P u.g u.m u.i u.p.toPresentation u.v x =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v y) :
    History.Packed.link R.hidden (x.map R.visible id, (0 : B d)) =
      History.Packed.link T.hidden (y.map T.visible id, (0 : B d)) := by
  have hs := same.lists hn
  rcases x with x|x <;> rcases y with y|y
  · have hv : R.visible x = T.visible y := by
      apply Fin.ext
      rw [visible_index, visible_index]
      exact congrArg₂ Navigation.index (congrArg (fun p => p.2.2) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (false, i, (0 : B d))) hv
  · exact (Bool.false_ne_true (congrArg Prod.fst he)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst he.symm)).elim
  · have hv : R.hidden x = T.hidden y :=
      compact_eq (congrArg (fun p => p.2.1) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (true, i, (0 : B d))) hv

theorem Same.packedCode (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) :
    u.packedCode R names index old new = v.packedCode T names index old new := by
  have keys := same.lists hn
  apply Prod.ext
  · apply compact_extend (congrArg (fun p => p.2.1) keys)
    intro i j hij
    exact congrArg (fun x => if x.isRight then new else old) hij
  · unfold State.packedCode History.Packed.encode Room.atoms Navigation.atoms
    dsimp only
    refine compact_extend (congrArg Prod.fst keys) _ _ _ ?_
    intro i j hij
    have hu : u.H.anchor u.g u.m u.col i.val = u.v :=
      (anchor_eq _).trans (includeAtom u.hz i).property
    have hv : v.H.anchor v.g v.m v.col j.val = v.v :=
      (anchor_eq _).trans (includeAtom v.hz j).property
    have he := same.kind hn hu hv hij
    refine Prod.ext rfl (Prod.ext (congrArg names he) (funext fun q => ?_))
    refine extend_slot (History.kind S P z u.hz) index he
      (fun x h => ((u.atomMap i.val hu).slot x h).map R.visible id)
      (fun x h => ((v.atomMap j.val hv).slot x h).map T.visible id)
      (fun x => History.Packed.link R.hidden (x, (0 : B d)))
      (fun x => History.Packed.link T.hidden (x, (0 : B d)))
      (.inl 0) (.inl 0) rfl ?_ q
    intro x y hxy hx hy
    exact same.link hn R T (same.atom_slot hn hu hv hij x y hxy hx hy)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'} {m' d' h' e n : ℕ} {hz : 0 < z} {hle : Δ ≤ D}

theorem Same.localRecord (same : u.Same v n) (hn : 8 ≤ n) (b : Book S P z hz)
    (ru : u.Room e) (rv : v.Room e) (cap : ℕ)
    (α : u.Assignment hle (b.scheme m' d' h' e cap)) (β : v.Assignment hle (b.scheme m' d' h' e cap))
    (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
      Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
      α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
    (ha : u.Ranked α) (hb : v.Ranked β) :
    u.localRecord b ru cap α = v.localRecord b rv cap β := by
  have hp := same.packedCode (by omega) ru rv b.names b.index (b.put (P.b * z)) (b.put z)
  have hf := same.fields hn α β (u.sizes b) (v.sizes b) (fun _ _ he => congrArg b.put he) hindex ha hb
  exact Prod.ext rfl (Prod.ext hf (congrArg (Dense.encode cap) hp))

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {hz : 0 < z} {e m' d' h' : ℕ}
  (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e) (cap : ℕ)
  (hle : Δ ≤ D)

abbrev allocate (host : Site u.G.V (h - a) ↪ B m') (block : Cell a ↪ B h')
    (slot : Site u.G.V (h - a) → Site u.G.V (h - a) → B d') :
    u.Assignment hle (b.scheme m' d' h' e cap) :=
  ⟨host, block, slot, fun v => (r.recenter v).visible⟩

variable {hle} (A : u.Assignment hle (b.scheme m' d' h' e cap)) (nav : B m' → B d' → B m')

abbrev output := Post.write b.menu (Dense.unpack (m := e) cap) nav (u.records b r cap A)

structure Ready : Prop where
  seat : ∀ v, A.seat v = (r.recenter v).visible
  sizes : ∀ j, b.len (b.put (u.p.toPresentation.borderWidth j)) = u.p.toPresentation.borderWidth j
  hop : ∀ v w, w ∈ (u.G.project a u.ha Δ D hle).C v → nav (A.host v) (A.index v w) = A.host w
  neutral : ∀ v, u.G.diagram.arity v = 0 → ∀ x, Transcript.sample (u.G.diagram.table v) x = 1
  budget : ∀ v, b.overhead e + (u.recenter v).inherited b.ord ≤ cap

private theorem offsets {e : ℕ} (w : B e → ℕ) {x y : B e} (he : x = y)
    {n : ℕ} (i : Fin n) (hx : n = w x) (hy : n = w y) :
    (⟨x, i.cast hx⟩ : Σ j, Fin (w j)) = ⟨y, i.cast hy⟩ := by subst y; rfl

namespace Ready

variable {u b r cap A nav} (H : Ready u b r cap A nav)

include H in
theorem emitted : A.Emitted (u.sizes b) nav (u.records b r cap A) := by
  refine A.emitted _ _ _ b.zero ?_ (A.end_nav nav H.hop)
  rintro (j|j)
  · exact H.sizes j
  · exact b.unit

include H in
theorem ranked : u.Ranked A := by
  intro v j
  rw [H.seat v]
  exact visible_index (r.recenter v) j

include H in
set_option maxHeartbeats 500000 in
theorem agrees : A.Agrees (H.emitted.lengths) u.hz := by
  apply H.emitted.agrees
  intro v t
  rw [u.record_at b r cap A v]
  let u' := u.recenter v
  let r' := r.recenter v
  let w := fun j => ((b.scheme m' d' h' e cap)).width (u.output b r cap A nav) (A.vertex v, j)
  change b.menu.decode w (Dense.unpack (m := e) cap (u'.data b r' cap)) t = _
  rw [u'.unpack_data b r' cap (H.budget v)]
  have ho (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v) :
      w (r'.visible j) = visibleWidth u.g u.m P u.i u.p.toPresentation z j.val := by
    rw [show r'.visible = A.seat v from (H.seat v).symm]
    exact A.length_at (H.emitted.lengths) v j
  let pin := A.pin (H.emitted.lengths) u.hz v
  have hp (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v)
      (k : Fin (visibleWidth u.g u.m P u.i u.p.toPresentation z j.val)) :
      pin (visibleBits u.g u.m P u.H.units u.hz u.i u.p.toPresentation v ⟨j, k⟩) =
        ⟨r'.visible j, k.cast (ho j).symm⟩ := by
    refine (A.pin_at (H.emitted.lengths) u.hz v j k).trans ?_
    exact offsets w (congrArg (· j) (H.seat v)) k _ _
  exact u'.bundle.decode b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
    b.len w b.zero (u'.hiddenSize_spec _ _ b.len b.old b.unit) ho pin hp H.neutral r'.atoms r'.hidden t

include H in
def posting : ((b.scheme m' d' h' e cap)).Posting (u.output b r cap A nav) (HostNet.contracted (u.G.project a u.ha Δ D hle) u.g u.m u.hz hle u.i) :=
  A.posting (H.emitted.lengths) u.hz H.agrees hle

theorem floor {w : ℕ} (hw : ∀ j, w ≤ u.p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  H.emitted.floor u.hz H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, u.p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := A.presentation (H.emitted.lengths) u.hz H.agrees
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := u.p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have h := (H.emitted.boundary u.hz H.agrees (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht] at h
  have h := h.trans (congrArg (fun q : S.Pin u.r => S.width u.r q.1) (u.p.toPresentation.border_pin t))
  exact Eq.mp (congrArg (· ∈ W) h.symm) (hw t.1)

include H in
theorem stored (v : Site u.H.V (h - a)) :
    Dense.used (Post.order d' e b.d cap (((u.output b r cap A nav) (A.vertex v).1).2 (A.vertex v).2.1)).val ≤
      (Post.headerFmt d' e b.d).width + b.overhead e + (u.recenter v).inherited b.ord := by
  let u' := u.recenter v
  let r' := r.recenter v
  let p := u'.bundle.packed b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
  let q := u'.localRecord b r' cap A
  have h := u'.stored b.ord p (fun _ => rfl) r'.atoms r'.hidden (H.budget v) q rfl
  change Dense.used (Post.order d' e b.d cap ((Post.record _ _ _ _).serial
    (u.records b r cap A (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [u.record_at]
  exact h.2

end Ready
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Packing
open scoped Classical

namespace Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ} (G : HostNet F L h u)

theorem active_floor (he : ∀ t, u ≤ G.tetherLoad (G.far t)) (w : G.V × Cell h)
    (hp : 0 < G.tetherLoad w + degree G.pair w * u) : u ≤ G.footprint w := by
  by_cases hx : G.tetherLoad w = 0
  · have hh : 0 < degree G.pair w := by
      by_contra! hz
      simp [hx, Nat.eq_zero_of_le_zero hz] at hp
    have := Nat.le_mul_of_pos_left u hh
    unfold footprint
    omega
  · have hf : ∃ t, G.far t = w := by
      by_contra! hn
      have hv : (G.tetherLoad w : ℝ) = 0 := by
        rw [tetherLoad, port_load]
        change push G.far (fun _ => 1) w = 0
        simp [push, hn]
      exact hx (Nat.cast_eq_zero.mp hv)
    obtain ⟨t, rfl⟩ := hf
    have := he t
    unfold footprint
    omega

theorem arity_active [Fintype T] (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    0 < G.tetherLoad (G.units.place v) + degree G.pair (G.units.place v) * u := by
  let w := G.units.place v
  have ht : (G.diagram.arity v : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) w := by
    unfold push
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ v))
    simp [w]
  have he := G.load_eq w
  simp only [load, Prod.mk.eta] at he
  have hp : (0 : ℝ) < (G.diagram.arity v : ℝ) := Nat.cast_pos.mpr hv
  have h : 0 < (G.tetherLoad w : ℝ) + degree G.pair w * (u : ℝ) := by linarith only [ht, he, hp]
  exact_mod_cast h

end Packing.HostNet

namespace Assembly.State
open Coloring History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ)

def Charged := ∀ w : u.G.V × Cell h, 0 < u.G.tetherLoad w + degree u.G.pair w * (P.b * z) →
  Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val * unit ≤ cost * u.G.footprint w

variable {o unit cost} (hc : Δ ≤ D)

theorem inherited_charge (tag : u.Charged o unit cost) (hu : 0 < unit) :
    u.inherited o * unit ≤ cost * ((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).footprint (((u.G.project a u.ha Δ D hc)).place u.v) := by
  let c : ℝ := (cost : ℝ) / unit
  have hc' : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (p : u.H.V × Cell (h - a)) := c * (u.H.footprint p : ℝ)
  have hh := u.inherited_le o mass (fun t => mul_nonneg hc' (Nat.cast_nonneg _)) (by
    intro v hv
    let w := u.G.units.place v
    have ht := tag w (u.G.arity_active v hv)
    rw [oldTag, u.p.vertex_eq]
    change (Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val : ℝ) ≤
      (cost : ℝ) / unit * (u.G.regroup a u.ha).footprint (splitAddr u.G.V a u.ha w)
    rw [u.G.regroup_footprint, div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hf := HostNet.footprint_route (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i u.v
  have hm : push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v ≤ c * ((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).footprint (((u.G.project a u.ha Δ D hc)).place u.v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hc')
    have ee := push_div (Function.uncurry (u.g.route u.m u.col))
      (fun t => (u.H.footprint t : ℝ)) c⁻¹ u.v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : u.Charged o unit cost) (hu : 0 < unit) (B : ℕ)
    (hm : ((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).mass ≤ u.L.cap) (hl : ∀ v i, ((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).load v i ≤ (B : ℝ) * unit) :
    u.inherited o ≤ cost * (2 ^ u.L.discount * B) := by
  let w := ((u.G.project a u.ha Δ D hc)).place u.v
  have hp : ((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).footprint w ≤ 2 ^ u.L.discount * B * unit := by
    have he := (((HostNet.contracted (u.G.project a u.ha Δ D hc) u.g u.m u.hz hc u.i)).footprint_le hm w).trans (mul_le_mul_of_nonneg_left (hl w.1 w.2) (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (u.inherited_charge hc tag hu).trans (Nat.mul_le_mul_left _ hp)

end Assembly.State
end OAI.LinearAlgebra.MatrixExponent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
open Coloring

abbrev radius (d : ℕ) := (d + 1) * 8
abbrev mask (d n k : ℕ) := Format.vec (radius d + (n + 1)) (.vec k (.vec (radius d + (n + 1)) .bit))
abbrev word (d a n k : ℕ) (A : Format) :=
  Format.pair .bit (.pair .bit (.pair (.addr a)
    (.pair (.addr (n + 1)) (.pair (mask d n k) (.vec (radius d) A)))))

abbrev incoming (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (.vec m (mask d n k)) (Fmt.groups m d a (.vec (radius d) A))))

variable {m d a n k : ℕ} {A : Format}

def tile (x : (incoming m d a n k A).obj) (v : B (m + (n + 1))) (b : B a) : (word d a n k A).obj :=
  let p := Match.rowIndex m (n + 1) v
  (x.1 v, x.2.1, b, p.2, x.2.2.1 p.1, (x.2.2.2 p.1).2 b)

def bank (live : B (m + (n + 1)) → Bool) (col : Bool) (nav : (Neighborhood.Rows (m + (n + 1)) k).obj)
    (x : (Fmt.groups m d a A).obj) : (incoming m d a n k A).obj :=
  (live, col, Child.mask (Neighborhood.walks 8 (fun v => (x v).1)) nav, reads 8 x)

theorem width : (word d a n k A).width = 2 + a + (n + 1) +
    2 ^ (radius d + (n + 1)) * (2 ^ k * 2 ^ (radius d + (n + 1))) + 2 ^ (radius d) * A.width := by
  simp only [word, mask, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (n + 1)]
  ring

def atHost (p : B m × B a) (label : B (n + 1)) : B (m + (n + 1)) :=
  (Match.rowIndex m (n + 1)).symm (p.1, label)

theorem tile_at (x : (incoming m d a n k A).obj) (p : B m × B a) (label : B (n + 1)) :
    tile x (atHost p label) p.2 =
      (x.1 (atHost p label), x.2.1, p.2, label, x.2.2.1 p.1, (x.2.2.2 p.1).2 p.2) := by
  simp only [tile, atHost, Equiv.apply_symm_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m d a n k : ℕ} {A H : Format} {L : Set (Table F)}

theorem project_const {f : A.obj → H.obj}
    (hf : ∀ i, (∃ j, ∀ x, H.code (f x) i = A.code x j) ∨ ∃ b, ∀ x, H.code (f x) i = b) :
    Circuit F A H f (A.width + 34 * H.width) := by
  have h : Install.Depends (H.code ∘ f ∘ A.code.symm) 1 := by
    intro i
    rcases hf i with ⟨j, hj⟩ | ⟨b, hb⟩
    · refine ⟨{j}, by simp, fun x y e => ?_⟩
      simpa only [Function.comp_apply, hj, Equiv.apply_symm_apply] using e j (by simp)
    · exact ⟨∅, by simp, fun x y _ => (hb _).trans (hb _).symm⟩
  exact h.bnet F

abbrev output (m a n : ℕ) (H : Format) := Format.vec (m + (n + 1)) (.vec a H)

private theorem prepare :
    Circuit F (incoming m d a n k A) (output m a n (word d a n k A)) tile
      ((incoming m d a n k A).width + 34 * (output m a n (word d a n k A)).width) := by
  apply project_const
  rintro ⟨v, b, i | i | i | i | i | i⟩
  · exact .inl ⟨.inl (v, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code b i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (n + 1)).code (Match.rowIndex m (n + 1) v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inl ((Match.rowIndex m (n + 1) v).1, i))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inr ((Match.rowIndex m (n + 1) v).1, .inr (b, i)))), fun _ => rfl⟩

def cost (m d a n k : ℕ) (A H : Format) :=
  4 * (incoming m d a n k A).width +
    2 ^ (m + (n + 1)) * 2 ^ a * (1 + 137 * (word d a n k A).width + H.width)

def gate (F : Type) [Field F] (g : (word d a n k A).obj → H.obj) :=
  lookup F (word d a n k A) H (fun x y => if g x = y then 1 else 0)

theorem computes (hu : 3 ≤ u) (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (allowed : gate F g ∈ L) :
    Map F u L (incoming m d a n k A) (output m a n H)
      (fun x v b => g (tile x v b)) (cost m d a n k A H) := by
  have one : Map F u L (word d a n k A) H g (1 + (word d a n k A).width + H.width) :=
    Kernel.lookup fit allowed
  have run := Map.vec _ (fun _ : B (m + (n + 1)) => Map.vec _ (fun _ : B a => one))
  refine ((Map.circuit hu prepare).comp run).mono ?_
  simp only [cost, output, Format.width_vec]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile

open Coloring

abbrev raw (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (Neighborhood.Rows (m + (n + 1)) k) (Fmt.groups m d a A)))

def bankCost (m d a n k : ℕ) (A : Format) (v N t : ℕ) :=
  24 * (raw m d a n k A).width +
    4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 20 + 2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N

variable {F : Type} [Field F] {u m d a n k v N t : ℕ} {L : Set (Table F)} {A H : Format}

def fill (x : (raw m d a n k A).obj) : (incoming m d a n k A).obj :=
  bank x.1 x.2.1 x.2.2.1 x.2.2.2

variable {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v N)
    (cap : 2 ^ a * (Walks 8 d A).width ≤ v)
    (hm : m + (n + 1) ≤ t) (hq : 2 ^ (radius d + (n + 1)) ≤ t) (hk : 2 ^ k ≤ t)
    (X : I → (raw m d a n k A).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (X i).2.2.2)

include hu ht cap hm hq hk recip

theorem bank_net :
    Assembly.Computes F u L (raw m d a n k A) (incoming m d a n k A) X (fill ∘ X) (fun _ => 1)
      (bankCost m d a n k A v N t) := by
  let R := raw m d a n k A
  let T := Format.vec (m + (n + 1)) .bit
  let W := Neighborhood.Rows m d
  let C := Neighborhood.Rows (m + (n + 1)) k
  let G := Fmt.groups m d a A
  let M := Format.pair T (.pair .bit (.pair (.pair W C) G))
  let nav (x : R.obj) : W.obj := fun i => (x.2.2.2 i).1
  let prepare (x : R.obj) : M.obj := (x.1, x.2.1, (nav x, x.2.2.1), x.2.2.2)
  have pre : Circuit F R M prepare (R.width + 2 * M.width) := by
    let idx : M.pins → R.pins
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr (.inl (.inl (i, j)))) => .inr (.inr (.inr (i, .inl j)))
      | .inr (.inr (.inl (.inr i))) => .inr (.inr (.inl i))
      | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
    exact Circuit.project idx (by rintro x (i | i | (⟨i, j⟩ | i) | i) <;> rfl)
  obtain ⟨s, hs, h₁⟩ := Neighborhood.cheap_walks F m d 8 (by decide)
  obtain ⟨p, hp, h₂⟩ := Child.cheap_mask F hm hq hk
  have run := (hs.par (Circuit.id F C)).comp hp
  have moves := reads_net hu ht (fun i => (X i).2.2.2) recip cap
  have mask := Computes.of_map (x := fun i => (nav (X i), (X i).2.2.1))
    (Map.circuit (L := L) hu run) (fun _ => rfl)
  have live := Computes.of_map (x := fun i => (X i).1)
    (Map.circuit (L := L) hu (Circuit.id F T)) (fun _ => rfl)
  have col := Computes.of_map (x := fun i => (X i).2.1)
    (Map.circuit (L := L) hu (Circuit.id F .bit)) (fun _ => rfl)
  have post := live.par (col.par (mask.par moves))
  have done := (Computes.of_map (x := X) (Map.circuit hu pre) (fun _ => rfl)).comp post
  simp only [one_mul] at done
  refine done.mono ?_
  have hr : R.width = T.width + Format.bit.width + C.width + G.width := by
    simp only [R, raw, T, C, G, Format.width_pair]
    omega
  have hd : M.width = R.width + W.width := by
    simp only [M, Format.width_pair, hr]
    omega
  have hv : W.width ≤ G.width := by
    unfold W G Neighborhood.Rows Fmt.groups Fmt.bank
    simp only [Format.width_vec, Format.width_pair]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change _ ≤ 24 * R.width + 4 * (2 ^ m * (100 + (m + 2 ^ ((d + 1) * 8))) ^ 20 +
    2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N
  omega

theorem print_net (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (ok : gate F g ∈ L) :
    Assembly.Computes F u L (raw m d a n k A) (output m a n H) X
      (fun i w j => g (tile (fill (X i)) w j)) (fun _ => 1)
      (bankCost m d a n k A v N t + cost m d a n k A H) := by
  have b := bank_net hu ht cap hm hq hk X recip
  have p := Computes.of_map (x := fill ∘ X) (y := fun i w j => g (tile (fill (X i)) w j))
    (computes hu g fit ok) (fun _ => rfl)
  simpa only [mul_one] using b.comp p

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window

open Coloring

variable {V W X : Type} {A : Format} {d h e ℓ a m m' k t r : ℕ}

structure View (α : Env V X d h e ℓ) (loc : V ↪ B m × B a) (T : (Fmt.groups m d a A).obj)
    (D : A.obj → (Match.Input d h e e ℓ).obj) (R : A.obj → B h → B e → Option (B d))
    (Z : A.obj → X) : Prop where
  nav : ∀ v j, loc (α.nav v j) = ((T (loc v).1).1 j, (loc v).2)
  data : ∀ v, α.data v = D ((T (loc v).1).2 (loc v).2)
  recv : ∀ v, α.recv v = R ((T (loc v).1).2 (loc v).2)
  extra : ∀ v, α.extra v = Z ((T (loc v).1).2 (loc v).2)

variable {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} {loc : V ↪ B m × B a} {loc' : W ↪ B m' × B a}
  {T : (Fmt.groups m d a A).obj} {T' : (Fmt.groups m' d a A).obj}
  {D : A.obj → (Match.Input d h e e ℓ).obj} {R : A.obj → B h → B e → Option (B d)} {Z : A.obj → X}
  (H : View α loc T D R Z) (H' : View β loc' T' D R Z)

include H in
theorem View.node (p : List (B d)) :
    loc (α.node p) = (visit (fun v => (T v).1) (loc α.root).1 p, (loc α.root).2) := by
  induction p with
  | nil => rfl
  | cons j p ih => rw [show α.node (j :: p) = α.nav (α.node p) j from rfl, H.nav, ih]; rfl

variable {b : (Neighborhood.Rows (m + t) k).obj} {b' : (Neighborhood.Rows (m' + t) k).obj}
  (hmask : Child.mask (Neighborhood.walks r (fun v => (T v).1)) b (loc α.root).1 =
    Child.mask (Neighborhood.walks r (fun v => (T' v).1)) b' (loc' β.root).1)

include H H' hmask

theorem View.index_agree {v v' : V} {w w' : W} (hv : Related α β r v w)
    (hv' : Related α β r v' w') (i j : B t) :
    Child.index b ((Match.rowIndex m t).symm ((loc v).1, i)) ((Match.rowIndex m t).symm ((loc v').1, j)) =
      Child.index b' ((Match.rowIndex m' t).symm ((loc' w).1, i))
        ((Match.rowIndex m' t).symm ((loc' w').1, j)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := hv
  obtain ⟨q, hq, rfl, rfl⟩ := hv'
  simp only [H.node, H'.node]
  exact Child.index_agree hmask hp hq i j

theorem View.agree (hself : ∀ i, b i 0 = i) (hself' : ∀ i, b' i 0 = i)
    (hr : (reads r T (loc α.root).1).2 (loc α.root).2 =
      (reads r T' (loc' β.root).1).2 (loc' β.root).2) : Agree α β r := by
  have recs (p : List (B d)) (hp : p.length ≤ r) :
      (T (loc (α.node p)).1).2 (loc (α.node p)).2 =
      (T' (loc' (β.node p)).1).2 (loc' (β.node p)).2 := by
    obtain ⟨i, hi⟩ := Child.visit_slot p hp
    simpa only [reads, hi, H.node, H'.node] using congrFun hr i
  refine ⟨fun p q hp hq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← loc.injective.eq_iff, ← loc'.injective.eq_iff]
    simp only [H.node, H'.node, Prod.mk.injEq, and_true]
    exact Child.visit_agree hmask hp hq hself hself'
  · rw [H.data, H'.data, recs p hp]
  · rw [H.recv, H'.recv, recs p hp]
  · rw [H.extra, H'.extra, recs p hp]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Packing

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Tags := Format.vec S.m (.vec a (.vec n (.addr (n + 1))))
abbrev Fields := Format.pair S.format
  (.pair (Tags S a n) (.pair (.vec n .bit) (Branches.format S.m a (n + S.e) b)))

abbrev Source := Format.pair (.vec n (.addr S.ℓ)) (.pair (.vec (n + S.e) (.addr b))
  (Match.Input S.d n S.e S.e (n + 1)))

def gather (order : B a → B n → B S.h) (x : (Fields S a n b).obj) :
    (Fmt.groups S.m S.d a (Source S n b)).obj :=
  fun v =>
    let nav := (x.1 v).1
    (nav, fun i =>
      let atom j := (x.1 v).2 (order i j)
      (atom, fun j => x.2.2.2 ((v, i), j), x.2.2.1,
       fun j => (x.2.1 v i j, (S.decode (atom j)).outgoing),
       fun j w => x.2.1 (nav w) i j))

variable {n b}

def matching (x : (Source S n b).obj) := x.2.2

def receiving (x : (Source S n b).obj) (j : B n) (i : B S.e) :=
  ((S.decode (x.1 j)).peer 0 i).map Prod.fst

def detail [Field F] (P : Gadget F) (x : (Source S n b).obj) :
    Scheme.Posting.Detail S (ChoiceTag P) n :=
  (x.1, fun j => Branches.read P (x.2.1 j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Outgoing := Format.vec S.e (.pair .bit (.pair (.addr S.d) (.addr S.e)))
abbrev LabelSet := Format.vec a (.vec n (.addr (n + 1)))
private abbrev ByBlock (A : Format) := Format.vec S.m (.vec a (.vec n A))
private abbrev Remote := Format.vec S.m (.vec S.d (LabelSet a n))

def labelBank (x : (Fields S a n b).obj) : (Fmt.bank S.m S.d (LabelSet a n)).obj :=
  fun i => ((x.1 i).1, x.2.1 i)

def collectCost (v N p : ℕ) :=
  gatherCost S.m S.d v N + 100 * ((Fields S a n b).width + (Fmt.groups S.m S.d a (Source S n b)).width)
    + 2 ^ S.m * 2 ^ a * 2 ^ n * p

variable [Field F] {u v N p : ℕ} {L : Set (Table F)} {I : Type*}

def outgoingGate : Table F :=
  letI : DecidableEq (Outgoing S).obj := Classical.typeDecidableEq _
  lookup F (.addr S.ℓ) (Outgoing S) (fun i y => if (S.decode i).outgoing = y then 1 else 0)

theorem map_outgoing (fit : S.ℓ + (Outgoing S).width ≤ u) (ok : outgoingGate S ∈ L) :
    Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing)
      (1 + S.ℓ + (Outgoing S).width) := by
  have hw : (Format.addr S.ℓ).width + (Outgoing S).width ≤ u := by rwa [Format.width_addr]
  have hg := Kernel.lookup hw ok
  rw [Format.width_addr] at hg
  exact hg

theorem computes_gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v N)
    (cap : (LabelSet a n).width ≤ v)
    (out : Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing) p)
    (order : B a → B n → B S.h) (X : I → (Fields S a n b).obj)
    (recip : ∀ i, Fmt.Reciprocal (LabelSet a n) (labelBank S a n b (X i))) :
    Assembly.Computes F u L (Fields S a n b) (Fmt.groups S.m S.d a (Source S n b))
      X (gather S a n b order ∘ X) (fun _ => 1) (collectCost S a n b v N p) := by
  let A := Fields S a n b
  let H := Fmt.bank S.m S.d (LabelSet a n)
  let C := ByBlock S a n (.addr S.ℓ)
  let O := ByBlock S a n (Outgoing S)
  let R := Remote S a n
  let D := Fmt.groups S.m S.d a (Source S n b)
  have label : Circuit F A H (labelBank S a n b) (A.width + 2 * H.width) := by
    let pins : H.pins → A.pins
      | (i, .inl t) => .inl (i, .inl t)
      | (i, .inr t) => .inr (.inl (i, t))
    apply Circuit.project pins
    rintro x ⟨i, t|t⟩ <;> rfl
  let pattern (x : A.obj) : C.obj := fun i j k => (x.1 i).2 (order j k)
  have locate : Circuit F A C pattern (A.width + 2 * C.width) :=
    Circuit.project (fun z => .inl (z.1, .inr (order z.2.1 z.2.2.1, z.2.2.2))) (fun _ _ => rfl)
  have expand : Map F u L C O (fun x i j k => (S.decode (x i j k)).outgoing)
      (2 ^ S.m * (2 ^ a * (2 ^ n * p))) :=
    Map.vec _ fun _ => Map.vec _ fun _ => Map.vec _ fun _ => out
  let Y := labelBank S a n b ∘ X
  have relay := (Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu label) (fun _ => rfl)).comp
    (gather_neighbors (LabelSet a n) hu ht cap Y recip)
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F A)) (fun _ => rfl)
  have localMap := (Map.circuit hu locate).comp expand
  have middle := keep.pair hu ((Computes.of_map (x := X) localMap (fun _ => rfl)).pair hu relay)
  let W := Format.pair A (.pair O R)
  let join (x : W.obj) : D.obj := fun i =>
    ((x.1.1 i).1, fun j =>
      (pattern x.1 i j, fun t => x.1.2.2.2 ((i, j), t), x.1.2.2.1,
       fun k => (x.1.2.1 i j k, x.2.1 i j k), fun k w => x.2.2 i w j k))
  have post : Circuit F W D join (W.width + 2 * D.width) := by
    let pins : D.pins → W.pins
      | (i, .inl s) => .inl (.inl (i, .inl s))
      | (i, .inr (j, .inl (k, s))) => .inl (.inl (i, .inr (order j k, s)))
      | (i, .inr (j, .inr (.inl (t, s)))) => .inl (.inr (.inr (.inr ⟨((i, j), t), s⟩)))
      | (_, .inr (_, .inr (.inr (.inl s)))) => .inl (.inr (.inr (.inl s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inl s)))))) => .inl (.inr (.inl (i, j, k, s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inr s)))))) => .inr (.inl (i, j, k, s))
      | (i, .inr (j, .inr (.inr (.inr (.inr (k, w, s)))))) => .inr (.inr (i, w, j, k, s))
    apply Circuit.project pins
    rintro x ⟨i, s | ⟨j, ⟨k, s⟩ | ⟨t, s⟩ | s | ⟨k, s | s⟩ | ⟨k, w, s⟩⟩⟩ <;> rfl
  have H' := middle.comp (Computes.of_map (Map.circuit hu post) (y := gather S a n b order ∘ X)
    (fun _ => rfl))
  simp only [one_mul] at H'
  refine H'.mono ?_
  have hsize : H.width + C.width + O.width + R.width ≤ D.width := by
    simp only [H, C, O, R, D, Remote, LabelSet, ByBlock, Fmt.groups, Fmt.bank, Source,
      Match.Input, Fmt.occ, Outgoing, Format.width_vec, Format.width_pair]
    ring_nf
    omega
  change _ ≤ gatherCost _ _ _ _ + 100 * (A.width + D.width) + _
  rw [show W.width = A.width + (O.width + R.width) by simp only [W, Format.width_pair]]
  simp only [mul_assoc, A]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')
  (order : B a → B (h - a) → B S.h) (x : (Fields S a (h - a) b).obj)

structure Supplied : Prop where
  old : x.1 = u.r
  closed : ∀ v j, (u.r (u.p.host v)).1 j ∈ Set.range u.p.host
  index : ∀ v i, order (cellIndex a v) i = u.p.block ((splitCell a u.ha).symm (v, (cellIndex _).symm i))
  label : ∀ v i j, x.2.1 (u.p.host v) (cellIndex a i) j =
    Scheme.Posting.label a u.g (v, i) ((cellIndex _).symm j)
  color : ∀ i, x.2.2.1 i = decide (thick u.m.color ((cellIndex _).symm i))
  choice : ∀ v i, Branches.read P (x.2.2.2 (u.p.placeGroup a v, i)) = u.selector (v, i)

variable {u order x} (hs : u.Supplied order x)
include hs

theorem Supplied.navigate (v : u.G.V) (j : B S.d) :
    u.p.host (u.p.nav v j) = (u.r (u.p.host v)).1 j := by
  have h : ∃ w, u.p.host w = (u.r (u.p.host v)).1 j := hs.closed v j
  rw [Scheme.Posting.nav, dite_eq_left h]
  exact h.choose_spec

theorem Supplied.view :
    Window.View u.env (u.p.placeGroup a) (Window.gather S a (h - a) b order x)
      (Window.matching S) (Window.receiving S) (Window.detail S P) := by
  let tape := Window.gather S a (h - a) b order x
  have layer v i j : ((tape (u.p.host v)).2 (cellIndex a i)).1 j =
      (u.r (u.p.host v)).2 (u.p.block ((splitCell a u.ha).symm (i, (cellIndex _).symm j))) := by
    change (x.1 (u.p.host v)).2 (order (cellIndex a i) j) = _
    rw [hs.old, hs.index]
  constructor
  · rintro ⟨v, i⟩ j
    change (u.p.host (u.p.nav v j), cellIndex a i) = ((x.1 (u.p.host v)).1 j, cellIndex a i)
    rw [hs.old, hs.navigate]
  · rintro ⟨v, i⟩
    change u.p.records a u.ha u.g u.m.color (v, i) =
      (x.2.2.1, fun j => (x.2.1 (u.p.host v) (cellIndex a i) j,
        (S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).outgoing),
      fun j w => x.2.1 ((x.1 (u.p.host v)).1 w) (cellIndex a i) j)
    simp only [layer, hs.old, ← hs.navigate, hs.label, show x.2.2.1 = _ from funext hs.color]
    rfl
  · rintro ⟨v, i⟩
    funext j t
    change _ = ((S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).peer 0 t).map Prod.fst
    rw [layer]
    rfl
  · rintro ⟨v, i⟩
    exact Prod.ext (funext fun j => (layer v i j).symm) (funext fun j => (hs.choice (v, i) j).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

structure Board (d : ℕ) (A : Format) (read : A.obj → (Source S (h - a) b).obj) where
  parent : (Fmt.groups S.m S.d a A).obj
  child : (Neighborhood.Rows (S.m + ((h - a) + 1)) d).obj
  live : B (S.m + ((h - a) + 1)) → Bool
  self : ∀ i, child i 0 = i
  view : Window.View u.env (u.p.placeGroup a) parent
    (matching S ∘ read) (receiving S ∘ read) (detail S P ∘ read)

variable {u} {v : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

namespace Board
variable (p : u.Board d A read)

abbrev tape := Tile.bank p.live u.col p.child p.parent

def childAt (t : Site (u.G.V × Cell a) (h - a)) :=
  Child.host u.p.host (h - a) (t.1.1, t.2)

def look := Tile.tile p.tape (childAt u.v) (cellIndex a u.v.1.2)

private theorem look_eq :
    p.look = (p.live (childAt u.v), u.col, cellIndex a u.v.1.2, intervalCode _ u.v.2,
      Child.mask (Neighborhood.walks 8 (fun w => (p.parent w).1)) p.child (u.p.host u.v.1.1),
      (reads 8 p.parent (u.p.host u.v.1.1)).2 (cellIndex a u.v.1.2)) :=
  Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)

variable {p} {q : v.Board d A read}

theorem agrees (he : p.look = q.look) : u.Same v 8 ∧ u.v.1.2 = v.v.1.2 := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, hc, hg, hl, hm, hr⟩ := he
  exact ⟨⟨p.view.agree q.view hm p.self q.self hr, hc, hl⟩, (cellIndex a).injective hg⟩

theorem index_eq (he : p.look = q.look)
    (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a))
    (hr : Related u.env v.env 4 x.1 y.1) (hk : intervalCode _ x.2 = intervalCode _ y.2) :
    Child.index p.child (childAt u.v) (childAt x) = Child.index q.child (childAt v.v) (childAt y) := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, _, _, hl, hm, _⟩ := he
  have hi := p.view.index_agree q.view hm (related_root.widen (by decide)) (hr.widen (by decide))
    (intervalCode _ u.v.2) (intervalCode _ x.2)
  exact hi.trans (congrArg₂ (fun i j => Child.index q.child (Tile.atHost (v.p.placeGroup a v.v.1) i)
    (Tile.atHost (v.p.placeGroup a y.1) j)) hl hk)

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}
  (p : u.Board d A read)

def recenter (v : Site (u.G.V × Cell a) (h - a)) : (u.recenter v).Board d A read :=
  ⟨p.parent, p.child, p.live, p.self, ⟨p.view.nav, p.view.data, p.view.recv, p.view.extra⟩⟩

def Live : Prop := ∀ i, p.live i = true ↔ i ∈ Set.range (Child.host u.p.host (h - a))

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (room : u.Room e) (cap : ℕ) (le : Δ ≤ D)

abbrev assign : u.Assignment le (M.scheme (S.m + ((h - a) + 1)) d a e cap) :=
  let address := Child.host u.p.host (h - a)
  ⟨address, (cellIndex a).toEmbedding, fun v w => Child.index p.child (address v) (address w),
    fun v => (room.recenter v).visible⟩

theorem look_at (v : Site (u.G.V × Cell a) (h - a)) :
    Tile.tile p.tape ((p.assign M room cap le).vertex v).1 ((p.assign M room cap le).vertex v).2.1 =
      (p.recenter v).look := rfl

theorem live_at (live : p.Live) (i : B (S.m + ((h - a) + 1))) (j : B a) :
    p.live i = true ↔ (i, j, 0) ∈ Set.range (p.assign M room cap le).vertex := by
  rw [live]
  constructor
  · rintro ⟨⟨v, w⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (cellIndex a).surjective j
    exact ⟨((v, b), w), rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨(v.1.1, v.2), congrArg Prod.fst hv⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.route_iff (e : u.Same v 8) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) (t : Cell (h - a)) :
    u.g.route u.m u.col i t = u.v ↔ v.g.route v.m v.col j t = v.v := by
  let w := e.agree.restrict (by decide : 4 ≤ 8)
  have center : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  have move : Names u.env v.env
      (u.c.site (u.g.route u.m u.col i t)) (v.c.site (v.g.route v.m v.col j t)) := by
    have hm := w.motion hr u.col (cellIndex _ t)
    have hv := v.c.moved v.col j t
    rw [← e.layout] at hv
    rw [← e.layout]
    exact (u.c.moved u.col i t) ▸ hv ▸ hm
  simpa only [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] using w.identical move center

namespace Board
variable {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
    {p : u.Board d A read} {q : v.Board d A read}

theorem source_eq (he : p.look = q.look) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) :
    (p.parent (u.p.placeGroup a i).1).2 (u.p.placeGroup a i).2 =
      (q.parent (v.p.placeGroup a j).1).2 (v.p.placeGroup a j).2 := by
  obtain ⟨path, hp, rfl, rfl⟩ := hr
  have ha := Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)
  have hb := Tile.tile_at q.tape (v.p.placeGroup a v.v.1) (intervalCode _ v.v.2)
  have hrec := congrArg (fun z => z.2.2.2.2.2) (ha.symm.trans (he.trans hb))
  change (reads 8 p.parent (u.p.placeGroup a u.env.root).1).2 (u.p.placeGroup a u.env.root).2 =
    (reads 8 q.parent (v.p.placeGroup a v.env.root).1).2 (v.p.placeGroup a v.env.root).2 at hrec
  obtain ⟨t, ht⟩ := Child.visit_slot path (hp.trans (by decide : 2 ≤ 8))
  simpa only [reads, ht, p.view.node, q.view.node] using congrFun hrec t

private def inbound (u : State S P a h z Δ D k B') :=
  univ.filter fun t : u.H.V × Cell (h - a) => u.g.route u.m u.col t.1 t.2 = u.v

private theorem inbound_eq (u : State S P a h z Δ D k B') (l : u.H.V × Cell (h - a) → ℝ) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v = ∑ i ∈ inbound u, l i := by
  unfold Packing.push inbound
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨i, b⟩ _
  by_cases he : u.g.route u.m u.col i b = u.v <;> simp [he]

private theorem counterpart (e : u.Same v 8) (i : u.H.V × Cell (h - a)) (hi : i ∈ inbound u) :
    ∃ j ∈ inbound v, Related u.env v.env 2 i.1 j.1 ∧ i.2 = j.2 := by
  have hloc := (mem_filter.mp hi).2
  have place : (u.g.route u.m u.col i.1 i.2).1 = u.v.1 := congrArg Prod.fst hloc
  have win : i.1 ∈ u.env.issuers :=
    (congrArg (fun x => i.1 ∈ u.q.neighborhood x) place).mp (u.q.window_move u.g u.m u.col i.1 i.2)
  obtain ⟨j, _, hj⟩ := Related.issuers (β := v.env) win
  exact ⟨(j, i.2), mem_filter.mpr ⟨mem_univ _, (e.route_iff hj _).mp hloc⟩, hj, rfl⟩

theorem push_eq (he : p.look = q.look) (l : u.H.V × Cell (h - a) → ℝ) (r : v.H.V × Cell (h - a) → ℝ)
    (agree : ∀ i j, Related u.env v.env 2 i j → ∀ t, l (i, t) = r (j, t)) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v =
      push (Function.uncurry (v.g.route v.m v.col)) r v.v := by
  have e := (agrees he).1
  have same {i i' : u.H.V} {j j' : v.H.V}
      (hi : Related u.env v.env 2 i j) (hj : Related u.env v.env 2 i' j') :
      i = i' ↔ j = j' := (e.agree.restrict (by decide : 2 ≤ 8)).equal hi hj
  choose f hf hrel hblk using counterpart e
  rw [inbound_eq, inbound_eq]
  apply sum_bij f hf
  · intro i hi j hj eq
    exact Prod.ext ((same (hrel _ hi) (hrel _ hj)).mpr (congrArg Prod.fst eq))
      ((hblk _ hi).trans ((congrArg Prod.snd eq).trans (hblk _ hj).symm))
  · intro j hj
    obtain ⟨i, hi, ⟨path, hs, hj', hi'⟩, hb⟩ := counterpart e.symm j hj
    have h : Related u.env v.env 2 i.1 j.1 := ⟨path, hs, hi', hj'⟩
    exact ⟨i, hi, Prod.ext ((same (hrel _ hi) h).mp rfl) ((hblk _ hi).symm.trans hb.symm)⟩
  · intro i hi
    exact (agree _ _ (hrel i hi) i.2).trans (congrArg (fun b => r ((f i hi).1, b)) (hblk i hi))

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
  {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
  {I : Type*} (U : I → State S P a h z Δ D k B')
  (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
  {Y : Type} (blank : Y)
  (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y)

theorem print_table (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank) :
    ∃ f : (Tile.word S.d a (h - a) d A).obj → Y, ∀ i x y,
      f (Tile.tile (board i).tape x y) =
        post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) := by
  let g i := (board i).assign M (room i) cap le
  have ranked (i : I) : (U i).Ranked (g i) :=
    fun v j => visible_index ((room i).recenter v) j
  let J := Σ i : I, Site ((U i).G.V × Cell a) (h - a)
  let key (x : J) := ((board x.1).recenter x.2).look
  let value (x : J) := post x.1 (childAt x.2) (cellIndex a x.2.1.2)
    (((U x.1).recenter x.2).localRecord M ((room x.1).recenter x.2) cap (g x.1))
  have eqn : Function.FactorsThrough value key := by
    rintro ⟨i, t⟩ ⟨j, u⟩ he
    change ((board i).recenter t).look = ((board j).recenter u).look at he
    have H := (agrees he).1.localRecord (le_refl 8) M ((room i).recenter t) ((room j).recenter u)
      cap (g i) (g j) (index_eq he) (ranked i) (ranked j)
    exact (congrArg _ H).trans (agree i j t u he _)
  let f := Function.extend key value (fun _ => blank)
  refine ⟨f, fun i x y => ?_⟩
  have ht := (board i).live_at M (room i) cap le (live i) x y
  by_cases hl : (board i).live x = true
  · obtain ⟨t, he⟩ := ht.mp hl
    have h₁ : ((g i).vertex t).1 = x := congrArg Prod.fst he
    have h₂ : ((g i).vertex t).2.1 = y := congrArg (fun z => z.2.1) he
    rw [← h₁, ← h₂]
    exact (eqn.extend_apply (fun _ => blank) ⟨i, t⟩).trans
      (congrArg _ ((U i).record_at M (room i) cap (g i) t).symm)
  · have he : Tile.tile (board i).tape x y ∉ Set.range key := by
      rintro ⟨⟨j, t⟩, hq⟩
      have hq' : (board j).live (childAt t) = (board i).live x := congrArg Prod.fst hq
      exact hl (hq' ▸ (live j _).mpr ⟨(t.1.1, t.2), rfl⟩)
    have hv : (U i).records M (room i) cap (g i) x y = Post.vacant :=
      (g i).record_vacant _ _ (x, y, 0) (mt ht.mpr hl)
    exact (Function.extend_apply' _ _ _ he).trans
      ((congrArg _ hv).trans (vacant i x y (Bool.eq_false_iff.mpr hl))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

def raw (p : u.Board d A read) : (Tile.raw S.m S.d a (h - a) d A).obj :=
  (p.live, u.col, p.child, p.parent)

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
    {I : Type*} (U : I → State S P a h z Δ D k B')
    (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
    (Y : Format) (blank : Y.obj)
    (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y.obj)

theorem print_net (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (board i).parent) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = (Tile.word S.d a (h - a) d A).width + Y.width ∧
      ∀ {u v N t : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → (Tile.word S.d a (h - a) d A).width + Y.width ≤ u →
      Access F u L (S.m + S.d) v N → 2 ^ a * (Walks 8 S.d A).width ≤ v →
      S.m + ((h - a) + 1) ≤ t → 2 ^ (Tile.radius S.d + ((h - a) + 1)) ≤ t → 2 ^ d ≤ t →
      Assembly.Computes F u L (Tile.raw S.m S.d a (h - a) d A) (Tile.output S.m a (h - a) Y)
        (fun i => (board i).raw)
        (fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y))
        (fun _ => 1) (Tile.bankCost S.m S.d a (h - a) d A v N t + Tile.cost S.m S.d a (h - a) d A Y) := by
  obtain ⟨f, hf⟩ := print_table M cap le U board room blank post live agree vacant
  refine ⟨Tile.gate F (H := Y) f, by simp only [Tile.gate, lookup, wd_word], ?_⟩
  intro u v N t L hu allowed fit access send hm hq hd
  have H := Tile.print_net hu access send hm hq hd (fun i => (board i).raw) recip f fit allowed
  have eqn : (fun i x y => f (Tile.tile (Tile.fill (board i).raw) x y)) =
      fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) :=
    funext fun i => funext fun x => funext fun y => hf i x y
  rwa [eqn] at H

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end
end
