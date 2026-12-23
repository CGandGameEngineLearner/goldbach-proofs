import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book042
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book045
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book047
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Coloring Packing

abbrev Suffix (d k l : ℕ) :=
  Format.pair (.pair .bit .bit) (.vec l (.pair (.pair .bit .bit) (.pair (.addr (d + 1)) (.addr k))))

abbrev Input (m d k l : ℕ) := Format.pair (Neighborhood.Rows m d) (.vec (m + k) (Suffix d k l))
abbrev Graph (m l : ℕ) :=
  Format.pair (Neighborhood.Rows m l) (.vec m (.pair (.pair .bit .bit) (Group.Flags l)))

def follow {m d : ℕ} (nav : (Neighborhood.Rows m d).obj) (parent : B m) (hop : B (d + 1)) :=
  if h : hop.val < 2 ^ d then nav parent ⟨hop.val, h⟩ else parent

def build (m d k l : ℕ) (r : (Input m d k l).obj) : (Graph (m + k) l).obj :=
  (fun i j =>
    let parent := (Match.rowIndex m k i).1
    let q := ((r.2 i).2 j).2
    (Match.rowIndex m k).symm (follow r.1 parent q.1, q.2),
   fun i => ((r.2 i).1, fun j => ((r.2 i).2 j).1))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing Coloring

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}

structure Describes (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
    (index : G.V → G.V → B d) (g : (Graph m d).obj) : Prop where
  live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host
  frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v
  closed : ∀ v j, g.1 (host v) j ∈ Set.range host
  reciprocal : ∀ i j, g.1 i j ≠ i → ∃! l, g.1 (g.1 i j) l = i
  edge : ∀ v z, z ∈ (if full then G.N else G.C) v ↔
    ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).1 = true
  core : ∀ v z, z ∈ G.C v ↔ ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).2 = true
  hop : ∀ v z, z ∈ G.C v → g.1 (host v) (index v z) = host z

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing Coloring
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}
  (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
  (index : G.V → G.V → B d) (g : (Graph m d).obj)

theorem describes_of_columns
    (live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host)
    (frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v)
    (idle : ∀ i ∉ Set.range host, ∀ j, g.1 i j = i)
    (used : ∀ v w, w ∈ ((ite (full = true) G.N G.C)) v → g.1 (host v) (index v w) = host w ∧
      (g.2 (host v)).2 (index v w) = (true, decide (w ∈ G.C v)))
    (spare : ∀ v j, (∀ w ∈ ((ite (full = true) G.N G.C)) v, index v w ≠ j) →
      g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) :
    Describes full G host index g := by
  have sym : ∀ v w, w ∈ ((ite (full = true) G.N G.C)) v → v ∈ ((ite (full = true) G.N G.C)) w := by
    cases full
    · exact G.cs
    · exact G.ns
  have sub : ∀ v, G.C v ⊆ ((ite (full = true) G.N G.C)) v := by
    cases full
    · exact fun _ _ h => h
    · exact G.sub
  have split (v j) :
      (∃ w ∈ ((ite (full = true) G.N G.C)) v, index v w = j) ∨ (g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) := by
    by_cases h : ∃ w ∈ ((ite (full = true) G.N G.C)) v, index v w = j
    · exact .inl h
    exact .inr (spare v j (fun w hw he => h ⟨w, hw, he⟩))
  refine ⟨live, frozen, ?_, ?_, ?_, ?_, fun v w hw => (used v w (sub v hw)).1⟩
  · intro v j
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    · exact ⟨w, (used _ _ hw).1.symm⟩
    · exact ⟨v, he.symm⟩
  · intro i j hn
    by_cases hi : i ∈ Set.range host
    swap
    · exact (hn (idle i hi j)).elim
    obtain ⟨v, rfl⟩ := hi
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    swap
    · exact (hn he).elim
    rw [(used v w hw).1] at hn ⊢
    refine ⟨index w v, (used _ _ (sym _ _ hw)).1, fun l hl => ?_⟩
    rcases split w l with ⟨z, hz, rfl⟩|⟨he, _⟩
    · exact congrArg (index w) (host.injective ((used w z hz).1.symm.trans hl))
    · exact (hn (he.symm.trans hl)).elim
  · intro v w
    constructor
    · intro h
      exact ⟨index v w, (used v w h).1, congrArg Prod.fst (used v w h).2⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · exact host.injective ((used v z hz).1.symm.trans hj) ▸ hz
    · rw [he] at h; cases h
  · intro v w
    constructor
    · intro h
      obtain ⟨he, hf⟩ := used v w (sub v h)
      exact ⟨index v w, he, by simp [hf, h]⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · have : z = w := host.injective ((used v z hz).1.symm.trans hj)
      subst z
      simpa only [(used _ _ hz).2, decide_eq_true_eq] using h
    · rw [he] at h; cases h

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {Y w : ℕ}

namespace Child

abbrev Part (R : Rotor F Y w) (Δ n : ℕ) := R.Host (Schedule.Address n) (terminalWidth Δ Y)

def code (R : Rotor F Y w) (Δ n : ℕ) : Part R Δ n ↪ B (extra R Δ n) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have h := Fintype.card_le_of_embedding (intervalCode n)
  rw [Fintype.card_fin, pow_succ] at h
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (resetPositions R Δ)
  rw [Fintype.card_fin, extra, pow_add 2 n]
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  unfold Part Rotor.Host resetPositions
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [mul_assoc, ← mul_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Child
namespace Setup

variable {S : Scheme F} {h u a Δ D : ℕ} {B' c : ℝ} [NeZero Y] [NeZero w]
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

abbrev parts : (U.graph R fits).V ≃ U.G.V × Child.Part R Δ (h - a) :=
  Schedule.splitHost R a h (terminalWidth Δ Y)

abbrev neighbors (full : Bool) := if full then (U.graph R fits).N else (U.graph R fits).C

def host : (U.graph R fits).V ↪ B (S.m + Child.extra R Δ (h - a)) :=
  (U.parts R fits).toEmbedding.trans ((U.post.host.prodMap (Child.code R Δ (h - a))).trans
    (Match.rowIndex S.m (Child.extra R Δ (h - a))).symm.toEmbedding)

@[simp] theorem host_parts (i : (U.graph R fits).V) :
    Match.rowIndex S.m (Child.extra R Δ (h - a)) (U.host R fits i) =
      (U.post.host (U.parts R fits i).1, Child.code R Δ (h - a) (U.parts R fits i).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem frozen_parts (i : (U.graph R fits).V) :
    (U.graph R fits).frozen i = U.G.frozen (U.parts R fits i).1 := by
  rcases i with a|b <;> rfl

end Setup
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Coloring Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {d : ℕ}

def hops (nav : V → B d → V) (v w : V) : Finset (B d) :=
  univ.filter fun i => nav v i = w

def label (nav : V → B d → V) (v w : V) : Option (B d) :=
  if v = w then none else if h : (hops nav v w).Nonempty then some h.choose else none

theorem label_spec (nav : V → B d → V) {v w : V} (h : w = v ∨ ∃ i, nav v i = w) :
    (label nav v w).elim v (nav v) = w := by
  unfold label
  by_cases he : v = w
  · simp [he]
  obtain ⟨i, hi⟩ := h.resolve_left (Ne.symm he)
  have hh : (hops nav v w).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [ite_eq_right he, dite_eq_left hh]
  exact (mem_filter.mp hh.choose_spec).2

theorem label_eq {nav : V → B d → V} {nav' : W → B d → W} {v t : V} {w z : W}
    (he : v = t ↔ w = z) (ht : ∀ j, nav v j = t ↔ nav' w j = z) :
    label nav v t = label nav' w z := by
  have hh : hops nav v t = hops nav' w z := by ext i; simp [hops, ht]
  simp only [label, he, hh]

def chart (nav : V → B d → V) (ok : ∀ v w, w ∈ C v → ∃ i, nav v i = w) : Chart C d where
  label := label nav
  self v := by simp [label]
  inj v i hi j hj he := by
    have decode (i : V) (h : i ∈ insert v (C v)) : (label nav v i).elim v (nav v) = i :=
      label_spec nav ((mem_insert.mp h).imp_right (ok v i))
    rw [← decode i hi, he, decode j hj]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

theorem host_nav (v : G.V) (j : B D.scheme.d) :
    p.post.host (p.post.nav v j) = D.nav r (p.post.host v) j := by
  have hh : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 j := p.closed v j
  rw [Scheme.Posting.nav, dite_eq_left hh]
  exact hh.choose_spec

def resetChart : History.Reset.Chart G.C D.scheme.d :=
  History.Reset.chart p.post.nav fun v w he => by
    obtain ⟨i, hi, _⟩ := (p.core v w).mp he
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing Coloring History.Reset Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (c : CoreContact G.C)

abbrev columns := hops p.post.nav c.val.1 c.val.2

theorem contact_mem : p.contactCol c ∈ p.columns c := by
  exact mem_filter.mpr ⟨mem_univ _, p.post.host.injective ((p.host_nav _ _).trans (p.nav_contact c))⟩

include hu in
private theorem no_units (j : B D.scheme.d) (hj : j ∈ p.columns c) (hn : j ≠ p.contactCol c)
    (b : Cell D.scheme.h) : p.usedCol c.val.1 b j = ∅ := by
  apply p.unused hu
  rintro ⟨c', he⟩
  obtain ⟨hv, hj'⟩ := Prod.mk.inj he
  have hs : c'.val.1 = c.val.1 := p.post.host.injective hv
  have ht : p.post.nav c'.val.1 (p.contactCol c') = c'.val.2 := (mem_filter.mp (p.contact_mem c')).2
  rw [hs, hj'] at ht
  have eq : c' = c := Subtype.ext (Prod.ext hs (ht.symm.trans (mem_filter.mp hj).2))
  exact hn (hj'.symm.trans (congrArg p.contactCol eq))

include hu in
theorem column_load (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b =
      (∑ j ∈ p.columns c, (p.usedCol c.val.1 b j).card : ℕ) * w := by
  rw [p.contact_load hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  exact fun j hj hn => by rw [p.no_units hu c j hj hn, card_empty]

include hu in
theorem column_total (w : ℝ) :
    (∑ b, (coreDemands G.ix G.edge).amounts w c b) =
      (∑ j ∈ p.columns c, (D.unitCount r (p.post.host c.val.1) j).val : ℕ) * w := by
  rw [p.amount_total hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  intro j hj hn
  simp only [p.unit_count, p.no_units hu c j hj hn, card_empty, sum_const_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev tag (v : U.G.V) (x : Cell h) := (U.r (U.post.host v)).2 (U.post.block x)
abbrev pat (v : U.G.V) (x : Cell h) := S.decode (U.tag v x)

theorem stub_link (i : U.G.E) (t : Bool) :
    let v := Scheme.side U.G i t
    let q := Scheme.side U.G i (!t)
    (U.pat v (U.G.ix i)).peer 0 (U.post.stub i t) = some (U.post.index v q, 0, U.post.stub i (!t)) :=
  U.post.link i t

theorem endpoint (v : U.G.V) (x : Cell h) (t : Bool) (i : B S.e)
    (hp : 0 < (U.pat v x).width 0 i) (hd : (U.pat v x).direction 0 i = t)
    (he : ((U.pat v x).peer 0 i).isSome) :
    ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
  let p := U.post
  let z : S.Span := ((p.host v, p.block x, 0), i)
  have used : (S.peer U.r z).isSome := by simpa [Scheme.peer, Scheme.pattern, z, p, pat, tag] using he
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨z, ⟨0, hp⟩⟩
  have hit := congrArg Sigma.fst hq
  have key (i' : U.G.E) (b : Bool) (j : Fin u)
      (hs : (p.toSeating.ends (Scheme.endBit U.G i' b j)).1 = z) :
      ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
    have hspan := (p.ordered i' b j).1.symm.trans hs
    have hb : b = t := (p.dir i' b).symm.trans ((congrArg (S.direction U.r) hspan).trans hd)
    subst b
    obtain ⟨ha, hi⟩ := Prod.mk.inj hspan
    exact ⟨i', p.host.injective (Prod.mk.inj ha).1, p.block.injective (Prod.mk.inj (Prod.mk.inj ha).2).1, hi⟩
  change (p.toSeating.ends q).1 = z at hit
  rcases q with (i|e)|(i|e)
  · rw [← hit, p.input] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f false j hit
  · rw [← hit, p.output] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f true j hit

theorem stub_nav (e : U.G.E) (t : Bool) :
    let x := Scheme.side U.G e t
    let y := Scheme.side U.G e (!t)
    U.post.nav x (U.post.index x y) = y := by
  cases t
  · exact U.post.nav_target U.hu e
  · exact U.post.return_nav U.hu e

theorem transfer {e : U.G.E} {t : Bool} {v : U.G.V} {z : V.G.V}
    (hv : Scheme.side U.G e t = v) (ht : U.tag v (U.G.ix e) = V.tag z (U.G.ix e)) :
    ∃ f : V.G.E, Scheme.side V.G f t = z ∧ U.G.ix e = V.G.ix f ∧
      (∀ b, U.post.stub e b = V.post.stub f b) ∧
      U.post.index v (Scheme.side U.G e (!t)) = V.post.index z (Scheme.side V.G f (!t)) := by
  subst v
  let i := U.post.stub e t
  let x := U.G.ix e
  let v := Scheme.side U.G e t
  have pat : U.pat v x = V.pat z x := congrArg S.decode ht
  have eq := U.stub_link e t
  change (U.pat v x).peer 0 i = some _ at eq
  obtain ⟨f, hf, hx, hi⟩ := V.endpoint z x t i
    (by rw [← pat]; exact U.hu.trans_eq (U.post.length e t).symm)
    (by rw [← pat]; exact U.post.dir e t)
    (by rw [← pat, eq]; rfl)
  have other := V.stub_link f t
  dsimp only at other
  rw [hf, hx, hi, ← pat, eq, Option.some.injEq] at other
  refine ⟨f, hf, hx.symm, ?_, (Prod.mk.inj other).1⟩
  intro b
  by_cases hb : b = t
  · rw [hb]; exact hi.symm
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact (Prod.mk.inj (Prod.mk.inj other).2).2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (full : Bool)

abbrev adj := if full then U.G.N else U.G.C

structure Reading where
  flags : U.G.V → (Group.Flags S.d).obj
  counts : U.G.V → B S.d → ℕ
  chart : U.chart.label = label U.post.nav
  links : ∀ v z, z ∈ U.adj full v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).1 = true
  core : ∀ v z, z ∈ U.G.C v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).2 = true
  weight : ∀ (c : CoreContact U.G.C) x,
    U.amount c x = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, ((U.pat c.val.1 x).uses j).card : ℕ) * ((u : ℝ) / B')
  total : ∀ c : CoreContact U.G.C,
    (∑ x, U.amount c x) = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, counts c.val.1 j : ℕ) * ((u : ℝ) / B')

def reading {T : Template F} (U : Setup T.scheme T.scheme.h u a Δ D Y w B')
    (b : (Format.vec T.scheme.m T.header).obj) (p : T.Encodes (U.r, b) U.G)
    (he : p.post = U.post) (hc : U.chart = p.resetChart) : U.Reading T.full where
  flags v := T.flags (U.r, b) (U.post.host v)
  counts v j := (T.unitCount (U.r, b) (U.post.host v) j).val
  chart := by rw [hc, ← he]; rfl
  links v z := by
    change z ∈ T.adj U.G v ↔ _
    rw [p.edge, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  core v z := by
    rw [p.core, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  weight c x := by
    simp only [pat, tag, ← he, p.block]
    exact p.column_load U.hu c x _
  total c := by
    rw [← he]
    exact p.column_total U.hu c _

variable {U V full} (P : U.Reading full) (Q : V.Reading full)
  (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Look : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  mix : U.Z.π = V.Z.π
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z
  tag : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j
  load : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j

namespace Look
variable {P Q σ R n} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem group (x : Cell h) : U.Z.group x = V.Z.group x := by unfold Schedule.group; rw [p.mix]

theorem symm : Look Q P σ (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, p.mix.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm,
   fun r => (p.base r).symm, fun r x h => (p.tag r x ((p.group x).trans h)).symm,
   fun r x h => (p.load r x ((p.group x).trans h)).symm⟩

variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end Look
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Look
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w k n : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
  {σ : Cell a} {R : Relation U V} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {c : CoreContact U.G.C} {c' : CoreContact V.G.C}

include p in
theorem amounts (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' ∧ ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hs := p.columns hk hr hb
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, hs, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  constructor
  · change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
      (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
    rw [hc, hd, p.margin]
  · intro j hj
    rw [P.weight, Q.weight, hs]
    simp only [pat, p.tag ha j hj]

include p in
theorem siblings (hk : k + 1 < n) (hr : R k v z) : Siblings U V σ R k v z := by
  intro c t he
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp hm
  let w := V.post.nav z j
  have ht : R (k + 1) (unitEnds c (!t)) w := hj ▸ p.next hr j
  have hm' := (p.core (by omega) hr (p.widen hk.le ht)).mp hm
  have hl := p.labels (by omega) hr (p.widen hk.le ht)
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk ht hv⟩

include p in
theorem side (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    SurveySide U V σ R k := by
  refine ⟨p.mix, fun _ _ _ hr hi => p.base (p.widen (hi.trans hn.le) hr),
    fun _ _ _ hr hi => p.load (p.widen (hi.trans hn.le) hr), ?_, ?_, ?_⟩
  · intro i v z hr hi t ht hd
    have hm : t ∈ U.adj full v := by
      by_cases he : full = true
      · simpa [adj, he] using ht
      have h' := delayed (by simpa using he)
      have hc : t ∈ U.G.C v := by
        by_contra hbad
        simp only [delay, resetDelay, hbad, ite_false] at hd
        omega
      simpa [adj, he] using hc
    obtain ⟨j, hj, _⟩ := (P.links _ _).mp hm
    let t' := V.post.nav z j
    have ht' : R (i + 1) t t' := hj ▸ p.next hr j
    have hh := p.widen (by omega : i + 1 ≤ n) ht'
    have he := (p.links (by omega) hr hh).mp hm
    have hc := p.core (by omega) hr hh
    refine ⟨?_, t', ?_, ?_, ht'⟩
    · unfold delay resetDelay
      apply Nat.mul_pos (by decide)
      apply Nat.clog_pos (by decide)
      have := U.hΔ
      split_ifs <;> omega
    · unfold adj at he
      split at he <;> first | exact he | exact V.G.sub _ he
    · simp only [delay, resetDelay, hc]
  · intro i v z hr hi
    exact p.siblings (by omega) hr
  · intro i v z hr hi e t hx hv
    obtain ⟨f, hz, hb, hs, he⟩ := U.transfer V hv (p.tag (p.widen (by omega) hr) _ hx)
    have ht := p.next hr (U.post.index v (Scheme.side U.G e (!t)))
    have eh := U.stub_nav e t
    have fh := V.stub_nav f t
    dsimp only at eh fh
    rw [hv] at eh
    rw [hz] at fh
    rw [eh, he, fh] at ht
    exact ⟨f, hz, ⟨hb, hs, p.labels (by omega) hr (p.widen (by omega) ht)⟩, ht⟩

include p in
theorem region (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    Region U V σ R k :=
  ⟨⟨p.side hn hD delayed, p.symm.side hn hD delayed⟩, p.widen,
    fun r s => p.same (p.widen hn.le r) (p.widen hn.le s),
    fun h r s => p.labels (h.trans hn) r (p.widen hn.le s)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Look
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj}
  (p : A.Encodes r G) {a t Δ D Y w Z k d : ℕ} {W ε : ℝ}

def margin (Δ : ℕ) := 2 * Δ * 2 ^ (32 * Nat.clog 2 (2 * Δ))

theorem margin_eq (Δ : ℕ) : (margin Δ : ℝ) = reserveCount Δ := by simp [margin, reserveCount]

variable (ok : Fits (G := G) a t Δ D (margin Δ) Z k d W ε) (enough : 4 * coreBins Δ ≤ Y)
  (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def elected : Setup A.scheme A.scheme.h u a Δ D Y w W where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  post := p.post
  chart := p.resetChart
  k := t
  g := margin Δ
  ε := ε
  Z := p.resetSchedule ok
  bound := (p.resetSchedule ok).reserve G.cs G.sub ok.corePos ok.cdeg enough (margin_eq _)
  hu := ok.width
  hB := ok.capacity
  hΔ := ok.corePos
  deg := ok.cdeg
  space := space
  unit := unit

def reading : (p.elected ok enough space unit).Reading A.full :=
  Setup.reading _ r.2 p rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)

abbrev summary := Format.pair (.addr A.scheme.h) (.vec A.scheme.m (A.Statistics k))
abbrev pair := A.format.pair (summary A k)
abbrev data := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev row := (A.Statistics k).pair ((Group.Flags A.scheme.d).pair (.vec (A.scheme.h - a) (data A)))
abbrev bank := Fmt.groups A.scheme.m A.scheme.d a (row A a k)

def packet (x : (pair A k).obj) : (bank A a k).obj :=
  fun v => (A.nav x.1 v, fun i => (x.2.2 v, A.flags x.1 v, fun j =>
    let b := cellIndex _ (Mixing.original A.scheme.h a ha x.2.1 i j)
    ((x.1.1 v).2 b, A.counter x.1 v b)))

abbrev coincides (d n : ℕ) := Format.vec ((d + 1) * n) (.vec ((d + 1) * n) .bit)

def mask (n : ℕ) (r : A.format.obj) (v : B A.scheme.m) : (coincides A.scheme.d n).obj :=
  fun i j => decide (Neighborhood.walks n (A.nav r) v i = Neighborhood.walks n (A.nav r) v j)

abbrev sample (n t : ℕ) :=
  Format.pair (.pair .bit (.addr t)) (.pair (.pair (.addr A.scheme.h) (.addr a))
    (.pair (coincides A.scheme.d n) (Window.Walks n A.scheme.d (row A a k))))

def look (n t : ℕ) (x : (pair A k).obj) (v : B (A.scheme.m + t)) (i : B a) :
    (sample A a k n t).obj :=
  let p := Match.rowIndex A.scheme.m t v
  ((A.live x.1 p.1, p.2), (x.2.1, i), mask A n x.1 p.1, (Window.reads n (packet A a k ha x) p.1).2 i)

abbrev output (D : Template F) :=
  (data D).pair (.vec D.scheme.k (.vec D.scheme.e (BatchDescent.Trail.pointer (A.scheme) 0)))

abbrev whole (D : Template F) := D.format.pair (BatchDescent.Trail.controls (A.scheme) D.scheme 0)

def part (D : Template F) (x : (whole A D).obj) (v : B D.scheme.m) (i : B D.scheme.h) :
    (output A D).obj :=
  (((x.1.1 v).2 i, D.counter x.1 v i), x.2 v i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] (A : Template F) {u a Δ D Y w : ℕ} {W : ℝ}
  (U : Setup A.scheme A.scheme.h u a Δ D Y w W)

structure Board (k : ℕ) where
  read : U.Reading A.full
  tape : (Tile.pair A k).obj
  nav : ∀ v i, U.post.host (U.post.nav v i) = A.nav tape.1 (U.post.host v) i
  live : ∀ i, A.live tape.1 i = true ↔ i ∈ Set.range U.post.host
  frozen : ∀ v, A.frozen tape.1 (U.post.host v) = true ↔ U.G.frozen v
  flags : ∀ v, read.flags v = A.flags tape.1 (U.post.host v)
  counts : ∀ v j, read.counts v j = ((tape.2.2 (U.post.host v)).2 j).val
  depth : ∀ v, U.Z.base v = (tape.2.2 (U.post.host v)).1.val
  mix : U.Z.π = Packing.menu A.scheme.h tape.2.1
  margin : U.g = reserveCount Δ
  block : ∀ x, U.post.block x = cellIndex _ x
  tag : ∀ v x, U.tag v x = (tape.1.1 (U.post.host v)).2 (cellIndex _ x)
  load : ∀ v x, U.G.load v x = A.load (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  park : ∀ v x, push U.G.park U.L.charge (v, x) = A.park (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  past : ∀ v x, U.G.past (v, x) = A.past (A.counter tape.1 (U.post.host v) (cellIndex _ x))

variable {A} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {G : HostNet F L A.scheme.h u}
  {r : A.format.obj} (p : A.Encodes r G) {t Z k d : ℕ} {ε : ℝ}
  (ok : Template.Encodes.Fits (G := G) a t Δ D (Template.Encodes.margin Δ) Z k d W ε)
  (enough : 4 * coreBins Δ ≤ Y) (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def electedBoard : Board A (p.elected ok enough space unit) k where
  read := p.reading ok enough space unit
  tape := (r, A.mixerChoice a t Δ D u _ Z k d ok.depth W r,
    fun v => (A.baseDepth a t Δ D Z k d W r v, A.unitCount r v))
  nav := p.host_nav
  live := p.live
  frozen := p.frozen
  flags _ := rfl
  counts _ _ := rfl
  depth := p.reset_depth ok
  mix := p.reset_mixer ok
  margin := Template.Encodes.margin_eq Δ
  block := p.block
  tag v x := congrArg (r.1 (p.post.host v)).2 (p.block x)
  load v x := (p.load v x).symm.trans (by rw [p.block]; rfl)
  park v x := (p.park v x).symm.trans (by rw [p.block]; rfl)
  past v x := (p.past v x).symm.trans (by rw [p.block]; rfl)

namespace Board
variable {U} (b : Board A U k) (v : U.G.V)

def node (p : List (B A.scheme.d)) := Window.visit U.post.nav v p

include b in
theorem at_node (p : List (B A.scheme.d)) :
    U.post.host (node v p) = Window.visit (A.nav b.tape.1) (U.post.host v) p := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rw [show node v (j::p) = U.post.nav (node v p) j from rfl, b.nav, ih]
    rfl

def localRow (σ : Cell a) :=
  ((Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ)

theorem original (x : Cell A.scheme.h) :
    Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex _ (U.Z.group x))
      (cellIndex _ (splitCell a U.groups (U.Z.π x)).2) = x := by
  simp only [Mixing.original, Mixing.merge, Equiv.symm_apply_apply, ← b.mix]
  change U.Z.π.symm ((splitCell a U.groups).symm (splitCell a U.groups (U.Z.π x))) = x
  simp

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing Finset
open scoped Classical

namespace Child
variable {m d k l : ℕ} (r : (Input m d k l).obj)

theorem follow_hop (x : B m) (p : Option (B d)) :
    follow r.1 x (BatchDescent.Trail.hop d p) = p.elim x (r.1 x) := by
  cases p <;> simp [follow, BatchDescent.Trail.hop]

theorem build_hop (x : B (m + k)) (j : B l) (p : Option (B d)) (z : B k)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d p, z)) :
    let v := (Match.rowIndex m k x).1
    (build m d k l r).1 x j = (Match.rowIndex m k).symm (p.elim v (r.1 v), z) := by
  simp only [build, he, follow_hop]

theorem build_stay (x : B (m + k)) (j : B l)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d none, (Match.rowIndex m k x).2)) :
    (build m d k l r).1 x j = x :=
  (build_hop r x j none _ he).trans ((Match.rowIndex m k).symm_apply_apply _)

end Child

namespace Board
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W : ℝ}
  {U : Setup A.scheme A.scheme.h u a Δ D Y w W} (b : Board A U k)

theorem parent_hop (v z : U.G.V) (h : z ∈ insert v (U.adj A.full v)) :
    (U.chart.label v z).elim (U.post.host v) (A.nav b.tape.1 (U.post.host v)) = U.post.host z := by
  have ht : z = v ∨ ∃ i, U.post.nav v i = z := by
    rcases mem_insert.mp h with he|he
    · exact .inl he
    obtain ⟨i, hi, _⟩ := (b.read.links _ _).mp he
    exact .inr ⟨i, hi⟩
  have he := label_spec U.post.nav ht
  rw [← b.read.chart] at he
  cases hm : U.chart.label v z with
  | none => simp only [hm, Option.elim_none] at he; exact congrArg U.post.host he
  | some i =>
    simp only [hm, Option.elim_some] at he
    exact (b.nav _ i).symm.trans (congrArg U.post.host he)

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z Δ D k : ℕ}
  (G : HostNet F L h u)

def footprint (v : G.V × Cell h) := G.past v + G.tetherLoad v + degree G.pair v * u

theorem regroup_degree (ha : a ≤ h) (v : G.V × Cell h) :
    degree (G.regroup a ha).pair (splitAddr G.V a ha v) = degree G.pair v := by
  let e := splitAddr G.V a ha
  change degree (fun i => Prod.map e e (G.pair i)) (e v) = _
  rw [degree_map]
  simp

theorem regroup_footprint (ha : a ≤ h) (v : G.V × Cell h) :
    (G.regroup a ha).footprint (splitAddr G.V a ha v) = G.footprint v := by
  let e := splitAddr G.V a ha
  have ext : (exterior G.diagram (e ∘ G.units.place) (e v) : ℝ) = G.tetherLoad v := by
    rw [exterior_comp]
    simp [push, tetherLoad]
  unfold footprint
  rw [G.regroup_degree]
  change G.past (e.symm (e v)) + _ + _ = _
  rw [Equiv.symm_apply_apply, show (G.regroup a ha).tetherLoad _ = _ from Nat.cast_injective ext]

variable [Fintype T]

theorem footprint_le (hm : G.mass ≤ L.cap) (v : G.V × Cell h) :
    G.footprint v ≤ (2 : ℝ) ^ L.discount * G.load v.1 v.2 := by
  have hr := G.rate_le
  have hs := mul_nonneg L.pos.le (push_nonneg G.park L.charge L.nonneg v)
  have hi := mul_le_of_le_one_left
    (show 0 ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) by positivity) hr
  have hv : G.rate * (G.footprint v : ℝ) ≤ G.load v.1 v.2 := by
    simp only [load, footprint, Nat.cast_add, Nat.cast_mul]
    linarith only [hi, hs]
  rw [rate, ite_eq_left hm, one_div_mul_eq_div] at hv
  exact ((div_le_iff₀ (by positivity)).mp hv).trans_eq (mul_comm _ _)

theorem regroup_park (ha : a ≤ h) (v : G.V × Cell h) :
    push (G.regroup a ha).park L.charge (splitAddr G.V a ha v) = push G.park L.charge v := by
  let e := splitAddr G.V a ha
  change push (e ∘ G.park) L.charge (e v) = _
  simp [push]
  congr! 2

variable [Field F] {B : ℝ} {P : Gadget F} {H : HostNet F L h (P.b * z)}
  (s : H.Projection Δ D a) (g : Grouping H.N H.C Δ D k B H.load)
  (m : Matching (g.ends H.src H.ix) (g.ends H.dst H.ix) H.ix)
  (hz : 0 < z) (hle : Δ ≤ D) (i : g.Choice m P) (v : Site H.V h)

theorem push_route (l : H.V × Cell h → ℝ) :
    push (Function.uncurry (g.route m (g.layout m P i))) l v = push (assignment s g m i) l (s.place v) := by
  simp only [push, assignment, s.place.injective.eq_iff, Function.uncurry_def]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

theorem park_route : push (Function.uncurry (g.route m (g.layout m P i))) (push H.park L.charge) v = push ((contracted s g m hz hle i)).park L.charge (s.place v) := by
  rw [push_route s g m i, push_comp]
  rfl

theorem past_route :
    push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v = ((contracted s g m hz hle i)).past (s.place v) := by
  rw [push_route s g m i]
  change _ = (H.carried (assignment s g m i) (s.place v) : ℝ)
  simp only [carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]

theorem footprint_route : push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.footprint t : ℝ)) v ≤ ((contracted s g m hz hle i)).footprint (s.place v) := by
  have ext : push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.tetherLoad t : ℝ)) v = ((contracted s g m hz hle i)).tetherLoad (s.place v) := by
    rw [push_route s g m i]
    unfold tetherLoad
    erw [← exterior_comp, port_load]
  have add : push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.footprint t : ℝ)) v =
      push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v +
        push (Function.uncurry (g.route m (g.layout m P i))) (fun t => (H.tetherLoad t : ℝ)) v := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · simp only [footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  erw [add, ext, past_route s g m hz hle i]
  simp only [footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (s : D.Shows r Q)

def weight (a : Q.V × Cell D.scheme.h) :=
  D.load (D.counter r (s.host a.1) (cellIndex _ a.2))

theorem weight_eq (a : Q.V × Cell D.scheme.h) : s.weight a = push Q.frame.place Q.charge a := by
  rw [weight, s.amount]
  unfold push
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [s.vertex]
  simp only [s.host.injective.eq_iff, (cellIndex _).injective.eq_iff, ← Prod.ext_iff]
  congr

theorem weight_at (v : Q.diagram.V) : s.weight (Q.frame.place v) = Q.charge v := by
  rw [weight_eq]
  simp [push, Q.one.eq_iff]

theorem amount_at (v : Q.diagram.V) :
    D.load (D.counter r (s.pres.vertex v).1 (s.pres.vertex v).2.1) = Q.charge v := by
  rw [s.vertex]
  exact s.weight_at v

theorem occupied (hu : 0 < u) (i : B D.scheme.m) (j : B D.scheme.h) :
    0 < D.load (D.counter r i j) ↔ (i, j, 0) ∈ Set.range s.pres.vertex := by
  constructor
  · intro h
    by_contra hc
    have hz : D.load (D.counter r i j) = 0 := by
      rw [s.amount]
      refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
      rintro ⟨hi, hj⟩
      exact hc ⟨v, Prod.ext hi (Prod.ext hj (by rw [s.vertex]))⟩
    linarith
  · rintro ⟨v, hv⟩
    have := s.amount_at v
    rw [hv] at this
    rw [this]
    exact (Nat.cast_pos.mpr hu).trans_le (Q.floor v)

private theorem missing {J I : Type} [Fintype J] {f : J → I} {a : I} (l : J → ℝ)
    (h : ∀ j, f j ≠ a) : push f l a = 0 := by simp [push, h]

theorem frozen_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Fixed => Q.frame.place t.val) (fun t => Q.charge t.val) a =
      if D.frozen r (s.host a.1) then s.weight a else 0 := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [ite_eq_left (hv.mpr f)]
      let w : Q.freeze.Fixed := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = Q.charge w.val
      simp [push, Q.one.eq_iff, Subtype.val_inj]
    · rw [ite_eq_right (mt hv.mp f)]
      exact missing _ fun j he => f (Q.one he ▸ j.property)
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, ite_self]
    exact missing _ fun j => ha j.val

theorem mobile_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Core => Q.frame.place t.val) (fun t => (Q.diagram.arity t.val : ℝ)) a =
      if D.frozen r (s.host a.1) then 0 else max 0 (s.weight a - u) := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at, s.charge, add_sub_cancel_right, max_eq_right (Nat.cast_nonneg _)]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [ite_eq_left (hv.mpr f)]
      exact missing _ fun j he => j.property ((Q.one he).symm ▸ f)
    · rw [ite_eq_right (mt hv.mp f)]
      let w : Q.freeze.Core := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = (Q.diagram.arity w.val : ℝ)
      simp [push, Q.one.eq_iff, Subtype.val_inj]
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg _)), ite_self]
    exact missing _ fun j => ha j.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)

include hc in
private theorem park_at (v : Q.V) (i : Cell D.scheme.h) :
    ((D.cut u L.scale)).park (((D.cut u L.scale)).counter (D.remove u L.scale r) (s.host v) (cellIndex _ i)) = push ((Q.frame.hostOf hu L hL s.packets)).park L.charge (v, i) := by
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ hf.symm
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]

include hc in
private theorem load_at (v : Q.V) (i : Cell D.scheme.h) :
    ((D.cut u L.scale)).load (((D.cut u L.scale)).counter (D.remove u L.scale r) (s.host v) (cellIndex _ i)) = ((Q.frame.hostOf hu L hL s.packets)).load v i := by
  have h := HostNet.load_eq ((Q.frame.hostOf hu L hL s.packets)) (v, i)
  rw [show ((Q.frame.hostOf hu L hL s.packets)).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at h
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ h.symm
  change _ = push (fun j : Q.freeze.Core => Q.frame.place j.val) (fun j => (Q.diagram.arity j.val : ℝ)) (v, i)
    + L.scale * push (fun j : Q.freeze.Fixed => Q.frame.place j.val) L.charge (v, i)
  rw [s.mobile_weight, hf]
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]
  split <;> simp only [zero_add, mul_zero, add_zero]

def encode : ((D.cut u L.scale)).Encodes (D.remove u L.scale r) ((Q.frame.hostOf hu L hL s.packets)) where
  post := s.posting hu L hL
  block _ := rfl
  live := s.live
  frozen := s.frozen
  closed := s.closed
  reciprocal := s.reciprocal
  edge := s.edge
  core := s.core
  load := s.load_at hu L hL hc
  park := s.park_at hu L hL hc
  past _ _ := rfl

theorem span (j : (s.encode hu L hL hc).post.toPresentation.BorderSpan) :
    (s.encode hu L hL hc).post.toPresentation.borderWidth j = u :=
  s.pres.freeze_borderWidth Q.freeze (D.mobile r) s.kept s.uniform j

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
open Coloring
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F a b D.scheme.h} (p : D.Presents r P)

include p in

theorem fits {t : ℕ} (bound : ∀ v, P.diagram.arity v ≤ 2 ^ t) :
    D.scheme.Fits r.1 (2 ^ D.scheme.m + wd a + wd b) (D.scheme.h + t) := by
  refine p.pres.fits le_rfl fun i => ?_
  let e := Equiv.ofBijective p.pres.toSeating.atPin p.pres.toSeating.atPin_bijective
  let locate (q : D.scheme.fiber r.1 i) := e.symm q.val.val
  have loc (q : D.scheme.fiber r.1 i) : (p.pres.vertex (locate q).1).1 = i :=
    (congrArg (fun z => z.1.1.1) (e.apply_symm_apply q.val.val)).trans q.property
  let rank (v : P.diagram.V) : P.diagram.Port v ↪ B t :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa [Diagram.Port, Diagram.arity] using bound v))
  let encode (q : Σ v, P.diagram.Port v) := ((p.pres.vertex q.1).2.1, rank q.1 q.2)
  have eq_of_code (q s : Σ v, P.diagram.Port v)
      (he : (p.pres.vertex q.1).1 = (p.pres.vertex s.1).1) (hh : encode q = encode s) : q = s := by
    obtain ⟨v, k⟩ := q
    obtain ⟨w, l⟩ := s
    have hv : v = w := p.pres.vertex.injective (Prod.ext he
      (Prod.ext (congrArg (fun z : B D.scheme.h × B t => z.1) hh) (by rw [p.vertex, p.vertex])))
    subst w
    exact congrArg (Sigma.mk v) ((rank v).injective (congrArg Prod.snd hh))
  have hinj : Function.Injective (encode ∘ locate) := fun q s h =>
    Subtype.ext (Subtype.ext (e.symm.injective (eq_of_code _ _ ((loc q).trans (loc s).symm) h)))
  simpa [Scheme.load, pow_add] using Fintype.card_le_of_injective _ hinj

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

structure Meter where
  count : ℕ
  load : B count → ℝ
  park : B count → ℝ
  past : B count → ℕ
  encode : ℕ → ℝ → ℕ → B count

namespace Meter
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (M : Meter) (H : HostNet F L h u)

def read (w : H.V × Cell h) :=
  M.encode (H.tetherLoad w + Packing.degree H.pair w * u) (push H.park L.charge w) (H.past w)

def Valid : Prop :=
  ∀ w, M.load (M.read H w) = H.load w.1 w.2 ∧
    M.park (M.read H w) = push H.park L.charge w ∧ M.past (M.read H w) = H.past w

end Meter
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Meter
open Coloring Packing
open scoped Classical

private abbrev words (n : ℕ) := B n × B n × B n

private def pack (n : ℕ) : words n ≃ B (3 * n) := Fintype.equivOfCardEq (by
  simp only [words, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  congr 1; omega)

private def word (n x : ℕ) : B n := if h : x < 2 ^ n then ⟨x, h⟩ else 0

private theorem exact_word {n x : ℕ} (h : x < 2 ^ n) : (word n x).val = x := by simp [word, h]

def bounded (n : ℕ) (scale rate : ℝ) : Meter where
  count := 3 * n
  load i := let w := (pack n).symm i
            w.1.val + scale * w.2.1.val + rate * w.2.2.val
  park i := ((pack n).symm i).2.1.val
  past i := ((pack n).symm i).2.2.val
  encode a p c := pack n (word n a, word n ⌊p⌋₊, word n c)

variable {F T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem bounded_valid (n : ℕ) (rate : ℝ) (hr : G.rate = rate)
    (hi : ∀ v, G.footprint v < 2 ^ n)
    (hp : ∀ v, ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j) :
    (bounded n L.scale rate).Valid G := by
  intro v
  obtain ⟨j, hj, hp⟩ := hp v
  have ha : G.tetherLoad v + Packing.degree G.pair v * u < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  have hc : G.past v < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  simp only [read, bounded, hp, Nat.floor_natCast, Equiv.symm_apply_apply, exact_word ha,
    exact_word hj, exact_word hc, HostNet.load, hr, Prod.mk.eta, Nat.cast_add, Nat.cast_mul, and_self]

theorem parked (n : ℕ) (hl : ∀ v i, G.load v i < L.scale * (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) (v : G.V × Cell h) :
    ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j := by
  choose f hf using charge
  let j := ∑ t, if G.park t = v then f t else 0
  have hj : push G.park L.charge v = (j : ℝ) := by
    simp only [push, j, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hf]
  refine ⟨j, ?_, hj⟩
  have he : L.scale * j ≤ G.load v.1 v.2 := by
    unfold HostNet.load
    rw [hj]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
  have hh := lt_of_mul_lt_mul_left (he.trans_lt (hl _ _)) L.pos.le
  exact_mod_cast hh

theorem valid_of_charge (n : ℕ) (B : ℝ)
    (mass : G.mass ≤ L.cap) (load : ∀ v i, G.load v i ≤ B)
    (scale : B < L.scale * (2 : ℝ) ^ n) (size : (2 : ℝ) ^ L.discount * B < (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) :
    (bounded n L.scale (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  refine bounded_valid G n _ (ite_eq_left mass) ?_ ?_
  · intro v
    have hv := (G.footprint_le mass v).trans (mul_le_mul_of_nonneg_left (load v.1 v.2) (by positivity))
    exact_mod_cast hv.trans_lt size
  · exact parked G n (fun v i => (load v i).trans_lt scale) charge

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Meter
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

namespace Assembly.Template
variable (T : Template F)

abbrev sweep : Template F := { T with scheme := T.scheme.sweep }

variable {T} {Z : Type} [Fintype Z] {L : Packing.Fringe x y Z} {u : ℕ}
  {r : T.format.obj} {G : Packing.HostNet F L T.scheme.h u}

def Encodes.sweep (e : T.Encodes r G) : T.sweep.Encodes r G.sweep :=
  { e with post := e.post.sweep }

end Assembly.Template

end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {F : Type} [Field F] {u m n k : ℕ} {L : Set (Table F)} {A D E : Format}

theorem Map.pair {f : A.obj → D.obj} {g : A.obj → E.obj} (hu : 3 ≤ u)
    (hf : Map F u L A D f m) (hg : Map F u L A E g n) :
    Map F u L A (.pair D E) (fun x => (f x, g x)) (20 * A.width + m + n) := by
  have h : Circuit F A (.pair A A) (fun x => (x, x)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro x (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  exact ((Map.circuit hu h).comp (hf.par hg)).mono (by omega)

theorem Map.project {f : A.obj → D.obj} (hu : 3 ≤ u) (e : D.pins → A.pins)
    (he : ∀ x i, D.code (f x) i = A.code x (e i)) :
    Map F u L A D f (4 * (A.width + 2 * D.width)) := Map.circuit hu (Circuit.project e he)

theorem Map.cheap {h b d : ℕ} {f : A.obj → D.obj} (hu : 3 ≤ u) (hf : Cheap F h b A D f d) :
    Map F u L A D f (4 * (2 ^ h * (100 + b) ^ d)) := by
  obtain ⟨_, ht, hc⟩ := hf
  exact Map.circuit hu (ht.mono (by omega))

namespace Template

variable (D : Template F) (k : ℕ)
abbrev Depths := Mixing.Num D.scheme.m k
abbrev Next := Mixing.Matrix D.scheme.m D.scheme.d k
abbrev NetworkDepths := D.format.pair (D.Depths k)
private abbrev Queries := (D.Depths k).pair (.vec D.scheme.d (Perm D.scheme.m))

def nearDepth (x : (D.NetworkDepths k).obj) : (D.Next k).obj :=
  fun i j => x.2 (D.nav x.1 i j)

def nearCost := 4 * ((D.NetworkDepths k).width + 2 * (D.Queries k).width) +
  4 * (2 ^ D.scheme.m * (100 + (D.scheme.m + k + 2 ^ D.scheme.d)) ^ 12)

theorem near_net (hu : 3 ≤ u) :
    Map F u L (D.NetworkDepths k) (D.Next k) (D.nearDepth k) (D.nearCost k) := by
  let X := D.NetworkDepths k
  let Y := D.Queries k
  let b := D.scheme.m + k + 2 ^ D.scheme.d
  have prep : Map F u L X Y (fun x => (x.2, fun i j => D.nav x.1 j i)) (4 * (X.width + 2 * Y.width)) := by
    apply Map.project hu (Sum.elim Sum.inr (fun t => .inl (.inl (t.2.1, .inl (t.1, t.2.2)))))
    rintro x (i|i) <;> rfl
  have he : 0 < 2 ^ D.scheme.d := by positivity
  have hn := Cheap.neighbors F (.addr k) D.scheme.m b D.scheme.d
    (by unfold b; omega) (by rw [Format.width_addr]; unfold b; omega) (by unfold b; omega)
  exact prep.comp (Map.cheap hu hn)

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)

abbrev Sources := Format.vec (T.scheme.m) (.vec (T.scheme.h) T.MixSource)
abbrev Digits := Format.vec (T.scheme.h) (T.Summand d)
abbrev Split := Format.pair (Mixing.Num (T.scheme.h) d) (Mixing.Matrix (T.scheme.h) (T.scheme.d) T.CounterBits)
abbrev Stats := Format.vec (T.scheme.m) (T.Statistics k)
abbrev Window := Format.pair .bit ((Group.Flags (T.scheme.d)).pair (.pair (.addr k) (Mixing.Num (T.scheme.d) k)))
abbrev Windows := Format.vec (T.scheme.m) (Window T k)
abbrev Travel := (T.NetworkDepths k).pair (T.Depths k)
abbrev Heads := Format.vec T.widthCols (Mixing.Header k)
abbrev Sides := Format.pair (.vec (T.scheme.m) (Heads T k)) (Mixing.Matrix (T.scheme.m) (T.scheme.h) T.profileBits)
abbrev First := T.format.pair (Stats T k)
abbrev Both := (First T k).pair (T.Depths k)

def project (A B : Format) := 4 * (A.width + 2 * B.width)

def arity := 3 + T.MixSource.width + (T.Summand d).width + (d + (T.scheme.h)) + k +
  (Window T k).width + (Heads T k).width + T.profileBits + Mixing.arity T.widthCols (T.scheme.h) k T.profileBits d

def localCost := 2 ^ (T.scheme.h) * (1 + arity T k d) + project (Digits T d) (Split T d) +
  (4 * (2 ^ (T.scheme.h) * (100 + d) ^ 5) + (1 + arity T k d) + 4 * Mixing.collectCost (T.scheme.h) (T.scheme.d) T.CounterBits)

def tallyCost := project T.format (Sources T) + 2 ^ (T.scheme.m) * localCost T k d

def gatherCost := 24 * (Travel T k).width + project (Travel T k) (T.NetworkDepths k) +
  T.nearCost k + project ((Travel T k).pair (T.Next k)) (Windows T k)

def waveCost (n : ℕ) := project (T.NetworkDepths k) (T.Depths k) +
  n * (24 * (T.NetworkDepths k).width + gatherCost T k + 2 ^ (T.scheme.m) * (1 + arity T k d))

def profileCost := 20 * (T.NetworkDepths k).width +
  (project (T.NetworkDepths k) (Travel T k) + gatherCost T k + 2 ^ (T.scheme.m) * (1 + arity T k d)) +
  (project (T.NetworkDepths k) (Sources T) + 2 ^ (T.scheme.m) * (2 ^ (T.scheme.h) * (1 + arity T k d))) +
  project (Sides T k) (T.profileShape k)

def cost (n : ℕ) := 48 * T.format.width + tallyCost T k d +
  24 * (First T k).width + project (First T k) (T.NetworkDepths k) + waveCost T k d n +
  20 * (Both T k).width + project (Both T k) (T.NetworkDepths k) + profileCost T k d +
  Mixing.extractionCost (T.scheme.m) T.widthCols (T.scheme.h) k T.profileBits d + Mixing.cost ((T.scheme.m) + T.widthCols) (T.scheme.h) k d +
  project (Both T k) (Stats T k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)

structure Params where
  a : ℕ
  u : ℕ
  Δ : ℕ
  D : ℕ
  Z : ℕ
  g : ℕ
  W : ℝ

variable (C : Params)

def step (z : (Window T k).obj) : B k :=
  Fin.ofNat _ (Mixing.update C.Δ C.D z.2.1 z.2.2.1.val (fun j => (z.2.2.2 j).val))

def heads (z : (Window T k).obj) : (Heads T k).obj := T.heads z.1 z.2.2.1 z.2.2.2

def pack (z : T.MixSource.obj) : B T.profileBits := (Match.rowIndex _ _).symm z

variable [Field F]
open scoped Classical

abbrev election := Mixing.rowKeys C.g (T.getLoad C.u C.Z d) F (T.scheme.h) k

def keys :=
  insert (Mixing.graph F T.MixSource (T.Summand d) (T.summand C.Z d))
  (insert (Mixing.graph F (.addr (d + (T.scheme.h))) (.addr k) (request C.a C.Z k C.W))
  (insert (Mixing.graph F (Window T k) (.addr k) (step T k C))
  (insert (Mixing.graph F (Window T k) (Heads T k) (heads T k))
  (insert (Mixing.graph F T.MixSource (.addr T.profileBits) (pack T))
    (election T k d C)))))

theorem few : (keys T k d C).card ≤ 12 := by
  unfold keys
  iterate 5
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact Mixing.rowKeys_size ..

theorem narrow {v : Table F} (hv : v ∈ keys T k d C) :
    wd v.1 + wd v.2.1 ≤ arity T k d := by
  unfold arity
  simp only [keys, Finset.mem_insert] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | hv
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · exact (Mixing.rowKeys_arity _ _ hv).trans (Nat.le_add_left ..)

variable {u : ℕ} {L : Set (Table F)} (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)

omit [Field F] in
include ha in
theorem three : 3 ≤ u := by unfold arity at ha; omega

include ha hl in
theorem gate (A D : Format) (f : A.obj → D.obj) (hf : Mixing.graph F A D f ∈ keys T k d C) :
    Map F u L A D f (1 + arity T k d) := by
  have hb : A.width + D.width ≤ arity T k d := by
    simpa only [Mixing.graph, lookup, wd_word] using narrow T k d C hf
  exact (Mixing.gate (hb.trans ha) (hl hf)).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def readSource : (Sources T).pins → T.format.pins
  | (i, j, .inl x) => .inl (i, .inr (j, x))
  | (i, j, .inr x) => .inr (i, .inr (.inr (j, x)))

omit [Field F] in
theorem source_read (r : T.format.obj) (i : (Sources T).pins) :
    (Sources T).code (T.source r) i = T.format.code r (readSource T i) := by
  rcases i with ⟨i, j, x|x⟩ <;> rfl

include ha hl in
private theorem summary_net :
    Map F u L (.vec (T.scheme.h) T.MixSource) (T.Statistics k) (T.summary C.a C.Z k d C.W)
      (localCost T k d) := by
  have hu := three T k d ha
  have h₁ := gate T k d C ha hl T.MixSource (T.Summand d) (T.summand C.Z d)
    (Finset.mem_insert_self ..)
  have h₂ := gate T k d C ha hl (.addr (d + (T.scheme.h))) (.addr k) (request C.a C.Z k C.W)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have split : Map F u L (Digits T d) (Split T d) (fun q => (fun j => (q j).1, fun j => (q j).2))
      (project (Digits T d) (Split T d)) := by
    refine Map.project hu (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2))) ?_
    rintro q (i|i) <;> rfl
  have h₃ := (Map.cheap (L:=L) hu (cheap_total F (T.scheme.h) d)).comp h₂
  have h₄ := Map.circuit (L:=L) hu (Mixing.collect_net F (T.scheme.h) (T.scheme.d) T.CounterBits)
  exact ((Map.vec (t:=(T.scheme.h)) _ (fun _ => h₁)).comp split).comp (h₃.par h₄)

def tally (r : T.format.obj) : (Stats T k).obj := fun v =>
  (T.startDepth C.a C.Z k d C.W r v, T.unitCount r v)

include ha hl in
theorem tally_net : Map F u L T.format (Stats T k) (tally T k d C) (tallyCost T k d) := by
  have prep := Map.project (L:=L) (three T k d ha) (readSource T) (source_read T)
  exact prep.comp (Map.vec _ (fun _ => summary_net T k d C ha hl))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def gather (x : (Travel T k).obj) : (Windows T k).obj :=
  fun v => (T.live x.1.1 v, T.flags x.1.1 v, x.1.2 v, x.2 ∘ T.nav x.1.1 v)

theorem gather_net (hu : 3 ≤ u) : Map F u L (Travel T k) (Windows T k) (gather T k)
    (gatherCost T k) := by
  let A := Travel T k
  let B := T.NetworkDepths k
  let D := A.pair (T.Next k)
  have pick : Map F u L A B (fun x => (x.1.1, x.2)) (project A B) := by
    apply Map.project hu (Sum.elim (fun i => .inl (.inl i)) Sum.inr)
    rintro x (i|i) <;> rfl
  let f (x : D.obj) (v : Coloring.B (T.scheme.m)) := (T.live x.1.1.1 v, T.flags x.1.1.1 v, x.1.1.2 v, x.2 v)
  have last : Map F u L D (Windows T k) f (project D (Windows T k)) := by
    let j : (Windows T k).pins → D.pins
      | (v, .inl i) => .inl (.inl (.inl (.inr (v, .inl (.inl i)))))
      | (v, .inr (.inl i)) => .inl (.inl (.inl (.inr (v, .inr (.inl i)))))
      | (v, .inr (.inr (.inl i))) => .inl (.inl (.inr (v, i)))
      | (v, .inr (.inr (.inr i))) => .inr (v, i)
    apply Map.project hu j
    rintro x ⟨v, i|i|i|i⟩ <;> rfl
  have mid := (Map.circuit hu (Circuit.id F A)).pair hu (pick.comp (T.near_net k hu))
  exact (mid.comp last).mono (by unfold gatherCost; dsimp only [A, B, D]; omega)

def wave (n : ℕ) (x : (T.NetworkDepths k).obj) :=
  Mixing.wave C.Δ C.D (T.nav x.1) (T.flags x.1) x.2 n

include ha hl in
theorem wave_net (n : ℕ) : Map F u L (T.NetworkDepths k) (T.Depths k) (wave T k C n)
    (waveCost T k d n) := by
  have hu := three T k d ha
  induction n with
  | zero =>
    rw [waveCost, zero_mul, add_zero]
    exact Map.project hu Sum.inr (fun _ _ => rfl)
  | succ n ih =>
    have g := gate T k d C ha hl (Window T k) (.addr k) (step T k C) (by simp [keys])
    have upd := (gather_net T k hu).comp (Map.vec (t:=(T.scheme.m)) _ (fun _ => g))
    have data := (Map.circuit hu (Circuit.id F (T.NetworkDepths k))).pair hu ih
    exact (data.comp upd).mono (by unfold waveCost; rw [Nat.succ_mul n]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

include ha hl in
theorem profile_net : Map F u L (T.NetworkDepths k) (T.profileShape k) (fun x => T.profile x.1 x.2)
    (profileCost T k d) := by
  have hu := three T k d ha
  let A := T.NetworkDepths k
  have dup : Map F u L A (Travel T k) (fun x => (x, x.2)) (project A (Travel T k)) := by
    apply Map.project hu (Sum.elim id Sum.inr)
    rintro x (j|j) <;> rfl
  have head := gate T k d C ha hl (Window T k) (Heads T k) (heads T k) (by simp [keys])
  have first := (dup.comp (gather_net T k hu)).comp (Map.vec (t:=(T.scheme.m)) _ (fun _ => head))
  have data : Map F u L A (Sources T) (fun x => T.source x.1) (project A (Sources T)) :=
    Map.project hu (Sum.inl ∘ readSource T) (fun x i => source_read T x.1 i)
  have encode := gate T k d C ha hl T.MixSource (.addr T.profileBits) (pack T) (by simp [keys])
  have second := data.comp (Map.vec (t:=(T.scheme.m)) _ (fun _ => Map.vec (t:=(T.scheme.h)) _ (fun _ => encode)))
  have zip : Map F u L (Sides T k) (T.profileShape k) (fun x v => (x.1 v, x.2 v))
      (project (Sides T k) (T.profileShape k)) := by
    apply Map.project (A:=Sides T k) hu (fun p : (T.profileShape k).pins => p.2.elim (fun i => .inl (p.1, i)) (fun i => .inr (p.1, i)))
    rintro x ⟨v, i|i⟩ <;> rfl
  exact (Map.pair hu first second).comp zip

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def prepare (t : ℕ) (hk : (T.scheme.h) < 2 ^ k) (r : T.format.obj) : (History.Reset.Tile.pair T k).obj :=
  (r, T.mixerChoice C.a t C.Δ C.D C.u C.g C.Z k d hk C.W r,
    fun v => (T.baseDepth C.a t C.Δ C.D C.Z k d C.W r v, T.unitCount r v))

include ha hl in
theorem prepare_net (t : ℕ) (hk : (T.scheme.h) < 2 ^ k) :
    Map F u L T.format (History.Reset.Tile.pair T k) (prepare T k d C t hk) (cost T k d ((T.scheme.h) - t - C.a)) := by
  have hu := three T k d ha
  let A := First T k
  let D := Both T k
  let Y := T.NetworkDepths k
  have start : Map F u L A Y (fun x => (x.1, fun v => (x.2 v).1)) (project A Y) := by
    apply Map.project hu (Sum.map id (fun p => (p.1, .inl p.2)))
    rintro q (i|⟨i, j⟩) <;> rfl
  have select : Map F u L D Y (fun x => (x.1.1, x.2)) (project D Y) := by
    apply Map.project hu (Sum.map Sum.inl id)
    rintro q (i|i) <;> rfl
  have stats : Map F u L D (Stats T k) (fun x v => (x.2 v, (x.1.2 v).2)) (project D (Stats T k)) := by
    apply Map.project (A:=D) hu (fun p : (Stats T k).pins => p.2.elim (fun i => .inr (p.1, i)) (fun i => .inl (.inr (p.1, .inr i))))
    rintro q ⟨i, j|j⟩ <;> rfl
  have input := Map.circuit (L:=L) hu (Circuit.id F T.format)
  have sums := Map.pair hu input (tally_net T k d C ha hl)
  have run := start.comp (wave_net T k d C ha hl ((T.scheme.h) - t - C.a))
  have mid := sums.comp (Map.pair hu (Map.circuit hu (Circuit.id F A)) run)
  have prof := select.comp (profile_net T k d C ha hl)
  have keys' : (election T k d C : Set (Table F)) ⊆ L := by
    intro i hi
    apply hl
    iterate 5 apply Finset.mem_insert_of_mem
    exact hi
  have win := Mixing.elect_records (m:=(T.scheme.m)) C.g (T.getLoad C.u C.Z d) hk
    ((Nat.le_add_left ..).trans ha) keys'
  have elect := mid.comp (Map.pair hu (prof.comp win) stats)
  exact (Map.pair hu input elect).mono (by unfold cost; dsimp only [A, D, Y, First, Both]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {a b : Wire}
  {G : Diagram F a b} (p : S.Seating r G)

def Bond (x y : G.End) : Prop :=
  S.Joins r (p.ends x) (p.ends y) ∧ S.Joins r (p.ends y) (p.ends x) ∧
    S.direction r (p.ends x).1 = x.isRight ∧ S.direction r (p.ends y).1 = y.isRight

theorem Bond.swap {p} {x y : G.End} (h : Bond (S := S) (r := r) p x y) : p.Bond y x :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

def Free (x : G.End) : Prop := S.peer r (p.ends x).1 = none ∧ S.direction r (p.ends x).1 = x.isRight

structure Connected : Prop where
  used : ∀ i, S.peer r i ≠ none → 0 < S.width r i
  bond : ∀ e, p.Bond (.inl (.inr e)) (.inr (.inr e))
  input : ∀ i, p.Free (.inl (.inl i))
  output : ∀ i, p.Free (.inr (.inl i))

namespace Connected
variable {p} (h : p.Connected)
include h

private theorem other {q : S.Pin r} {j : S.Span} (he : S.peer r q.1 = some j) :
    S.peer r j = some q.1 ∧ q.2.val < S.width r j ∧ S.direction r q.1 ≠ S.direction r j := by
  obtain ⟨x, rfl⟩ := p.ends.surjective q
  have aux {y : G.End} (b : p.Bond x y) (hn : x.isRight ≠ y.isRight) :
      S.peer r j = some (p.ends x).1 ∧ (p.ends x).2.val < S.width r j ∧
        S.direction r (p.ends x).1 ≠ S.direction r j := by
    rw [b.1.1, Option.some.injEq] at he
    subst j
    rw [b.1.2, b.2.2.1, b.2.2.2]
    exact ⟨b.2.1.1, (p.ends y).2.isLt, hn⟩
  rcases x with (i|e)|(i|e)
  · rw [(h.input i).1] at he
    cases he
  · exact aux (h.bond e) Bool.false_ne_true
  · rw [(h.output i).1] at he
    cases he
  · exact aux (h.bond e).swap Bool.false_ne_true.symm

private theorem size {i j : S.Span} (he : S.peer r i = some j) : S.width r i ≤ S.width r j := by
  by_contra! hn
  exact (lt_irrefl _) (h.other (q := ⟨i, ⟨_, hn⟩⟩) he).2.1

theorem proper : S.Proper r := by
  intro i j he
  have hi := h.used i (by rw [he]; simp)
  obtain ⟨hj, _, hd⟩ := h.other (q := ⟨i, ⟨0, hi⟩⟩) he
  exact ⟨hj, le_antisymm (h.size he) (h.size hj), hd⟩

def presentation : S.Presentation r G :=
  ⟨p, h.proper, fun i => (h.bond i).1, fun i => (h.input i).1, fun i => (h.output i).1⟩

theorem directed : h.presentation.Directed := by
  rintro ((i|e)|(i|e))
  · exact (h.input i).2
  · exact (h.bond e).2.2.1
  · exact (h.output i).2
  · exact (h.bond e).2.2.2

end Connected
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
open Coloring

abbrev Input (m d d' p : ℕ) : Format :=
  .pair (.vec p (.vec d (.addr m))) (.vec d' (.vec p (.addr m)))

abbrev Output (d d' p : ℕ) : Format :=
  .vec p (.vec d (.vec d' (.vec p .bit)))

def mask {m d d' p : ℕ} (x : (Input m d d' p).obj) : (Output d d' p).obj :=
  fun i j y t => decide (x.1 i j = x.2 y t)

theorem mask_circuit (F : Type) [Field F] (m d d' p : ℕ) :
    Circuit F (Input m d d' p) (Output d d' p) mask ((100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100) := by
  let A := Input m d d' p
  let D := Format.vec p (.vec d (.vec d' (.vec p (.pair (.addr m) (.addr m)))))
  let f : A.obj → D.obj := fun x i j y t => (x.1 i j, x.2 y t)
  have wire : Circuit F A D f (A.width + 2 * D.width) := by
    apply Circuit.project (A := A) (D := D) (fun (i, j, y, t, b) =>
      Sum.elim (fun z => Sum.inl (i, j, z)) (fun z => Sum.inr (y, t, z)) b)
    rintro x ⟨i, j, y, t, z|z⟩ <;> rfl
  have eqs := Circuit.map (h := p) _ (fun _ =>
    Circuit.map (h := d) _ (fun _ =>
      Circuit.map (h := d') _ (fun _ =>
        Circuit.map (h := p) _ (fun _ => numeric_eq F m))))
  refine (wire.comp eqs).mono ?_
  simp only [A, D, Input, Format.width_vec, Format.width_pair, Format.width_addr]
  let s := 100 + m + 2 ^ d + 2 ^ d' + 2 ^ p
  have h₁ : 0 ≤ 2 ^ d := Nat.zero_le _
  have h₂ : 0 ≤ 2 ^ d' := Nat.zero_le _
  have h₃ : 0 ≤ 2 ^ p := Nat.zero_le _
  have hs : 100 ≤ s := by dsimp [s]; omega
  have hm : m ≤ s := by dsimp [s]; omega
  have hd : 2 ^ d ≤ s := by dsimp [s]; omega
  have hd' : 2 ^ d' ≤ s := by dsimp [s]; omega
  have hp : 2 ^ p ≤ s := by dsimp [s]; omega
  calc
    _ ≤ s * (s * s) + s * (s * s) + 2 * (s * (s * (s * (s * (s + s))))) + s * (s * (s * (s * (2 * s + s)))) := by
      gcongr; omega
    _ = 2 * s ^ 3 + 7 * s ^ 5 := by ring
    _ ≤ 9 * s ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < s by omega) (show 3 ≤ 5 by decide)
      omega
    _ ≤ s ^ 6 := by rw [show s ^ 6 = s * s ^ 5 by ring]; gcongr; omega
    _ ≤ s ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

private theorem read_budget (n u v l : ℕ) :
    (100 + (n + u + v + l + u * l)) ^ 50 ≤ (100 + n + u + v + l) ^ 100 := by
  rw [show 100 = 2 * 50 from rfl, pow_mul]
  gcongr
  ring_nf
  omega

theorem local_read (F : Type) [Field F] (n a d p l : ℕ) (ha : a ≤ n) :
    Circuit F (.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n)))))
      (.vec a (.vec p (.addr l))) (fun x i j => x.1 (x.2 i j).1 (x.2 i j).2)
      (2 ^ n * (100 + n + 2 ^ d + 2 ^ p + l) ^ 100) := by
  let A := Format.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n))))
  let U := Format.vec d (.addr l)
  let k := n + 2 ^ d + 2 ^ p + l + 2 ^ d * l
  have := Nat.lt_two_pow_self (n := d)
  have := Nat.lt_two_pow_self (n := p)
  have hn : n ≤ k := by unfold k; omega
  have hd : 2 ^ d ≤ k := by unfold k; omega
  have hp : 2 ^ p ≤ k := by unfold k; omega
  have hl : l ≤ k := by unfold k; omega
  have hdn : d + n ≤ k := by unfold k; omega
  have hu : U.width ≤ k := by rw [Format.width_vec, Format.width_addr]; unfold k; omega
  have hrows : 2 ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ha
  let up := Fin.castLEEmb hrows
  let down := Function.invFun up
  have cancel (i : B a) : down (up i) = i := Function.leftInverse_invFun up.injective i
  have hA : A.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [mul_left_comm (2 ^ d)]
    calc
      _ ≤ 2 ^ n * k + 2 ^ n * (k * k) := by
        have h : 2 ^ d * l ≤ k := by unfold k; omega
        gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hv (V : Format) (hv : V.width ≤ k) : (Format.vec n V).width ≤ 2 ^ n * (100 + k) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (by nlinarith only [hv])
  have table : Cheap F n k A (.vec n U) (fun x i t => x.1 t i) 3 :=
    Cheap.project F hA (hv U hu) (fun z => .inl (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  have each (j : B p) : Cheap F n k A (.vec n (.addr l))
      (fun x i => x.1 (x.2 (down i) j).1 (x.2 (down i) j).2) 13 := by
    have block : Cheap F n k A (Perm n) (fun x i => (x.2 (down i) j).2) 3 :=
      Cheap.project F hA (hv (.addr n) (by simpa))
        (fun z => .inr (down z.1, j, .inr z.2)) (fun _ _ => rfl)
    have near : Cheap F n k A (.vec n (.addr d)) (fun x i => (x.2 (down i) j).1) 3 :=
      Cheap.project F hA (hv (.addr d) (by rw [Format.width_addr]; omega))
        (fun z => .inr (down z.1, j, .inl z.2)) (fun _ _ => rfl)
    have records := (table.pair block).comp (Cheap.lookup F n k U hn hu)
    have read := (near.pair records).zip.comp
      (Cheap.map _ (fun _ : B n => Match.read_one F (.addr l) (by omega) (by simpa) hd))
    exact read.mono (d := 13) (by decide)
  let Z := Format.vec p (.vec n (.addr l))
  let W := Format.vec a (.vec p (.addr l))
  have hz : Z.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [Z, Format.width_vec, Format.width_addr, pow_two]
    rw [mul_left_comm (2 ^ p)]
    gcongr <;> omega
  have hw : W.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [W, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have out : Cheap F n k Z W (fun x i j => x j (up i)) 3 :=
    Cheap.project F hz hw (fun z => (z.2.1, up z.1, z.2.2)) (fun _ _ => rfl)
  have ans := (Cheap.share _ each hp).comp out
  simp only [Function.comp_def, cancel] at ans
  obtain ⟨m, hm, hcost⟩ := ans.mono (d := 50) (by decide)
  refine hm.mono ((show m ≤ 2 ^ n * (100 + k) ^ 50 by omega).trans ?_)
  exact Nat.mul_le_mul_left _ (read_budget n (2 ^ d) (2 ^ p) l)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G)

def original : ((Z.border.attach Z.core)).V ≃ G.V :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl Z.frozen)

def joinedPin (i : ((Z.border.attach Z.core)).V) : ((Z.border.attach Z.core)).Port i ≃ S.LocalPin r (p.vertex (original Z i)) :=
  match i with
  | .inl v => p.pin v.val
  | .inr v => p.pin v.val

def joinedSeat : S.Seating r (Z.border.attach Z.core) where
  vertex := (original Z).toEmbedding.trans p.vertex
  pin := p.joinedPin Z
  cover i := by
    obtain ⟨v, hv⟩ := p.cover i
    obtain ⟨u, rfl⟩ := (original Z).surjective v
    exact ⟨u, hv⟩
  sample v t := by rcases v with v|v <;> exact p.sample v.val t
  vacant v hv t := p.vacant v (by
    rintro ⟨i, rfl⟩
    obtain ⟨u, rfl⟩ := (original Z).surjective i
    exact hv ⟨u, rfl⟩) t

private def joinedEnd : ((Z.border.attach Z.core)).End ≃ G.End :=
  ((Equiv.refl _).sumCongr Z.edges).sumCongr ((Equiv.refl _).sumCongr Z.edges)

theorem joined_at (i : ((Z.border.attach Z.core)).End) :
    (p.joinedSeat Z).ends i = p.toSeating.ends (joinedEnd Z i) := by
  rcases i with (_|_|_|_)|(_|_|_|_) <;> rfl

def joined : S.Presentation r (Z.border.attach Z.core) where
  toSeating := p.joinedSeat Z
  proper := p.proper
  input i := by rw [joined_at]; exact p.input i
  output i := by rw [joined_at]; exact p.output i
  internal i := by rw [joined_at, joined_at]; exact p.internal (Z.edges i)

theorem joined_directed (hd : p.Directed) : (p.joined Z).Directed := by
  intro i
  change S.direction r ((p.joinedSeat Z).ends i).1 = _
  rw [joined_at, hd]
  cases i <;> rfl

theorem joined_boundary (i : slots x ⊕ slots y) :
    (p.joined Z).boundary i = p.boundary i := by
  apply Subtype.ext
  cases i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
open Coloring

abbrev Packet (m d p a : ℕ) (A : Format) : Format :=
  .pair (.vec p (.addr m)) (.pair (.vec p (.vec d (.addr m))) (.vec a A))

abbrev Input (m d m' d' p a : ℕ) (A : Format) :=
  Fmt.bank m' d' (Packet m d p a A)

abbrev Row (d d' p : ℕ) (A : Format) : Format :=
  .pair (Alias.Output d d' p) (.pair A (.vec d' A))

abbrev Output (d m' d' p a : ℕ) (A : Format) : Format :=
  .vec m' (.vec a (Row d d' p A))

def cost (m d m' d' p a : ℕ) (A : Format) (v N : ℕ) :=
  gatherCost m' d' v N +
  56 * (Input m d m' d' p a A).width +
  32 * (Format.vec m' (.vec d' (Packet m d p a A))).width +
  8 * (Format.vec m' (Alias.Input m d d' p)).width +
  4 * (Format.vec m' (Alias.Output d d' p)).width +
  8 * (Output d m' d' p a A).width +
  4 * (2 ^ m' * (100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100)

variable {F : Type} [Field F] {u v N m d m' d' p a : ℕ}
  {A : Format} {L : Set (Table F)} {I : Type*}

def view (x : (Input m d m' d' p a A).obj) : (Output d m' d' p a A).obj :=
  fun i j =>
    (Alias.mask ((x i).2.2.1, fun t => (x ((x i).1 t)).2.1),
     (x i).2.2.2 j, fun t => (x ((x i).1 t)).2.2.2 j)

theorem run (hu : 3 ≤ u) (ht : Access F u L (m' + d') v N)
    (hc : (Packet m d p a A).width ≤ v) (X : I → (Input m d m' d' p a A).obj)
    (hx : ∀ i, Fmt.Reciprocal (Packet m d p a A) (X i)) :
    Assembly.Computes F u L (Input m d m' d' p a A) (Output d m' d' p a A)
      X (fun i => view (X i)) (fun _ => 1) (cost m d m' d' p a A v N) := by
  let T := Input m d m' d' p a A
  let R := Format.vec m' (.vec d' (Packet m d p a A))
  let U := Format.vec m' (Alias.Input m d d' p)
  let V := Format.vec m' (Alias.Output d d' p)
  let W := Format.pair T R
  let Y := Format.pair V W
  let Z := Output d m' d' p a A
  let select : W.obj → U.obj := fun x i => ((x.1 i).2.2.1, fun t => (x.2 i t).1)
  have pre : Circuit F W U select (W.width + 2 * U.width) := by
    apply Circuit.project (A := W) (D := U) (fun (i, b) =>
      Sum.elim (fun y => .inl (i, .inr (.inr (.inl y))))
        (fun t => .inr (i, t.1, .inl t.2)) b)
    rintro x ⟨i, b|b⟩ <;> rfl
  have cmp := pre.comp (Circuit.map (h := m') _ (fun _ => Alias.mask_circuit F m d d' p))
  let arrange : Y.obj → Z.obj := fun x i j =>
    (x.1 i, (x.2.1 i).2.2.2 j, fun t => (x.2.2 i t).2.2 j)
  have post : Circuit F Y Z arrange (Y.width + 2 * Z.width) := by
    apply Circuit.project (A := Y) (D := Z) (fun (i, j, b) =>
      Sum.elim (fun y => .inl (i, y)) (Sum.elim
        (fun y => .inr (.inl (i, .inr (.inr (.inr (j, y))))))
        (fun t => .inr (.inr (i, t.1, .inr (.inr (j, t.2)))))) b)
    rintro x ⟨i, j, b|b|b⟩ <;> rfl
  have read := (cmp.pair (Circuit.id F W)).comp post
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu (Circuit.id F T)) (fun _ => rfl)
  have both := keep.pair hu (gather_neighbors (Packet m d p a A) hu ht hc X hx)
  have h := both.comp (Computes.of_map (Map.circuit hu read)
    (y := fun i => view (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  unfold cost
  simp only [W, Y, Format.width_pair, T, R, U, V, Z]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F]

namespace Pattern
variable {d k e : ℕ} (P : Assembly.Pattern F d k e) (mobile : Bool) (peerMobile : B d → Bool)

def lane (mobile : Bool) : B 1 := if mobile then 0 else 1

def reseat : Assembly.Pattern F d 1 e where
  width j s := if j = lane mobile then P.width 0 s else 0
  direction _ s := P.direction 0 s
  peer j s := if j = lane mobile
    then (P.peer 0 s).map (fun a => (a.1, lane (peerMobile a.1), a.2.2)) else none
  value j z := if h : j = lane mobile
    then P.value 0 (fun s i => z s (i.cast (ite_eq_left h).symm)) else 1

end Pattern

namespace Template
variable (D : Template F) (u : ℕ) (scale : ℝ)

abbrev borderCode := Format.pair (.addr D.scheme.cutCode.width) (.addr D.count)

abbrev border : Attachment (D.cut u scale) where
  k := 1
  e := D.scheme.e
  ℓ := D.borderCode.width
  decode i :=
    let k := D.scheme.cutCode.serial.symm (D.borderCode.serial.symm i).1
    (D.scheme.decode k.1).reseat k.2.1 k.2.2
  live i j :=
    let c := D.borderCode.serial.symm i
    decide (0 < D.load c.2 ∧ j = Pattern.lane (D.scheme.cutCode.serial.symm c.1).2.1)
  charge i _ := D.load (D.borderCode.serial.symm i).2
  coreSpan := Function.Embedding.refl _

def enclose (r : D.format.obj) : (D.border u scale).format.obj :=
  (D.remove u scale r, fun v i => D.borderCode.serial ((((D.remove u scale r).1 v).2 i), D.counter r v i))

theorem border_length : (D.border u scale).ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d + D.count := by
  change D.borderCode.width = _
  rw [borderCode, Format.width_pair, Format.width_addr, Format.width_addr]
  exact congrArg (·+D.count) D.scheme.cut_length

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)

def dest (v : ((D.scheme)).Vtx) : ((Attachment.scheme (D.border u scale))).Vtx := (v.1, v.2.1, Pattern.lane (D.mobile r v.1))
abbrev newSpan (t : ((D.scheme)).Span) : ((Attachment.scheme (D.border u scale))).Span := (dest D u scale r t.1, t.2)
def src (v : ((Attachment.scheme (D.border u scale))).Vtx) : ((D.scheme)).Vtx := (v.1, v.2.1, 0)

theorem pattern (v : ((Attachment.scheme (D.border u scale))).Vtx) :
    ((Attachment.scheme (D.border u scale))).pattern (Attachment.rows (D.border u scale) (D.enclose u scale r)) v = (((D.scheme)).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1) := by
  simp only [Scheme.pattern, Attachment.rows, Attachment.scheme, border, enclose, remove, Scheme.remove,
    Equiv.symm_apply_apply, src, nav]

theorem width (v : ((Attachment.scheme (D.border u scale))).Vtx) (i : B D.scheme.e) :
    ((Attachment.scheme (D.border u scale))).width (Attachment.rows (D.border u scale) (D.enclose u scale r)) (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1) then ((D.scheme)).width r.1 (src D u scale v, i) else 0 := by
  rw [Scheme.width, pattern]
  rfl

theorem peer (v : ((Attachment.scheme (D.border u scale))).Vtx) (i : B D.scheme.e) :
    ((Attachment.scheme (D.border u scale))).peer (Attachment.rows (D.border u scale) (D.enclose u scale r)) (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1)
      then (((D.scheme)).peer r.1 (src D u scale v, i)).map (newSpan D u scale r) else none := by
  rw [Scheme.peer, pattern]
  unfold Pattern.reseat
  dsimp only
  split
  · simp only [Scheme.peer, Option.map_map]
    rfl
  · rfl

theorem untouched (v : ((Attachment.scheme (D.border u scale))).Vtx) (h : v.2.2 ≠ Pattern.lane (D.mobile r v.1))
    (t : ((Attachment.scheme (D.border u scale))).LocalPin (Attachment.rows (D.border u scale) (D.enclose u scale r)) v → Bool) : ((Attachment.scheme (D.border u scale))).table (Attachment.rows (D.border u scale) (D.enclose u scale r)) v t = 1 := by
  have aux (q : Assembly.Pattern F D.scheme.d 1 D.scheme.e)
      (he : q = (((D.scheme)).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1))
      (x : ∀ j, Fin (q.width v.2.2 j) → Bool) : q.value v.2.2 x = 1 := by
    subst q; exact dite_eq_right h
  exact aux _ (pattern D u scale r v) _

variable (h : D.scheme.k = 0)

include h in
omit [Field F] in
theorem slot (v : ((D.scheme)).Vtx) : v.2.2 = 0 := by
  apply Fin.ext
  have hv := v.2.2.isLt
  simp only [h, pow_zero, Fin.val_zero] at *
  omega

include h in
theorem src_dest (v : ((D.scheme)).Vtx) : src D u scale (dest D u scale r v) = v :=
  Prod.ext rfl (Prod.ext rfl (slot D h v).symm)

theorem dest_src (v : ((Attachment.scheme (D.border u scale))).Vtx) (hv : v.2.2 = Pattern.lane (D.mobile r v.1)) :
    dest D u scale r (src D u scale v) = v := Prod.ext rfl (Prod.ext rfl hv.symm)

include h in
theorem width_at (t : ((D.scheme)).Span) : ((Attachment.scheme (D.border u scale))).width (Attachment.rows (D.border u scale) (D.enclose u scale r)) (newSpan D u scale r t) = ((D.scheme)).width r.1 t := by
  rw [newSpan, width, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem peer_at (t : ((D.scheme)).Span) :
    ((Attachment.scheme (D.border u scale))).peer (Attachment.rows (D.border u scale) (D.enclose u scale r)) (newSpan D u scale r t) = (((D.scheme)).peer r.1 t).map (newSpan D u scale r) := by
  rw [newSpan, peer, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem direction_at (t : ((D.scheme)).Span) :
    ((Attachment.scheme (D.border u scale))).direction (Attachment.rows (D.border u scale) (D.enclose u scale r)) (newSpan D u scale r t) = ((D.scheme)).direction r.1 t := by
  rw [Scheme.direction, pattern]
  change (((D.scheme)).pattern r.1 t.1).direction 0 t.2 = _
  rw [Scheme.direction, slot D h t.1]

def pin (v : ((D.scheme)).Vtx) : ((D.scheme)).LocalPin r.1 v ≃ ((Attachment.scheme (D.border u scale))).LocalPin (Attachment.rows (D.border u scale) (D.enclose u scale r)) (dest D u scale r v) :=
  Equiv.sigmaCongrRight fun j => finCongr (width_at D u scale r h (v, j)).symm

private theorem preserved {d k e : ℕ} (P : Assembly.Pattern F d k e) (q : Assembly.Pattern F d 1 e)
    (j : B k) (hj : j = 0) (b : Bool) (f : B d → Bool) (he : q = P.reseat b f)
    (hw : ∀ i, P.width j i = q.width (Pattern.lane b) i)
    (z : ∀ i, Fin (q.width (Pattern.lane b) i) → Bool) :
    q.value (Pattern.lane b) z = P.value j (fun i t => z i (t.cast (hw i))) := by
  subst q; subst j
  exact dite_eq_left rfl

theorem table_at (v : ((D.scheme)).Vtx) (t : ((Attachment.scheme (D.border u scale))).LocalPin (Attachment.rows (D.border u scale) (D.enclose u scale r)) (dest D u scale r v) → Bool) :
    ((Attachment.scheme (D.border u scale))).table (Attachment.rows (D.border u scale) (D.enclose u scale r)) (dest D u scale r v) t = ((D.scheme)).table r.1 v (t ∘ pin D u scale r h v) :=
  preserved _ _ _ (slot D h v) _ _ (pattern D u scale r (dest D u scale r v))
    (fun i => (width_at D u scale r h (v, i)).symm) (fun j k => t ⟨j, k⟩)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F)

private theorem serial_bits (A : Format) :
    ∃ e : (Format.addr A.width).pins → A.pins,
      ∀ x i, (Format.addr A.width).code (A.serial x) i = A.code x (e i) := by
  refine ⟨@Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _)), fun x i => ?_⟩
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private abbrev RequestCut := D.scheme.cutInput.pair D.format
private abbrev CutReply := D.scheme.cut.format.pair D.format

private def requestCut (s : D.format.obj) : D.RequestCut.obj := ((s.1, D.mobile s), s)

private theorem ask_cut :
    Circuit F D.format D.RequestCut D.requestCut (D.format.width + 34 * D.RequestCut.width) := by
  have h : Install.Depends (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) 1 := by
    have pin (i : D.RequestCut.pins) (j : D.format.pins) (f : Bool → Bool)
        (he : ∀ t, D.RequestCut.code (D.requestCut t) i = f (D.format.code t j)) :
        ∃ s : Finset D.format.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) x i =
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply, h j (by simp)]
    rintro ((i|⟨v, b⟩)|i)
    · exact pin _ (.inl i) id (fun _ => rfl)
    · exact pin _ (.inr (v, .inl (.inr b))) Bool.not (fun _ => rfl)
    · exact pin _ i id (fun _ => rfl)
  exact h.bnet F

variable (u : ℕ) (scale : ℝ)

private def emitCut (s : D.CutReply.obj) : (D.border u scale).format.obj :=
  ((s.1, fun v => ((s.2.2 v).1, D.flags s.2 v, fun j =>
    D.cutCounter.serial (D.frozen s.2 v, D.counter s.2 v j))),
    fun v j => D.borderCode.serial ((s.1 v).2 j, D.counter s.2 v j))

private theorem emit_cut :
    Circuit F D.CutReply (D.border u scale).format (D.emitCut u scale)
      (D.CutReply.width + 2 * (D.border u scale).format.width) := by
  obtain ⟨k, hk⟩ := serial_bits D.cutCounter
  obtain ⟨l, hl⟩ := serial_bits D.borderCode
  let counter (v : B D.scheme.m) (j : B D.scheme.h) : D.cutCounter.pins → D.CutReply.pins
    | .inl b => .inr (.inr (v, .inl (.inr b)))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let border (v : B D.scheme.m) (j : B D.scheme.h) : D.borderCode.pins → D.CutReply.pins
    | .inl b => .inl (v, .inr (j, b))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let pin : (D.border u scale).format.pins → D.CutReply.pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (v, .inl i)) => .inr (.inr (v, .inl i))
    | .inl (.inr (v, .inr (.inl i))) => .inr (.inr (v, .inr (.inl i)))
    | .inl (.inr (v, .inr (.inr (j, i)))) => counter v j (k i)
    | .inr (v, j, i) => border v j (l i)
  refine Circuit.project pin ?_
  rintro s ((i | ⟨v, i|i|⟨j, i⟩⟩) | ⟨v, j, i⟩)
  · rfl
  · rfl
  · rfl
  · refine (hk (D.frozen s.2 v, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (counter v j (k i))
    cases k i <;> rfl
  · refine (hl ((s.1 v).2 j, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (border v j (l i))
    cases l i <;> rfl

def encloseCost := D.scheme.cutCost + 200 * (D.format.width + D.scheme.cutInput.width +
  D.scheme.cut.format.width + (D.border u scale).format.width)

theorem enclose_net {w : ℕ} {L : Set (Table F)} (hw : 3 ≤ w) :
    Map F w L D.format (D.border u scale).format (D.enclose u scale) (D.encloseCost u scale) := by
  have cut := (D.scheme.map_remove (L := L) hw).par (Map.circuit hw (Circuit.id F D.format))
  have network := ((Map.circuit hw D.ask_cut).comp cut).comp (Map.circuit hw (D.emit_cut u scale))
  refine network.mono ?_
  unfold encloseCost RequestCut CutReply
  rw [Format.width_pair D.scheme.cutInput D.format, Format.width_pair D.scheme.cut.format D.format]
  omega

private theorem enclose_price :
    D.encloseCost u scale =
      2 ^ (D.scheme.m) * (848 * (((2 ^ D.scheme.d)) * (D.scheme.m)) + 800 * ((2 ^ D.scheme.d)) + 1040 + 12 * (100 + ((D.scheme.m) + ((2 ^ D.scheme.d)))) ^ 12) +
      2 ^ ((D.scheme.m) + (D.scheme.h)) * (1048 * (D.scheme.ℓ) + 600 * D.count + 608 * ((2 ^ D.scheme.d)) + 808) := by
  have hc : (D.cut u scale).count = 1 + D.count := by
    change D.cutCounter.width = _
    rw [cutCounter, Format.width_pair, Format.width_bit, Format.width_addr]
  have hi : D.scheme.cutInput.width = 2 ^ (D.scheme.m) * (((2 ^ D.scheme.d)) * (D.scheme.m) + 2 ^ (D.scheme.h) * (D.scheme.ℓ)) + 2 ^ (D.scheme.m) := by
    rw [Scheme.cutInput, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr,
      Format.width_vec, Format.width_bit, mul_one]
  have hr : D.scheme.cut.format.width = 2 ^ (D.scheme.m) * (((2 ^ D.scheme.d)) * (D.scheme.m) + 2 ^ (D.scheme.h) * ((D.scheme.ℓ) + 1 + ((2 ^ D.scheme.d)))) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr, Scheme.cut_length]
  have ho : (D.border u scale).format.width =
      2 ^ (D.scheme.m) * (((2 ^ D.scheme.d)) * ((D.scheme.m) + 2) + 2 + 2 ^ (D.scheme.h) * (((D.scheme.ℓ) + 1 + ((2 ^ D.scheme.d))) + (1 + D.count))) + 2 ^ (D.scheme.m) * (2 ^ (D.scheme.h) * ((D.scheme.ℓ) + 1 + ((2 ^ D.scheme.d)) + D.count)) := by
    rw [Attachment.width, border_length, Template.width, hc]
    change 2 ^ (D.scheme.m) * (((2 ^ D.scheme.d)) * ((D.scheme.m) + 2) + 2 + 2 ^ (D.scheme.h) * (D.scheme.cut.ℓ + (1 + D.count))) + _ = _
    rw [Scheme.cut_length]
  rw [encloseCost, Scheme.cutCost, hi, hr, ho, D.width, pow_add]
  generalize (100 + ((D.scheme.m) + ((2 ^ D.scheme.d)))) ^ 12 = w
  ring

theorem enclose_bound {s : ℕ} (hs : 10000 + ((2 ^ D.scheme.d)) + (D.scheme.ℓ) + D.count ≤ s) :
    D.encloseCost u scale ≤ 2 ^ (D.scheme.m) * (s + (D.scheme.m)) ^ 13 + 2 ^ ((D.scheme.m) + (D.scheme.h)) * s ^ 2 := by
  rw [enclose_price]
  generalize ((2 ^ D.scheme.d)) = n at *
  have hs' : 10000 ≤ s := by omega
  let t := s + (D.scheme.m)
  have hn : n ≤ t := by unfold t; omega
  have hm : (D.scheme.m) ≤ t := Nat.le_add_left ..
  have ht : 10000 ≤ t := hs'.trans (Nat.le_add_right ..)
  have hpow : (100 + ((D.scheme.m) + n)) ^ 12 ≤ t ^ 12 := Nat.pow_le_pow_left (by unfold t; omega) _
  have hprod : n * (D.scheme.m) ≤ t ^ 12 := by
    refine (Nat.mul_le_mul hn hm).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht' : t ≤ t ^ 12 := Nat.le_self_pow (by decide) t
  have h₁ : 848 * (n * (D.scheme.m)) + 800 * n + 1040 + 12 * (100 + ((D.scheme.m) + n)) ^ 12 ≤ t ^ 13 := calc
    _ ≤ t ^ 12 * 3000 := by omega
    _ ≤ t ^ 12 * t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm
  have h₂ : 1048 * (D.scheme.ℓ) + 600 * D.count + 608 * n + 808 ≤ s ^ 2 := calc
    _ ≤ s * 4000 := by omega
    _ ≤ s * s := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_two _).symm
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)
variable (h : D.scheme.k = 0) {x y : Wire} {G : Diagram F x y}
    (p : D.scheme.Presentation r.1 G)

def position : ((D.scheme)).Vtx ↪ ((Attachment.scheme (D.border u scale))).Vtx :=
  ⟨(dest D u scale r), (show Function.LeftInverse (src D u scale) (dest D u scale r) from src_dest D u scale r h).injective⟩

def seat : ((Attachment.scheme (D.border u scale))).Seating (Attachment.rows (D.border u scale) (D.enclose u scale r)) G where
  vertex := p.vertex.trans (position D u scale r h)
  pin i := (p.pin i).trans (pin D u scale r h (p.vertex i))
  sample v t := (table_at D u scale r h _ t).trans (p.sample _ _)
  cover := by
    rintro ⟨⟨v, j⟩, k⟩
    have hw := k.pos
    rw [width] at hw
    split at hw
    · rename_i hv
      obtain ⟨a, ha⟩ := p.cover ⟨(src D u scale v, j), ⟨0, hw⟩⟩
      exact ⟨a, (congrArg (dest D u scale r) ha).trans (dest_src D u scale r v hv)⟩
    · exact (lt_irrefl _ hw).elim
  vacant v hv t := by
    by_cases e : v.2.2 = Pattern.lane (D.mobile r v.1)
    · obtain ⟨w, rfl⟩ : v ∈ Set.range (dest D u scale r) := ⟨_, dest_src _ _ _ _ v e⟩
      apply (table_at D u scale r h w t).trans
      exact p.vacant w (fun ⟨i, he⟩ => hv ⟨i, congrArg (dest D u scale r) he⟩) _
    · exact untouched D u scale r v e t

def put (j : ((D.scheme)).Pin r.1) : ((Attachment.scheme (D.border u scale))).Pin (Attachment.rows (D.border u scale) (D.enclose u scale r)) := ⟨(newSpan D u scale r) j.1, j.2.cast (width_at D u scale r h j.1).symm⟩

theorem ends (i : G.End) : ((seat D u scale r h p)).ends i = put D u scale r h (p.toSeating.ends i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  rfl

include h p in
theorem proper : ((Attachment.scheme (D.border u scale))).Proper (Attachment.rows (D.border u scale) (D.enclose u scale r)) := by
  rintro ⟨v, i⟩ t ht
  rw [peer] at ht
  split at ht
  swap
  · contradiction
  rename_i he
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ht
  have hv : (v, i) = (newSpan D u scale r) (src D u scale v, i) := Prod.ext (dest_src D u scale r v he).symm rfl
  obtain ⟨hb, hw, hd⟩ := p.proper _ _ hk
  rw [hv, peer_at _ _ _ _ h, hb, Option.map_some, width_at _ _ _ _ h, width_at _ _ _ _ h,
    direction_at _ _ _ _ h, direction_at _ _ _ _ h]
  exact ⟨rfl, hw, hd⟩

def present : ((Attachment.scheme (D.border u scale))).Presentation (Attachment.rows (D.border u scale) (D.enclose u scale r)) G where
  toSeating := (seat D u scale r h p)
  proper := proper D u scale r h p
  internal i := by
    rw [ends, ends]
    refine ⟨?_, (p.internal i).2⟩
    rw [put, peer_at _ _ _ _ h, (p.internal i).1]
    rfl
  input i := by rw [ends, put, peer_at _ _ _ _ h, p.input]; rfl
  output i := by rw [ends, put, peer_at _ _ _ _ h, p.output]; rfl

theorem directed (hd : p.Directed) : (present D u scale r h p).Directed := by
  intro i
  change ((Attachment.scheme (D.border u scale))).direction (Attachment.rows (D.border u scale) (D.enclose u scale r)) (((seat D u scale r h p)).ends i).1 = _
  rw [ends, put, direction_at _ _ _ _ h, hd]

theorem boundary (i : slots x ⊕ slots y) :
    ((present D u scale r h p).boundary i).val = put D u scale r h (p.boundary i).val := by
  cases i
  · exact ends D u scale r h p _
  · exact ends D u scale r h p _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)

abbrev attached := FreezeInput.present D u L.scale r h (s.pres.joined Q.freeze)

theorem vertex_at (v : Q.freeze.Core ⊕ Q.freeze.Fixed) :
    (s.attached h L).vertex v = FreezeInput.dest D u L.scale r (s.pres.vertex ((Scheme.Presentation.original Q.freeze) v)) := rfl

theorem mobile_lane (v : Q.freeze.Core) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 0 :=
  ite_eq_left ((s.kept _).mpr v.property)

theorem frozen_lane (v : Q.freeze.Fixed) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 1 :=
  ite_eq_right (fun h => (s.kept _).mp h v.property)

private theorem active (v : ((D.border u L.scale)).scheme.Vtx) :
    ((D.border u L.scale)).live (((D.enclose u L.scale r)).2 v.1 v.2.1) v.2.2 = true ↔
      0 < D.load (D.counter r v.1 v.2.1) ∧ v.2.2 = Pattern.lane (D.mobile r v.1) := by
  simp only [border, enclose, remove, Scheme.remove, Equiv.symm_apply_apply, decide_eq_true_eq]

include hu in
private theorem occupied_lane (v : ((D.border u L.scale)).scheme.Vtx) :
    ((D.border u L.scale)).live (((D.enclose u L.scale r)).2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range (s.attached h L).vertex := by
  rw [active, s.occupied hu]
  constructor
  · rintro ⟨⟨j, hj⟩, he⟩
    obtain ⟨i, rfl⟩ := ((Scheme.Presentation.original Q.freeze)).surjective j
    refine ⟨i, ?_⟩
    rw [s.vertex_at, hj]
    exact Prod.ext rfl (Prod.ext rfl he.symm)
  · rintro ⟨i, rfl⟩
    rw [s.vertex_at]
    refine ⟨⟨(Scheme.Presentation.original Q.freeze) i, ?_⟩, rfl⟩
    rw [s.vertex]
    rfl

def encloses : ((D.border u L.scale)).Encloses (D.enclose u L.scale r) (Q.frame.hostOf hu L hL s.packets) Q.freeze.border where
  full := rfl
  tether := hL
  core := s.encode hu L hL hc
  pres := s.attached h L
  directed := FreezeInput.directed D u L.scale r h (s.pres.joined Q.freeze)
    (s.pres.joined_directed Q.freeze s.directed)
  occupied := s.occupied_lane h hu L
  slot _ := 1
  positive _ := by exact (by decide : (1 : B 1) ≠ 0)
  internal v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.mobile_lane v, s.vertex]
    rfl
  frozen v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.frozen_lane v, s.vertex]
    rfl
  charge v := by
    have hm := s.weight_at v.val
    simp only [border, enclose, Equiv.symm_apply_apply]
    exact hm.trans (congrFun hc v).symm
  ordered v j := ⟨rfl, rfl⟩

theorem attached_boundary (i : slots x ⊕ slots y) :
    ((s.attached h L).boundary i).val =
      FreezeInput.put D u L.scale r h (s.pres.boundary i).val := by
  rw [attached, FreezeInput.boundary, s.pres.joined_boundary]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)

theorem outer_lane (i : slots x ⊕ slots y) : ((s.attached h L).boundary i).val.1.1.2.2 = (1 : B 1) := by
  have he : (s.pres.boundary i).val.1.1 = s.pres.vertex (portEnd Q.diagram i) := by
    cases i <;> exact s.pres.end_station _
  rw [s.attached_boundary]
  change Pattern.lane (D.mobile r (s.pres.boundary i).val.1.1.1) = _
  rw [he]
  exact s.frozen_lane ⟨_, Q.freeze.exterior i⟩

theorem retag : s.pres.Retag (s.attached h L) where
  m := rfl
  owner i := by unfold Scheme.owner; rw [attached_boundary]; rfl
  block i := by rw [attached_boundary]; rfl
  span i := by rw [attached_boundary]; rfl
  offset i := by rw [attached_boundary]; rfl
  left i j := (FreezeInput.slot D h _).trans (FreezeInput.slot D h _).symm
  right i j := (s.outer_lane h L i).trans (s.outer_lane h L j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end
end
