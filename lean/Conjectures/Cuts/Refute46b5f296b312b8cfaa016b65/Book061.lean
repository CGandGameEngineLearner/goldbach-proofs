import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book053
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book060
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

abbrev ChildHeader := Format.vec (D.size a) (.pair (.pair .bit .bit) (Group.Flags (D.degree a Δ C)))

def childHeader (r : D.format.obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((D.childLive a r i, D.childFrozen a r i),
    fun j => (true, Child.coreFlags (D.childNav a ha Δ C r) (D.childCore a ha Δ r) i j))

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (hd : 0 < Δ) (hc : Δ ≤ C)

theorem child_frozen (v : Site G.V (D.scheme.h - a)) :
    D.childFrozen a r ((Child.host p.post.host (D.scheme.h - a)) v) = true ↔ G.frozen v.1 := by
  rw [childFrozen, Child.host_parts]
  exact p.frozen v.1

include hd hc in
theorem child_closed (v : Site G.V (D.scheme.h - a)) (j : B (D.degree a Δ C)) :
    (D.childNav a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v) j ∈ Set.range (Child.host p.post.host (D.scheme.h - a)) := by
  obtain ⟨w, _, hw⟩ := ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).mp ⟨j, rfl⟩
  exact ⟨w, hw⟩

include hd in
theorem child_edge (v w : Site G.V (D.scheme.h - a)) :
    w ∈ (if D.full then ((G.project a ha Δ C hc)).N else ((G.project a ha Δ C hc)).C) v ↔
      ∃ j, (D.childNav a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v) j = (Child.host p.post.host (D.scheme.h - a)) w ∧ (((D.childHeader a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v)).2 j).1 = true := by
  have he : (∃ j, (D.childNav a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v) j = (Child.host p.post.host (D.scheme.h - a)) w) ↔ w ∈ cube (near (D.adj G) (D.bound Δ C)) v := by
    refine ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).trans ?_
    simp
  simp only [childHeader, and_true]
  rw [he]
  by_cases ht : D.full = true
  · rw [adj, bound, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    rfl
  · rw [adj, bound, ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
    rfl

include hd in
theorem child_core (v w : Site G.V (D.scheme.h - a)) :
    w ∈ ((G.project a ha Δ C hc)).C v ↔ ∃ j, (D.childNav a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v) j = (Child.host p.post.host (D.scheme.h - a)) w ∧ (((D.childHeader a ha Δ C r) ((Child.host p.post.host (D.scheme.h - a)) v)).2 j).2 = true := by
  have he : (∃ j, D.childCore a ha Δ r ((Child.host p.post.host (D.scheme.h - a)) v) j = (Child.host p.post.host (D.scheme.h - a)) w) ↔ w ∈ ((G.project a ha Δ C hc)).C v := by
    refine ((D.core_presents a ha p).mem hd v _).trans ?_
    change (∃ u ∈ cube (near G.C Δ) v, (Child.host p.post.host (D.scheme.h - a)) u = (Child.host p.post.host (D.scheme.h - a)) w) ↔ w ∈ cube (near G.C Δ) v
    simp
  simp only [childHeader, Child.coreFlags, decide_eq_true_eq]
  constructor
  · intro hw
    have hh := D.child_hop a ha Δ C p hd hc v w hw
    exact ⟨_, hh, by rw [hh]; exact he.mpr hw⟩
  · rintro ⟨j, hj, k, hk⟩
    exact he.mp ⟨k, hk.trans hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev Candidate := Branches.format D.scheme.m a ((D.scheme.h - a) + D.scheme.e) b

abbrev Source := Window.Source D.scheme (D.scheme.h - a) b
abbrev Batch := Fmt.groups D.scheme.m D.scheme.d a (D.Source a b)

def light (i : B ((D.scheme.h - a) + 1)) (j : B (D.scheme.h - a)) := decide (thick (colorIndex (D.scheme.h - a) i) ((cellIndex (D.scheme.h - a)).symm j))

def recolor (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : (D.Source a b).obj :=
  (x.1, x.2.1, D.light a c, x.2.2.2)

def score (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : B ((D.scheme.h - a) + D.scheme.e + 1) :=
  let row := Match.rows (D.recolor a b x c).2.2
  ⟨(Finset.univ.filter fun i => row.control.1 i).card, by
    refine (Finset.card_filter_le _ _).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ ((D.scheme.h - a) + D.scheme.e) := by positivity
    omega⟩

abbrev Vote := Format.vec ((D.scheme.h - a) + 1) (.addr ((D.scheme.h - a) + D.scheme.e + 1))
def vote (x : Bool × (D.Source a b).obj) : (D.Vote a).obj :=
  if x.1 then D.score a b x.2 else fun _ => 0

def sample (r : D.format.obj) (X : (D.Batch a b).obj) (i : B (D.scheme.m + a)) :=
  let y := Match.rowIndex D.scheme.m a i
  (D.live r y.1, (X y.1).2 y.2)

def winner (r : D.format.obj) (X : (D.Batch a b).obj) : B ((D.scheme.h - a) + 1) :=
  elect ⊤ (fun c i => D.vote a b (D.sample a b r X i) c)

def scout (r : D.format.obj) (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj)
    (x : (D.Candidate a b).obj) : (D.Batch a b).obj :=
  Window.gather D.scheme a (D.scheme.h - a) b (D.position a ha) (r.1, labels, fun _ => false, x)

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G)
  {Δ C k : ℕ} {cost : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load)

theorem nav_eq (v : G.V) (t : B D.scheme.d) :
    p.post.host (p.post.nav v t) = D.nav r (p.post.host v) t := by
  have h : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 t := p.closed v t
  rw [Scheme.Posting.nav, dite_eq_left h]
  exact h.choose_spec

variable (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj) (z : (D.Candidate a b).obj)
  (hl : ∀ v i j, labels (p.post.host v) (cellIndex a i) (cellIndex (D.scheme.h - a) j) = intervalCode (D.scheme.h - a) (g.here (v, i) j).2)

include hl in
theorem records (c : B ((D.scheme.h - a) + 1)) (v : G.V) (i : Cell a) :
    (D.recolor a b ((D.scout a ha b r labels z (p.post.host v)).2 (cellIndex a i)) c).2.2 =
      p.post.records a ha g (colorIndex (D.scheme.h - a) c) (v, i) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    let w := (splitCell a ha).symm (i, j)
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, position, Equiv.symm_apply_apply]
    exact Prod.ext (hl v i j) (by rw [Scheme.Posting.localStub, p.block])
  · funext j t
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, Equiv.symm_apply_apply]
    change labels (D.nav r (p.post.host v) t) _ _ = _
    rw [← D.nav_eq p]
    exact hl _ _ _

include hl in
theorem winner_eq : colorIndex (D.scheme.h - a) (D.winner a b r (D.scout a ha b r labels z)) =
    p.post.color a ha g (Group.embed p.post.host a) := by
  let X := D.scout a ha b r labels z
  let f := Group.embed p.post.host a
  have he : (fun c i => D.vote a b (D.sample a b r X i) c) = ballots f (p.post.colorScore a ha g) := by
    funext c i
    by_cases h : i ∈ Set.range f
    · obtain ⟨⟨v, j⟩, rfl⟩ := h
      simp only [ballots, f.injective.extend_apply, sample, f, Group.row_embed, vote,
        (p.live _).mpr ⟨v, rfl⟩, ↓reduceIte]
      apply Fin.ext
      simp only [score, Scheme.Posting.colorScore]
      erw [D.records a ha b p g labels z hl c v j]
    · have hz : D.live r (Match.rowIndex D.scheme.m a i).1 ≠ true := by
        intro h'
        obtain ⟨v, hv⟩ := (p.live _).mp h'
        let j := (cellIndex a).symm (Match.rowIndex D.scheme.m a i).2
        refine h ⟨(v, j), (Match.rowIndex _ _).injective ?_⟩
        simp only [f, Group.row_embed, hv, j, Equiv.apply_symm_apply]
      simp only [ballots, Function.extend_apply' _ _ _ h, sample, vote]
      erw [ite_eq_right hz]
  exact congrArg (fun x => colorIndex (D.scheme.h - a) (elect ⊤ x)) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

private abbrev Lists := Format.pair (.pair (D.Status a) (D.Status a)) (.vec (D.size a) (.vec (D.degree a Δ C) .bit))

private def collate (x : (D.Lists a Δ C).obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((x.1.1 i, x.1.2 i), fun j => (true, x.2 i j))

private theorem collate_net : Circuit F (D.Lists a Δ C) (D.ChildHeader a Δ C)
    (D.collate a Δ C) ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width) := by
  have h : Install.Depends ((D.ChildHeader a Δ C).code ∘ D.collate a Δ C ∘ (D.Lists a Δ C).code.symm) 1 := by
    rintro ⟨i, (⟨⟩ | ⟨⟩) | ⟨j, ⟨⟩ | ⟨⟩⟩⟩
    · exact ⟨{.inl (.inl (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨{.inl (.inr (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨{.inr (i, j, ())}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
  exact h.bnet F

def headerCost :=
  5 * D.format.width + (5 * D.format.width + D.statusCost a + (D.format.width + 2 * (D.Status a).width)) +
    (5 * D.format.width + D.navCost a (D.degree a Δ C) + D.navCost a (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d) + 2 ^ (D.size a) * (100 + ((D.size a) + 2 ^ (D.degree a Δ C) + 2 ^ (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d))) ^ 16) +
    ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width)

theorem header_net : Circuit F D.format (D.ChildHeader a Δ C)
    (D.childHeader a ha Δ C) (D.headerCost a Δ C) := by
  have hf : Circuit F D.format (D.Status a) (D.childFrozen a) (D.format.width + 2 * (D.Status a).width) :=
    Circuit.project (fun i => .inr ((Match.rowIndex _ _ i.1).1, .inl (.inr i.2))) (fun _ _ => rfl)

  obtain ⟨k, hk, h⟩ := Child.cheap_coreFlags F (t := (D.size a) + 2 ^ (D.degree a Δ C) + 2 ^ (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d))
    ((Nat.le_add_right (D.size a) (2 ^ (D.degree a Δ C))).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left (2 ^ (D.degree a Δ C)) (D.size a)).trans (Nat.le_add_right _ _)) (Nat.le_add_left (2 ^ (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d)) _)
  have flags := hk.mono (show k ≤ 2 ^ (D.size a) * (100 + ((D.size a) + 2 ^ (D.degree a Δ C) + 2 ^ (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d))) ^ 16 from le_trans (Nat.le_add_left _ _) h)
  have nav : Circuit F D.format (Neighborhood.Rows (D.size a) (D.degree a Δ C)) (D.childNav a ha Δ C) (D.navCost a (D.degree a Δ C)) :=
    D.nav_net a ha false (D.bound Δ C)
  have core : Circuit F D.format (Neighborhood.Rows (D.size a) (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d)) (D.childCore a ha Δ) (D.navCost a (Child.nextWidth (D.scheme.h - a) Δ D.scheme.d)) :=
    D.nav_net a ha true Δ
  have lists := nav.pair core
  have all := (((D.status_net a).pair hf).pair (lists.comp flags)).comp (D.collate_net a Δ C)
  unfold headerCost
  exact all

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)
  {u : ℕ} {L : Set (Table F)}

abbrev Poll := D.format.pair (D.Batch a b)
abbrev PollRow := Format.pair .bit (D.Source a b)
abbrev Polls := Format.vec ((D.scheme.m + a)) (D.PollRow a b)
abbrev Votes := Format.vec ((D.scheme.m + a)) (D.Vote a)

def voteTable := weightTable (A := D.PollRow a b) (D := D.Vote a) (D.vote a b) (fun _ => (1 : F))

def pollCost := 4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
  2 ^ ((D.scheme.m + a)) * (1 + (D.PollRow a b).width + (D.Vote a).width) +
  4 * (3 * (D.Votes a).width + 2 ^ ((((D.scheme.h - a)) + 1)) * (2 ^ ((D.scheme.m + a)) * (100 + ((((D.scheme.h - a)) + D.scheme.e + 1))) ^ 5 + (100 + (((((D.scheme.h - a)) + 1)) + (((((D.scheme.h - a)) + D.scheme.e + 1)) + ((D.scheme.m + a))))) ^ 42))

theorem sampling :
    Circuit F (D.Poll a b) (D.Polls a b) (fun x => D.sample a b x.1 x.2)
      ((D.Poll a b).width + 2 * (D.Polls a b).width) := by
  let pins : (D.Polls a b).pins → (D.Poll a b).pins
    | (i, .inl t) => .inl (.inr ((Match.rowIndex D.scheme.m a i).1, .inl (.inl t)))
    | (i, .inr t) => .inr ((Match.rowIndex D.scheme.m a i).1, .inr ((Match.rowIndex D.scheme.m a i).2, t))
  exact Circuit.project pins (by rintro _ ⟨i, t|t⟩ <;> rfl)

private theorem tally :
    Circuit F (D.Votes a) (.addr ((((D.scheme.h - a)) + 1))) (fun x => elect ⊤ fun y t => x t y)
      (3 * (D.Votes a).width + 2 ^ ((((D.scheme.h - a)) + 1)) * (2 ^ ((D.scheme.m + a)) * (100 + ((((D.scheme.h - a)) + D.scheme.e + 1))) ^ 5 + (100 + (((((D.scheme.h - a)) + 1)) + (((((D.scheme.h - a)) + D.scheme.e + 1)) + ((D.scheme.m + a))))) ^ 42)) := by
  let X := Format.vec ((((D.scheme.h - a)) + 1)) (.vec ((D.scheme.m + a)) (.addr ((((D.scheme.h - a)) + D.scheme.e + 1))))
  have flip : Circuit F (D.Votes a) X (fun x i t => x t i) ((D.Votes a).width + 2 * X.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) fun _ _ => rfl
  have eq : X.width = (D.Votes a).width := by
    simp only [X, Votes, Vote, Format.width_vec, mul_left_comm]
  rw [eq, show (D.Votes a).width + 2 * (D.Votes a).width = 3 * (D.Votes a).width by omega] at flip
  have hk := flip.comp (election F ((D.scheme.m + a)) ((((D.scheme.h - a)) + 1)) ((((D.scheme.h - a)) + D.scheme.e + 1)) ⊤)
  simp only [Function.comp_def] at hk
  exact hk

theorem map_winner (hu : 3 ≤ u) (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u)
    (hl : D.voteTable a b ∈ L) :
    Map F u L (D.Poll a b) (.addr ((((D.scheme.h - a)) + 1))) (fun x => D.winner a b x.1 x.2) (D.pollCost a b) := by
  have lk : Map F u L (D.PollRow a b) (D.Vote a) (D.vote a b)
      (1 + (D.PollRow a b).width + (D.Vote a).width) := Kernel.lookup hw hl
  have v := Map.vec _ (fun _ : B ((D.scheme.m + a)) => lk)
  exact ((Map.circuit hu (D.sampling a b)).comp v).comp (Map.circuit hu (D.tally a))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev WithCount := Format.pair (D.Source a b) (.vec (D.scheme.h - a) (.addr D.count))

abbrev Counted := Fmt.groups D.scheme.m D.scheme.d a (D.WithCount a b)

def counted (x : (D.Poll a b).obj) : (D.Counted a b).obj :=
  fun i => ((x.2 i).1, fun j => ((x.2 i).2 j, fun k => D.counter x.1 i (D.position a ha j k)))

theorem counted_circuit : Circuit F (D.Poll a b) (D.Counted a b) (D.counted a ha b)
    ((D.Poll a b).width + 2 * (D.Counted a b).width) := by
  let pins : (D.Counted a b).pins → (D.Poll a b).pins
    | (i, .inl q) => .inr (i, .inl q)
    | (i, .inr (j, .inl q)) => .inr (i, .inr (j, q))
    | (i, .inr (j, .inr (k, q))) => .inl (.inr (i, .inr (.inr (D.position a ha j k, q))))
  exact Circuit.project pins (by rintro x ⟨i, q | ⟨j, q | ⟨k, q⟩⟩⟩ <;> rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)
abbrev Request := D.format.pair (D.Candidate a b)
abbrev Elected := Format.vec ((D.scheme.m) + a) (Group.Labels ((D.scheme.h - a)))

def columns (y : (D.Elected a).obj) : (Window.Tags (D.scheme) a ((D.scheme.h - a))).obj :=
  fun v i => y ((Match.rowIndex (D.scheme.m) a).symm (v, i))

def setup (x : (D.Request a b).obj × (D.Elected a).obj) : (Window.Fields (D.scheme) a ((D.scheme.h - a)) b).obj :=
  (x.1.1.1, D.columns a x.2, fun _ => false, x.1.2)

private theorem setup_net :
    Circuit F ((D.Request a b).pair (D.Elected a)) (Window.Fields (D.scheme) a ((D.scheme.h - a)) b) (D.setup a b)
      (((D.Request a b).pair (D.Elected a)).width + 34 * (Window.Fields (D.scheme) a ((D.scheme.h - a)) b).width) := by
  let A := (D.Request a b).pair (D.Elected a)
  let B := Window.Fields (D.scheme) a ((D.scheme.h - a)) b
  have h : Install.Depends (B.code ∘ D.setup a b ∘ A.code.symm) 1 := by
    have pin (v : B.pins) (t : A.pins) (ht : ∀ x, B.code (D.setup a b x) v = A.code x t) :
        ∃ s : Finset A.pins, s.card ≤ 1 ∧ ∀ x y, (∀ i ∈ s, x i = y i) →
          (B.code ∘ D.setup a b ∘ A.code.symm) x v = (B.code ∘ D.setup a b ∘ A.code.symm) y v := by
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, ht, Equiv.apply_symm_apply]
      exact he t (by simp)
    rintro (i | (⟨v, i, j⟩ | (j | k)))
    · exact pin _ (.inl (.inl (.inl i))) fun _ => rfl
    · exact pin _ (.inr ((Match.rowIndex (D.scheme.m) a).symm (v, i), j)) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inr k)) fun _ => rfl
  exact h.bnet F

variable (k : ℕ) (B' : ℝ) (Δ C : ℕ)

def tags (r : D.format.obj) := D.columns a (D.intervals a ha k B' Δ C r)

def collect (z : (D.Request a b).obj) :=
  D.scout a ha b z.1 (D.tags a ha k B' Δ C z.1) z.2

def collectCost (v N v' N' p : ℕ) :=
  200 * ((D.Request a b).width + (D.groupInput a).width + (D.Elected a).width +
    (Window.Fields (D.scheme) a ((D.scheme.h - a)) b).width) +
  Group.patchCost (D.scheme.m) (D.scheme.d) a ((D.scheme.h - a)) D.count v N + Group.cost ((D.scheme.m) + a) ((((D.scheme.d) + 1) * ((D.scheme.h - a)))) ((D.scheme.h - a)) D.count +
    Window.collectCost (D.scheme) a ((D.scheme.h - a)) b v' N' p

variable {v N v' N' p u : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes_collect (hu : 3 ≤ u) (hn : 0 < ((D.scheme.h - a)))
    (hg : Access F u L ((D.scheme.m) + ((((D.scheme.d) + 1) * ((D.scheme.h - a))))) v N) (hv : (Group.Parcel (D.scheme.d) a ((D.scheme.h - a)) D.count).width ≤ v)
    (hc : Access F u L ((D.scheme.m) + (D.scheme.d)) v' N') (hv' : (Window.LabelSet a ((D.scheme.h - a))).width ≤ v')
    (hb : Group.arity ((((D.scheme.d) + 1) * ((D.scheme.h - a)))) ((D.scheme.h - a)) D.count ≤ u)
    (hL : (Group.keys F ((((D.scheme.d) + 1) * ((D.scheme.h - a)))) ((D.scheme.h - a)) D.count Δ C (D.relative k B') : Set _) ⊆ L)
    (out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing (D.scheme)) (fun i => (D.scheme.decode i).outgoing) p)
    (X : I → (D.Request a b).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Assembly.Computes F u L (D.Request a b) (D.Batch a b) X (D.collect a ha b k B' Δ C ∘ X)
      (fun _ => 1) (D.collectCost a b v N v' N' p) := by
  let A := D.Request a b
  have pr : Circuit F A D.format Prod.fst (A.width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  let Y i := D.groups a ha (X i).1
  have g := Computes.of_map (L := L) (x := X) (y := Y)
    (Map.circuit hu (pr.comp (D.groups_circuit a ha))) (fun _ => rfl)
  have h := g.comp (Group.labels_net hu hn hg hv Y hx hb hL)
  have keep := Computes.of_map (L := L) (x := X) (y := X) (Map.circuit hu (Circuit.id F A)) (fun _ => rfl)
  let Z i := D.setup a b (X i, D.intervals a ha k B' Δ C (X i).1)
  have fields := (keep.pair hu h).comp
    (Computes.of_map (y := Z) (Map.circuit hu (D.setup_net a b)) (fun _ => rfl))
  have hit := fields.comp (Window.computes_gather (D.scheme) a ((D.scheme.h - a)) b hu hc hv' out (D.position a ha) Z hx)
  simp only [one_mul] at hit
  refine hit.mono ?_
  have hA : D.format.width ≤ A.width := by simp [A, Request]
  unfold collectCost
  rw [Format.width_pair (D.Request a b) (D.Elected a)]
  unfold A at *
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)

def chosen (r : D.format.obj) : B (((D.scheme.h - a)) + 1) :=
  D.winner a b r (D.collect a ha b k cost Δ C (r, fun _ => 0))

omit [Field F] in
theorem choose_eq (v : (D.Request a b).obj) :
    D.chosen a ha b k cost Δ C v.1 = D.winner a b v.1 (D.collect a ha b k cost Δ C v) := by
  unfold chosen winner
  apply congrArg (elect ⊤)
  funext c i
  unfold vote sample
  split <;> rfl

def prepared (v : (D.Request a b).obj) : (D.Poll a b).obj :=
  (v.1, Window.gather D.scheme a ((D.scheme.h - a)) b (D.position a ha)
    (v.1.1, D.tags a ha k cost Δ C v.1, D.light a (D.chosen a ha b k cost Δ C v.1), v.2))

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (σ : ℝ) (hu : 0 < u)

structure Selection where
  group : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load
  tags : ∀ v i j, D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex ((D.scheme.h - a)) j) =
    intervalCode ((D.scheme.h - a)) (group.here (v, i) j).2
  matching : Scheme.Posting.Matchings a ha group
  color : matching.color = colorIndex ((D.scheme.h - a)) (D.chosen a ha b k cost Δ C r)
  control : p.post.Controls hu a ha group matching
  saving : (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (matching.count : ℝ)

theorem selection (hΔ : 0 < Δ) (hC : 0 < C) (hk : 1 ≤ k) (hn : k ≤ ((D.scheme.h - a))) (hb : 0 < cost)
    (hG : G.Bounded Δ C cost) (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * cost * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ)
    (delayed : D.full = false → ((D.scheme.h - a)) ≤ 32 * Nat.clog 2 (2 * C)) :
    Nonempty (D.Selection a ha b k cost Δ C p σ hu) := by
  obtain ⟨g, hg⟩ := D.grouping a ha p k cost Δ C hΔ hC hk hn hb hG delayed
  have ht v i j : D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex ((D.scheme.h - a)) j) =
      intervalCode ((D.scheme.h - a)) (g.here (v, i) j).2 := hg (v, i) j
  obtain ⟨t, hc, hctl, hshrink⟩ :=
    p.post.elected_matching hu a ha g (Group.embed p.post.host a) σ hb hG hbins slack
  exact ⟨⟨g, ht, t, hc.trans (D.winner_eq a ha b p g _ _ ht).symm, hctl, hshrink⟩⟩

namespace Selection
variable {a ha b k cost Δ C p σ hu}

theorem prepared_at (s : D.Selection a ha b k cost Δ C p σ hu)
    (z : (D.Candidate a b).obj) (v : G.V) (i : Cell a) :
    Window.matching D.scheme
      (((D.prepared a ha b k cost Δ C (r, z)).2 (p.post.host v)).2 (cellIndex a i)) =
        p.post.records a ha s.group s.matching.color (v, i) := by
  rw [s.color]
  exact D.records a ha b p s.group _ z s.tags _ v i

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Selection
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D : Template F} {P : Gadget F} {z a b k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

abbrev choices := s.group.Choice s.matching P

def selector : Transcript.Selector s.choices (D.Candidate a b).obj :=
  p.post.branches hu a ha s.group s.matching s.control P hb

variable (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a))

def state : State D.scheme P a D.scheme.h z Δ C k B' where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  p := p.post
  ha := ha
  hz := Nat.pos_of_mul_pos_left hu
  g := s.group
  m := s.matching
  ctl := s.control
  i := i
  selector j := Branches.read P ((s.selector hb).write i (p.post.placeGroup a j.1, j.2))
  selected t := p.post.read_branch hu a ha s.group s.matching s.control P hb i t
  v := v

def fields : (Window.Fields D.scheme a ((D.scheme.h - a)) b).obj :=
  (r.1, D.tags a ha k B' Δ C r, D.light a (D.chosen a ha b k B' Δ C r), (s.selector hb).write i)

theorem supplied : (s.state hb i v).Supplied (D.position a ha) (s.fields hb i) where
  old := rfl
  closed := p.closed
  index t j := by
    change D.position a ha (cellIndex a t) j = p.post.block _
    rw [position, Equiv.symm_apply_apply, p.block]
  label v c j := by
    obtain ⟨j, rfl⟩ := (cellIndex ((D.scheme.h - a))).surjective j
    rw [Equiv.symm_apply_apply]
    exact s.tags v c j
  color j := by
    change decide (thick (colorIndex _ (D.chosen a ha b k B' Δ C r)) ((cellIndex _).symm j)) =
      decide (thick s.matching.color _)
    rw [s.color]
  choice _ _ := rfl

abbrev parents := D.counted a ha b (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i))

def board {d : ℕ} (child : (Neighborhood.Rows (D.scheme.m + (((D.scheme.h - a)) + 1)) d).obj)
    (live : B (D.scheme.m + (((D.scheme.h - a)) + 1)) → Bool) (self : ∀ j, child j 0 = j) :
    (s.state hb i v).Board d (D.WithCount a b) Prod.fst where
  parent := s.parents hb i
  child := child
  live := live
  self := self
  view := by
    have H := (s.supplied hb i v).view
    exact ⟨H.nav, H.data, H.recv, H.extra⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Selection
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) (P : Gadget F)

abbrev Slots := Branches.Slot (D.scheme.m) a ((D.scheme.h - a + D.scheme.e))

def seatIndex : B (((D.scheme.m) + a) + ((D.scheme.h - a + D.scheme.e))) ≃ D.Slots a :=
  (Match.rowIndex ((D.scheme.m) + a) ((D.scheme.h - a + D.scheme.e))).trans ((Match.rowIndex (D.scheme.m) a).prodCongr (.refl _))

def mark (x : (D.PollRow a b).obj) : (Side.Input ((D.scheme.h - a + D.scheme.e)) b).obj :=
  fun i => (x.1 && (Match.rows (Window.matching D.scheme x.2)).control.1 i, x.2.2.1 i)

def marks (x : (D.Poll a b).obj) : (Branches.Marked (D.Slots a) b).obj :=
  fun t => D.mark a b (D.live x.1 t.1.1, (x.2 t.1.1).2 t.1.2) t.2

def layout (x : (D.Poll a b).obj) : Bool :=
  Side.pick (profileOf P ∘ Branches.read P) (D.marks a b x ∘ D.seatIndex a)

def valid (x : (D.Poll a b).obj) : F :=
  ∏ i, Branches.test F (Fintype.card (Branches.Tag P)) (D.marks a b x i).1 (D.marks a b x i).2

namespace Selection

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D a b P} {z k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

theorem mask (t : (D.Candidate a b).obj) (j : D.Slots a) :
    (D.marks a b (D.prepared a ha b k B' Δ C (r, t)) j).1 = true ↔
      j ∈ Set.range (p.post.seats hu a ha s.group s.matching s.control) := by
  let y := D.prepared a ha b k B' Δ C (r, t)
  apply p.post.seats_iff hu a ha s.group s.matching s.control (fun i => (D.marks a b y i).1)
  · rintro ⟨v, i⟩ j
    have hl := (p.live _).mpr ⟨v, rfl⟩
    change (D.live r (p.post.host v) &&
      (Match.rows (Window.matching D.scheme ((y.2 (p.post.host v)).2 (cellIndex a i)))).control.1 j) = _
    rw [hl, Bool.true_and, show Window.matching _ _ = _ from prepared_at D s t v i]
  · rintro ⟨v, i⟩ hv j
    have hl : D.live r v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨w, hw⟩ := (p.live v).mp he
      exact hv ⟨(w, (cellIndex a).symm i), Prod.ext hw ((cellIndex _).apply_symm_apply _)⟩
    change (D.live r v && _) = false
    rw [hl, Bool.false_and]

theorem valid_eq (t : (D.Candidate a b).obj) :
    D.valid a b P (D.prepared a ha b k B' Δ C (r, t)) = ((s.selector hb).read t).elim 0 (fun _ => 1) :=
  p.post.guard_branch hu a ha s.group s.matching s.control P hb _ (s.mask t) t

theorem layout_eq (i : s.choices) :
    D.layout a b P (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i)) =
      s.group.layout s.matching P i := by
  let t := (s.selector hb).write i
  let j := D.seatIndex a
  let w := ((p.post.seats hu a ha s.group s.matching s.control)).trans j.symm.toEmbedding
  unfold layout Grouping.layout
  apply Side.pick_eq_side _ (s.group.profile s.matching i) _ w
  · intro z
    refine (s.mask t (j z)).trans ?_
    exact ⟨fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mpr he⟩,
      fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mp he⟩⟩
  · intro z
    change profileOf P (Branches.read P (t (j (j.symm (((p.post.seats hu a ha s.group s.matching s.control)) z))))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (profileOf P) (p.post.read_branch hu a ha s.group s.matching s.control P hb i z)

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)

abbrev Entries := Branches.Marked (D.Slots a) b
private abbrev Groups := Format.vec ((D.scheme.m + a)) (Side.Input ((D.scheme.h - a + D.scheme.e)) b)

def markTable := weightTable (A := D.PollRow a b) (D := Side.Input ((D.scheme.h - a + D.scheme.e)) b) (D.mark a b) (fun _ => (1 : F))

def markCost :=
  4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
    2 ^ ((D.scheme.m + a)) * (1 + (D.PollRow a b).width + (Side.Input ((D.scheme.h - a + D.scheme.e)) b).width) +
    4 * ((D.Groups a b).width + 2 * (D.Entries a b).width)

variable {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (size : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u) (allowed : D.markTable a b ∈ L)

include hu size allowed in
theorem map_marks :
    Map F u L (D.Poll a b) (D.Entries a b) (D.marks a b) (D.markCost a b) := by
  let f (x : (D.Groups a b).obj) (i : D.Slots a) := x ((Match.rowIndex _ _).symm i.1) i.2
  have post : Circuit F (D.Groups a b) (D.Entries a b) f
      ((D.Groups a b).width + 2 * (D.Entries a b).width) :=
    Circuit.project (fun t => ((Match.rowIndex _ _).symm t.1.1, t.1.2, t.2)) (fun _ _ => rfl)
  have lk : Map F u L (D.PollRow a b) (Side.Input ((D.scheme.h - a + D.scheme.e)) b) (D.mark a b)
      (1 + (D.PollRow a b).width + (Side.Input ((D.scheme.h - a + D.scheme.e)) b).width) := Kernel.lookup size allowed
  have H := ((Map.circuit hu (D.sampling a b)).comp (Map.vec _ (fun _ : B ((D.scheme.m + a)) => lk))).comp
    (Map.circuit hu post)
  convert H using 1
  · funext x i
    simp only [Function.comp_apply, marks, f, sample, Equiv.apply_symm_apply]
  · rfl

def layoutCost (t : ℕ) :=
  D.markCost a b + Fintype.card (D.Slots a) * Branches.charge b +
    4 * ((D.Entries a b).width + 2 * (Side.Input (((D.scheme.m + a)) + ((D.scheme.h - a + D.scheme.e))) b).width) + 4 * (2 ^ (((D.scheme.m + a)) + ((D.scheme.h - a + D.scheme.e))) * (100 + t) ^ 8)

include hu size allowed in
theorem layout_net (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) .bit (D.layout a b P) (D.valid a b P) (D.layoutCost a b t) := by
  let profile (i : B b) := profileOf P (Branches.read P i)
  have bound (i : B b) : ∑ s, profile i s < 2 ^ t := by
    unfold profile
    cases Branches.read P i with
    | none => simp [profileOf]
    | some q => exact (P.cost _ q.2.property).trans_le hp
  have perm : Circuit F (D.Entries a b) (Side.Input (((D.scheme.m + a)) + ((D.scheme.h - a + D.scheme.e))) b) (fun x => x ∘ D.seatIndex a)
      ((D.Entries a b).width + 2 * (Side.Input (((D.scheme.m + a)) + ((D.scheme.h - a + D.scheme.e))) b).width) :=
    Circuit.project (fun i => ⟨D.seatIndex a i.1, i.2⟩) (fun _ _ => rfl)
  have mask := D.map_marks a b hu size allowed
  have valid := (Branches.check (J := D.Slots a) (b := b) hu (Fintype.card (Branches.Tag P))).pre mask
  exact (valid.post (Map.circuit hu perm)).post (Side.map_pick profile F hu L _ t hw bound)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) {u : ℕ} {L : Set (Table F)}

abbrev Colors := Format.vec ((D.scheme.h - a)) .bit
abbrev Colored := (D.Poll a b).pair (D.Colors a)

def relight (x : (D.Colored a b).obj) : (D.Poll a b).obj :=
  (x.1.1, fun i => ((x.1.2 i).1, fun j =>
    let r := (x.1.2 i).2 j
    (r.1, r.2.1, x.2, r.2.2.2)))

def lightTable := weightTable (A := .addr (((D.scheme.h - a)) + 1)) (D := D.Colors a) (D.light a) (fun _ => (1 : F))

theorem relight_net :
    Circuit F (D.Colored a b) (D.Poll a b) (D.relight a b)
      ((D.Colored a b).width + 2 * (D.Poll a b).width) := by
  let read : (D.Poll a b).pins → (D.Colored a b).pins
    | .inr (_, .inr (_, .inr (.inr (.inl k)))) => .inr k
    | i => .inl i
  exact Circuit.project read (by rintro x (i | ⟨i, j|⟨j, k|(k|(k|k))⟩⟩) <;> rfl)

def lightCost := D.pollCost a b + 1 + (((D.scheme.h - a)) + 1) + (D.Colors a).width +
  40 * (D.Colored a b).width

theorem computes_relight {I : Type*} (hu : 3 ≤ u)
    (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u) (hl : D.voteTable a b ∈ L)
    (hd : ((D.scheme.h - a)) + 1 + (D.Colors a).width ≤ u) (hk : D.lightTable a ∈ L)
    (X : I → (D.Poll a b).obj) :
    Assembly.Computes F u L (D.Poll a b) (D.Poll a b) X
      (fun i => D.relight a b (X i, D.light a (D.winner a b (X i).1 (X i).2)))
      (fun _ => 1) (D.lightCost a b) := by
  have he : Map F u L (.addr (((D.scheme.h - a)) + 1)) (D.Colors a) (D.light a)
      (1 + (Format.addr (((D.scheme.h - a)) + 1)).width + (D.Colors a).width) :=
    Kernel.lookup (by rwa [Format.width_addr]) hk
  have hm := (D.map_winner a b hu hw hl).comp he
  have ht := Computes.of_map (x := X) hm (fun _ => rfl)
  have hi := Computes.of_map (L := L) (x := X) (y := X)
    (Map.circuit hu (Circuit.id F (D.Poll a b))) (fun _ => rfl)
  have h := (hi.pair hu ht).comp (Computes.of_map (Map.circuit hu (D.relight_net a b)) (fun _ => rfl))
  simp only [one_mul, Function.comp_apply] at h
  refine h.mono ?_
  unfold lightCost
  rw [Format.width_addr]
  have hp : (D.Poll a b).width ≤ (D.Colored a b).width := by simp [Colored]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)

def stubTable := weightTable (A := .addr D.scheme.ℓ) (D := Window.Outgoing (D.scheme))
  (fun i => (D.scheme.decode i).outgoing) (fun _ => (1 : F))

def tableWidth := D.scheme.ℓ + (Window.Outgoing (D.scheme)).width

def keys : Finset (Table F) :=
  insert D.stubTable (insert (D.lightTable a) (insert (D.voteTable a b)
    (Group.keys F ((((D.scheme.d) + 1) * ((D.scheme.h - a)))) ((D.scheme.h - a)) D.count Δ C (D.relative k cost))))

theorem card_keys : (D.keys a b k cost Δ C).card ≤ 5 := by
  unfold keys
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Group.card_keys F) _

def arity := D.tableWidth + Group.arity ((((D.scheme.d) + 1) * ((D.scheme.h - a)))) ((D.scheme.h - a)) D.count + (((D.scheme.h - a)) + 1 + (D.Colors a).width) +
  ((D.PollRow a b).width + (D.Vote a).width)

def prepareCost (v N v' N' : ℕ) :=
  40 * ((D.Request a b)).width + D.collectCost a b v N v' N' (1 + D.tableWidth) + D.lightCost a b

variable {v N v' N' u : ℕ} {L : Set (Table F)} {I : Type*}

theorem prepare_net (hu : 3 ≤ u) (hn : 0 < ((D.scheme.h - a)))
    (hg : Access F u L ((D.scheme.m) + ((((D.scheme.d) + 1) * ((D.scheme.h - a))))) v N) (hv : (Group.Parcel (D.scheme.d) a ((D.scheme.h - a)) D.count).width ≤ v)
    (hc : Access F u L ((D.scheme.m) + (D.scheme.d)) v' N') (hv' : (Window.LabelSet a ((D.scheme.h - a))).width ≤ v')
    (hb : D.arity a b ≤ u) (hL : (D.keys a b k cost Δ C : Set _) ⊆ L)
    (X : I → ((D.Request a b)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Assembly.Computes F u L (D.Request a b) (D.Poll a b) X (D.prepared a ha b k cost Δ C ∘ X)
      (fun _ => 1) (D.prepareCost a b v N v' N') := by
  unfold arity at hb
  simp only [keys, Finset.coe_insert, Set.insert_subset_iff] at hL
  have out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing (D.scheme))
      (fun i => (D.scheme.decode i).outgoing) (1 + D.tableWidth) := by
    have he : (Format.addr D.scheme.ℓ).width + (Window.Outgoing (D.scheme)).width = D.tableWidth := by
      simp [tableWidth]
    rw [← he, ← add_assoc]
    exact Kernel.lookup (by rw [he]; omega) hL.1
  have h := D.computes_collect a ha b k cost Δ C hu hn hg hv hc hv' (by omega) hL.2.2.2 out X hx
  have pr : Circuit F (D.Request a b) D.format Prod.fst (((D.Request a b)).width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu pr) (fun _ => rfl)
  let Y i := ((X i).1, D.collect a ha b k cost Δ C (X i))
  have step := D.computes_relight a b hu (by omega) hL.2.2.1 (by omega) hL.2.1 Y
  have val : (fun i => D.relight a b (Y i, D.light a (D.winner a b (Y i).1 (Y i).2))) =
      D.prepared a ha b k cost Δ C ∘ X := by
    funext i
    simp only [Function.comp_apply, prepared, D.choose_eq a ha b k cost Δ C (X i)]
    rfl
  rw [val] at step
  have all := (keep.pair hu h).comp step
  simp only [mul_one] at all
  refine all.mono ?_
  unfold prepareCost
  have he : D.format.width ≤ ((D.Request a b)).width := by simp [Request]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b Δ C : ℕ)

abbrev Raw := Window.Tile.raw D.scheme.m D.scheme.d a (D.scheme.h - a) (D.degree a Δ C) (D.WithCount a b)

def poll_raw (P : Gadget F) (x : (D.Poll a b).obj) : (D.Raw a b Δ C).obj :=
  (D.childLive a x.1, D.layout a b P x, D.childNav a ha Δ C x.1, D.counted a ha b x)

private abbrev Copies := Format.pair D.format (.pair (D.Poll a b) (D.Poll a b))
private abbrev Fields := Format.pair (.pair (D.Status a) (D.Graph a Δ C)) (.pair .bit (D.Counted a b))

def rawCost (t : ℕ) :=
  4 * ((D.Poll a b).width + 2 * (D.Copies a b).width) +
    (D.childCost a Δ C + (D.layoutCost a b t + 4 * ((D.Poll a b).width + 2 * (D.Counted a b).width))) +
    4 * ((D.Fields a b Δ C).width + 2 * (D.Raw a b Δ C).width)

theorem raw_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (fit : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) (D.Raw a b Δ C) (D.poll_raw a ha b Δ C P) (D.valid a b P)
      (D.rawCost a b Δ C t) := by
  have copy : Circuit F (D.Poll a b) (D.Copies a b) (fun x => (x.1, x, x))
      ((D.Poll a b).width + 2 * (D.Copies a b).width) :=
    Circuit.project (Sum.elim Sum.inl (Sum.elim id id)) (by rintro x (i | (i | i)) <;> rfl)
  let pin : (D.Raw a b Δ C).pins → (D.Fields a b Δ C).pins
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl i)) => .inl (.inr i)
    | .inr (.inr (.inr i)) => .inr (.inr i)
  have reorder : Circuit F (D.Fields a b Δ C) (D.Raw a b Δ C) (fun x => (x.1.1, x.2.1, x.1.2, x.2.2))
      ((D.Fields a b Δ C).width + 2 * (D.Raw a b Δ C).width) :=
    Circuit.project pin (by rintro x (i | (i | (i | i))) <;> rfl)
  have H := (Action.of_map (D.child_map a ha Δ C hu)).par
    ((D.layout_net a b hu fit allow P t hw hp).par (Action.of_map (Map.circuit hu (D.counted_circuit a ha b))))
  have K := (H.pre (Map.circuit hu copy)).post (Map.circuit hu reorder)
  simp only [mul_one, one_mul] at K
  exact K

namespace Selection
variable {D a ha b Δ C} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
  {P : Gadget F} {z k : ℕ} {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)}
  {p : D.Encodes r G} {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a))

def canonicalBoard : (s.state hb i v).Board (D.degree a Δ C) (D.WithCount a b) Prod.fst :=
  s.board hb i v (D.childNav a ha Δ C r) (D.childLive a r) (D.childSelf a ha Δ C r)

theorem canonical_live : (s.canonicalBoard hb i v).Live := D.child_live a p

theorem poll_raw_eq :
    D.poll_raw a ha b Δ C P (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i)) =
      (s.canonicalBoard hb i v).raw := by
  rw [poll_raw, s.layout_eq hb i]
  rfl

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b Δ C : ℕ)

abbrev Headed := (D.Raw a b Δ C).pair (D.ChildHeader a Δ C)

def headed (P : Gadget F) (x : (D.Poll a b).obj) : (D.Headed a b Δ C).obj :=
  (D.poll_raw a ha b Δ C P x, D.childHeader a ha Δ C x.1)

def headedCost (t : ℕ) :=
  4 * ((D.Poll a b).width + 2 * ((D.Poll a b).pair D.format).width) +
    (D.rawCost a b Δ C t + 4 * D.headerCost a Δ C)

theorem headed_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (fit : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) (D.Headed a b Δ C) (D.headed a ha b Δ C P) (D.valid a b P)
      (D.headedCost a b Δ C t) := by
  have copy : Circuit F (D.Poll a b) ((D.Poll a b).pair D.format) (fun x => (x, x.1))
      ((D.Poll a b).width + 2 * ((D.Poll a b).pair D.format).width) :=
    Circuit.project (Sum.elim id Sum.inl) (by rintro x (i | i) <;> rfl)
  have H := ((D.raw_net a ha b Δ C hu fit allow P t hw hp).par
    (Action.of_map (Map.circuit hu (D.header_net a ha Δ C)))).pre (Map.circuit hu copy)
  simp only [mul_one] at H
  exact H

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

namespace State.Board
variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k b d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'} {A : Format}
  {read : A.obj → (Window.Source S (h - a) b).obj}

def routed (p : u.Board d A read) (f : A.obj → Cell (h - a) → ℝ) :=
  push (Function.uncurry (u.g.route u.m u.col)) (fun t =>
    f ((p.parent (u.p.placeGroup a t.1).1).2 (u.p.placeGroup a t.1).2) t.2) u.v

theorem routed_eq {p : u.Board d A read} {q : v.Board d A read} (he : p.look = q.look)
    (f : A.obj → Cell (h - a) → ℝ) : p.routed f = q.routed f :=
  push_eq he _ _ (fun _ _ hr t => congrArg (fun s => f s t) (source_eq he hr))

end State.Board

namespace Template
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  (D : Template F) (a b : ℕ)

def beforePark (x : (D.WithCount a b).obj) (t : Cell (D.scheme.h - a)) :=
  D.park (x.2 (cellIndex _ t))

def beforePast (x : (D.WithCount a b).obj) (t : Cell (D.scheme.h - a)) : ℝ :=
  (D.past (x.2 (cellIndex _ t)) + (D.scheme.decode (x.1.1 (cellIndex _ t))).volume true : ℕ)

namespace Selection

variable {D a b} {P : Gadget F} {z k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)
  (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a)) (hc : Δ ≤ C)

private theorem pos (w : G.V × Cell D.scheme.h) :
    D.position a ha (cellIndex _ ((splitAddr G.V a ha) w).1.2) (cellIndex _ ((splitAddr G.V a ha) w).2) = p.post.block w.2 := by
  change D.position a ha (cellIndex _ ((splitCell a ha) w.2).1)
    (cellIndex _ ((splitCell a ha) w.2).2) = _
  simp only [position, Equiv.symm_apply_apply, Prod.mk.eta, p.block]

theorem routed_park :
    ((s.canonicalBoard hb i v)).routed (D.beforePark a b) = push ((HostNet.contracted (G.project a ha Δ C hc) s.group s.matching (Nat.pos_of_mul_pos_left hu) hc i)).park L.charge (((G.project a ha Δ C hc)).place v) := by
  refine Eq.trans ?_ (HostNet.park_route (G.project a ha Δ C hc) s.group s.matching _ hc i v)
  apply congrArg (fun f => push (Function.uncurry (s.group.route s.matching
    (s.group.layout s.matching P i))) f v)
  funext w
  obtain ⟨w, rfl⟩ := ((splitAddr G.V a ha)).surjective w
  change D.park (D.counter r (p.post.host w.1)
    (D.position a ha (cellIndex _ ((splitAddr G.V a ha) w).1.2) (cellIndex _ ((splitAddr G.V a ha) w).2))) = push ((G.regroup a ha)).park L.charge ((splitAddr G.V a ha) w)
  rw [pos (p := p), p.park, G.regroup_park]

theorem routed_past :
    ((s.canonicalBoard hb i v)).routed (D.beforePast a b) = (((HostNet.contracted (G.project a ha Δ C hc) s.group s.matching (Nat.pos_of_mul_pos_left hu) hc i)).past (((G.project a ha Δ C hc)).place v) : ℝ) := by
  refine Eq.trans ?_ (HostNet.past_route (G.project a ha Δ C hc) s.group s.matching _ hc i v)
  apply congrArg (fun f => push (Function.uncurry (s.group.route s.matching
    (s.group.layout s.matching P i))) f v)
  funext w
  obtain ⟨w, rfl⟩ := ((splitAddr G.V a ha)).surjective w
  let j := D.position a ha (cellIndex _ ((splitAddr G.V a ha) w).1.2) (cellIndex _ ((splitAddr G.V a ha) w).2)
  change ((D.past (D.counter r (p.post.host w.1) j) +
    (D.scheme.decode ((r.1 (p.post.host w.1)).2 j)).volume true : ℕ) : ℝ) =
      (G.past (((splitAddr G.V a ha)).symm ((splitAddr G.V a ha) w)) + Packing.degree ((G.regroup a ha)).pair ((splitAddr G.V a ha) w) * (P.b * z) : ℕ)
  rw [show j = p.post.block w.2 from pos (p := p) w, p.past, Equiv.symm_apply_apply, G.regroup_degree]
  exact congrArg (fun k => ((G.past w + k : ℕ) : ℝ)) (p.post.internal_volume w)

end Selection
end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (P : Gadget F) (a : ℕ) (ha : a ≤ D.scheme.h)
    (b k : ℕ) (cost : ℝ) (Δ C : ℕ) (A : Format)

def start (x : ((Format.pair (D.format.pair A) (D.Candidate a b))).obj) : ((Format.pair (D.Headed a b Δ C) (D.scheme.format.pair A))).obj :=
  (D.headed a ha b Δ C P (D.prepared a ha b k cost Δ C (x.1.1, x.2)), x.1.1.1, x.1.2)

def check (x : ((Format.pair (D.format.pair A) (D.Candidate a b))).obj) := D.valid a b P (D.prepared a ha b k cost Δ C (x.1.1, x.2))

variable {u N N' v v' : ℕ} {L : Set (Table F)} {I : Type*}

theorem start_net (hu : 3 ≤ u) (hn : 0 < ((D.scheme.h - a)))
    (hg : Access F u L ((D.scheme.m) + ((((D.scheme.d) + 1) * ((D.scheme.h - a))))) v N) (hv : (Group.Parcel (D.scheme.d) a ((D.scheme.h - a)) D.count).width ≤ v)
    (hc : Access F u L ((D.scheme.m) + (D.scheme.d)) v' N') (hv' : (Window.LabelSet a ((D.scheme.h - a))).width ≤ v')
    (hb : D.arity a b ≤ u) (hL : (D.keys a b k cost Δ C : Set _) ⊆ L)
    (fit : (D.PollRow a b).width + (Side.Input (((D.scheme.h - a)) + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t)
    (x : I → ((Format.pair (D.format.pair A) (D.Candidate a b))).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (x i).1.1.1) :
    Assembly.Computes F u L (Format.pair (D.format.pair A) (D.Candidate a b)) (Format.pair (D.Headed a b Δ C) (D.scheme.format.pair A)) x (D.start P a ha b k cost Δ C A ∘ x) (D.check P a ha b k cost Δ C A ∘ x)
      (100 * ((Format.pair (D.format.pair A) (D.Candidate a b))).width + D.prepareCost a b v N v' N' + D.headedCost a b Δ C t) := by
  let R := D.Request a b
  let load : ((Format.pair (D.format.pair A) (D.Candidate a b))).obj → R.obj := fun x => (x.1.1, x.2)
  let save : ((Format.pair (D.format.pair A) (D.Candidate a b))).obj → ((D.scheme.format.pair A)).obj := fun x => (x.1.1.1, x.1.2)
  have hload : Circuit F (Format.pair (D.format.pair A) (D.Candidate a b)) R load (((Format.pair (D.format.pair A) (D.Candidate a b))).width + 2 * R.width) :=
    Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (by rintro x (i|i) <;> rfl)
  have hsave : Circuit F (Format.pair (D.format.pair A) (D.Candidate a b)) (D.scheme.format.pair A) save (((Format.pair (D.format.pair A) (D.Candidate a b))).width + 2 * ((D.scheme.format.pair A)).width) :=
    Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      (by rintro x (i|i) <;> rfl)
  have h₁ := Computes.of_map (L := L) (x := x) (Map.circuit hu hload) (fun _ => rfl)
  have h₂ := D.prepare_net a ha b k cost Δ C hu hn hg hv hc hv' hb hL (load ∘ x) recip
  have h₃ := D.headed_net a ha b Δ C hu fit allow P t hw hp
  have h₄ := Computes.of_map (L := L) (x := x) (Map.circuit hu hsave) (fun _ => rfl)
  have h := ((h₁.comp h₂).comp (Computes.of_action h₃ (fun _ => rfl) (fun _ => rfl))).pair hu h₄
  simp only [one_mul, mul_one] at h
  refine h.mono ?_
  simp only [R, Request, format, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (a b k : ℕ) (cost : ℝ) (Δ C : ℕ)

theorem keys_width (s : Table F) (hs : s ∈ D.keys a b k cost Δ C) :
    Processor.arity s ≤ D.arity a b := by
  simp only [keys, Finset.mem_insert] at hs
  unfold arity
  rcases hs with rfl | rfl | rfl | h
  · simp only [stubTable, Processor.arity, weightTable, lookup, wd_word, Format.width_addr, tableWidth]
    omega
  · simp only [lightTable, Processor.arity, weightTable, lookup, wd_word]
    rw [Format.width_addr]
    omega
  · simp only [voteTable, Processor.arity, weightTable, lookup, wd_word]
    omega
  · have := Group.arity_keys F h
    omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (P : Gadget F) (a : ℕ) (ha : a ≤ D.scheme.h)
  (b k : ℕ) (cost : ℝ) (Δ C z : ℕ) (σ : ℝ) (hu : 0 < P.b * z)

structure Branch where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h (P.b * z)
  r : D.format.obj
  p : D.Encodes r G
  s : D.Selection a ha b k cost Δ C p σ hu
  i : s.choices
  v : Site (G.V × Cell a) (D.scheme.h - a)

instance proofInstance061_1 : ProjectionType (@Branch.finite) := @Branch.finite

variable {P z} {hz : 0 < z}

abbrev after (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) : Template F where
  scheme := M.scheme (D.size a) (D.degree a Δ C) a e cap
  count := K.count
  load := K.load
  park := K.park
  past := K.past
  order := Post.order (D.degree a Δ C) e M.d cap
  full := D.full

namespace Branch
variable {D a ha b k cost Δ C σ hu} (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

abbrev state := t.s.state hb t.i t.v
abbrev board := t.s.canonicalBoard hb t.i t.v
abbrev layout := HostNet.contracted (t.G.project a ha Δ C hc) t.s.group t.s.matching
  (Nat.pos_of_mul_pos_left hu) hc t.i

variable {e : ℕ} (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ)

abbrev assign := (t.board hb).assign M room cap hc
abbrev Ready := (t.state hb).Ready M room cap (t.assign hb hc M room cap) (D.childNav a ha Δ C t.r)
abbrev records := (t.state hb).records M room cap (t.assign hb hc M room cap)
abbrev written := (t.state hb).output M room cap (t.assign hb hc M room cap) (D.childNav a ha Δ C t.r)

def counters (K : Meter) : B (D.size a) → B a → B K.count :=
  Function.extend (Child.host t.p.post.host (D.scheme.h - a))
    (fun v j => K.read (t.layout hc) (v, (cellIndex a).symm j)) (fun _ _ => 0)

theorem counters_at (K : Meter) (v : Site t.G.V (D.scheme.h - a)) (j : Cell a) :
    t.counters hc K (Child.host t.p.post.host (D.scheme.h - a) v) (cellIndex a j) =
      K.read (t.layout hc) (v, j) := by
  rw [counters, (Child.host _ _).injective.extend_apply, Equiv.symm_apply_apply]

theorem counters_vacant (K : Meter) (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    t.counters hc K i j = 0 := by
  rw [counters, Function.extend_apply' _ _ _ (fun h => Bool.noConfusion (hi.symm.trans ((D.child_live a t.p i).mpr h)))]

end Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    {s t : D.Branch P a ha b k cost Δ C z σ hu}
    {hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b} {hc : Δ ≤ C}
    {M : Book D.scheme P z hz} {rs : (s.state hb).Room e} {rt : (t.state hb).Room e} {cap : ℕ}
    (hs : s.Ready hb hc M rs cap) (ht : t.Ready hb hc M rt cap)
    {v : Site (s.G.V × Cell a) (D.scheme.h - a)} {w : Site (t.G.V × Cell a) (D.scheme.h - a)}

include hs ht in
theorem counters_eq (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) (K : Meter) :
    s.counters hc K (Child.host s.p.post.host (D.scheme.h - a) (v.1.1, v.2)) (cellIndex a v.1.2) =
    t.counters hc K (Child.host t.p.post.host (D.scheme.h - a) (w.1.1, w.2)) (cellIndex a w.1.2) := by
  let X := (s.G.project a ha Δ C hc).place v
  let Y := (t.G.project a ha Δ C hc).place w
  have h := (agrees he).1.localRecord (le_refl 8) M (rs.recenter v) (rt.recenter w)
    cap (s.assign hb hc M rs cap) (t.assign hb hc M rt cap) (index_eq he) hs.ranked ht.ranked
  have hr := ((s.state hb).record_at M rs cap (s.assign hb hc M rs cap) v).trans
    (h.trans ((t.state hb).record_at M rt cap (t.assign hb hc M rt cap) w).symm)
  let Z := M.scheme (D.size a) (D.degree a Δ C) a e cap
  have eq : hs.posting.atBlock X = ht.posting.atBlock Y :=
    congrArg (Z.decode ∘ (Post.record (D.degree a Δ C) e M.d (.addr cap)).serial) hr
  have internal := (hs.posting.internal_volume X).symm.trans
    ((congrArg (fun r => r.volume true) eq).trans (ht.posting.internal_volume Y))
  have exposed := (hs.posting.exterior_volume X).symm.trans
    ((congrArg (fun r => r.volume false) eq).trans (ht.posting.exterior_volume Y))
  have park := (s.s.routed_park hb s.i v hc).symm.trans
    ((routed_eq he (D.beforePark a b)).trans (t.s.routed_park hb t.i w hc))
  have past := (s.s.routed_past hb s.i v hc).symm.trans
    ((routed_eq he (D.beforePast a b)).trans (t.s.routed_past hb t.i w hc))
  rw [counters_at, counters_at]
  exact congr (congrArg₂ K.encode (congrArg₂ (· + ·) exposed internal) park) (Nat.cast_injective past)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ) (K : Meter)

def output : (D.after a Δ C M e cap K).format.obj :=
  (t.written hb hc M room cap, fun i =>
    let q := D.childHeader a ha Δ C t.r i
    (q.1, q.2, t.counters hc K i))

def encodes (hd : 0 < Δ) (ready : t.Ready hb hc M room cap) (valid : K.Valid (t.layout hc)) :
    (D.after a Δ C M e cap K).Encodes (t.output hb hc M room cap K) (t.layout hc) where
  post := ready.posting
  block _ := rfl
  live := D.child_live a t.p
  frozen := D.child_frozen a t.p
  closed := D.child_closed a ha Δ C t.p hd hc
  reciprocal := D.child_reciprocal a ha Δ C t.p hd hc _ (fun i => (t.written hb hc M room cap i).2)
  edge := D.child_edge a ha Δ C t.p hd hc
  core := D.child_core a ha Δ C t.p hd hc
  load v j := (congrArg K.load (t.counters_at hc K v j)).trans (valid (v, j)).1
  park v j := (congrArg K.park (t.counters_at hc K v j)).trans (valid (v, j)).2.1
  past v j := (congrArg K.past (t.counters_at hc K v j)).trans (valid (v, j)).2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b Δ C : ℕ)
  {P : Gadget F} {z : ℕ} {hz : 0 < z} (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) (W : Format)

abbrev Envelope := (D.Graph a Δ C).pair (D.ChildHeader a Δ C)
abbrev Label := Format.pair (.addr ((D.after a Δ C M e cap K)).scheme.ℓ) (.pair (.addr K.count) W)
abbrev Labels := (Tile.output D.scheme.m a (D.scheme.h - a)) (D.Label a Δ C M e cap K W)
abbrev Issued := ((D.after a Δ C M e cap K)).format.pair ((Tile.output D.scheme.m a (D.scheme.h - a)) W)

def envelope (x : (D.Headed a b Δ C).obj) : (D.Envelope a Δ C).obj := (x.1.2.2.1, x.2)

def joinLabels (x : ((D.Envelope a Δ C).pair (D.Labels a Δ C M e cap K W)).obj) :
    (D.Issued a Δ C M e cap K W).obj :=
  ((fun i => (x.1.1 i, fun j => (x.2 i j).1),
    fun i => ((x.1.2 i).1, (x.1.2 i).2, fun j => (x.2 i j).2.1)), fun i j => (x.2 i j).2.2)

private theorem join_net : Circuit F (((D.Envelope a Δ C)).pair (D.Labels a Δ C M e cap K W)) (D.Issued a Δ C M e cap K W) (D.joinLabels a Δ C M e cap K W)
    ((((D.Envelope a Δ C)).pair (D.Labels a Δ C M e cap K W)).width + 2 * ((D.Issued a Δ C M e cap K W)).width) := by
  let pin : ((D.Issued a Δ C M e cap K W)).pins → (((D.Envelope a Δ C)).pair (D.Labels a Δ C M e cap K W)).pins
    | .inl (.inl (i, .inl q)) => .inl (.inl (i, q))
    | .inl (.inl (i, .inr (j, q))) => .inr (i, j, .inl q)
    | .inl (.inr (i, .inl q)) => .inl (.inr (i, .inl q))
    | .inl (.inr (i, .inr (.inl q))) => .inl (.inr (i, .inr q))
    | .inl (.inr (i, .inr (.inr (j, q)))) => .inr (i, j, .inr (.inl q))
    | .inr (i, j, q) => .inr (i, j, .inr (.inr q))
  refine Circuit.project pin ?_
  rintro x ((⟨i, q | ⟨j, q⟩⟩ | ⟨i, q | (q | ⟨j, q⟩)⟩) | ⟨i, j, q⟩) <;> rfl

def joinCost (N : ℕ) :=
  20 * ((D.Headed a b Δ C)).width + (4 * (((D.Headed a b Δ C)).width + 2 * ((D.Envelope a Δ C)).width) + (4 * (((D.Headed a b Δ C)).width + 2 * ((D.Raw a b Δ C)).width) + N)) +
    4 * ((((D.Envelope a Δ C)).pair (D.Labels a Δ C M e cap K W)).width + 2 * ((D.Issued a Δ C M e cap K W)).width)

theorem join_computes {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    {I : Type*} (x : I → ((D.Headed a b Δ C)).obj) (y : I → ((D.Labels a Δ C M e cap K W)).obj)
    (net : Assembly.Computes F u L (D.Raw a b Δ C) (D.Labels a Δ C M e cap K W) (fun i => (x i).1) y (fun _ => 1) N) :
    Assembly.Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K W) x (fun i => D.joinLabels a Δ C M e cap K W (D.envelope a b Δ C (x i), y i))
      (fun _ => 1) (D.joinCost a b Δ C M e cap K W N) := by
  have keep : Circuit F (D.Headed a b Δ C) (D.Envelope a Δ C) (D.envelope a b Δ C) (((D.Headed a b Δ C)).width + 2 * ((D.Envelope a Δ C)).width) :=
    Circuit.project (Sum.elim (fun q => .inl (.inr (.inr (.inl q)))) Sum.inr) (by rintro x (i|i) <;> rfl)
  have pr : Circuit F (D.Headed a b Δ C) (D.Raw a b Δ C) Prod.fst (((D.Headed a b Δ C)).width + 2 * ((D.Raw a b Δ C)).width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have h := Computes.of_map (L := L) (x := x) (Map.circuit hu keep) (fun _ => rfl)
  have k := Computes.of_map (L := L) (x := x) (Map.circuit hu pr) (fun _ => rfl)
  have all := (h.pair hu (k.comp net)).comp
    (Computes.of_map (Map.circuit hu (D.join_net a Δ C M e cap K W)) (fun _ => rfl))
  simp only [mul_one] at all
  exact all

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (hd : 0 < Δ) (hs : 0 ≤ σ) (hp : 0 ≤ cost) (bounds : t.G.Bounded Δ C cost)

include hd hs hp bounds in
theorem estimates :
    ((t.layout hc)).Bounded ((4 * Δ) ^ 900) ((4 * C) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * cost)) ∧
    (((t.layout hc)).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * t.G.X + (t.L.Z + σ) ∧
    t.G.Preserves (t.layout hc) ∧ ((t.layout hc)).mass = t.G.mass + 2 * t.G.X ∧ t.G.Tracks (t.layout hc) ((Δ + 1) * 2) :=
  (t.G.projected_bounds P (Nat.pos_of_mul_pos_left hu) a k Δ C hd hc ha cost σ hp hs bounds
    t.s.group t.s.matching t.s.saving t.i).2

include hp hd bounds in
theorem room (he : (10 : ℝ) * (4 * Δ) ^ 300 * 2 ^ k * cost ≤ 2 ^ e * z)
    (floor : ∀ j, P.b * z ≤ t.p.post.toPresentation.borderWidth j) : ((t.state hb)).Room e where
  budget := ⟨Nat.pos_of_mul_pos_left hu, hp, hd, (t.G.regroup_bounded a ha bounds).1, he⟩
  contacts := Scheme.Presentation.contacts (H := t.G.regroup a ha) t.p.post.toPresentation floor
  floor j := (Nat.le_mul_of_pos_left _ P.pos).trans (floor j)

variable (M : Book D.scheme P z hz) (rm : (t.state hb).Room e) {unit c B cap : ℕ}

include hd in
theorem fitted (neutral : ∀ v, t.G.diagram.arity v = 0 → ∀ x, Transcript.sample (t.G.diagram.table v) x = 1)
    (sizes : ∀ j, M.len (M.put (t.p.post.toPresentation.borderWidth j)) = t.p.post.toPresentation.borderWidth j)
    (tag : ((t.state hb)).Charged M.ord unit c) (hv : 0 < unit)
    (mass : ((t.layout hc)).mass ≤ t.L.cap) (bound : ∀ v i, ((t.layout hc)).load v i ≤ (B : ℝ) * unit)
    (budget : M.overhead e + c * (2 ^ t.L.discount * B) ≤ cap) :
    t.Ready hb hc M rm cap := by
  constructor
  · exact fun _ => rfl
  · exact sizes
  · exact D.child_hop a ha Δ C t.p hd hc
  · exact neutral
  · intro v
    exact (Nat.add_le_add_left ((((t.state hb)).recenter v).inherited_bound hc tag hv B mass bound) _).trans budget

theorem charged_after (ready : t.Ready hb hc M rm cap) (K : Meter)
    (tag : ((t.state hb)).Charged M.ord unit c) (hv : 0 < unit) (hle : unit ≤ z)
    (w : ((t.layout hc)).V × Cell a) (active : 0 < ((t.layout hc)).tetherLoad w + Packing.degree ((t.layout hc)).pair w * z) :
    (D.after a Δ C M e cap K).tagLength (t.output hb hc M rm cap K)
      (ready.posting.host w.1) (ready.posting.block w.2) * unit ≤
      (c + (Post.headerFmt (D.degree a Δ C) e M.d).width + M.overhead e) * ((t.layout hc)).footprint w := by
  have floor := ((t.layout hc)).active_floor (ready.posting.toPresentation.contacts (State.Ready.floor ready (State.Room.floor rm))) w active
  let v := (t.G.project a ha Δ C hc).place.symm w
  let W := (Post.headerFmt (D.degree a Δ C) e M.d).width + M.overhead e
  have ho := ready.stored v
  have hi := (((t.state hb)).recenter v).inherited_charge hc tag hv
  have hf : W * unit ≤ W * ((t.layout hc)).footprint w := Nat.mul_le_mul_left W (hle.trans floor)
  change (((t.state hb)).recenter v).inherited M.ord * unit ≤ c * ((t.layout hc)).footprint w at hi
  calc
    _ ≤ (W + (((t.state hb)).recenter v).inherited M.ord) * unit := Nat.mul_le_mul_right _ ho
    _ ≤ W * ((t.layout hc)).footprint w + c * ((t.layout hc)).footprint w := by rw [Nat.add_mul]; exact Nat.add_le_add hf hi
    _ = _ := by rw [← Nat.add_mul, Nat.add_comm W, Nat.add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z}
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def Branch.head (t : D.Branch P a ha b k cost Δ C z σ hu) : (D.Headed a b Δ C).obj :=
  ((t.board hb).raw, D.childHeader a ha Δ C t.r)

theorem Branch.headed_eq (t : D.Branch P a ha b k cost Δ C z σ hu) :
    D.headed a ha b Δ C P (D.prepared a ha b k cost Δ C (t.r, (t.s.selector hb).write t.i)) =
      t.head hb := Prod.ext (t.s.poll_raw_eq hb t.i t.v) rfl

variable (D a b Δ C) (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) (W : Format)

def issueWidth := (Tile.word (D.scheme.d) a ((D.scheme.h - a)) (D.degree a Δ C) (D.WithCount a b)).width + ((D.Label a Δ C M e cap K W)).width

def issueCost (v N l : ℕ) := D.joinCost a b Δ C M e cap K W
  (Tile.bankCost (D.scheme.m) (D.scheme.d) a ((D.scheme.h - a)) (D.degree a Δ C) (D.WithCount a b) v N l + Tile.cost (D.scheme.m) (D.scheme.d) a ((D.scheme.h - a)) (D.degree a Δ C) (D.WithCount a b) (D.Label a Δ C M e cap K W))

variable {a b Δ C e} (hc : Δ ≤ C) {I : Type*}
    (t : I → D.Branch P a ha b k cost Δ C z σ hu)
    (room : ∀ i, ((t i).state hb).Room e)
    (ready : ∀ i, (t i).Ready hb hc M (room i) cap)
    (extra : I → (Tile.output D.scheme.m a (D.scheme.h - a) W).obj)

include ready in
theorem issue_net (blank : W.obj)
    (agree : ∀ i j x y, (((t i).board hb).recenter x).look = (((t j).board hb).recenter y).look →
      extra i (childAt x) (cellIndex a x.1.2) = extra j (childAt y) (cellIndex a y.1.2))
    (vacant : ∀ i x y, D.childLive a (t i).r x = false → extra i x y = blank) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L ((D.scheme.m) + (D.scheme.d)) v N → 2 ^ a * (Walks 8 (D.scheme.d) (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius (D.scheme.d) + (((D.scheme.h - a)) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Assembly.Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K W)
        (fun i => (t i).head hb) (fun i => ((t i).output hb hc M (room i) cap K, extra i))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K W v N l) := by
  let X := Post.record (D.degree a Δ C) e M.d (.addr cap)
  let post (i : I) (x : B (D.size a)) (y : B a) (v : X.obj) : ((D.Label a Δ C M e cap K W)).obj :=
    (X.serial v, (t i).counters hc K x y, extra i x y)
  let idle : ((D.Label a Δ C M e cap K W)).obj := (X.serial Post.vacant, 0, blank)
  obtain ⟨gate, size, h⟩ := print_net M cap hc (fun i => (t i).state hb) (fun i => (t i).board hb)
    room (D.Label a Δ C M e cap K W) idle post (fun i => (t i).s.canonical_live hb (t i).i (t i).v)
    (fun i j x y he v => Prod.ext rfl (Prod.ext (Branch.counters_eq (ready i) (ready j) he K)
      (agree i j x y he)))
    (fun i x y hv => Prod.ext rfl (Prod.ext ((t i).counters_vacant hc K x y hv) (vacant i x y hv)))
    (fun i => (t i).p.reciprocal)
  refine ⟨gate, size, ?_⟩
  intro u v N l L h3 hg fit acc bound hm hr hq
  have net := h h3 hg fit acc bound hm hr hq
  exact D.join_computes a b Δ C M e cap K W h3 (fun i => (t i).head hb) _ net

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History
open scoped Classical

namespace State
variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {e : ℕ}

theorem Room.inherited (rm : u.Room e) (ord : B S.ℓ ≃ B S.ℓ) :
    u.inherited ord ≤ 2 ^ e * S.ℓ := by
  let J := History.Subround.Receipt P u.H u.g u.m u.i u.v
  have hi (i : J) : Kind.carried S P (S.e + 2) ord (u.kind i.val) ≤ S.ℓ := by
    rcases u.kind i.val with ⟨x, j⟩ | t
    · exact Dense.used_le.mpr (ord x).isLt
    · simp
  have hcard : Fintype.card J ≤ 2 ^ e := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rm.atoms rm.atoms.injective
  calc
    _ ≤ ∑ _ : J, S.ℓ := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card J * S.ℓ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end State

namespace Template.Branch
variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C) (hd : 0 < Δ)
    (M : Book D.scheme P z hz) (rm : (t.state hb).Room e)

include hd in
theorem direct
    (neutral : ∀ v, t.G.diagram.arity v = 0 → ∀ x, Transcript.sample (t.G.diagram.table v) x = 1)
    (sizes : ∀ j, M.len (M.put (t.p.post.toPresentation.borderWidth j)) = t.p.post.toPresentation.borderWidth j) :
    t.Ready hb hc M rm (M.overhead e + 2 ^ e * D.scheme.ℓ) := by
  constructor
  · exact fun _ => rfl
  · exact sizes
  · exact D.child_hop a ha Δ C t.p hd hc
  · exact neutral
  · exact fun v => Nat.add_le_add_left ((rm.recenter v).inherited M.ord) _

end Template.Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

variable {F : Type} {x y : Wire} {a u d e m : ℕ}

private theorem channel_names (G : Diagram F x y) (hG : G.Trivalent) (host : G.V ↪ B m) (hd : 3 ≤ d) :
    ∃ f : Stack.Outer x y ↪ B m × Fin d, ∀ i, (f i).1 = host (portEnd G i) := by
  have pick (v : G.V) : Nonempty (G.Port v ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Diagram.Port, Diagram.arity] using (hG v).trans hd
  let code (v) := (pick v).some
  let f : (Σ v, G.Port v) ↪ B m × Fin d :=
    { toFun i := (host i.1, code i.1 i.2)
      inj' := by
        rintro ⟨i, s⟩ ⟨j, t⟩ h
        obtain ⟨h, h'⟩ := Prod.mk.inj h
        have he : i = j := host.injective h
        subst j
        exact congrArg (Sigma.mk i) ((code i).injective h') }
  refine ⟨(boundaryEnd G).trans (G.portEquiv.symm.toEmbedding.trans f), fun i => ?_⟩
  change host (G.portEquiv.symm (boundaryEnd G i)).1 = _
  rw [← G.station_port, Equiv.apply_symm_apply, station_boundary]

variable [Field F] {S : Scheme F} {r : S.format.obj}
    {H : Diagram F (copies x (2 ^ a * u)) (copies y (2 ^ a * u))}

theorem initial (G : Diagram F x y) (hG : G.Trivalent) (p : S.Presentation r H)
    (host : G.V ↪ B S.m) (hu : 0 < u) (hd : 3 ≤ d)
    (name : Stack.Outer x y ↪ (Fin e → Bool))
    (h : ∀ (i : Stack.Outer x y) (s : Cell a), ∃ w : S.Span,
      S.width r w = u ∧ w.1.1 = host (portEnd G i) ∧ ∀ t,
        let v := (p.boundary (Stack.bit a u x y ((s, t), i))).val
        v.1 = w ∧ v.2.val = t.val) :
    ∃ data : Record S a d e, Tracks p name data := by
  obtain ⟨f, hf⟩ := channel_names G hG host hd
  choose w hw hg hp using h
  let w' (q : Stack.Outer x y × Cell a) := w q.1 q.2
  have hinj : Function.Injective w' := by
    rintro ⟨i, s⟩ ⟨j, t⟩ he
    let l : Fin u := ⟨0, hu⟩
    have e₁ := (hp i s l).1.trans (he.trans (hp j t l).1.symm)
    have e₂ := (hp i s l).2.trans (hp j t l).2.symm
    have eq : ((s, l), i) = ((t, l), j) := by
      apply (Stack.bit a u x y).injective
      apply p.boundary.injective
      exact Subtype.ext (Sigma.ext e₁ ((Fin.heq_ext_iff (congrArg (S.width r) e₁)).mpr e₂))
    exact Prod.ext (congrArg Prod.snd eq) (congrArg (·.1.1) eq)
  let data : Record S a d e :=
    { short := Function.extend w' (fun q => tag (f q.1).2 q.2) (fun _ _ => false)
      long := Function.curry (Function.extend f name (fun _ _ => false)) }
  refine ⟨data, fun _ i => (f i).2, fun i s => ⟨w i s, hw i s, ?_, ?_, hp i s⟩⟩
  · exact hinj.extend_apply (fun q => tag (f q.1).2 q.2) (fun _ _ => false) (i, s)
  · rw [hg, ← hf]
    exact f.injective.extend_apply name (fun _ _ => false) i

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History BatchDescent
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B') {hle : Δ ≤ D} {Z : Scheme F}

private def encodePointer (t : Option (B S.d) × B S.h × B S.e) : B (S.d + 1) × Trail.Stub S :=
  (Trail.hop S.d t.1, t.2.1, 0, t.2.2)

def facePointer : u.Faces → Option (B (S.d + 1) × Trail.Stub S)
  | .inl j => some (encodePointer (u.predecessor j))
  | .inr _ => none

def pointerList (α : u.Assignment hle Z) (w : Site (u.G.V × Cell a) (h - a)) :
    B Z.e → Option (B (S.d + 1) × Trail.Stub S) :=
  Function.extend (α.seat w) (fun i => u.facePointer i.val) (fun _ => none)

def localPointers (α : u.Assignment hle Z) : (Format.vec Z.e (Trail.pointer S (S.d + 1))).obj :=
  Trail.point S ∘ u.pointerList α u.v

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

private theorem pointer_same {i : u.localFaces} {j : v.localFaces}
    (hg : u.v.1.2 = v.v.1.2) (hk : u.p.block = v.p.block)
    (he : u.faceName i.val = v.faceName j.val) : u.facePointer i.val = v.facePointer j.val := by
  rcases i with ⟨i|i, hi⟩ <;> rcases j with ⟨j|j, hj⟩
  · exact congrArg (fun t => some (encodePointer t)) (predecessor_eq hi hj he hg hk)
  · cases he
  · cases he
  · rfl

theorem Same.localPointers (same : u.Same v n) (hn : 8 ≤ n)
    (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
    (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
    (ha : u.Ranked α) (hb : v.Ranked β) (hg : u.v.1.2 = v.v.1.2) (hk : u.p.block = v.p.block) :
    u.localPointers α = v.localPointers β := by
  unfold State.localPointers
  apply congrArg (Trail.point S ∘ ·)
  funext r
  unfold pointerList
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat same hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (pointer_same hg hk hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => v.facePointer t.val) (fun _ => none) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat same.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State

open Coloring Packing History History.Subround BatchDescent
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B') {hle : Δ ≤ D} {Z : Scheme F}
    (α : u.Assignment hle Z) (parent : B Z.m → B S.m)

def subround : Trail.Move S Z (S.d + 1) where
  nav := Trail.subroundNav (U := Z) parent u.r
  read x := Function.extend α.vertex (u.pointerList α) (fun _ _ => none) x.1 x.2

theorem subround_at (w : Site (u.G.V × Cell a) (h - a)) :
    let v := α.vertex w
    (u.subround α parent).commands v.1 v.2.1 v.2.2 = (u.recenter w).localPointers α := by
  funext i
  change Trail.point S (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) (α.vertex w) i) = _
  erw [α.vertex.injective.extend_apply]
  have he : u.facePointer = (u.recenter w).facePointer := by funext j; cases j <;> rfl
  unfold pointerList
  erw [he]
  rfl

theorem subround_vacant (v : Z.Vtx) (hv : v ∉ Set.range α.vertex) :
    (u.subround α parent).commands v.1 v.2.1 v.2.2 = fun _ => Trail.point S none := by
  funext i
  change Trail.point S (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) v i) = _
  erw [Function.extend_apply' _ _ _ hv]

private theorem read_span (j : u.Faces) :
    (u.subround α parent).read (α.span j) = u.facePointer j := by
  let w := whereAt u.g u.m P u.H.units u.i u.p.toPresentation j
  change Function.extend α.vertex (u.pointerList α) (fun _ _ => none) (α.vertex w) (α.seat w ⟨j, rfl⟩) = _
  erw [α.vertex.injective.extend_apply, pointerList, (α.seat w).injective.extend_apply]

private theorem read_live {t : Z.Span} (ht : ((u.subround α parent).read t).isSome) :
    ∃ j : u.p.toPresentation.BorderSpan, α.span (.inl j) = t := by
  obtain ⟨v, r⟩ := t
  change (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) v r).isSome = true at ht
  by_cases hv : v ∈ Set.range α.vertex
  swap
  · erw [Function.extend_apply' _ _ _ hv] at ht
    cases ht
  obtain ⟨w, rfl⟩ := hv
  erw [α.vertex.injective.extend_apply, pointerList] at ht
  by_cases hr : r ∈ Set.range (α.seat w)
  swap
  · erw [Function.extend_apply' _ _ _ hr] at ht
    cases ht
  obtain ⟨j, rfl⟩ := hr
  erw [(α.seat w).injective.extend_apply] at ht
  obtain ⟨j|j, hj⟩ := j
  · exact ⟨j, Prod.ext (congrArg α.vertex hj) (α.slot_eq w ⟨.inl j, hj⟩)⟩
  · cases ht

private theorem recover_host (w : u.G.V × Cell a) (b : Cell (h - a)) :
    let v := (u.g.route u.m u.col w b).1
    (u.q.reverse v w).elim (u.p.host v.1) (u.r (u.p.host v.1)).1 = u.p.host w.1 := by
  intro v
  have he : u.q.recover v (u.q.reverse v w) = w := u.q.recover_reverse u.g u.m u.col w b
  by_cases hv : v = w
  · have hh : u.q.reverse v w = none := ite_eq_left hv
    rw [hh, Option.elim_none, hv]
  · have hh : u.q.reverse v w = some (u.q.slot v w) := ite_eq_right hv
    rw [hh, Option.elim_some]
    rw [hh] at he
    let i := u.q.slot v w
    change (u.p.nav v.1 i, v.2) = w at he
    unfold Scheme.Posting.nav at he
    split at he
    · rename_i ht
      exact ht.choose_spec.symm.trans (congrArg (fun p => u.p.host p.1) he)
    · exact (hv he).elim

private theorem previous_span (hp : ∀ w, parent (α.vertex w).1 = u.p.host w.1.1)
    (j : u.p.toPresentation.BorderSpan) :
    (u.subround α parent).previous (α.span (.inl j)) = some (u.p.vertex j.val.1, j.val.2) := by
  erw [Trail.Move.previous, u.read_span α parent (.inl j)]
  let b := u.H.units.place j.val.1
  let w := u.g.route u.m u.col b.1 b.2
  let old := u.p.vertex j.val.1
  change some ((Trail.subroundNav (U := Z) parent u.r (α.vertex w).1
    (Trail.hop S.d (u.q.reverse w.1 b.1)), old.2.1, 0), j.val.2) = _
  erw [Trail.nav_hop, hp w, u.recover_host b.1 b.2]
  unfold old
  rw [u.p.vertex_eq]
  rfl

private theorem boundary_val {x y : Wire} {G : Diagram F x y} {S : Scheme F}
    {r : S.format.obj} (p : S.Presentation r G) (i : slots x ⊕ slots y) :
    (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem subround_agrees (hp : ∀ w, parent (α.vertex w).1 = u.p.host w.1.1)
    {out : Z.format.obj} (l : α.Lengths out) (ha : α.Agrees l u.hz) :
    (u.subround α parent).Agrees u.p.toPresentation (α.presentation l u.hz ha) := by
  let p := u.p.toPresentation
  have eq (j : p.BorderBit) :
      ((α.presentation l u.hz ha).boundary (p.exteriorBits j)).val =
        ⟨α.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ := by
    rw [boundary_val]
    exact α.exposed_pin l u.hz ha j
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := p.exteriorBits.surjective i
    rw [eq, boundary_val, p.border_pin]
    exact ⟨u.previous_span α parent hp _, l.used (.inl j.1), rfl⟩
  · intro w hw
    obtain ⟨j, rfl⟩ := u.read_live α parent hw
    let t : p.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
    exact ⟨p.exteriorBits t, congrArg Sigma.fst (eq t)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F}
  {r : S.format.obj} {a K : ℕ} {G : Diagram F x y}
  {Q : HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) a D.z}
  {p : S.Posting r Q} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
  {rec : Record S D.h D.d D.e} {lane : B S.m → Stack.Outer x y → Fin D.d}

theorem Marked.strips (h : Marked p.toPresentation name rec lane) : Strips (Exterior.ports p) := by
  rintro ⟨⟨i, s⟩, j⟩
  obtain ⟨q, _, _, _, hq⟩ := h i s
  exact ⟨q, j.val, fun t => hq (finProdFinEquiv (j, t))⟩

theorem Marked.long_at (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (i : Stack.Outer x y) (s : Cell D.h) :
    let H := p.host (L.core i s)
    rec.long H (lane H i) = name i := by
  obtain ⟨q, _, _, he, hq⟩ := h i s
  let j : Fin D.b := ⟨0, D.bpos⟩
  let t : Fin D.z := ⟨0, D.zpos⟩
  have ht : (Exterior.ports p (((i, s), j), t)).val.1 = q := (hq (finProdFinEquiv (j, t))).1
  have hu := Exterior.ports_at p L i s j t
  rw [ht] at hu
  rw [hu] at he
  exact he

theorem Marked.separate (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (i j : Stack.Outer x y) (s t : Cell D.h)
    (hs : L.core i s = L.core j t)
    (ht : lane (p.host (L.core i s)) i = lane (p.host (L.core j t)) j) : i = j := by
  apply name.injective
  simpa only [ht, hs] using ((h.long_at L i s).symm.trans (by rw [ht, hs]; exact h.long_at L j t))

def Marked.assign (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (hc : ∀ i, (Finset.univ.image (L.core i)).card * D.q ≤ 2 ^ D.h) :
    Assignment D S G :=
  ⟨a, Q, r, p, K, L, lane, h.separate L, hc, h.strips⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical Finset

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
  {h u a z K k : ℕ} {G : Diagram F x y}
  {Q : HostNet F (Stack.fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z}
  (p : S.Posting r Q) (L : Stack.Holders G Q K)

theorem owners (i : Stack.Outer x y) (s : Cell h) (t : Fin u) :
    (p.toPresentation.boundary (Stack.bit h u x y ((s, t), i))).val.1.1.1 = p.host (L.core i s) := by
  rw [Exterior.boundary_owner, p.vertex_eq, L.tip]

include L in

theorem origins_bound (hu : 0 < u) (hg : G.Trivalent)
    (tk : (Stack.start G h u).Tracks Q k) (v : B S.m) :
    (origins p.toPresentation v).card ≤ 3 * k := by
  by_cases hv : ∃ w, p.host w = v
  · obtain ⟨w, rfl⟩ := hv
    apply le_trans _ (L.origins hg hu tk w)
    apply card_le_card
    intro j hj
    obtain ⟨_, s, t, ht⟩ := mem_filter.mp hj
    rw [owners p L] at ht
    exact mem_filter.mpr ⟨mem_univ _, s, p.host.injective ht⟩
  · suffices origins p.toPresentation v = ∅ by rw [this, card_empty]; omega
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨_, s, t, ht⟩ := mem_filter.mp hj
    rw [owners p L] at ht
    exact hv ⟨_, ht⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical
variable {F : Type} [Field F] {D : Dimensions} {S : Scheme F} {x y : Wire}
  {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

private def unitAt (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :=
  t.pieces.equiv.symm (t.endpoint a s b)

private theorem unitAt_pin (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) (k : Fin D.z) :
    (Exterior.ports t.post (((a, s), b), k)).val = join S t.rows D.z t.pieces.uniform (unitAt t a s b, k) := by
  apply t.pieces.slots.injective
  rw [t.end_bit]
  unfold Pieces.slots
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, unitAt,
    Equiv.apply_symm_apply]

private theorem unitAt_loc (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :
    let j := unitAt t a s b
    (j.1, j.2.1) = t.loc a s := by
  have h := Exterior.ports_at t.post t.holders a s b ⟨0, D.zpos⟩
  rw [unitAt_pin] at h
  exact congrArg (fun k => (k.1, k.2.1)) h

private theorem unitAt_surj (q : units S t.rows D.z) (he : S.peer t.rows (unitSpan q) = none) :
    ∃ j s b, unitAt t j s b = q := by
  obtain ⟨⟨⟨⟨j, s⟩, b⟩, k⟩, h⟩ :=
    (Exterior.ports t.post).surjective (toOuter t.pieces.uniform ⟨q, he⟩ ⟨0, D.zpos⟩)
  have hh := congrArg Subtype.val h
  rw [unitAt_pin] at hh
  exact ⟨j, s, b, congrArg Prod.fst ((join S t.rows D.z t.pieces.uniform).injective hh)⟩

variable (name : Stack.Outer x y ↪ (D.Names → Bool)) (data : Record S D.h D.d D.e)
  (ht : Marked t.post.toPresentation name data t.lane)

include ht in
private theorem unitAt_mark (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :
    let q := unitAt t a s b
    S.peer t.rows (unitSpan q) = none ∧
      data.short (unitSpan q) = tag (t.lane q.1 a) s ∧ q.2.2.2.val = b.val ∧
      data.long q.1 (t.lane q.1 a) = name a := by
  intro q
  obtain ⟨v, _, hs, he, hv⟩ := ht a s
  let z : Fin D.z := ⟨0, D.zpos⟩
  let u := Exterior.ports t.post (((a, s), b), z)
  have hp : u.val = join S t.rows D.z t.pieces.uniform (q, z) := unitAt_pin t a s b z
  have hv' : u.val.1 = v ∧ u.val.2.val = z.val + D.z * b.val := hv (finProdFinEquiv (b, z))
  have hu := u.property
  rw [hp] at hv' hu
  change unitSpan q = v ∧ z.val + D.z * q.2.2.2.val = z.val + D.z * b.val at hv'
  rw [← hv'.1] at hs he
  exact ⟨hu, hs, Nat.eq_of_mul_eq_mul_left D.zpos (Nat.add_left_cancel hv'.2), he⟩

variable (D S)

abbrev TrailMetadata (S : Scheme F) (h d : ℕ) :=
  (B S.h × slots (word S.ℓ)) ⊕ (Stub S × Short h d)

omit [Field F] in
theorem card_meta (h d : ℕ) :
    Fintype.card (TrailMetadata S h d) = 2 ^ S.h * (S.ℓ + 2 ^ (S.k + S.e) * (d + h)) := by
  simp only [TrailMetadata, Stub, Short, B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_slots, wd_word, pow_add]
  ring

private def readLabel (z : TrailMetadata S D.h D.d → Bool) (j : B S.h) : B S.ℓ :=
  Control.decode _ (fun k => z (.inl (j, k)))

private def Found (z : TrailMetadata S D.h D.d → Bool) (j : B S.h) (k : Fin D.u) (v : D.Label) : Prop :=
  let P := S.decode (readLabel D S z j)
  ∃ (h : Fintype.card (Parts.Unit P D.z) ≤ D.u) (q : Parts.Unit P D.z),
    Parts.number P D.z h q = k ∧ P.peer q.1.1 q.1.2 = none ∧
      (fun a => z (.inr ((j, q.1), a))) = tag v.1 v.2.1 ∧ q.2.val = v.2.2.val

private def readSource (z : TrailMetadata S D.h D.d → Bool) (j : B S.h) : D.Source :=
  fun k => if h : ∃ v, Found D S z j k v then some h.choose else none

omit [Field F] in
private theorem found_iff (z : TrailMetadata S D.h D.d → Bool) (j : B S.h) (k : Fin D.u) (v : D.Label) :
    readSource D S z j k = some v ↔ Found D S z j k v := by
  unfold readSource
  split
  · rename_i h
    rw [Option.some.injEq]
    refine ⟨fun hv => hv ▸ h.choose_spec, fun hv => ?_⟩
    obtain ⟨h₁, q, hq, _, ht, he⟩ := h.choose_spec
    obtain ⟨h₂, q', hq', _, ht', he'⟩ := hv
    have := (Parts.number _ _ h₁).injective (hq'.trans hq.symm)
    subst q'
    obtain ⟨hc, hs⟩ := tag_injective (ht.symm.trans ht')
    exact Prod.ext hc (Prod.ext hs (Fin.ext (he.symm.trans he')))
  · rename_i h
    exact iff_of_false (by simp) (fun hv => h ⟨v, hv⟩)

def view (name : Stack.Outer x y ↪ (D.Names → Bool)) :
    View D S x y (S.format.pair (format S D.h D.d D.e)) (TrailMetadata S D.h D.d) where
  names := name
  rows := fun j => .inl (.inl j)
  short := fun i => Sum.elim (fun q => .inl (.inl (i, .inr q)))
    (fun q => .inl (.inr (.inl (locate i q.1, q.2))))
  long := fun i c j => .inl (.inr (.inr (i, c, j)))
  pattern := readLabel D S
  source := readSource D S

variable {D S}

private theorem readLabel_eq (i : B S.m) (j : B S.h) :
    readLabel D S ((view D S name).record (t.rows, data) i) j = (t.rows i).2 j :=
  (Control.decode S.ℓ).apply_symm_apply ((t.rows i).2 j)

private theorem found_data (i : B S.m) (j : B S.h) (k : Fin D.u) (v : D.Label) :
    Found D S ((view D S name).record (t.rows, data) i) j k v ↔
      ∃ q : units S t.rows D.z,
        (q.1, q.2.1) = (i, j) ∧ t.coordinate hw (t.pieces.equiv q) = k ∧
        S.peer t.rows (unitSpan q) = none ∧ data.short (unitSpan q) = tag v.1 v.2.1 ∧
        q.2.2.2.val = v.2.2.val := by
  unfold Found
  rw [readLabel_eq t name data]
  constructor
  · rintro ⟨h, q, hk, he, hz, hb⟩
    refine ⟨⟨i, j, q⟩, rfl, (t.coordinate_equiv hw _).trans hk, ?_, hz, hb⟩
    simp only [Scheme.peer, Scheme.pattern, unitSpan, he, Option.map_none]
  · rintro ⟨⟨u, a, q⟩, hl, hk, he, hz, hb⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    refine ⟨t.pieces.fits hw.room _ _, q, (t.coordinate_equiv hw _).symm.trans hk, ?_, hz, hb⟩
    simpa only [Scheme.peer, Scheme.pattern, unitSpan, Option.map_eq_none_iff] using he

include ht in
theorem view_valid : (view D S name).Valid t hw (t.rows, data) := by
  refine ⟨rfl, fun i => funext (readLabel_eq t name data i), ?_, ?_⟩
  · intro i j k c s b
    change readSource D S _ j k = some (c, s, b) ↔ _
    rw [found_iff, found_data t hw name data]
    constructor
    · rintro ⟨q, hl, hk, hp, hz, hb⟩
      obtain ⟨a, s', b', rfl⟩ := unitAt_surj t q hp
      obtain ⟨_, hz', hb', _⟩ := unitAt_mark t name data ht a s' b'
      obtain ⟨hc, rfl⟩ := tag_injective (hz'.symm.trans hz)
      have := Fin.ext (hb'.symm.trans hb)
      subst b'
      refine ⟨a, (unitAt_loc t a _ _).symm.trans hl, ?_, ?_⟩
      · exact (congrArg (fun q => t.lane q.1 a) hl.symm).trans hc
      · simpa only [unitAt, Equiv.apply_symm_apply] using hk
    · rintro ⟨a, hl, hc, hk⟩
      have he := (unitAt_loc t a s b).trans hl
      obtain ⟨hp, hz, hb, _⟩ := unitAt_mark t name data ht a s b
      refine ⟨unitAt t a s b, he, ?_, hp, ?_, hb⟩
      · simpa only [unitAt, Equiv.apply_symm_apply] using hk
      · exact hz.trans (congrArg (fun c => tag c s) ((congrArg (fun q => t.lane q.1 a) he).trans hc))
  · intro a s
    let b : Fin D.b := ⟨0, D.bpos⟩
    have h := (unitAt_mark t name data ht a s b).2.2.2
    have he := congrArg Prod.fst (unitAt_loc t a s b)
    change data.long (t.loc a s).1 (t.lane (t.loc a s).1 a) = name a
    rw [← he]
    exact h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History State.Board BatchDescent
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ)

def parent (x : B (D.size a)) := (Match.rowIndex D.scheme.m (D.scheme.h - a + 1) x).1

abbrev Pointers (e : ℕ) := Format.vec 0 (.vec e (Trail.pointer D.scheme (D.scheme.d + 1)))

namespace Branch
variable {D a} {P : Gadget F} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ)

abbrev move := (t.state hb).subround (t.assign hb hc M room cap) (D.parent a)

theorem move_agrees (h : t.Ready hb hc M room cap) :
    (t.move hb hc M room cap).Agrees t.p.post.toPresentation h.posting.toPresentation := by
  refine (t.state hb).subround_agrees _ _ ?_ h.emitted.lengths h.agrees
  intro w
  change D.parent a (Child.host t.p.post.host (D.scheme.h - a) (w.1.1, w.2)) = _
  rw [parent, Child.host_parts]
  rfl

theorem commands_vacant (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    (t.move hb hc M room cap).commands i j = fun _ _ => Trail.point D.scheme none := by
  funext l
  have hz' : l = 0 := Fin.eq_zero _
  subst l
  have hv := (t.board hb).live_at M room cap hc (t.s.canonical_live hb t.i t.v) i j
  exact (t.state hb).subround_vacant (t.assign hb hc M room cap) (D.parent a) (i, j, 0)
    (fun h => Bool.noConfusion (hi.symm.trans (hv.mpr h)))

variable {t hb hc M cap} {s : D.Branch P a ha b k cost Δ C z σ hu}
    {rs : (s.state hb).Room e} {rt : (t.state hb).Room e}

theorem commands_eq (hs : s.Ready hb hc M rs cap) (ht : t.Ready hb hc M rt cap)
    {v : Site (s.G.V × Cell a) (D.scheme.h - a)} {w : Site (t.G.V × Cell a) (D.scheme.h - a)}
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    (s.move hb hc M rs cap).commands (Child.host s.p.post.host _ (v.1.1, v.2)) (cellIndex a v.1.2) =
    (t.move hb hc M rt cap).commands (Child.host t.p.post.host _ (w.1.1, w.2)) (cellIndex a w.1.2) := by
  funext l
  have hz' : l = 0 := Fin.eq_zero _
  subst l
  have block : s.p.post.block = t.p.post.block := by
    ext i : 1
    exact (s.p.block i).trans (t.p.block i).symm
  have h := (agrees he).1.localPointers (le_refl 8) (s.assign hb hc M rs cap)
    (t.assign hb hc M rt cap) hs.ranked ht.ranked (agrees he).2 block
  exact ((s.state hb).subround_at _ (D.parent a) v).trans
    (h.trans ((t.state hb).subround_at _ (D.parent a) w).symm)

end Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window BatchDescent
open scoped Classical

variable {F : Type} [Field F] (D : Template F) {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Meter) {I : Type*}
    (t : I → D.Branch P a ha b k cost Δ C z σ hu)
    (room : ∀ i, ((t i).state hb).Room e)

theorem trace_net (ready : ∀ i, (t i).Ready hb hc M (room i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K (D.Pointers e) ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K (D.Pointers e) ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Assembly.Computes F u L (D.Headed a b Δ C) (((D.after a Δ C M e cap K)).format.pair (Trail.controls D.scheme ((D.after a Δ C M e cap K)).scheme (D.scheme.d + 1)))
        (fun i => (t i).head hb)
        (fun i => ((t i).output hb hc M (room i) cap K, ((t i).move hb hc M (room i) cap).commands))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K (D.Pointers e) v N l) :=
  D.issue_net hb M cap K (D.Pointers e) hc t room ready (fun i => ((t i).move hb hc M (room i) cap).commands)
    (fun _ _ => Trail.point D.scheme none)
    (fun i j _ _ he => Branch.commands_eq (ready i) (ready j) he)
    (fun i => (t i).commands_vacant hb hc M (room i) cap)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
end
