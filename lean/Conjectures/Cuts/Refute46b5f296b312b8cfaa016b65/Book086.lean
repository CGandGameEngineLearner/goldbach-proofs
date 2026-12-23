import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book080
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Blueprint
open Coloring
open scoped Classical

variable {T X Y : Type} {w d e k : ℕ}

abbrev LengthKey (k : ℕ) := Option (B k × Bool)
abbrev ReadIn (X : Type) (k b : ℕ) := X ⊕ (LengthKey k × Fin b)
abbrev ReadOut (Y : Type) (w e b : ℕ) := Y ⊕ (B w × B e × Fin b)

def lengths (u : ℕ) (size : Option (B k) → Bool → ℕ) : LengthKey k → ℕ
  | none => u
  | some (v, s) => size (some v) s

variable (emb : T ↪ (X → Bool)) (blue : T → Blueprint w d e k)
  (info : T → Y → Bool) (outer : Bool ↪ B e) (b : ℕ) (bit : ℕ → Fin b → Bool)

def readIn (t : T) (u : ℕ) (size : Option (B k) → Bool → ℕ) : ReadIn X k b → Bool :=
  Sum.elim (emb t) (fun h => bit (lengths u size h.1) h.2)

def readOut (t : T) (u : ℕ) (size : Option (B k) → Bool → ℕ) : ReadOut Y w e b → Bool :=
  Sum.elim (info t) (fun h => bit ((blue t h.1).width u outer size h.2.1) h.2.2)

private def sliceCode : T × (LengthKey k → Bool) ↪ (X ⊕ LengthKey k → Bool) where
  toFun p := Sum.elim (emb p.1) p.2
  inj' _ _ h := Prod.ext (emb.injective (funext fun i => congrFun h (.inl i)))
    (funext fun i => congrFun h (.inr i))

private def digit (v : B w) (s : B e) (j : Fin b) (t : T × (LengthKey k → Bool)) :=
  let o := blue t.1 v
  let side h := o.name.elim (bit 0 j) fun i => t.2 (some (i, h))
  if (o.peer s).isSome then t.2 none else
    if s = outer false then side false else if s = outer true then side true else bit 0 j

private theorem digit_eq (v : B w) (s : B e) (j : Fin b)
    (t : T) (u : ℕ) (size : Option (B k) → Bool → ℕ) (hzero : ∀ h, size none h = 0) :
    digit blue outer b bit v s j (t, fun l => bit (lengths u size l) j) =
      bit ((blue t v).width u outer size s) j := by
  unfold digit Outline.width
  dsimp only
  split_ifs <;> cases hn : (blue t v).name <;> simp [lengths, hzero]

variable [Fintype T] [Fintype X]

def readCost (T X : Type) [Fintype T] [Fintype X] (k : ℕ) :=
  (3 * Fintype.card X + 2) * Fintype.card T + 1 +
  ((3 * Fintype.card (X ⊕ LengthKey k) + 2) * Fintype.card (T × (LengthKey k → Bool)) + 1)

theorem read_bit (i : ReadOut Y w e b) :
    ∃ g : BitFormula (ReadIn X k b), g.cost ≤ readCost T X k ∧
      ∀ t u (size : Option (B k) → Bool → ℕ), (∀ h, size none h = 0) →
        g.eval (readIn emb b bit t u size) = readOut blue info outer b bit t u size i := by
  rcases i with i|⟨v, s, j⟩
  · obtain ⟨g, hg, hc⟩ := finite_formula emb (fun t => info t i)
    refine ⟨g.rename Sum.inl, ?_, ?_⟩
    · rw [BitFormula.cost_rename]
      exact hc.trans (Nat.le_add_right _ _)
    · intro t u size _
      rw [BitFormula.eval_rename]
      exact hg t
  · obtain ⟨g, hg, hc⟩ := finite_formula (sliceCode emb) (digit blue outer b bit v s j)
    let f : X ⊕ LengthKey k → ReadIn X k b := Sum.map id (fun l => (l, j))
    refine ⟨g.rename f, ?_, ?_⟩
    · rw [BitFormula.cost_rename]
      exact hc.trans (Nat.le_add_left _ _)
    · intro t u size hz
      have hf : readIn emb b bit t u size ∘ f =
          sliceCode emb (t, fun l => bit (lengths u size l) j) := by
        funext x
        cases x <;> rfl
      rw [BitFormula.eval_rename, hf, hg]
      exact digit_eq blue outer b bit v s j t u size hz

theorem read_net [Fintype Y] :
    ∃ g : ReadOut Y w e b → BitFormula (ReadIn X k b),
      (∀ t u size, (∀ h, size none h = 0) → ∀ i,
        (g i).eval (readIn emb b bit t u size) = readOut blue info outer b bit t u size i) ∧
      (∀ i, (g i).cost ≤ readCost T X k) ∧
      (∑ i, (g i).cost) ≤ readCost T X k * (Fintype.card Y + 2 ^ w * 2 ^ e) * (b + 1) := by
  choose g hg he using read_bit emb blue info outer b bit
  refine ⟨g, fun t u size h i => he i t u size h, hg, ?_⟩
  calc
    _ ≤ ∑ _ : ReadOut Y w e b, readCost T X k := Finset.sum_le_sum fun i _ => hg i
    _ = readCost T X k * (Fintype.card Y + 2 ^ w * 2 ^ e * b) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ReadOut,
        Fintype.card_sum, Fintype.card_prod, B, Fintype.card_fin]
      ring
    _ ≤ _ := by
      rw [mul_assoc (readCost T X k)]
      gcongr
      rw [add_mul]
      exact add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

abbrev Flags (w d e k : ℕ) :=
  B w ⊕ (B w × Option (B k)) ⊕ (B w × B e) ⊕
    (B w × B e × Option (B d × B 0 × B e)) ⊕ (B k × B w)

def flags (a : Blueprint w d e k) : Flags w d e k → Bool
  | .inl i => (a i).live
  | .inr (.inl (i, h)) => decide ((a i).name = h)
  | .inr (.inr (.inl (i, j))) => (a i).direction j
  | .inr (.inr (.inr (.inl (i, j, h)))) => decide ((a i).peer j = h)
  | .inr (.inr (.inr (.inr (h, i)))) => decide (a.find h = i)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Blueprint
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K X Z J I : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ r₀ t₀ : ℕ} {W : ℝ} {P : Input F x y S.h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam S.m d S.h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I (B S.k) P.Occupied P.grid.Seam Z X}
  {G : Record F (M * r) (M * t) P.Occupied P.grid.Seam K (B S.k)}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option (B S.k) → Bool → ℕ} {old : P.V ↪ B S.m}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  (H : U.Signal Q left right a π β R₀ G hm index size ext old data status)

open SphereScale (Scales depth)

variable {tape : S.format.obj} {pres : S.Presentation tape P.diagram}

variable {G₀ : (Key.share s Q).Geo P k} (B : U.Physical G₀ π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)
  (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)
  (keeps : NamedKeeps Q left right hm pres a.coord)
  (hl : B.rules.left = left) (hr : B.rules.right = right)

include H keeps hl hr in
theorem origin (dir : pres.Directed) :
    U.Origin S tape data status (B.select.write p) pres (B.shows p hw) := by
  have ke : Keeps Q B.rules.left B.rules.right pres a.coord := by rw [hl, hr]; exact keeps.keeps
  refine ⟨rfl, dir, B.retains p (B.frame p hw) rfl pres ke, ?_, H.injection keeps dir G₀.count, B.presentAt p⟩
  intro e v
  obtain ⟨i, hpos, hleft, hright, hn, hi⟩ := keeps e
  have he : Sum.elim Q.left Q.right e = i := by
    cases e with
    | inl e => exact (left.mem i e).mp (by rw [hleft]; exact (P.diagram.mem_extLeft _ _).mpr rfl)
    | inr e => exact (right.mem i e).mp (by rw [hright]; exact (P.diagram.mem_extRight _ _).mpr rfl)
  have hv : v = pres.vertex (Packing.portEnd P.diagram e) := Payload.owner pres e
  rw [← hv] at hpos hn
  have heq := eq_of_heq (H.read (a.coord i.1))
  rw [Atlas.fill_at, hpos] at heq
  have hx : namedIndex (U.namesAt ((data v.1).2 v.2.1)) v.2.2 = i.2.val := by
    rw [namesAt, heq, Option.elim_some]
    exact named_index hm i _ hn hi
  refine (B.boundary_child p hw e i he).trans ?_
  unfold childFor
  have hi' := i.2.isLt.trans_le (G₀.count i.1)
  exact congrArg (fun j => U.slot (.inl (.inl (true, j))))
    (Fin.ext (by simp only [Fin.val_castLE, hx, Nat.mod_eq_of_lt hi']))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Packing Rounds
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (data : U.rows.obj) (status : (Children.Header S.m d).obj)
    (choice : U.selectors.obj)

variable {Y : U.template.format.obj}

private theorem paired_width (v : B U.labelBits) (s : B U.spanBits)
    (hs : (U.engine.decode v).peer 0 s ≠ none) : (U.engine.decode v).width 0 s = u := by
  cases h : U.read v with
  | none => simp [engine, h, Star.vacant] at hs
  | some a =>
    simp only [engine, h, Option.map_some, Option.getD_some, Star.pattern] at hs ⊢
    rcases a.active U.ix u (Or.inr hs) with ⟨b, rfl⟩|⟨b, l, i, t, m, rfl, hi, hj⟩
    · rw [Star.desc_ext] at hs
      exact (hs rfl).elim
    · rw [a.desc_link U.ix u hi i hj]

variable {a b : Wire} {G : Diagram F a b} {Q : LocalTerm F a b U.template.scheme.h u}
    (p : S.Presentation x G) (P : U.template.Shows Y Q)

namespace Origin
variable {S U x data status choice p P} (f : U.Origin S x data status choice p P)
include f

private theorem exterior : Geometry.Widths G U.template.scheme (Y).1 (U.holder S x (U.canonical S x Y) p) U.outer := by
  apply Geometry.widths_of_retains f.retains
  intro i
  rw [f.address, Payload.owner]

theorem matching (v : U.Actors S) :
    (U.localAt S (U.canonical S x Y) v).Matches u U.outer (S.extWidth (U.originalAt S x v))
      (U.engine.decode (U.printedAt S Y v)) := by
  let o := U.localAt S (U.canonical S x Y) v
  let k₀ := U.printedAt S Y v
  have eq : o = U.original S (U.originalAt S x v) k₀ := U.local_canonical S x Y v
  have hp : o.peer = (U.engine.decode k₀).peer 0 := congrArg Geometry.Outline.peer eq
  refine ⟨hp, congrArg Geometry.Outline.direction eq, ?_⟩
  funext s
  change o.width u U.outer _ s = (U.engine.decode k₀).width 0 s
  unfold Geometry.Outline.width
  by_cases free : o.peer s = none
  swap
  · rw [ite_eq_left (Option.isSome_iff_ne_none.mpr free)]
    exact (U.paired_width S k₀ s (hp ▸ free)).symm
  rw [free, ite_eq_right (by simp)]
  have hv : v.2.2 = 0 := Fin.eq_zero _
  have hw : U.template.scheme.borderLen (Y).1 (v, s) = (U.engine.decode k₀).width 0 s := by
    have no : U.template.scheme.peer (Y).1 (v, s) = none := by
      unfold Scheme.peer
      apply Option.map_eq_none_iff.mpr
      change (U.engine.decode k₀).peer v.2.2 s = none
      rw [hv, ← hp]
      exact free
    rw [Scheme.borderLen, ite_eq_left no]
    change (U.engine.decode k₀).width v.2.2 s = _
    rw [hv]
  refine Eq.trans ?_ ((f.exterior v s).symm.trans hw)
  let out : Bool ↪ B U.spanBits := U.outer
  let u₀ : B S.ℓ := U.originalAt S x v
  change (if s = out false then S.extWidth u₀ o.name false else
    if s = out true then S.extWidth u₀ o.name true else 0) =
      ∑ i : G.V, if U.holder S x (U.canonical S x Y) p i = v then
        if s = out false then (G.extLeft i).length else if s = out true then (G.extRight i).length else 0 else 0
  by_cases hl : s = out false
  · simp only [hl, ite_true]
    exact U.holder_width S x Y (U.canonical S x Y) f.registered p f.directed v false
  simp only [hl, ite_false]
  by_cases hr : s = out true
  · simp only [hr, ite_true]
    exact U.holder_width S x Y (U.canonical S x Y) f.registered p f.directed v true
  simp only [hr, ite_false, ite_self, Finset.sum_const_zero]

end Origin
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly Rounds
open scoped Classical
variable {F K : Type} [Field F] [Finite K] {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g σ ν : ℕ} {x y : Wire} {W : ℝ} {P : Input F x y S.h D T R g W}
  (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
  {old : P.V ↪ B S.m} {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  {nav : B S.m → B d → B S.m} (A : Children.Shows P.adj old (nav, status))
  (hdata : ∀ i, (data i).1 = nav i) (hg : g ≤ D ^ k) (c : U.selectors.obj)
  {x₀ : S.format.obj} (p : S.Presentation x₀ P.diagram) (hd : p.Directed)
  {loc : P.Occupied ↪ B S.m × B S.h} {part : Fin ν → P.Occupied → P.Occupied}
  {E H : P.Occupied → ℕ} (a : P.Occupied → U.Tag S g σ ν)

private def coverage {I V : Type} [Fintype V]
    (rows : U.template.format.obj) (G : U.Graph S rows V)
    (b : U.Matrix S) (hv : U.Valid S x₀ rows b) (loc : I ↪ B S.m × B S.h)
    (hc : ∀ v : U.Actors S, (U.localAt S b v).live = true → ((U.split v.1).1, v.2.1) ∈ Set.range loc)
    (hf : ∀ v, U.template.frozen rows v = U.fixedChild (U.split v).2) :
    Geometry.Support I (fun i => b (loc i).1 (loc i).2) (fun _ => U.fixedChild)
      (U.admitted S x₀ rows b hv G p hd).term := by
  have eq : U.board S x₀ rows b hv G (U.materialize S x₀ rows b hv p hd) (fun _ => Iff.rfl) =
      U.admitted S x₀ rows b hv G p hd := rfl
  let sup := U.board_support S x₀ rows b hv G (U.materialize S x₀ rows b hv p hd) (fun _ => Iff.rfl)
    loc hc U.fixedChild (fun v _ => hf v.1)
  exact Eq.mp (congrArg (fun E : Geometry.Board (U.revised S) (U.overlay S x₀ rows b) x y u =>
    Geometry.Support I (fun i => b (loc i).1 (loc i).2) (fun _ => U.fixedChild) E.term) eq) sup

private theorem admitted_concentrated {V : Type} [Fintype V]
    (rows : U.template.format.obj) (G : U.Graph S rows V)
    (pass : U.passes S loc part E H (T / u) x₀ rows a)
    (fixed : ∀ v, U.template.frozen rows v = U.fixedChild (U.split v).2)
    (cells : Fintype.card V ≤ D ^ (Input.terminalExponent g σ) * Fintype.card P.V)
    (full : ∀ v, (G.adj v).card ≤ D ^ (Input.terminalExponent g σ))
    (core : ∀ v, ((G.adj v).filter (fun w => ¬G.frozen v ∧ ¬G.frozen w)).card ≤ 3)
    (he : (∑ v, (E v : ℝ)) * T ≤ 2 * SphereScale.budget g * ((ν : ℝ) + 1) * W)
    (hh : (∑ v, (H v : ℝ)) * D * T ≤ 3 * (D : ℝ) ^ 5 * W) :
    Concentrated P (U.admitted S x₀ rows (U.complete S loc (fun i => Prod.fst (a i))) pass.1 G p hd).term (Geometry.overhead g (Input.terminalExponent g σ)) n σ := by
  have support := coverage U p hd rows G (U.complete S loc (fun i => Prod.fst (a i))) pass.1 loc (U.complete_support S loc _) fixed
  rw [funext (U.complete_here S loc (fun i => (a i).1))] at support
  have hD : 0 < D := lt_of_lt_of_le (by decide) U.large
  have hv : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Input.Occupied, Fintype.card_coe] using P.occupied
  have totals := Geometry.totals (fun v => (a v).1) (fun _ => U.fixedChild) hD hv he hh pass.2.1 pass.2.2
  exact support.concentrated (P := P) (C := Input.terminalExponent g σ) (U.admitted_fibers S x₀ rows (U.complete S loc (fun i => Prod.fst (a i))) pass.1 G p hd) hD cells core full totals pass.2.2

theorem approved_term (ok : U.passes S loc part E H (T / u) x₀ (U.advance data status c) a)
    (hk : k = Layout.Sharing.allocation g σ)
    (he : (∑ v, (E v : ℝ)) * T ≤ 2 * SphereScale.budget g * ((ν : ℝ) + 1) * W)
    (hh : (∑ v, (H v : ℝ)) * D * T ≤ 3 * (D : ℝ) ^ 5 * W) :
    Concentrated P (U.admitted S x₀ (U.advance data status c) (U.complete S loc (fun i => Prod.fst (a i))) ok.1 (U.graph A hdata hg c) p hd).term (Geometry.overhead g (Input.terminalExponent g σ)) n σ := by
  exact admitted_concentrated U p hd a (U.advance data status c) (U.graph A hdata hg c) ok (fun _ => rfl)
    (U.graph_cells A hg hk) (U.graph_fullDegree A hdata hg c hk) (U.graph_coreDegree A hdata hg c) he hh

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K N X Z J I : Type} [Field F] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ : ℕ} {W : ℝ} {P : Input F x y h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K N m d h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam m d h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I N P.Occupied P.grid.Seam Z X}
  {G : Record F (M * r) (M * t) P.Occupied P.grid.Seam K N}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option N → Bool → ℕ} {old : P.V ↪ B m}
  {data : U.rows.obj} {status : (Children.Header m d).obj}
  (H : U.Signal Q left right a π β R₀ G hm index size ext old data status)

open SphereScale (Scales depth)

include H in
theorem capacity (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b c)
    (ha : M * r = c * b) (hb : M * t = c) (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T)
    (hc : Input.terminalExponent g σ * D * T ≤ u * U.cap) (hz : depth σ D g j (c * b) < 2 ^ z) :
    ∃ (G₀ : (Key.share s Q).Geo P k) (B : U.Physical G₀ π old data status),
      B.rules.left = left ∧ B.rules.right = right ∧
      ∀ p : Layout.Profile s.scene.cell s.scene.level,
        Concentrated P (B.term p) (Input.terminalExponent g σ) n σ ∧
          ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap := by
  subst M k
  let steer := H.parents.steer U.degree
  let G₀ := {bound.geometry sc with steer := steer}
  have hr := (bound.raw sc hb).with_steer steer
  have hs := hr.budgets sc ha hb rfl le_rfl n
  obtain ⟨B, hl, hr⟩ := H.physical G₀ (fun _ => rfl) rfl rfl (fun i => (bound.shape_bound sc i).trans_lt hz)
  refine ⟨G₀, B, hl, hr, fun p => ?_⟩
  have hC : 1 ≤ Input.terminalExponent g σ := by
    have := (Layout.Fanout.exponent_bounds (c := Sharing.radius (Sharing.allocation g σ)) (ℓ := σ) le_rfl).1
    exact le_trans (by omega) this
  have he := G₀.concentrated U.dyadic U.large hs p j U.pos le_rfl hu
  exact ⟨B.concentrated p he, Sharing.Geo.capacity U.dyadic U.large U.pos p he hC hc⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K X Z J I : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ r₀ t₀ : ℕ} {W : ℝ} {P : Input F x y S.h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F r₀ t₀ Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam S.m d S.h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I (B S.k) P.Occupied P.grid.Seam Z X}
  {G : Record F r₀ t₀ P.Occupied P.grid.Seam K (B S.k)}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option (B S.k) → Bool → ℕ} {old : P.V ↪ B S.m}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  (H : U.Signal Q left right a π β R₀ G hm index size ext old data status)

open SphereScale (Scales depth)

variable {tape : S.format.obj} {pres : S.Presentation tape P.diagram}

def namedRelease (keeps : NamedKeeps Q left right hm pres a.coord) (hn : Nonempty P.V)
    (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b c)
    (hr : r₀ = M * r) (ht : t₀ = M * t) (ha : r₀ = c * b) (hb : t₀ = c)
    (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T)
    (hc : Input.terminalExponent g σ * D * T ≤ u * U.cap) (hz : depth σ D g j (c * b) < 2 ^ z) :
    U.NamedRelease pres data status (fun x y => ∑ i, s.value j (Q.init x y i)) σ := by
  apply Classical.choice
  subst r₀ t₀
  obtain ⟨G₀, B, hl, hr, cap⟩ := H.capacity bound sc ha hb hM hk hu hc hz
  have ke : Keeps Q B.rules.left B.rules.right pres a.coord := by rw [hl, hr]; exact keeps.keeps
  exact ⟨{
    I := Layout.Profile s.scene.cell s.scene.level
    finite := Input.FinalBounds.profileType _ _
    select := B.select
    coeff := Layout.Profile.sign
    term := B.term
    value := B.value
    bound := fun i => (cap i).1
    populated := fun i => B.populated i hn
    valid := B.score
    shows := fun i => B.shows i (cap i).2
    retains := fun i => B.retains i (B.frame i (cap i).2) rfl pres ke
    reciprocal := by
      intro v i hi
      simp only [H.graph] at hi ⊢
      exact H.parents.reciprocal v i hi
    nonzero := by
      intro i
      rw [← sign_stamp]
      apply Finset.prod_ne_zero_iff.mpr
      intro v _
      simp [Shapes.sign]
    named := by
      intro p e v
      obtain ⟨i, hpos, hleft, hright, hn, hi⟩ := keeps e
      have he : Sum.elim Q.left Q.right e = i := by
        cases e with
        | inl e => exact (left.mem i e).mp (by rw [hleft]; exact (P.diagram.mem_extLeft _ _).mpr rfl)
        | inr e => exact (right.mem i e).mp (by rw [hright]; exact (P.diagram.mem_extRight _ _).mpr rfl)
      have hv : v = pres.vertex (Packing.portEnd P.diagram e) := Payload.owner pres e
      rw [← hv] at hpos hn
      have heq := eq_of_heq (H.read (a.coord i.1))
      rw [Atlas.fill_at, hpos] at heq
      have hx : namedIndex (U.namesAt ((data v.1).2 v.2.1)) v.2.2 = i.2.val := by
        rw [namesAt, heq, Option.elim_some]
        exact named_index hm i _ hn hi
      refine (B.boundary_child p (cap p).2 e i he).trans ?_
      unfold childFor
      have hi' := i.2.isLt.trans_le (G₀.count i.1)
      exact congrArg (fun j => U.slot (.inl (.inl (true, j))))
        (Fin.ext (by simp only [Fin.val_castLE, hx, Nat.mod_eq_of_lt hi']))
  }⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K X Z J I : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ r₀ t₀ ν : ℕ} {W : ℝ} {P : Input F x y S.h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F r₀ t₀ Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam S.m d S.h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I (B S.k) P.Occupied P.grid.Seam Z X}
  {G : Record F r₀ t₀ P.Occupied P.grid.Seam K (B S.k)}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option (B S.k) → Bool → ℕ} {old : P.V ↪ B S.m}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  (H : U.Signal Q left right a π β R₀ G hm index size ext old data status)

open SphereScale (Scales depth)

variable {tape : S.format.obj} {pres : S.Presentation tape P.diagram}

def measuredRelease (keeps : NamedKeeps Q left right hm pres a.coord) (hn : Nonempty P.V)
    (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b c)
    (hr : r₀ = M * r) (ht : t₀ = M * t) (ha : r₀ = c * b) (hb : t₀ = c)
    (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T)
    (hc : Input.terminalExponent g σ * D * T ≤ u * U.cap) (hz : depth σ D g j (c * b) < 2 ^ z)
    (dir : pres.Directed) (credit : P.Occupied → Geometry.Credits g σ D ν)
    (hcount : ∀ v, D ^ 5 * Fintype.card {i : Fin (s.scene.cell v).stations.length //
        (item s.scene.cell ⟨v, i⟩).label.role = .collector} ≤ (credit v).time (Fin.last ν))
    (henergy : ∀ v, Geometry.clip ν (j * SphereScale.energy σ D (c * b)) (s.tally j Role.collected v) ≤
        (credit v).power (Fin.last ν)) :
    U.MeasuredRelease pres data status (fun x y => ∑ i, s.value j (Q.init x y i)) σ a.coord credit := by
  apply Classical.choice
  subst r₀ t₀ M k
  let steer := H.parents.steer U.degree
  let geo := {bound.geometry sc with steer := steer}
  have raw := (bound.raw sc hb).with_steer steer
  have budgets := raw.budgets sc ha hb rfl le_rfl n
  obtain ⟨B, hl, hr⟩ := H.physical geo (fun _ => rfl) rfl rfl (fun i => (bound.shape_bound sc i).trans_lt hz)
  have hC : 1 ≤ Input.terminalExponent g σ := by
    have := (Layout.Fanout.exponent_bounds (c := Sharing.radius (Sharing.allocation g σ)) (ℓ := σ) le_rfl).1
    exact le_trans (by omega) this
  have conc (p : Layout.Profile s.scene.cell s.scene.level) :=
    geo.concentrated U.dyadic U.large budgets p j U.pos le_rfl hu
  have hw (p : Layout.Profile s.scene.cell s.scene.level) :=
    Sharing.Geo.capacity U.dyadic U.large U.pos p (conc p) hC hc
  have auth (p : Layout.Profile s.scene.cell s.scene.level) := H.origin B p (hw p) keeps hl hr dir
  have hf (i : Place s.scene.cell) (hi : geo.frozen i) :
      (item s.scene.cell i).label.role = .collector ∧ ¬thinStation (item s.scene.cell i) := by
    change (item s.scene.cell i).label.role = .collector at hi
    exact ⟨hi, by simp [thinStation, hi]⟩
  exact ⟨{
    I := Layout.Profile s.scene.cell s.scene.level
    finite := Input.FinalBounds.profileType _ _
    select := B.select
    coeff := Layout.Profile.sign
    term := B.term
    value := B.value
    bound := fun i => B.concentrated i (conc i)
    populated := fun i => B.populated i hn
    valid := B.score
    shows := fun i => B.shows i (hw i)
    retains := fun i => (auth i).retains
    reciprocal := by
      intro v i hi
      simp only [H.graph] at hi ⊢
      exact H.parents.reciprocal v i hi
    nonzero := by
      intro i
      rw [← sign_stamp]
      apply Finset.prod_ne_zero_iff.mpr
      intro v _
      simp [Shapes.sign]
    named := fun i => (auth i).named
    checked := by
      intro p
      refine ⟨⟨(auth p).registered, B.linked p (hw p)⟩, ?_, (auth p).address,
        B.away p (auth p).registered, ?_⟩
      · intro v
        exact U.pattern_canonical S _ _ v ((auth p).matching v)
      · intro v
        apply (B.displayed p (tape := tape)).quota (hw p) raw sc ha hb rfl rfl hu hf v (credit v)
        · convert hcount v using 1
          unfold Sharing.Geo.collectorCount
          congr!
        · exact henergy v
  }⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Coloring Packing Finset
open scoped Classical

variable {F : Type} {a b : Wire} {h D T R g : ℕ} {W : ℝ} (P : Input F a b h D T R g W)

abbrev region (v : P.diagram.V) :=
  {w : P.diagram.V // (P.place w).2 = (P.place v).2 ∧
    (P.place w).1 ∈ insert (P.place v).1 (P.adj (P.place v).1)}

theorem region_bound (v : P.diagram.V) : Fintype.card (P.region v) ≤ (g + 1) * (100 * D) := by
  let N := insert (P.place v).1 (P.adj (P.place v).1)
  have hn : N.card ≤ g + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (P.degree _) _)
  let fiber (j : N) := {w // P.place w = (j.val, (P.place v).2)}
  let f (w : P.region v) : Σ j, fiber j :=
    ⟨⟨(P.place w.val).1, w.property.2⟩, w.val, Prod.ext rfl w.property.1⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x => x.2.val) he)
  calc
    _ ≤ Fintype.card (Σ j, fiber j) := Fintype.card_le_of_injective f hf
    _ = ∑ j, Fintype.card (fiber j) := Fintype.card_sigma
    _ ≤ ∑ _ : N, 100 * D := sum_le_sum fun _ _ => P.count _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (100 * D) hn

def inputBits (g D : ℕ) := Nat.clog 2 (2 * ((g + 1) * (100 * D) + 1))

theorem bundleCount (v : P.diagram.V) :
    Nonempty (Bool × Option (P.region v) ↪ B (inputBits g D)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (P.region_bound v) 1)).trans
    (Nat.le_pow_clog (by decide) _)

theorem width_cap (v : P.diagram.V) : P.diagram.arity v < 2 ^ (Nat.clog 2 (100 * D * T + 1)) := by
  have hv : (P.diagram.arity v : ℝ) ≤ (100 : ℝ) * D * T := by
    refine le_trans ?_ (P.mass (P.place v))
    unfold push
    simpa only [ite_true] using single_le_sum
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  have hh : P.diagram.arity v ≤ 100 * D * T := by exact_mod_cast hv
  exact (Nat.lt_succ_of_le hh).trans_le (Nat.le_pow_clog (by decide) _)

theorem channel_cap {ℓ : ℕ} (hD : 2 * SphereScale.budget g ≤ D) :
    2 ^ (Nat.clog 2 (g + 1) + 1) ≤ D ^ (Sphere.Layout.Sharing.allocation g ℓ) + 1 := by
  have hb : 4 * (g + 1) ≤ D := by
    have h := Nat.le_mul_of_pos_right (10000000 * (1 + 4 * g)) (by omega : 0 < Routing.Private.energyConstant + 1)
    unfold SphereScale.budget at hD
    omega
  calc
    _ ≤ 4 * (g + 1) := by
      rw [pow_succ]
      have := Transcript.pow_clog_le_twice (by omega : 0 < g + 1)
      omega
    _ ≤ D := hb
    _ ≤ _ := (Nat.le_self_pow (by unfold Sphere.Layout.Sharing.allocation; omega) _).trans
      (Nat.le_add_right _ _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W) [IsEmpty P.V]

theorem noStations : IsEmpty P.diagram.V := ⟨fun v => isEmptyElim (P.place v).1⟩
theorem noWires : IsEmpty P.diagram.E := ⟨fun e => isEmptyElim (P.place (P.diagram.source e)).1⟩

include P in
theorem noExterior : IsEmpty (slots x ⊕ slots y) :=
  ⟨fun i => isEmptyElim (P.place (portEnd P.diagram i)).1⟩

abbrev emptyTerm (u : ℕ) : LocalTerm F x y h u where
  V := P.V
  diagram := P.diagram
  freeze := ⟨fun _ => True, fun _ => trivial, fun e => isEmptyElim (P.place (P.diagram.source e)).1⟩
  frame := {
    place := P.place, frozen := fun _ => True, keep := fun _ => Iff.rfl
    N := P.adj, C := P.adj, ns := P.sym, cs := P.sym, sub := fun _ => Finset.Subset.refl _
    group := fun e => (P.edge e).1.symm
    edge := fun e => isEmptyElim (P.place (P.diagram.source e.val)).1
    full := fun e => isEmptyElim (P.place (P.diagram.source e)).1 }
  one v := isEmptyElim (P.place v).1
  width v := isEmptyElim (P.place v).1
  charge _ := 0
  cover v := isEmptyElim (P.place v).1
  floor v := isEmptyElim (P.place v).1

theorem emptyConcentrated (u C d ℓ : ℕ) : Concentrated P (P.emptyTerm u) C d ℓ := by
  have hW := (show 0 ≤ (univ.image P.place).card * (D : ℝ) * T by positivity).trans P.occupied
  let _ : IsEmpty (P.emptyTerm u).freeze.Fixed := ⟨fun t => isEmptyElim (P.place t.val).1⟩
  let _ : IsEmpty (P.emptyTerm u).freeze.Core := ⟨fun t => isEmptyElim (P.place t.val).1⟩
  refine ⟨?_, fun v => isEmptyElim v, fun v => isEmptyElim v, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card P.V ≤ _; simp
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]; positivity
  · exact fun v => isEmptyElim v
  · simp only [univ_eq_empty, sum_empty]; positivity
  · exact fun v => isEmptyElim v
  · simp only [univ_eq_empty, sum_empty]; positivity

theorem emptyExpansion [Field F] (u C d ℓ A : ℕ) : LocalExpansion P u C d ℓ A :=
  ⟨Unit, inferInstance, fun _ => P.emptyTerm u, fun _ => 1, by simpa using Nat.one_le_pow _ 2 (by decide),
    fun _ _ => by simp, fun _ => P.emptyConcentrated ..⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
open Packing

variable {F : Type} {x y : Wire} {h D T g u : ℕ} {W : ℝ}
    (Q : Raw F x y h D T g W) (B : LocalTerm F x y h u) (parent : B.V → Q.V)

structure Holders : Prop where
  location : ∀ i, let v := B.frame.place (portEnd B.diagram i)
    (parent v.1, v.2) = Q.place (portEnd Q.diagram i)
  fibers : ∀ i j, portEnd B.diagram i = portEnd B.diagram j ↔ portEnd Q.diagram i = portEnd Q.diagram j

end OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Coloring Assembly Sphere Surface Surface.Local Routing.Private
open Sphere.Layout (Place item)

variable {F K J : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)
  {S : Scheme F} {r : S.format.obj} {portal : S.Presentation r P.diagram}
  {loc : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
  (placed : P.Placed portal loc tone mobile)
  {β : P.Occupied ⊕ ℕ → J} {G : Record F (d * b) d P.Occupied P.grid.Seam J (B S.k)}
  (hm : Matches (P.reference p (finiteName S.k ∘ P.stationRank)).world β z G)
include placed

theorem namedKeeps (e : slots x ⊕ slots y) :
    let v := Packing.portEnd P.diagram e
    ∃ i : Place z.scene.cell, loc i.1 = ((portal.vertex v).1, (portal.vertex v).2.1) ∧
      (P.inputPorts p s hz).ports i = P.diagram.extLeft v ∧
      (P.outputPorts p s hz).ports i = P.diagram.extRight v ∧
      (hm.row i).name = some (portal.vertex v).2.2 ∧
      ∀ j, j.1 = i.1 → (hm.row j).name = (hm.row i).name → j = i := by
  intro v
  let i := P.draw p s hz e
  have pos (j : Place z.scene.cell) (w : P.diagram.V)
      (hn : (item z.scene.cell j).label.name = some w) :
      loc j.1 = ((portal.vertex w).1, (portal.vertex w).2.1) := by
    rw [← (P.reached_name p s hz (List.get_mem _ j.2) hn).2, placed.location]
  have row (j : Place z.scene.cell) :
      (hm.row j).name = (item z.scene.cell j).label.name.map (fun w => (portal.vertex w).2.2) := by
    have name : finiteName S.k ∘ P.stationRank = fun w => (portal.vertex w).2.2 := by
      funext w
      rw [Function.comp_apply, placed.name]
      exact Fin.ext (Nat.mod_eq_of_lt (portal.vertex w).2.2.isLt)
    rw [← name]
    exact (hm.represents j).name.symm
  have hn : (item z.scene.cell i).label.name = some v := P.draw_name p s hz e
  have hi : (hm.row i).name = some (portal.vertex v).2.2 := by rw [row, hn]; rfl
  refine ⟨i, pos i v hn, ?_, ?_, hi, ?_⟩
  · exact congrArg (fun a => a.elim [] P.diagram.extLeft) hn
  · exact congrArg (fun a => a.elim [] P.diagram.extRight) hn
  · intro j eq he
    rw [row j, hi] at he
    obtain ⟨w, hw, hs⟩ := Option.map_eq_some_iff.mp he
    have hl := (pos j w hw).symm.trans ((congrArg loc eq).trans (pos i v hn))
    obtain ⟨ha, hb⟩ := Prod.mk.inj hl
    have hv : w = v := portal.vertex.injective (Prod.ext ha (Prod.ext hb hs))
    exact (P.draw_eq p s hz e j (hw.trans (congrArg some hv))).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Sphere Finset
open scoped Classical

abbrev stationBits (D : ℕ) := Nat.clog 2 (100 * D + 1)
abbrev channelBits (g : ℕ) := Nat.clog 2 (g + 1)

variable {F : Type} {x y : Wire} {h D T R g m : ℕ} {W : ℝ}
  (P : Input F x y h D T R g W)

structure Seating (m : ℕ) where
  host : P.V ↪ B m
  vtx : P.diagram.V ↪ B m × B h × B (stationBits D)
  place : ∀ i, ((vtx i).1, (vtx i).2.1) = (host (P.place i).1, cellIndex h (P.place i).2)
  tape : (Print.Children.Tape m (channelBits g)).obj
  shows : Print.Children.Shows P.adj host tape
  moving : ∀ v j, tape.1 (host v) j ≠ host v → (tape.2 (host v)).2 j = true
  index : P.V → P.V → B (channelBits g)
  nav_link : ∀ v w, w ∈ insert v (P.adj v) → tape.1 (host v) (index v w) = host w

theorem seating (hm : Fintype.card P.V ≤ 2 ^ m) : Nonempty (P.Seating m) := by
  obtain ⟨host⟩ : Nonempty (P.V ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let adj v := insert v (P.adj v)
  have sym v w (hw : w ∈ adj v) : v ∈ adj w := by
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (P.sym _ _ hw)
  let link (v : P.V) : ↥(adj v) ↪ B (channelBits g) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact ((card_insert_le ..).trans (Nat.add_le_add_right (P.degree v) 1)).trans
        (Nat.le_pow_clog (by decide) _)))
  let A := Directory.numbered adj sym host link
  let tape : (Print.Children.Tape m (channelBits g)).obj :=
    (A.nav, fun i => (decide (i ∈ Set.range A.host), A.flags i))
  have shows : Print.Children.Shows P.adj A.host tape := by
    refine ⟨fun i => decide_eq_true_iff, A.closed, A.reciprocal, ?_⟩
    intro v w hw
    have he := A.marks v w
    simpa only [adj, mem_insert, hw.symm, false_or, tape] using he
  let seat (j : P.V × Packing.Cell h) : {i // P.place i = j} ↪ B (stationBits D) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact ((P.count j).trans (Nat.le_add_right _ _)).trans (Nat.le_pow_clog (by decide) _)))
  let number i := seat (P.place i) ⟨i, rfl⟩
  have num_eq i j (h : P.place i = j) : number i = seat j ⟨i, h⟩ := by subst j; rfl
  let f i := (A.host (P.place i).1, cellIndex h (P.place i).2, number i)
  have inj : Function.Injective f := by
    intro i j he
    simp only [f, Prod.mk.injEq] at he
    have ht := Prod.ext (A.host.injective he.1) ((cellIndex h).injective he.2.1)
    have eq := he.2.2
    rw [num_eq i _ ht, num_eq j _ rfl] at eq
    exact congrArg Subtype.val ((seat _).injective eq)
  exact ⟨⟨A.host, ⟨f, inj⟩, fun _ => rfl, tape, shows,
    fun v => Directory.numbered_moving adj sym host link (A.host v), A.index, A.nav_link⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Packing Sphere
open scoped Classical

abbrev widthBits (D T : ℕ) := Nat.clog 2 (100 * D * T + 1)

variable {F : Type} [Field F] {a e : ℕ}

abbrev bundleScheme (read : BundleReader F a e) (m h g D T : ℕ) :=
  BundleOrder.scheme read m h (channelBits g) (stationBits D) (widthBits D T)

abbrev mobility (a e g D T : ℕ) := BundleOrder.mobile a e (channelBits g) (stationBits D) (widthBits D T)

namespace Seating
variable {x y : Wire} {h D T R g m : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {read : BundleReader F a e} (v : P.Seating m) (o : BundleOrder P.diagram read)

omit [Field F] in
private theorem linked (i : ((P.diagram)).E) (b : Bool) :
    let x := P.place (Restore.endpoint (P.diagram) i b)
    let y := P.place (Restore.endpoint (P.diagram) i (!b))
    x.2 = y.2 ∧ y.1 ∈ insert x.1 (P.adj x.1) := by
  obtain ⟨hb, he⟩ := P.edge i
  cases b
  · exact ⟨hb.symm, Finset.mem_insert.mpr he⟩
  · exact ⟨hb, Finset.mem_insert.mpr (he.imp Eq.symm (P.sym _ _))⟩

def schedule : o.Schedule m h (channelBits g) (stationBits D) (widthBits D T) where
  vertex := v.vtx
  flag i := decide (P.mobile i)
  nav := v.tape.1
  index i j := v.index (P.place i).1 (P.place j).1
  link i j he := by
    obtain ⟨t, b, rfl, rfl⟩ := o.peer_source he
    rw [o.station, o.station, Restore.station_tip, Restore.station_tip]
    let x := Restore.endpoint (P.diagram) t b
    let y := Restore.endpoint (P.diagram) t (!b)
    obtain ⟨hx, hx'⟩ := Prod.mk.inj (v.place x)
    obtain ⟨hy, hy'⟩ := Prod.mk.inj (v.place y)
    obtain ⟨hb, hn⟩ := linked (P := P) t b
    apply Prod.ext
    · exact (congrArg (fun i => v.tape.1 i (v.index (P.place x).1 (P.place y).1)) hx).trans
        ((v.nav_link _ _ hn).trans hy.symm)
    · exact Prod.ext (hx'.trans ((congrArg (cellIndex h) hb).trans hy'.symm)) rfl
  capacity := P.width_cap

def chart : P.HostChart ((bundleScheme read m h g D T)) ((v.schedule o)).tape where
  host := v.host
  block := (cellIndex h).toEmbedding
  adjacent i j he _ := ⟨v.index i j, v.nav_link i j (Finset.mem_insert_of_mem he)⟩
  reciprocal := v.shows.reciprocal

abbrev ordered := (v.chart o).normalized ((v.schedule o)).presentation ((v.schedule o)).directed (2 * D ^ 5 + 2)
abbrev next := (v.chart o).next ((v.schedule o)).presentation ((v.schedule o)).directed (2 * D ^ 5 + 2)
abbrev pres : ((bundleScheme read m h g D T)).Presentation ((v.schedule o)).tape (v.ordered o).diagram :=
  ((v.schedule o)).presentation.toOrdered ((v.schedule o)).directed

theorem eval : (v.ordered o).diagram.eval = P.diagram.eval :=
  P.normalize_eval _ _ _

theorem directed : (v.pres o).Directed := by
  intro i
  change ((bundleScheme read m h g D T)).direction ((v.schedule o)).tape ((((v.schedule o)).presentation.toOrdered ((v.schedule o)).directed).toSeating.ends i).1 = _
  rw [Scheme.Presentation.ordered_ends]
  exact ((v.schedule o)).directed i

def mobile (z : ((bundleScheme read m h g D T)).Vtx) := mobility a e g D T ((((v.schedule o)).tape z.1).2 z.2.1) z.2.2

theorem placed : (v.ordered o).Placed (v.pres o) (v.next o).coord
    (fun i => ((v.next o).tone (2 * D ^ 5 + 2) i).val) (v.mobile o) :=
  (v.chart o).normalized_placed _ _ _ _ v.place (fun i => (((v.schedule o)).mobility i).symm)

theorem ranks : (v.ordered o).LocalRanks :=
  (v.chart o).normalized_ranks _ _ _ (by omega) (v.mobile o) v.place (fun i => (((v.schedule o)).mobility i).symm)

theorem location (x : (v.ordered o).Occupied) :
    (v.next o).coord x = ((v.next o).host x.val.1, cellIndex h x.val.2) := rfl

theorem parents :
    Print.Children.Shows (v.ordered o).adj (v.next o).host ((v.next o).graph, v.tape.2) := v.shows

end Seating
end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.Seating
open Assembly Coloring Sphere
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h D T R₀ g a e m : ℕ} {W : ℝ}
  {P : Input F x y h D T R₀ g W} {read : BundleReader F a e}
  (v : P.Seating m) (o : BundleOrder P.diagram read) (R : ℕ)
  (hr₀ : 0 < R) (hD : 400 * (g + 1) ≤ D) (hr : R * D ^ 2 ≤ 2 * T)

private def baseChart : ((P.packetize R hr₀ hD hr)).HostChart ((Scheme.padded (bundleScheme read m h g D T) R)) ((v.schedule o)).tape :=
  ⟨v.host, (cellIndex h).toEmbedding, (v.chart o).adjacent, (v.chart o).reciprocal⟩

private abbrev paddedPres : ((Scheme.padded (bundleScheme read m h g D T) R)).Presentation ((v.schedule o)).tape ((P.packetize R hr₀ hD hr)).diagram :=
  ((v.schedule o)).presentation.pad ((v.schedule o)).directed ((v.schedule o)).resolved R P.loopless

private theorem padDirected : (v.paddedPres o R hr₀ hD hr).Directed :=
  ((v.schedule o)).presentation.pad_directed ((v.schedule o)).directed ((v.schedule o)).resolved R P.loopless

abbrev packetOrdered := ((v.baseChart o R hr₀ hD hr)).normalized (v.paddedPres o R hr₀ hD hr) (v.padDirected o R hr₀ hD hr) (2 * D ^ 5 + 2)
abbrev packetChart := ((v.baseChart o R hr₀ hD hr)).next (v.paddedPres o R hr₀ hD hr) (v.padDirected o R hr₀ hD hr) (2 * D ^ 5 + 2)

abbrev packetPres : ((Scheme.padded (bundleScheme read m h g D T) R)).Presentation ((v.schedule o)).tape ((v.packetOrdered o R hr₀ hD hr)).diagram := ((v.paddedPres o R hr₀ hD hr)).toOrdered (v.padDirected o R hr₀ hD hr)

theorem packetEval : ((v.packetOrdered o R hr₀ hD hr)).diagram.eval = P.diagram.eval :=
  (((P.packetize R hr₀ hD hr)).normalize_eval _ _ _).trans (P.packetize_eval R hr₀ hD hr)

theorem packetDirected : (v.packetPres o R hr₀ hD hr).Directed := by
  intro i
  change ((Scheme.padded (bundleScheme read m h g D T) R)).direction ((v.schedule o)).tape ((((v.paddedPres o R hr₀ hD hr)).toOrdered (v.padDirected o R hr₀ hD hr)).toSeating.ends i).1 = _
  rw [Scheme.Presentation.ordered_ends]
  exact (v.padDirected o R hr₀ hD hr) i

theorem packetPlaced : ((v.packetOrdered o R hr₀ hD hr)).Placed (v.packetPres o R hr₀ hD hr) ((v.packetChart o R hr₀ hD hr)).coord
    (fun i => (((v.packetChart o R hr₀ hD hr)).tone (2 * D ^ 5 + 2) i).val) (v.mobile o) :=
  ((v.baseChart o R hr₀ hD hr)).normalized_placed (v.paddedPres o R hr₀ hD hr) (v.padDirected o R hr₀ hD hr) (2 * D ^ 5 + 2) (v.mobile o) v.place (fun i => (((v.schedule o)).mobility i).symm)

theorem packetRanks : ((v.packetOrdered o R hr₀ hD hr)).LocalRanks :=
  ((v.baseChart o R hr₀ hD hr)).normalized_ranks (v.paddedPres o R hr₀ hD hr) (v.padDirected o R hr₀ hD hr) (2 * D ^ 5 + 2) (by omega) (v.mobile o) v.place (fun i => (((v.schedule o)).mobility i).symm)

theorem packetLocation (i : ((v.packetOrdered o R hr₀ hD hr)).Occupied) :
    ((v.packetChart o R hr₀ hD hr)).coord i = (((v.packetChart o R hr₀ hD hr)).host i.val.1, cellIndex h i.val.2) := rfl

theorem packetParents :
    Print.Children.Shows ((v.packetOrdered o R hr₀ hD hr)).adj ((v.packetChart o R hr₀ hD hr)).host (((v.packetChart o R hr₀ hD hr)).graph, v.tape.2) := v.shows

theorem packetMoving : ∀ w j, ((v.packetChart o R hr₀ hD hr)).graph (((v.packetChart o R hr₀ hD hr)).host w) j ≠ ((v.packetChart o R hr₀ hD hr)).host w →
    (v.tape.2 (((v.packetChart o R hr₀ hD hr)).host w)).2 j = true := v.moving

theorem packetBounds {u c d ℓ : ℕ} {Z : LocalTerm F x y h u}
    (hz : Concentrated ((v.packetOrdered o R hr₀ hD hr)) Z c d (ℓ + 1)) : Concentrated P Z (202 * c) d ℓ :=
  Concentrated.of_packetize P hr₀ hD hr
    ⟨hz.cells, hz.coreDegree, hz.fullDegree, hz.frozenCount, hz.frozenMax, hz.frozenSquare, hz.coreMax, hz.coreSum⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.Seating
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly

theorem widthBits_le (D T : ℕ) : widthBits D T ≤ stationBits D + Nat.clog 2 (T + 1) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact (show 100 * D * T + 1 ≤ (100 * D + 1) * (T + 1) by ring_nf; omega).trans
    (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

def rowFactor (g D : ℕ) :=
  let e := inputBits g D
  2 ^ stationBits D * (3 + 2 ^ e * (2 * stationBits D + 3 + channelBits g + e))

private theorem linear (d k t e a : ℕ) :
    (2 + a + 2 ^ e * (k + t + 2 + d + k + e)) ≤ (3 + 2 ^ e * (2 * k + 3 + d + e)) * (1 + a + t) := by
  let n := 1 + a + t
  have h₁ : 2 + a ≤ 3 * n := by unfold n; omega
  have h₂ : k + t + 2 + d + k + e ≤ (2 * k + 3 + d + e) * n := by
    unfold n
    ring_nf
    omega
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left (2 ^ e) h₂)).trans_eq (by unfold n; ring)

theorem bundleBits {F : Type} [Field F] {a e : ℕ} (read : BundleReader F a e)
    (m h g D T : ℕ) (he : e ≤ inputBits g D) :
    (bundleScheme read m h g D T).ℓ ≤ rowFactor g D * (1 + a + Nat.clog 2 (T + 1)) := by
  let k := stationBits D
  let d := channelBits g
  let z := inputBits g D
  let t := Nat.clog 2 (T + 1)
  change (BundleOrder.row a e d k (widthBits D T)).width ≤ _
  rw [BundleOrder.row_width]
  have hq := widthBits_le D T
  calc
    _ ≤ 2 ^ k * (2 + a + 2 ^ z * (k + t + 2 + d + k + z)) := by gcongr
    _ ≤ 2 ^ k * ((3 + 2 ^ z * (2 * k + 3 + d + z)) * (1 + a + t)) := Nat.mul_le_mul_left _ (linear ..)
    _ = _ := (mul_assoc ..).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open SphereScale

abbrev rounded (D : ℕ) := 2 ^ Nat.clog 2 D
abbrev unitSize (g ℓ D T : ℕ) := (2 * T) / (rounded D) ^ terminalExponent g (ℓ + 1)

def threshold (g : ℕ) := 2 * budget g + 400 * (g + 1)

variable {D T g : ℕ}

theorem threshold_large (hD : threshold g ≤ D) : 2 ≤ D := by
  unfold threshold at hD
  omega

theorem threshold_packet (hD : threshold g ≤ D) : 400 * (g + 1) ≤ rounded D :=
  (Nat.le_add_left ..).trans (hD.trans (Nat.le_pow_clog (by decide) D))

theorem threshold_scales (hD : threshold g ≤ D) : 2 * budget g ≤ rounded D :=
  (Nat.le_add_right ..).trans (hD.trans (Nat.le_pow_clog (by decide) D))

theorem inputBits_round (g D : ℕ) : inputBits g D ≤ inputBits g (rounded D) := by
  unfold inputBits
  gcongr
  exact Nat.le_pow_clog (by decide) _

theorem doubled_log (T a B : ℕ) :
    B * (1 + a + Nat.clog 2 (2 * T + 1)) ≤ (2 * B) * (1 + a + Nat.clog 2 (T + 1)) := by
  have he : Nat.clog 2 (2 * T + 1) ≤ Nat.clog 2 (T + 1) + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
    omega
  rw [mul_comm 2 B, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem packet_unit {ℓ : ℕ} (hD : 2 ≤ D) (hT : (rounded D) ^ terminalExponent g (ℓ + 1) ≤ 2 * T) :
    0 < unitSize g ℓ D T ∧ T ≤ unitSize g ℓ D T * D ^ (2 * terminalExponent g (ℓ + 1)) := by
  let C := terminalExponent g (ℓ + 1)
  let a := (rounded D) ^ C
  let u := unitSize g ℓ D T
  obtain ⟨hu, _, ht⟩ := floor_units (B := a) (pow_pos (by unfold rounded; positivity) _) hT
  have hd : rounded D ≤ D ^ 2 := (Transcript.pow_clog_le_twice (by omega : 0 < D)).trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hD)
  have ha : a ≤ D ^ (2 * C) := by rw [pow_mul]; exact Nat.pow_le_pow_left hd C
  have hb : 2 * T ≤ 2 * (u * a) := ht.trans_eq (mul_assoc ..)
  exact ⟨hu, (show T ≤ u * a by omega).trans (Nat.mul_le_mul_left _ ha)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {g ℓ D T b d p l j : ℕ} {W : ℝ} {S : Scheme F}
    (P : Input F x y S.h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

theorem printSignal (pres : S.Presentation z P.diagram) {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (h : P.Placed pres A.coord tone mobile) (hd : pres.Directed)
    {menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j} (c : ((P.localWorld A sc hK s)).Code ((design S g ℓ D b d p l)).waves menu)
    {M r t k n u j' e : ℕ}
    (U : Print.Printer F (panelKeys (design S g ℓ D b d p l)) (B S.k) S.m S.d S.h j M r t ((design S g ℓ D b d p l)).R D k n u j' e)
    (ha : d * b = M * r) (hb : d = M * t) (hm : U.menu = printMenu S menu ha hb)
    (status : (Print.Children.Header S.m S.d).obj)
    (loc : ∀ v, A.coord v = (A.host v.val.1, cellIndex S.h v.val.2))
    (parents : Print.Children.Shows P.adj A.host (A.graph, status)) :
    let f := c.frame
    let Q := P.finalSource A sc hK s f
    let left := P.inputPorts (P.kit sc hK) s f.reach
    let right := P.outputPorts (P.kit sc hK) s f.reach
    U.Signal Q left right ((P.localWorld A sc hK s)).atlas ((P.localWorld A sc hK s)).π f.address ((P.localWorld A sc hK s)).ref f.record f.match'
      (P.panelIndex sc hK) ((P.localWorld A sc hK s)).size (P.panelExt A) A.host c.tape status ∧
      Print.Keeps Q left right pres A.coord := by
  intro f Q left right
  refine ⟨?_, P.keeps (P.kit sc hK) s f.reach h⟩
  refine ⟨Nat.le_add_left _ _, rfl, rfl, ⟨_, f.layout⟩, ?_, loc, parents, c.host, ?_, ?_, fun _ _ _ _ => rfl, ?_, fun _ => rfl⟩
  · have he := f.clean.distinct
    change Distinct (((P.localWorld A sc hK s)).atlas.near (horizon _ ((design S g ℓ D b d p l)).waves ((design S g ℓ D b d p l)).waves)) _ _ at he
    simp only [horizon, Nat.sub_self, mul_zero, zero_add] at he
    exact he
  · intro i
    rw [hm]
    apply HEq.trans (cast_heq _ _)
    apply heq_of_eq
    refine (P.panel_read A sc hK s c i).trans ?_
    refine congrArg (fun z => ((P.localWorld A sc hK s)).atlas.fill z i) (funext fun v => ?_)
    simp only [panelFace, Print.Printer.faces, Frame.info, f]
    congr 4
    exact Subsingleton.elim _ _
  · intro i w
    erw [← (f.match'.represents i).name]
    exact P.portsWidth (P.kit sc hK) s f.reach h hd i w
  · intro i a b w
    let j := (Layout.item f.stage.scene.cell i).label.name
    change P.exposed (P.kit sc hK) j ((a, b), w) =
      ((j.elim [] P.diagram.extLeft).map (bits x a), (j.elim [] P.diagram.extRight).map (bits y b))
    cases j <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Trial
open Sphere.Print

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {a H T R : ℕ} {θ L : ℝ} {b : D.Binning a H T R θ}
    {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
    (t : b.Trial p L) (q : ℕ)

theorem parents : Children.Shows (t.normal q).adj (t.atlas q).host ((t.atlas q).graph, b.status r) :=
  ⟨t.live_status q, t.closed q, (t.atlas q).reciprocal, t.edge_status q⟩

theorem directed_order : t.order.Directed := by
  unfold Scheme.Presentation.Directed
  rw [t.post.ordered_ends]
  exact t.directed

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Trial
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {g ℓ D T b d p l j : ℕ} {W : ℝ} {S : Scheme F}
    (P : Input F x y S.h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

def localNamedRelease (pres : S.Presentation z P.diagram) {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (h : P.Placed pres A.coord tone mobile) (hd : pres.Directed)
    {menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j} (c : ((P.localWorld A sc hK s)).Code ((design S g ℓ D b d p l)).waves menu)
    {M r t k n u e : ℕ}
    (U : Print.Printer F (panelKeys (design S g ℓ D b d p l)) (B S.k) S.m S.d S.h j M r t ((design S g ℓ D b d p l)).R D k n u (p ^ l) e)
    (ha : d * b = M * r) (hb : d = M * t) (hm : U.menu = printMenu S menu ha hb)
    (status : (Print.Children.Header S.m S.d).obj)
    (loc : ∀ v, A.coord v = (A.host v.val.1, cellIndex S.h v.val.2))
    (parents : Print.Children.Shows P.adj A.host (A.graph, status)) (hn : Nonempty P.V)
    (hM : M = chunks ℓ D) (hk : k = Sphere.Layout.Sharing.allocation g ℓ)
    (hu : u * D ^ (terminalExponent g ℓ) ≤ T)
    (hc : terminalExponent g ℓ * D * T ≤ u * U.cap) (hz : depth ℓ D g (p ^ l) (d * b) < 2 ^ e) :
    U.NamedRelease pres c.tape status (((P.localWorld A sc hK s)).eval c.frame) ℓ := by
  have sig := P.printSignal A sc hK s pres h hd c U ha hb hm status loc parents
  have bd := P.panelBounds A sc hK s c.frame
  have keep := P.namedKeeps (P.kit sc hK) s c.frame.reach h c.frame.match'
  exact sig.1.namedRelease keep hn bd sc ha hb rfl rfl hM hk hu hc hz

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

abbrev motionWidth (p l k : ℕ) :=
  let cfg := Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l
  cfg.widthAt (Input.panelQuery B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l k).width k cfg.waves

abbrev Printer (p l k r t z f : ℕ) :=
  let cfg := Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l
  Print.Printer F (Input.panelKeys cfg) (Coloring.B B.target.k) B.target.m B.target.d B.target.h
    (P.motionWidth B p l k) (chunks 10 s.D) r t cfg.R s.D
    (Sphere.Layout.Sharing.allocation (((4 * 5) ^ 300 : ℕ)) 10) s.d (s.b * z) (p ^ l) f

variable [Fintype F] {p l k r t z f : ℕ} [ExpChar F p]
    (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room 10 s.D (((4 * 5) ^ 300 : ℕ)) *(2 * depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f)

abbrev Releases := ∀ i : (P.moved B trials sc hK hF k).state,
  U.Release (P := (trials i.1.1).normal (panelRadius s.D)) (trials i.1.1).order
    i.2.tape (B.status (P.data i.1.1)) ((P.moved B trials sc hK hF k).eval i) 10

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local

private theorem retype_none {α β : Type} (h : α = β) :
    cast (congrArg Option h) (none : Option α) = none := by cases h; rfl

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {h g ℓ D T b d p l j : ℕ} {W : ℝ} {S : Scheme F}
    (P : Input F x y h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

theorem printMenu_away {menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j} (c : ((P.localWorld A sc hK s)).Code ((design S g ℓ D b d p l)).waves menu)
    {M r t : ℕ} (ha : d * b = M * r) (hb : d = M * t) (v : B S.m × B S.h) (hv : v ∉ Set.range A.coord) :
    printMenu S menu ha hb ((c.tape v.1).2 v.2) = none := by
  unfold printMenu
  rw [P.panel_read A sc hK s c v, ((P.localWorld A sc hK s)).atlas.fill_away _ hv]
  exact retype_none (congrArg₂ (fun x y => Print.Face F x y ((design S g ℓ D b d p l)).R (panelKeys (design S g ℓ D b d p l)) (B S.k)) ha hb)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.NamedRelease
open Coloring Assembly Rounds

variable {F K J : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g σ : ℕ} {W : ℝ} {P : Input F x y S.h D T R g W}
  {tape : S.format.obj} {U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z}
  {pres : S.Presentation tape P.diagram} {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  {f : Val x → Val y → F} (o : U.NamedRelease pres data status f σ)
  (loc : J ↪ B S.m × B S.h)
  (vacant : ∀ v ∉ Set.range loc, U.menu ((data v.1).2 v.2) = none)

include vacant

theorem supported (i : o.I) : Sparse.Supported loc U.pad (o.select.write i) := by
  apply U.supported data _ loc vacant
  rw [o.valid, (o.select.valid _ i).mpr rfl, Option.elim_some]
  exact o.nonzero i

def localIndex := Sparse.compress loc U.pad o.select (o.supported loc vacant)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.NamedRelease
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale Transcript Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {g ℓ D T b d p l : ℕ}

section
variable (S : Scheme F)

def localMenu (hK : Ready K ℓ D g (p ^ l) b d) (mobility : B S.ℓ → B S.k → Bool) (k : ℕ) :
    ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) ((panelQuery S g ℓ D b d p l) k).width := fun j =>
  let v := (Design.number ((panelQuery S g ℓ D b d p l) k)).symm j
  if live S v.1.1 then
    if h : v.1.2.2.2.val < Fintype.card (Shape (probes ℓ D) b d) then
      viewStart S hK v.1.1 v.1.2.1 v.1.2.2.1 (fun i => (v.2 i).1) (fun i => (v.2 i).2.1)
        (mobility v.1.1) ((Fintype.equivFin _).symm ⟨_, h⟩)
    else (v.1.1, none)
  else (v.1.1, none)

end

variable {x y : Wire} {h k : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d) {t : S.Presentation z P.diagram}
  {mobility : B S.ℓ → B S.k → Bool}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) (fun v => mobility ((z v.1).2 v.2.1) v.2.2))

include H

theorem localWeight (hk : initialChoices ℓ D b d ≤ 2 ^ k) (c : (Boot.selectors S.m S.h k).obj) :
    Fmt.weight (panelGuard S sc k) (panelAround S sc z c) =
      ((P.panelSelector A hk).read c).elim 0 (fun _ => 1) := by
  let w (v : B S.m × B S.h) := panelGuard S sc k (((panelAround S sc z c) v.1).2 v.2)
  have fits : Fintype.card (Shape (probes ℓ D) b d) ≤ 2 ^ k := by rw [card_shape]; exact hk
  have hw := Selector.scattered_weight A.coord (fun _ => (Shape (probes ℓ D) b d)) (fun _ => fits)
    (Function.uncurry c) (fun _ _ => (1 : F)) w (by
      intro j
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hj, ite_true, Function.uncurry]
      split_ifs <;> rfl)
    (by
      intro v hv
      have hv' := mt (H.live_iff v).mp hv
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hv', ite_false, Function.uncurry]
      split_ifs <;> rfl)
  simp only [prod_const_one, Fintype.prod_prod_type] at hw
  exact hw

def localCode (hr : P.LocalRanks) (hk : initialChoices ℓ D b d ≤ 2 ^ k) :
    (P.localWorld A sc hK s).Code 0 (localMenu S hK mobility k) where
  frame := P.start A sc hK s
  tape := panelTape S sc z ((P.panelSelector A hk).write s)
  host _ := rfl
  read := by
    intro i
    simp only [panelTape, Fmt.update, localMenu, Equiv.symm_apply_apply, panelAround, Boot.around, Boot.colored]
    by_cases hi : i ∈ Set.range A.coord
    · obtain ⟨j, rfl⟩ := hi
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [hj, ite_true, P.panelSelector_at, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact (P.start_at A sc hK s H hr j).symm
    · rw [ite_eq_right (mt (H.live_iff i).mp hi)]
      exact (P.start_away A sc hK s i hi).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Transcript

variable {F : Type} {x y : Wire} {g ℓ D T b d p l h k : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (hk : initialChoices ℓ D b d ≤ 2 ^ k)

theorem panel_supported (i : P.Occupied → Shape (probes ℓ D) b d) :
    Sparse.Supported A.coord 0 ((P.panelSelector A hk).write i) :=
  fun v hv => Selector.scatter_away A.coord _ (fun _ => by rw [card_shape]; exact hk) i v hv

def localIndex := Sparse.compress A.coord 0 (P.panelSelector A hk) (P.panel_supported A hk)

variable [Field F] (sc : Scales g ℓ D T (p ^ l) b d)
  {t : S.Presentation z P.diagram} {mobility : B S.ℓ → B S.k → Bool}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) (fun v => mobility ((z v.1).2 v.2.1) v.2.2))

include H hk in
theorem guard_supported (c : (Boot.selectors S.m S.h k).obj)
    (hc : Fmt.weight (panelGuard S sc k) (panelAround S sc z c) ≠ 0) :
    Sparse.Supported A.coord 0 c := by
  rw [P.localWeight A sc H hk] at hc
  exact Sparse.of_weight A.coord 0 _ (P.panel_supported A hk) hc

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Coloring Assembly

variable {F A N : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {e k : ℕ} {x y : Wire} {menu : a.Menu F N A e}
  (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (s : w.Code j.val menu)
  (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

def localIndex := Sparse.compress w.atlas.coord 0 (w.selector hF j s hk) (w.selector_away hF j s hk)

include hk in
theorem weight_supported (c : (a.selectors k).obj)
    (hc : Fmt.weight (a.tariff hF j menu k) (a.around s.tape c) ≠ 0) :
    Sparse.Supported w.atlas.coord 0 c := by
  rw [w.weighted hF j s hk] at hc
  exact Sparse.of_weight w.atlas.coord 0 _ (w.selector_away hF j s hk) hc

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring Assembly Sphere
open scoped Classical

namespace Rounds.Input
open SphereScale
variable {F : Type} [Field F] {x y : Wire} {h k g ℓ D T b d p l : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d)
  {pres : S.Presentation z P.diagram} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}

theorem guard_occupied (H : P.Placed pres A.coord tone mobile) (c : P.Occupied → B k) :
    let t := panelAround S sc z (Sparse.pack A.coord 0 c)
    Fmt.weight (panelGuard S sc k) t =
      ∏ i, panelGuard S sc k ((t (A.coord i).1).2 (A.coord i).2) := by
  intro t
  refine Sparse.prod_occupied A.coord (fun v => panelGuard S sc k ((t v.1).2 v.2)) ?_
  intro v hv
  have empty := mt (H.live_iff v).mp hv
  have zero := Sparse.pack_supported A.coord 0 c v hv
  simp only [t, panelGuard, panelAround, Boot.around, Boot.colored, empty, ite_false, zero, ite_true]

end Rounds.Input

namespace Sphere.Surface.Local.Scenario
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p] {x y : Wire}
  (w : Scenario F N A a x y) {e k : ℕ} (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (menu : a.Menu F N A e) (start : w.Code 0 menu)

theorem charge_occupied (i : ℕ) (hi : i ≤ a.waves) (c : w.History k i) :
    a.totalCharge start.tape hF menu i hi (w.tapes c) =
      ∏ v, a.localCharge start.tape hF menu i hi (w.tapes c) (w.atlas.coord v) := by
  refine a.total_occupied start.tape hF menu w.atlas.coord ?_ i hi (w.tapes c)
    (fun j => Sparse.pack_supported _ _ (c j))
  intro v hv
  rw [start.read, stored, Palette.records_away _ _ _ _ _ hv]

end Sphere.Surface.Local.Scenario

namespace Sphere.Print.Printer
variable {F K N : Type} [Field F] {m d h e M r t q D k n u j z : ℕ}
  (U : Printer F K N m d h e M r t q D k n u j z) (data : U.rows.obj)

theorem score_occupied {J : Type} [Fintype J] (loc : J ↪ B m × B h)
    (vacant : ∀ v ∉ Set.range loc, U.menu ((data v.1).2 v.2) = none) (c : J → B U.digits) :
    U.score data (Sparse.pack loc U.pad c) =
      ∏ v, U.tariff (((U.around data (Sparse.pack loc U.pad c)) (loc v).1).2 (loc v).2) := by
  let tape := Sparse.pack loc U.pad c
  refine Sparse.prod_occupied loc (fun v => U.tariff (((U.around data tape) v.1).2 v.2)) ?_
  intro v hv
  let w := U.view (((U.around data tape) v.1).2 v.2)
  have he : w 0 0 = (none, fun _ _ => 0) := by
    have padAt : tape v.1 v.2 = U.pad := Sparse.pack_supported loc U.pad c v hv
    simp only [w, view, around, Fmt.around, Fmt.expand, Fmt.zip, Neighborhood.origin, vacant v hv,
      padAt, pad, Equiv.symm_apply_apply]
  have ok : w.valid U.positive := by simp [Lens.valid, Lens.ask, he, quota, tally]
  change w.score U.positive = 1
  simp [Lens.score, ok, he]

end Sphere.Print.Printer
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Assembly Coloring Transcript Finset
open scoped Classical

variable {F N A : Type} [Field F] [Fintype F] {x y : Wire} {a : Design} [ExpChar F a.p]
    (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
    {e : ℕ} (menu : a.Menu F N A e) (k : ℕ) (start : w.Code 0 menu)

abbrev Invariant := ∀ i, w.History k i → w.At i → Prop

abbrev AtCode (i : ℕ) (hi : i ≤ a.waves) := w.Code i (a.menuAt hF menu k i hi)

structure Run (Good : w.Invariant k) (i : ℕ) (hi : i ≤ a.waves) where
  I : Type
  [finite : Fintype I]
  select : Selector I (w.History k i)
  coeff : I → F
  code : I → w.AtCode hF menu k i hi
  good : ∀ j, Good i (select.write j) (code j).frame
  written : ∀ j, (code j).tape = a.path start.tape i (w.tapes (select.write j))
  valid : ∀ c, a.totalCharge start.tape hF menu i hi (w.tapes c) = (select.read c).elim 0 coeff
  value : ∀ u v, w.eval start.frame u v = ∑ j, coeff j * w.eval (code j).frame u v

instance proofInstance086_1 : ProjectionType (@Run.finite) := @Run.finite

def Extends (Good : w.Invariant k) (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k) : Prop :=
  ∀ (j : Fin a.waves) (c : w.History k j.val) (s : w.AtCode hF menu k j.val j.isLt.le),
    s.tape = a.path start.tape j.val (w.tapes c) → Good j.val c s.frame →
    ∃ q : w.Branch hF j s → w.AtCode hF menu k (j.val + 1) j.isLt,
      (∀ t, (q t).tape = a.update s.tape ((w.selector hF j s hk).write t)) ∧
      (∀ t, Good (j.val + 1) (Fin.snoc c ((w.localIndex hF j s hk).write t)) (q t).frame) ∧
      ∀ u v, w.eval s.frame u v = ∑ t, w.scalar hF j s t * w.eval (q t).frame u v

variable {Good : w.Invariant k}

private def emptyIndex {X : Type} : Selector Unit (Fin 0 → X) where
  write _ := Fin.elim0
  read _ := some ()
  valid _ _ := ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

private def first (h : Good 0 Fin.elim0 start.frame) : w.Run hF menu k start Good 0 (Nat.zero_le _) where
  I := Unit
  select := emptyIndex
  coeff _ := 1
  code _ := start
  good _ := h
  written _ := rfl
  valid _ := rfl
  value u v := by simp only [one_mul, Fintype.sum_unique]

private def snocIndex {X : Type} (i : ℕ) : ((Fin i → X) × X) ≃ (Fin (i + 1) → X) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => X)

variable (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

theorem path_write (j : Fin a.waves) (c : w.History k j.val) (s : w.AtCode hF menu k j.val j.isLt.le)
    (hc : s.tape = a.path start.tape j.val (w.tapes c)) (t : w.Branch hF j s) :
    a.path start.tape (j.val + 1) (w.tapes (Fin.snoc c ((w.localIndex hF j s hk).write t))) =
      a.update s.tape ((w.selector hF j s hk).write t) := by
  rw [tapes_snoc, Design.path_snoc, ← hc]
  exact congrArg (a.update s.tape) (Sparse.pack_sample _ _ (w.selector_away hF j s hk t))

private theorem more (step : w.Extends hF menu k start Good hk) {i : ℕ} (hi : i < a.waves)
    (p : w.Run hF menu k start Good i hi.le) :
    Nonempty (w.Run hF menu k start Good (i + 1) hi) := by
  let j : Fin a.waves := ⟨i, hi⟩
  choose q ht hg hv using fun x => step j (p.select.write x) (p.code x) (p.written x) (p.good x)
  let S x := w.localIndex hF j (p.code x) hk
  let sel := (p.select.bind S).relabel (snocIndex i)
  let coeff (a : Σ x : p.I, w.Branch hF j (p.code x)) := p.coeff a.1 * w.scalar hF j (p.code a.1) a.2
  refine ⟨{ I := Σ x, w.Branch hF j (p.code x)
            select := sel
            coeff := coeff
            code := fun x => q x.1 x.2
            good := fun x => hg x.1 x.2
            written := ?_
            valid := ?_
            value := ?_ }⟩
  · rintro ⟨x, t⟩
    exact (ht x t).trans (w.path_write hF menu k start hk j _ _ (p.written x) t).symm
  · intro c
    obtain ⟨⟨u, v⟩, rfl⟩ := (snocIndex i).surjective c
    simp only [sel, Selector.relabel, Equiv.symm_apply_apply]
    change a.totalCharge start.tape hF menu (i + 1) hi (w.tapes (Fin.snoc u v)) =
      ((p.select.read u).bind fun x => ((S x).read v).map (Sigma.mk x)).elim 0 coeff
    rw [tapes_snoc, Design.charge_snoc, p.valid]
    cases he : p.select.read u with
    | none => simp
    | some x =>
      have hu := (p.select.valid _ x).mp he
      rw [hu, ← p.written]
      have hw := w.weighted hF j (p.code x) hk (Sparse.pack w.atlas.coord 0 v)
      change _ = ((S x).read v).elim 0 _ at hw
      rw [hw]
      simp only [Option.bind_some, Option.elim_some]
      cases (S x).read v <;> simp [coeff]
  · intro u v
    rw [p.value, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    rw [hv, Finset.mul_sum]
    exact sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

theorem run (h : Good 0 Fin.elim0 start.frame) (step : w.Extends hF menu k start Good hk)
    (i : ℕ) (hi : i ≤ a.waves) : Nonempty (w.Run hF menu k start Good i hi) := by
  induction i with
  | zero => exact ⟨w.first hF menu k start h⟩
  | succ i ih => exact w.more hF menu k start hk step hi (ih (Nat.le_of_succ_le hi)).some

theorem Run.card_le {i : ℕ} {hi : i ≤ a.waves} (p : w.Run hF menu k start Good i hi) :
    Fintype.card p.I ≤ 2 ^ (k * Fintype.card w.V * i) := by
  have h := Fintype.card_le_of_injective p.select.write p.select.injective
  simpa only [History, Fintype.card_fun, Fintype.card_fin, pow_mul] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Coloring

variable {F N A : Type} [Field F] [Fintype F] {x y : Wire} {a : Design} [ExpChar F a.p]
    (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
    {e : ℕ} (menu : a.Menu F N A e) (k : ℕ) (start : w.Code 0 menu)

def before {X : Type} {i j : ℕ} (c : Fin i → X) (h : j ≤ i) : Fin j → X := c ∘ Fin.castLE h

@[simp] theorem before_self {X : Type} {i : ℕ} (c : Fin i → X) : before c le_rfl = c := rfl

theorem before_snoc {X : Type} {i j : ℕ} (c : Fin i → X) (t : X) (h : j ≤ i) :
    before (Fin.snoc c t) (h.trans (Nat.le_succ i)) = before c h := by
  funext l
  exact Fin.snoc_castSucc (α := fun _ => X) t c (Fin.castLE h l)

def Certified : w.Invariant k := fun i c _ =>
  ∀ (j : Fin a.waves) (h : j.val < i),
    ∃ (p : w.AtCode hF menu k j.val j.isLt.le) (q : w.AtCode hF menu k (j.val + 1) j.isLt),
      p.tape = a.path start.tape j.val (w.tapes (before c h.le)) ∧
      q.tape = a.path start.tape (j.val + 1) (w.tapes (before c h)) ∧
      w.Balanced j p.frame q.frame

theorem certified_snoc (j : Fin a.waves) (c : w.History k j.val) (t : w.V → B k)
    (p : w.AtCode hF menu k j.val j.isLt.le) (q : w.AtCode hF menu k (j.val + 1) j.isLt)
    (hp : p.tape = a.path start.tape j.val (w.tapes c))
    (hq : q.tape = a.path start.tape (j.val + 1) (w.tapes (Fin.snoc c t)))
    (hb : w.Balanced j p.frame q.frame) (hc : w.Certified hF menu k start _ c p.frame) :
    w.Certified hF menu k start _ (Fin.snoc c t) q.frame := by
  intro l hl
  by_cases e : l = j
  · subst l
    rw [before_snoc c t le_rfl, before_self, before_self]
    exact ⟨p, q, hp, hq, hb⟩
  · have hlt : l.val < j.val := by
      have hne := Fin.val_injective.ne e
      omega
    rw [before_snoc c t hlt.le, before_snoc c t hlt]
    exact hc l hlt

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Coloring

variable {F N A : Type} [Field F] [Fintype F] {x y : Wire} {a : Design} [ExpChar F a.p]
    (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
    {e : ℕ} (menu : a.Menu F N A e) (k : ℕ) (start : w.Code 0 menu)
    (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

abbrev CompleteRun := w.Run hF menu k start (w.Certified hF menu k start) a.waves le_rfl

include hk in
theorem run_balanced (hP : 0 < a.chart) (hH : 0 < a.H) : Nonempty (w.CompleteRun hF menu k start) := by
  apply w.run hF menu k start hk
  · intro j hj
    exact (Nat.not_lt_zero _ hj).elim
  · intro j c y hy hc
    obtain ⟨q, ht, hb, hv⟩ := w.step_balanced hF j y hk hP hH
    refine ⟨q, ht, fun i => ?_, hv⟩
    exact w.certified_snoc hF menu k start j c _ y (q i) hy
      ((ht i).trans (w.path_write hF menu k start hk j c y hy i).symm) (hb i) hc

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Coloring
open scoped Classical

abbrev Journal (V : Type) (k w z : ℕ) := V → B k × (Fin w → B k) × B z

namespace Journal
variable {V : Type} {m h k w z : ℕ} (c : Journal V k w z) (loc : V ↪ B m × B h)

def join : (V → B k) × (Fin w → V → B k) × (V → B z) ≃ Journal V k w z where
  toFun t v := (t.1 v, fun i => t.2.1 i v, t.2.2 v)
  invFun f := (fun v => (f v).1, fun i v => (f v).2.1 i, fun v => (f v).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def opening := Sparse.pack loc 0 (fun v => (c v).1)
def moves (i : Fin w) := Sparse.pack loc 0 (fun v => (c v).2.1 i)
def close (pad : B z) := Sparse.pack loc pad (fun v => (c v).2.2)

theorem card [Fintype V] : Fintype.card (Journal V k w z) = 2 ^ ((k + k * w + z) * Fintype.card V) := by
  simp only [Journal, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul, pow_add, mul_assoc]

end Journal
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Sphere SphereScale Surface.Local
variable {F V : Type} [Field F] {g ℓ D T b d p l k f : ℕ} (S : Scheme F)
    (sc : Scales g ℓ D T (p ^ l) b d) (z : S.format.obj) (loc : V ↪ B S.m × B S.h)

def page (c : Journal V k ((design S g ℓ D b d p l)).waves f) (i : ℕ) (hi : i ≤ ((design S g ℓ D b d p l)).waves) :
    (((design S g ℓ D b d p l)).port (((design S g ℓ D b d p l)).widthAt (Format.width (panelQuery S g ℓ D b d p l k)) k i)).obj :=
  ((design S g ℓ D b d p l)).path (panelTape S sc z (c.opening loc)) i (Scenario.before (c.moves loc) hi)

abbrev lastPage (c : Journal V k ((design S g ℓ D b d p l)).waves f) := page S sc z loc c ((design S g ℓ D b d p l)).waves le_rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l : ℕ} [ExpChar F p] {W : ℝ}

section
variable (S : Scheme F)

abbrev endWidth (g ℓ D b d p l k : ℕ) :=
  let a := design S g ℓ D b d p l
  a.widthAt (panelQuery S g ℓ D b d p l k).width k a.waves

abbrev LocalPrinter (g ℓ D b d p l k r t n u f : ℕ) :=
  let a := design S g ℓ D b d p l
  Print.Printer F (panelKeys a) (B S.k) S.m S.d S.h (endWidth S g ℓ D b d p l k)
    (chunks ℓ D) r t a.R D (Layout.Sharing.allocation g ℓ) n u (p ^ l) f

abbrev lastMenu (hK : Ready K ℓ D g (p ^ l) b d) (hF : ((design S g ℓ D b d p l)).M * (2 * ((design S g ℓ D b d p l)).D + 1) < Fintype.card F)
    (mobility : B S.ℓ → B S.k → Bool) (k : ℕ) :=
  ((design S g ℓ D b d p l)).menuAt hF (localMenu S hK mobility k) k ((design S g ℓ D b d p l)).waves le_rfl

end

variable {S : Scheme F} (P : Input F x y S.h D T (d * b) g W) {z : S.format.obj}
    (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)

variable (hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F)
    (mobility : B S.ℓ → B S.k → Bool) (k : ℕ) {r t n u f : ℕ}
    (U : LocalPrinter S g ℓ D b d p l k r t n u f)
    (status : (Print.Children.Header S.m S.d).obj) (pres : S.Presentation z P.diagram)

structure ReadyPanel : Prop where
  placed : P.Placed pres A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val)
    (fun v => mobility ((z v.1).2 v.2.1) v.2.2)
  directed : pres.Directed
  ranks : P.LocalRanks
  location : ∀ v, A.coord v = (A.host v.val.1, cellIndex S.h v.val.2)
  parents : Print.Children.Shows P.adj A.host (A.graph, status)
  populated : Nonempty P.V
  init : initialChoices ℓ D b d ≤ 2 ^ k
  waves : Frame.budget F ((design S g ℓ D b d p l)).chart ((design S g ℓ D b d p l)).g ((design S g ℓ D b d p l)).H ((design S g ℓ D b d p l)).M ((design S g ℓ D b d p l)).D ((design S g ℓ D b d p l)).U ≤ 2 ^ k
  first : d * b = chunks ℓ D * r
  second : d = chunks ℓ D * t
  menu : U.menu = printMenu S (lastMenu S hK hF mobility k) first second
  units : u * D ^ (terminalExponent g ℓ) ≤ T
  cap : terminalExponent g ℓ * D * T ≤ u * U.cap
  digits : depth ℓ D g (p ^ l) (d * b) < 2 ^ f

variable {P A sc hK hF mobility k U status pres}
    (h : P.ReadyPanel A hK hF mobility k U status pres)

abbrev InitialShapes (P : Input F x y S.h D T (d * b) g W) (ℓ : ℕ) :=
  P.Occupied → Shape (probes ℓ D) b d

variable (sc)

abbrev ReadyPanel.initial (s : P.InitialShapes ℓ) := P.localCode A sc hK s h.placed h.ranks h.init

abbrev ReadyPanel.Motion (s : P.InitialShapes ℓ) :=
  (P.localWorld A sc hK s).CompleteRun hF (localMenu S hK mobility k) k (h.initial sc s)

structure Expansion where
  motion : ∀ s, h.Motion sc s
  release : ∀ s i, U.NamedRelease pres ((motion s).code i).tape status
    ((P.localWorld A sc hK s).eval ((motion s).code i).frame) ℓ

def ReadyPanel.expand : Expansion sc h where
  motion s := ((P.localWorld A sc hK s).run_balanced hF _ k (h.initial sc s) h.waves sc.pos sc.Hpos).some
  release s _ := P.localNamedRelease A sc hK s pres h.placed h.directed _ U h.first h.second h.menu
    status h.location h.parents h.populated rfl rfl h.units h.cap h.digits

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.Expansion
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local Finset Transcript
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {sc : Scales g ℓ D T (p ^ l) b d} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}
    {h : P.ReadyPanel A hK hF mobility k U status pres} (E : Expansion sc h)

abbrev I := Σ s, Σ i, (E.release s i).I

abbrev term (i : E.I) := (E.release i.1 i.2.1).term i.2.2
abbrev coeff (i : E.I) := (E.motion i.1).coeff i.2.1 * (E.release i.1 i.2.1).coeff i.2.2

theorem value (a : Val x) (b : Val y) :
    P.diagram.eval a b = ∑ i, E.coeff i * (E.term i).diagram.eval a b := by
  rw [P.start_sum A sc hK, Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  have hm := (E.motion s).value a b
  refine hm.trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← (E.release s i).value, Finset.mul_sum]
  exact sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

theorem vacant (s : P.InitialShapes ℓ) (i : (E.motion s).I) :
    ∀ v ∉ Set.range A.coord, U.menu ((((E.motion s).code i).tape v.1).2 v.2) = none := by
  intro v hv
  rw [h.menu]
  exact P.printMenu_away A sc hK s _ h.first h.second v hv

def lastIndex (s : P.InitialShapes ℓ) (i : (E.motion s).I) :=
  (E.release s i).localIndex A.coord (E.vacant s i)

def select : Selector E.I (Journal P.Occupied k ((design S g ℓ D b d p l)).waves U.digits) :=
  ((P.localIndex A h.init).bind fun s => (E.motion s).select.bind (E.lastIndex s)).relabel Journal.join

theorem card_le : Fintype.card E.I ≤ 2 ^ ((k + k * ((design S g ℓ D b d p l)).waves + U.digits) * Fintype.card P.Occupied) :=
  by
    have hc := Nat.card_le_card_of_injective E.select.write E.select.injective
    have he := Journal.card (V := P.Occupied) (k := k) (w := ((design S g ℓ D b d p l)).waves) (z := U.digits)
    simp only [← Nat.card_eq_fintype_card] at he ⊢
    exact hc.trans_eq he

theorem opening (i : E.I) :
    (E.select.write i).opening A.coord = (P.panelSelector A h.init).write i.1 :=
  Sparse.pack_sample _ _ (P.panel_supported A h.init i.1)

theorem moves (i : E.I) :
    (E.select.write i).moves A.coord = (P.localWorld A sc hK i.1).tapes ((E.motion i.1).select.write i.2.1) := rfl

theorem close (i : E.I) :
    (E.select.write i).close A.coord U.pad = (E.release i.1 i.2.1).select.write i.2.2 :=
  Sparse.pack_sample _ _ ((E.release i.1 i.2.1).supported A.coord (E.vacant i.1 i.2.1) i.2.2)

theorem written (i : E.I) :
    lastPage S sc z A.coord (E.select.write i) = ((E.motion i.1).code i.2.1).tape := by
  unfold lastPage page
  rw [Scenario.before_self, E.opening, E.moves]
  exact ((E.motion i.1).written i.2.1).symm

abbrev record (i : E.I) := U.advance (((E.motion i.1).code i.2.1).tape)
  status ((E.release i.1 i.2.1).select.write i.2.2)

abbrev shows (i : E.I) : U.template.Shows (E.record i) (E.term i) :=
  (E.release i.1 i.2.1).shows i.2.2

theorem record_eq (i : E.I) :
    E.record i = U.advance (lastPage S sc z A.coord (E.select.write i)) status
        ((E.select.write i).close A.coord U.pad) := by
  rw [E.written, E.close]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

theorem selectorBits_le_polynomial {A D M T Q c : ℕ} (hQ : Q ≤ (T + 1) ^ c) :
    selectorBits A D M T Q ≤ (A + 2 * (c + 1)) * (1 + Nat.clog 2 (T + 1)) * ((D ^ 5 + 1) * (M + 1)) := by
  let t := Nat.clog 2 (T + 1)
  have hd : T + 1 ≤ 2 ^ t := Nat.le_pow_clog (by decide) _
  have hl : Nat.clog 2 (Q + 1) ≤ t * c + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ' 2 (t * c), pow_mul 2 t c]
    have hOne : 1 ≤ (T + 1) ^ c := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine (Nat.add_le_add hQ hOne).trans ?_
    rw [← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
  have hb : t * c + 1 ≤ (c + 1) * (1 + t) := by
    rw [add_mul, mul_add, one_mul, mul_one, mul_comm c t]
    omega
  unfold selectorBits
  apply Nat.mul_le_mul_right
  change A * (1 + t) + Nat.clog 2 (Q + 1) * 2 ≤ (A + 2 * (c + 1)) * (1 + t)
  rw [add_mul]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right 2 (hl.trans hb)).trans_eq (by ring)

theorem layoutParameters (g ℓ D p l b : ℕ) :
    ∃ K₀ : ℕ, ∀ {T d n f : ℕ}, Scales g ℓ D T (p ^ l) b d →
      ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Algebra K F] [ExpChar F p],
      (ready : Ready K ℓ D g (p ^ l) b d) →
      K₀ * (1 + T) ^ K₀ ≤ Fintype.card F → Fintype.card F ≤ 2 ^ f →
      D = 2 ^ n → D ^ (terminalExponent g ℓ) ≤ T →
      ∀ (S : Scheme F) (mobility : B S.ℓ → B S.k → Bool),
      2 ^ (S.d + 1) ≤ D ^ (Layout.Sharing.allocation g ℓ) + 1 →
        let k := selectorBits K₀ D (room ℓ D g) T (Nat.card F)
        let u := T / D ^ (terminalExponent g ℓ)
        ∃ (hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F)
          (r t : ℕ) (U : LocalPrinter S g ℓ D b d p l k r t n u f),
          U.cap = 2 * terminalExponent g ℓ * D * D ^ (terminalExponent g ℓ) ∧
            ∀ {x y : Wire} {W : ℝ} (P : Input F x y S.h D T (d * b) g W) {z : S.format.obj}
              (chart : P.HostChart S z)
              (status : (Print.Children.Header S.m S.d).obj)
              (pres : S.Presentation z P.diagram),
              P.Placed pres chart.coord (fun i => (chart.tone (2 * D ^ 5 + 2) i).val)
                (fun v => mobility ((z v.1).2 v.2.1) v.2.2) →
              pres.Directed → P.LocalRanks →
              (∀ v, chart.coord v = (chart.host v.val.1, cellIndex S.h v.val.2)) →
              Print.Children.Shows P.adj chart.host (chart.graph, status) → Nonempty P.V →
              P.ReadyPanel chart (hK := ready) hF mobility k U status pres := by
  obtain ⟨K₀, bounds⟩ := selector_bound g ℓ D (p ^ l) b
  refine ⟨K₀, ?_⟩
  intro T d n f sc F K _ _ _ _ _ ready fieldLo fieldHi hD hT S mobility degree
  dsimp only
  obtain ⟨field, initial, waves, _⟩ := bounds sc F
  let k := selectorBits K₀ D (room ℓ D g) T (Nat.card F)
  let C := terminalExponent g ℓ
  let u := T / D ^ C
  let cap := 2 * C * D * D ^ C
  have hf : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F := field.trans_le fieldLo
  have enough : depth ℓ D g (p ^ l) (d * b) < 2 ^ f := by
    have hm : 0 < room ℓ D g := by unfold SphereScale.room SphereScale.slots; positivity
    have hN : depth ℓ D g (p ^ l) (d * b) ≤ 2 * depth ℓ D g (p ^ l) (d * b) + 1 := by omega
    exact ((hN.trans (Nat.le_mul_of_pos_left _ hm)).trans_lt hf).trans_le fieldHi
  obtain ⟨uPos, lower, upper⟩ := floor_units (B:=D ^ C) (pow_pos sc.Dpos _) hT
  have hc : C * D * T ≤ u * cap := (Nat.mul_le_mul_left _ upper).trans_eq (by unfold cap u; ring)
  obtain ⟨t, ht⟩ := sc.divides
  let r := t * b
  have hr : d * b = chunks ℓ D * r := by rw [ht, mul_assoc]
  have hd4 : 4 ≤ D := (by decide : 4 ≤ 10000000).trans sc.bound
  let U : LocalPrinter S g ℓ D b d p l k r t n u f :=
    ⟨printMenu S (lastMenu S ready hf mobility k) hr ht, hD, hd4, sc.chunks_le,
      by simpa only [mul_one] using degree, cap, uPos⟩
  refine ⟨hf, r, t, U, rfl, ?_⟩
  intro x y W P z chart status pres placed directed ranks atCell parents populated
  exact ⟨placed, directed, ranks, atCell, parents, populated, initial, waves, hr, ht, rfl, lower, hc, enough⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

theorem ordered_parameters (g ℓ D p l b : ℕ) (hD : 2 * budget g ≤ D) :
    ∃ K₀ : ℕ, ∀ {T d n f : ℕ}, Scales g ℓ D T (p ^ l) b d →
      ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Algebra K F] [ExpChar F p],
      (ready : Ready K ℓ D g (p ^ l) b d) →
      K₀ * (1 + T) ^ K₀ ≤ Fintype.card F → Fintype.card F ≤ 2 ^ f →
      D = 2 ^ n → D ^ (terminalExponent g ℓ) ≤ T →
      ∀ {a e : ℕ} (m h : ℕ) (read : BundleReader F a e),
        let S := bundleScheme read m h g D T
        let k := selectorBits K₀ D (room ℓ D g) T (Nat.card F)
        let u := T / D ^ (terminalExponent g ℓ)
        ∃ (hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F)
          (r t : ℕ) (U : LocalPrinter S g ℓ D b d p l k r t n u f),
          U.cap = 2 * terminalExponent g ℓ * D * D ^ (terminalExponent g ℓ) ∧
            ∀ {x y : Wire} {W : ℝ} (P : Input F x y h D T (d * b) g W)
              (v : P.Seating m) (o : BundleOrder P.diagram read), Nonempty P.V →
                (v.ordered o).ReadyPanel (v.next o) ready hF (mobility a e g D T) k U v.tape.2 (v.pres o) := by
  obtain ⟨K₀, go⟩ := layoutParameters g ℓ D p l b
  refine ⟨K₀, ?_⟩
  intro T d n f sc F K _ _ _ _ _ ready lo hi dyad ht a e m h read
  obtain ⟨hf, r, t, U, hc, hh⟩ := go sc F K ready lo hi dyad ht (bundleScheme read m h g D T)
    (mobility a e g D T) (channel_cap hD)
  refine ⟨hf, r, t, U, hc, ?_⟩
  intro x y W P v o populated
  exact hh (v.ordered o) (v.next o) v.tape.2 (v.pres o)
    (v.placed o) (v.directed o) (v.ranks o) (v.location o) (v.parents o) populated

namespace Seating
variable {F : Type} [Field F] {x y : Wire} {h D T R g a e m : ℕ} {W : ℝ}
    {P : Input F x y h D T R g W} {read : BundleReader F a e}
    (v : P.Seating m) (o : BundleOrder P.diagram read)

theorem return_concentrated {u C d ℓ : ℕ} {Z : LocalTerm F x y h u}
    (hz : Concentrated (v.ordered o) Z C d ℓ) : Concentrated P Z C d ℓ :=
  ⟨hz.cells, hz.coreDegree, hz.fullDegree, hz.frozenCount, hz.frozenMax, hz.frozenSquare, hz.coreMax, hz.coreSum⟩

end Seating
end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local Finset Transcript
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {sc : Scales g ℓ D T (p ^ l) b d} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}
    {h : P.ReadyPanel A hK hF mobility k U status pres} (E : Expansion sc h)

section
variable (S sc hK hF mobility U z) {V : Type} (loc : V ↪ B S.m × B S.h)

def journalWeight (c : Journal V k ((design S g ℓ D b d p l)).waves U.digits) (v : B S.m × B S.h) : F :=
  panelGuard S sc k ((panelAround S sc z (c.opening loc) v.1).2 v.2) *
  (((design S g ℓ D b d p l)).localCharge (panelTape S sc z (c.opening loc)) hF (localMenu S hK mobility k)
    ((design S g ℓ D b d p l)).waves le_rfl (c.moves loc) v *
    U.tariff ((U.around (lastPage S sc z loc c) (c.close loc U.pad) v.1).2 v.2))

end

namespace Expansion

theorem valid (c : Journal P.Occupied k ((design S g ℓ D b d p l)).waves U.digits) :
    (∏ v, journalWeight S z sc hK hF mobility U A.coord c (A.coord v)) =
      (E.select.read c).elim 0 E.coeff := by
  obtain ⟨⟨i, j, t⟩, rfl⟩ := Journal.join.surjective c
  let ini := P.localIndex A h.init
  let c := Journal.join (i, j, t)
  simp only [select, Selector.relabel, Equiv.symm_apply_apply]
  change (∏ v, journalWeight S z sc hK hF mobility U A.coord c (A.coord v)) =
    ((ini.read i).bind (fun b =>
      (((E.motion b).select.read j).bind fun l => ((E.lastIndex b l).read t).map (Sigma.mk l)).map
        (Sigma.mk b))).elim 0 E.coeff
  have hi := (P.guard_occupied A sc h.placed i).symm.trans (P.localWeight A sc h.placed h.init _)
  change (∏ v, panelGuard S sc k ((panelAround S sc z (c.opening A.coord) (A.coord v).1).2 (A.coord v).2)) =
    (ini.read i).elim 0 (fun _ => 1) at hi
  simp only [journalWeight, prod_mul_distrib, hi]
  cases e : ini.read i with
  | none => simp
  | some b =>
    have hb := (ini.valid _ _).mp e
    let w := P.localWorld A sc hK b
    have open_eq : panelTape S sc z (c.opening A.coord) = (h.initial sc b).tape := by
      change panelTape S sc z (Sparse.pack A.coord 0 i) = _
      rw [hb]
      exact congrArg _ (Sparse.pack_sample _ _ (P.panel_supported A h.init b))
    have moves_eq : c.moves A.coord = w.tapes j := rfl
    have hm := (w.charge_occupied hF _ (h.initial sc b) _ le_rfl j).symm.trans ((E.motion b).valid j)
    rw [open_eq, moves_eq]
    erw [hm]
    simp only [Option.elim_some, Option.bind_some, one_mul]
    cases ej : (E.motion b).select.read j with
    | none => simp
    | some l =>
      have hl := ((E.motion b).select.valid _ _).mp ej
      have hw : lastPage S sc z A.coord c = ((E.motion b).code l).tape := by
        unfold lastPage page
        rw [Scenario.before_self, open_eq, moves_eq, hl]
        exact ((E.motion b).written l).symm
      rw [hw]
      have hf := (U.score_occupied _ A.coord (E.vacant b l) t).symm.trans ((E.release b l).valid _)
      change (∏ v, U.tariff ((U.around ((E.motion b).code l).tape (c.close A.coord U.pad)
        (A.coord v).1).2 (A.coord v).2)) = ((E.lastIndex b l).read t).elim 0 (E.release b l).coeff at hf
      rw [hf]
      simp only [Option.elim_some, Option.bind_some]
      cases (E.lastIndex b l).read t <;> simp [coeff]

end Expansion
end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end
end
