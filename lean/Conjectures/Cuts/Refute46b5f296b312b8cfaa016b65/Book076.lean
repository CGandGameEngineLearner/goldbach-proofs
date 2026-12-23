import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book074
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Coloring Assembly Surface.Local
open scoped Classical

structure Printer (F K N : Type) (m d h ℓ M r t q D k n u j z : ℕ) where
  menu : B ℓ → Option (Face F (M * r) (M * t) q K N)
  dyadic : D = 2 ^ n
  large : 4 ≤ D
  chunks : M ≤ D ^ k
  degree : 2 ^ ((d + 1) * 1) ≤ D ^ k + 1
  cap : ℕ
  pos : 0 < u

def indexBits (A : Type) := Nat.clog 2 (Nat.card A)

def indexCode (A : Type) [Finite A] : A ↪ B (indexBits A) := by
  letI := Fintype.ofFinite A
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [B, indexBits, Fintype.card_fin, Nat.card_eq_fintype_card]
  exact Nat.le_pow_clog (by decide) _

namespace Printer
variable {F K N : Type} {m d h ℓ M r t q D k n u j z : ℕ}
  (P : Printer F K N m d h ℓ M r t q D k n u j z)

abbrev digits (_ : Printer F K N m d h ℓ M r t q D k n u j z) := z * M * (q + 2 * (2 * D ^ k))
abbrev part (_ : Printer F K N m d h ℓ M r t q D k n u j z) := Children.Part M D k n
abbrev lane (_ : Printer F K N m d h ℓ M r t q D k n u j z) := Compass.FinalLane (Fin q) K M D k n
abbrev childBits := indexBits P.part
abbrev spanBits := indexBits (Band P.lane P.cap)
abbrev window := Fmt.wave d 1 1 (.addr ℓ) (.addr P.digits)
abbrev labelBits := P.window.width + P.childBits
abbrev selectors := Format.vec m (.vec h (.addr P.digits))
abbrev rows (_ : Printer F K N m d h ℓ M r t q D k n u j z) := Fmt.rows m d h (.addr ℓ)

theorem window_width : P.window.width = 2 ^ ((d + 1) * 1) * (2 ^ ((d + 1) * 1) * (ℓ + P.digits)) := by
  simp only [window, Fmt.wave, Fmt.view, Format.width_vec, Format.width_pair, Format.width_addr]

include P in
theorem positive : 0 < D ^ k := pow_pos (lt_of_lt_of_le (by decide) P.large) k

def ballot : Ballot M q D k z ≃ B P.digits :=
  Fintype.equivOfCardEq (by simp [B, Ballot, Axis, Number, Digits, digits, pow_mul])

abbrev slot := indexCode P.part
abbrev ix [Finite K] := indexCode (Band P.lane P.cap)

def view (v : P.window.obj) : Lens F K N M r t q D k z d :=
  fun a b => (P.menu (v a b).1, P.ballot.symm (v a b).2)

def tariff [Field F] (v : P.window.obj) : F := (P.view v).score P.positive

def request (v : Lens F K N M r t q D k z d) (c : P.part)
    (p : Page F (Fin q) (Number D k) K M r t) :
    Request F (Fin q) (Number D k) K M r t (Layout.Sharing.radius k * n) (Children.degree d P.childBits) :=
  ⟨p.1, p.2, wiring P.dyadic P.large P.chunks P.degree P.slot v.tone, lift (Prod.mk p.1.mark) c⟩

def send [Field F] (v : Lens F K N M r t q D k z d) (c : P.part) :=
  (v.page P.positive).bind fun s => (P.request v c s).emit j u

def read [Field F] (v : B P.labelBits) : Option (Star F P.lane (Children.degree d P.childBits)) :=
  let p := Match.rowIndex _ _ v
  Function.extend P.slot (P.send (P.view ((Design.number P.window).symm p.1))) (fun _ => none) p.2

variable [Field F] [Finite K]

def engine : Engine F P.lane where
  m := m + P.childBits
  d := Children.degree d P.childBits
  h := h
  e := P.spanBits
  ℓ := P.labelBits
  cap := P.cap
  ix := P.ix
  decode x := ((P.read x).map fun a => a.pattern P.ix u).getD Star.vacant

abbrev template : Assembly.Template F where
  scheme := P.engine.scheme
  count := P.labelBits
  load x := if (P.read x).isSome then (∑ i, (P.engine.decode x).width 0 i : ℕ) + (u : ℝ) else 0
  park _ := 0
  past _ := 0
  order := Equiv.refl _

abbrev split : B P.template.scheme.m ≃ B m × B P.childBits := Match.rowIndex _ _

def outer : Bool ↪ B P.template.scheme.e :=
  ⟨fun b => P.ix (b, none), fun _ _ h => congrArg Prod.fst (P.ix.injective h)⟩

end Printer
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Rounds
open scoped Classical

variable {F K N : Type} [Field F] [Finite K] {m d h ℓ M r t q D k n u j z : ℕ}
    (U : Printer F K N m d h ℓ M r t q D k n u j z)

variable {x y : Wire} {G : Diagram F x y} {r' : U.template.format.obj}
    (p : U.template.scheme.Presentation r'.1 G)

private theorem load_arity (v : G.V) (hv : (U.read ((r'.1 (p.vertex v).1).2 (p.vertex v).2.1)).isSome) :
    U.template.load ((r'.1 (p.vertex v).1).2 (p.vertex v).2.1) = G.arity v + (u : ℝ) := by
  have hh := Fintype.card_congr (p.pin v)
  simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hh
  change G.arity v = ∑ s, U.template.scheme.width r'.1 (p.vertex v, s) at hh
  have hz : (p.vertex v).2.2 = 0 := Fin.eq_zero _
  rw [hh]
  change (if (U.read _).isSome then _ else 0) = _
  rw [ite_eq_left hv]
  simp only [Scheme.width, hz]
  rfl

theorem amount (charge : G.V → ℝ) (hc : ∀ v, charge v = G.arity v + (u : ℝ))
    (copy : ∀ i j, U.template.counter r' i j = (r'.1 i).2 j)
    (live : ∀ v, (U.read ((r'.1 (p.vertex v).1).2 (p.vertex v).2.1)).isSome)
    (idle : ∀ v ∉ Set.range p.vertex, U.read ((r'.1 v.1).2 v.2.1) = none)
    (i : B U.template.scheme.m) (j : B U.template.scheme.h) :
    U.template.load (U.template.counter r' i j) =
      ∑ v, if (p.vertex v).1 = i ∧ (p.vertex v).2.1 = j then charge v else 0 := by
  rw [copy]
  let q : U.template.scheme.Vtx := (i, j, 0)
  have he (v : G.V) : (p.vertex v).1 = i ∧ (p.vertex v).2.1 = j ↔ p.vertex v = q :=
    ⟨fun hx => Prod.ext hx.1 (Prod.ext hx.2 (Fin.eq_zero _)), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  simp only [he]
  by_cases hq : q ∈ Set.range p.vertex
  · obtain ⟨v, hv⟩ := hq
    have h := U.load_arity p v (live v)
    rw [hv] at h
    simp only [← hv, p.vertex.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hc]
    exact h
  · have hv : U.read ((r'.1 i).2 j) = none := idle q hq
    change (if (U.read _).isSome then _ else 0) = _
    rw [hv]
    symm
    exact Finset.sum_eq_zero (fun v _ => ite_eq_right (fun he => hq ⟨v, he⟩))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly Surface.Local
open scoped Classical

variable {F K N : Type} {m d h ℓ M r t q D k n u j z : ℕ}
  (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (data : U.rows.obj) (status : (Children.Header m d).obj) (choice : U.selectors.obj)

def around :=
  Fmt.around 1 1 (show (Fmt.waveIn m d h (.addr ℓ) (.addr U.digits)).obj from (data, choice))

def update : (Children.input m d h U.window.width).obj :=
  (Fmt.update (D := .addr U.window.width) (Design.number U.window) (U.around data choice), status)

def score [Field F] : F := Fmt.weight U.tariff (U.around data choice)

def advance [Field F] [Finite K] : U.template.format.obj :=
  Children.write U.slot U.dyadic U.large U.chunks U.degree (U.update data status choice)

def gate [Field F] := weightTable (D := .addr U.window.width) (Design.number U.window) U.tariff

def pack : ((B m × B h) × Axis (Fin q) (Number D k) → Digits M z) ≃ U.selectors.obj where
  toFun v i l := U.ballot (fun x => v ((i, l), x))
  invFun v i := U.ballot.symm (v i.1.1 i.1.2) i.2
  left_inv v := funext fun i => congrFun (U.ballot.symm_apply_apply (fun x => v (i.1, x))) i.2
  right_inv v := funext fun i => funext fun l => U.ballot.apply_symm_apply (v i l)

def ballots (i : B m × B h) := U.ballot.symm (choice i.1 i.2)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Surface.Local
open scoped Classical

variable {F K N V E : Type} {m d h ℓ M r t q D k n u j z : ℕ}
  (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (data : U.rows.obj) (a : Atlas V E m d h) (f : V → Face F (M * r) (M * t) q K N)

structure Receives : Prop where
  graph : ∀ i, (data i).1 = a.graph i
  labels : ∀ i, U.menu ((data i.1).2 i.2) = a.fill f i

namespace Receives
variable {U data a f} (H : U.Receives data a f)
  (status : (Children.Header m d).obj) (c : U.selectors.obj)
include H

theorem tape : Children.tape (U.update data status c) = (a.graph, status) := by
  refine Prod.ext ?_ rfl
  exact funext H.graph

theorem view (v : B m × B h) :
    U.view (((U.around data c) v.1).2 v.2) = lens a f (U.ballots c) v := by
  funext i l
  let w := a.around 1 (a.around 1 v i) l
  have eq : ((U.around data c) v.1).2 v.2 i l = ((data w.1).2 w.2, c w.1 w.2) := by
    unfold Printer.around Fmt.around Fmt.expand Fmt.zip w Atlas.around
    simp only [H.graph]
  unfold Printer.view
  rw [eq, H.labels w]
  rfl

theorem score [Field F] :
    U.score data c = ∏ i, (lens a f (U.ballots c) i).score U.positive := by
  rw [Fintype.prod_prod_type]
  unfold Printer.score Fmt.weight tariff
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun l _ =>
    congrArg (fun v => v.score U.positive) (H.view c (i, l))

variable [Field F] [Finite K]

theorem read_at (i : B (m + U.childBits)) (l : B h) :
    U.read ((((U.advance data status c)).1 i).2 l) = Function.extend U.slot
      (U.send (lens a f (U.ballots c) ((U.split i).1, l))) (fun _ => none) (U.split i).2 := by
  change U.read (Children.label _ (U.update data status c) i l) = _
  unfold Printer.read
  rw [Children.label_at (U.update data status c) i l]
  simp only [Printer.update, Fmt.update, Equiv.symm_apply_apply]
  exact congrArg (fun v => Function.extend U.slot (U.send v) (fun _ => none) (U.split i).2)
    (H.view c ((U.split i).1, l))

end Receives
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place)
open scoped Classical

variable {F K N X Z J I : Type} [Field F] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g r₀ t₀ w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F r₀ t₀ Z P.Occupied P.grid.Seam X}
  (Q : Key.Source Y x y s) (left : Order.Exterior Q.left) (right : Order.Exterior Q.right)

def Keeps {S : Scheme F} {s₀ : S.format.obj} (p : S.Presentation s₀ P.diagram)
    (loc : P.Occupied ↪ B S.m × B S.h) : Prop :=
  ∀ e : slots x ⊕ slots y, let v := Packing.portEnd P.diagram e
    ∃ i : Place s.scene.cell, loc i.1 = ((p.vertex v).1, (p.vertex v).2.1) ∧
      left.ports i = P.diagram.extLeft v ∧ right.ports i = P.diagram.extRight v

namespace Printer
variable (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (a : Atlas P.Occupied P.grid.Seam m d h) (π : Palette a w q)
  (β : P.Occupied ⊕ ℕ → K) (R₀ : Reference J I N P.Occupied P.grid.Seam Z X)
  (G : Record F r₀ t₀ P.Occupied P.grid.Seam K N)
  (hm : Matches R₀.world β s G) (index : ∀ v, Y.state v ↪ ℕ) (size : P.Occupied → ℕ)
  (ext : P.Occupied → Option N → Bool → ℕ) (old : P.V ↪ B m)
  (data : U.rows.obj) (status : (Children.Header m d).obj)

def faces (v : P.Occupied) : Face F r₀ t₀ q K N :=
  ⟨ext v, π.mark v, G.tile π.edge (catalog size β s) v⟩

structure Signal : Prop where
  radius : 2 ≤ w
  source : Q.src = a.src
  target : Q.dst = a.dst
  layout : ∃ c, s.Layout a.src a.dst c
  distinct : Distinct (a.near 1) s β
  location : ∀ v, a.coord v = (old v.val.1, cellIndex h v.val.2)
  parents : Children.Shows P.adj old (a.graph, status)
  graph : ∀ i, (data i).1 = a.graph i
  read : ∀ i, HEq (U.menu ((data i.1).2 i.2)) (a.fill (faces (s := s) a π β G size ext) i)
  exterior : ∀ i b, cond b (right.ports i).length (left.ports i).length = ext i.1 (hm.row i).name b
  hi : ∀ v x y z, R₀.key v (Q.init x y z) = index v (z v)
  he : ∀ i b c z, R₀.ext (Layout.item s.scene.cell i).label.name (Q.init b c z) =
    ((left.ports i).map (bits x b), (right.ports i).map (bits y c))
  sel : ∀ v, (Y.width v, Order.decode _ _ (Y.code v) (Sum.inl ∘ index v)) =
    Key.info t₀ (.inl (size v))

end Printer
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

structure Physical where
  labels : Marking (Key.share s Q) (Fin q) (Number D k) K
  rules : Order.Rules (Key.share s Q)
  face : P.Occupied → Face F (M * r) (M * t) q K N
  aligned : Aligned π U.positive labels rules face
  wire : CircuitMap π G labels old U.degree
  location : ∀ i, a.coord i = (old (G.site i).1, cellIndex h (G.site i).2)
  parents : Children.Shows P.adj old (a.graph, status)
  steer : G.steer = parents.steer U.degree
  received : U.Receives data a face
  range : ∀ i, cost s.scene.cell s.scene.level i < 2 ^ z

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

abbrev term := ((G.layout U.dyadic U.large p j)).ordered (G.exposed U.dyadic U.large p j) U.pos (B.rules.script p j)
def select := (B.labels.select a.coord _ B.range).relabel U.pack
abbrev record := U.advance data status (B.select.write p)
abbrev host (_ : U.Physical G π old data status) := Children.host old U.slot
abbrev idx (_ : U.Physical G π old data status) := Children.idx old U.slot a.graph
abbrev vertex := Compass.vertex (U := U.engine) (G := G) U.dyadic U.large p j B.host (cellIndex h).toEmbedding
abbrev child (_ : U.Physical G π old data status) (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) := lift Prod.snd (((G.layout U.dyadic U.large p j)).place v).1
abbrev lensAt (i : Coloring.B m × Coloring.B h) := lens a B.face (B.aligned.ballots B.range p) i

omit [Finite K] in
theorem score (c : U.selectors.obj) : U.score data c = (B.select.read c).elim 0 Layout.Profile.sign :=
  (B.received.score c).trans (B.aligned.score B.range (U.ballots c))

omit [Field F] [Finite K] in
theorem ballots : U.ballots (B.select.write p) = B.aligned.ballots B.range p :=
  funext fun _ => U.ballot.symm_apply_apply _

theorem address (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) :
    U.split (B.vertex p v).1 = ((a.coord (((Key.share s Q)).home (root v))).1, U.slot (B.child p v)) ∧
      (B.vertex p v).2.1 = (a.coord (((Key.share s Q)).home (root v))).2 := by
  have e := Compass.home_eq (G := G) U.dyadic U.large p j v
  rw [B.location, ← e]
  exact ⟨Children.host_split old U.slot _, rfl⟩

omit [Finite K] in
theorem color (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : lift (Prod.mk (π.mark (((Key.share s Q)).home (root v)))) (B.child p v) =
    lift B.labels.spot v := by
  cases v with
  | inl v => exact congrArg Sum.inl (B.wire.slot v).symm
  | inr v => exact congrArg (fun w => Sum.inr (w, v.2)) (B.wire.slot v.1).symm

omit [Finite K] in
theorem active (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) :
    U.send (B.lensAt p (a.coord (((Key.share s Q)).home (root v)))) (B.child p v) =
      some ((B.labels.names p j u (G.layout U.dyadic U.large p j) B.idx).star (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u) v) := by
  let x := ((Key.share s Q)).home (root v)
  rw [send, B.aligned.page, Option.bind_some]
  refine B.wire.emit U.dyadic U.large U.slot p j u B.rules v _ rfl ?_ ?_ ?_
  · exact B.aligned.observes (B.aligned.ballots B.range p) x
  · change lift (Prod.mk (B.labels.mark x)) _ = _
    rw [B.aligned.mark]
    exact B.color p v
  · exact congrArg (wiring U.dyadic U.large U.chunks U.degree U.slot)
      (tones π B.face _ B.aligned.color x)

omit [Finite K] in
theorem active_only (i : Coloring.B m × Coloring.B h) (c : U.part) (h : (U.send (B.lensAt p i) c).isSome) :
    ∃ v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n)), a.coord (((Key.share s Q)).home (root v)) = i ∧ B.child p v = c := by
  by_cases hi : i ∈ Set.range a.coord
  swap
  · simp [send, lensAt, Lens.page, center, a.fill_away _ hi] at h
  obtain ⟨v, rfl⟩ := hi
  rw [send, B.aligned.page, Option.bind_some] at h
  obtain ⟨w, hw, hc⟩ := B.labels.emit_live B.rules p j u v _ rfl h
  refine ⟨w, congrArg a.coord hw, ?_⟩
  rw [← B.color p w] at hc
  have ee (i : Fin q) (x : U.part) : lift Prod.snd (lift (Prod.mk i) x) = x := by cases x <;> rfl
  exact (ee _ _).symm.trans ((congrArg (lift Prod.snd) hc).trans (ee _ _))

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K N X Z J I : Type} [Field F] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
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

omit [Field F] in
theorem physical (G₀ : (Key.share s Q).Geo P k) (hs : ∀ i, G₀.site i = i.val)
    (hf : G₀.frozen = (fun i => (item s.scene.cell i).label.role = .collector)) (hg : G₀.steer = H.parents.steer U.degree)
    (hz : ∀ i, cost s.scene.cell s.scene.level i < 2 ^ z) :
    ∃ B : U.Physical G₀ π old data status, B.rules.left = left ∧ B.rules.right = right := by
  obtain ⟨c, hc⟩ := H.layout
  obtain ⟨L, hl, hr, ht, he⟩ := Key.intrinsic index hm left right H.hi H.he
  let W := marking s Q a π β G₀.count H.source H.target H.radius hc H.distinct
  let f := faces (s := s) a π β G size ext
  have ep : W.edge = π.edge := by
    funext i
    change (π.mark (Q.src i), π.mark (Q.dst i)) = _
    rw [H.source, H.target]; rfl
  have hn (i : Place s.scene.cell) : W.number i = number U.positive i.2.val (hm.row i).role := by
    have e := (hm.represents i).role
    change (decide ((item s.scene.cell i).label.role = .collector), _) = _
    unfold number
    refine Prod.ext ?_ (Fin.ext (Nat.mod_eq_of_lt (i.2.isLt.trans_le (G₀.count i.1))).symm)
    rw [e]
  have near (i) : a.near 1 (Q.src i) (Q.dst i) := by rw [H.source, H.target]; exact a.near_edge i
  have ha : Aligned π U.positive W L f := by
    refine ⟨H.radius, rfl, fun _ => rfl, near, ?_, ?_, ?_⟩
    · intro i
      change ofBody (G.body π.edge i) (W.mark i) _ = _
      rw [← ep]
      exact ofBody_eq hm W _ hn i
    · intro i; exact (footprint hm W rfl i).symm
    · intro p i
      change ofTile ⟨G.body π.edge i, catalog size β s i⟩ (W.mark i) _ _ _ = _
      rw [← ep]
      apply ofTile_eq hm W rfl L size _ ext p hn
      · rw [hl, hr]; exact H.exterior
      · exact he
      · unfold Order.Rules.signal
        rw [ht]
        exact Key.symbol_info index size H.sel _
  have loc (i) : a.coord i = (old (G₀.site i).1, cellIndex h (G₀.site i).2) := by rw [hs, H.location]
  have ac : CircuitMap π G₀ W old U.degree := by
    refine ⟨fun i => congrArg Prod.fst (loc i), ?_, ?_, near, H.radius⟩
    · rintro ((i|v|v)|(v|v))
      · change (_, Sum.inl _) = (_, Sum.inl (decide (G₀.frozen i), _))
        rw [hf]
        dsimp only [W, marking, coordinate, Sharing.home]
        congr!
      all_goals rfl
    · intro v l; rw [hg]; rfl
  exact ⟨⟨W, L, f, ha, ac, loc, H.parents, hg, ⟨H.graph, fun i => eq_of_heq (H.read i)⟩, hz⟩, hl, hr⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

theorem read_eq (i : U.engine.scheme.Vtx) :
    U.read (((B.record p).1 i.1).2 i.2.1) = Function.extend U.slot
      (U.send (B.lensAt p ((U.split i.1).1, i.2.1))) (fun _ => none) (U.split i.1).2 := by
  have he := B.received.read_at status (B.select.write p) i.1 i.2.1
  rw [B.ballots] at he
  exact he

theorem read_active (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : U.read (((B.record p).1 (B.vertex p v).1).2 (B.vertex p v).2.1) =
    some ((B.labels.names p j u (G.layout U.dyadic U.large p j) B.idx).star (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u) v) := by
  rw [B.read_eq, (B.address p v).1, (B.address p v).2, U.slot.injective.extend_apply]
  exact B.active p v

theorem read_inactive (i : U.engine.scheme.Vtx) (hi : i ∉ Set.range (B.vertex p)) :
    U.read (((B.record p).1 i.1).2 i.2.1) = none := by
  rw [B.read_eq]
  by_cases he : (U.split i.1).2 ∈ Set.range U.slot
  swap
  · exact Function.extend_apply' _ _ _ he
  obtain ⟨c, hc⟩ := he
  rw [← hc, U.slot.injective.extend_apply]
  by_contra hne
  obtain ⟨v, hv, ht⟩ := B.active_only p _ _ (Option.isSome_iff_ne_none.mpr hne)
  obtain ⟨h₁, h₂⟩ := B.address p v
  rw [hv, ht, hc] at h₁
  rw [hv] at h₂
  refine hi ⟨v, Prod.ext (U.split.injective h₁) (Prod.ext h₂ ?_)⟩
  exact Fin.eq_zero i.2.2 |>.symm

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

theorem record_header :
    (((U.template)).nav (B.record p), fun i => ((((U.template)).live (B.record p) i, ((U.template)).frozen (B.record p) i), ((U.template)).flags (B.record p) i)) = (Children.graph U.slot U.dyadic U.large U.chunks U.degree (a.graph, status)) := by
  change Children.graph U.slot U.dyadic U.large U.chunks U.degree
    (Children.tape (U.update data status (B.select.write p))) = _
  rw [B.received.tape]

theorem nav_at (x y : Host P.V M D k n) (hy : y ∈ (((G.tree U.dyadic U.large))).adj x) :
    ((U.template)).nav (B.record p) (B.host x) (B.idx x y) = B.host y := by
  have he := congrArg Prod.fst (B.record_header p)
  change ((U.template)).nav (B.record p) = ((Children.graph U.slot U.dyadic U.large U.chunks U.degree (a.graph, status))).1 at he
  rw [he]
  exact (Children.used_column U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer x y hy).1

omit [Finite K] in
theorem charge (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : (((B.term p))).charge v = (((B.term p))).diagram.arity v + (u : ℝ) := by
  have h := (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u).drawing.arity v
  exact congrArg (fun i : ℕ => (i : ℝ) + u) h.symm

variable (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

def frame : Frame U.engine ((B.record p)).1 (B.labels.names p j u (G.layout U.dyadic U.large p j) B.idx) (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u) u where
  vertex := B.vertex p
  pos := U.pos
  width i := Diagram.dvd_padWidth U.pos _
  bound i := hw i.1
  active v := by
    change ((U.read _).map _).getD _ = _
    rw [B.read_active]
    rfl
  inactive v hv := by
    change ((U.read _).map _).getD _ = _
    rw [B.read_inactive p v hv]
    rfl
  address t i := by
    let x := ((G.layout U.dyadic U.large p j)).place (side (((G.layout U.dyadic U.large p j)).pad u).route.net t i)
    let y := ((G.layout U.dyadic U.large p j)).place (side (((G.layout U.dyadic U.large p j)).pad u).route.net (!t) i)
    have he : x.2 = y.2 ∧ y.1 ∈ (((G.tree U.dyadic U.large))).adj x.1 := by
      have hi := (((G.layout U.dyadic U.large p j)).pad u).edges i
      have hp (v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : (((G.layout U.dyadic U.large p j)).pad u).place v = ((G.layout U.dyadic U.large p j)).place v := by cases v <;> rfl
      simp only [Layout.Fanout.linked, hp] at hi
      unfold x y
      cases t
      · exact hi
      · exact ⟨hi.1.symm, (((G.tree U.dyadic U.large))).adj_symm hi.2⟩
    change (((U.template)).nav (B.record p) (B.host x.1) (B.idx x.1 y.1), cellIndex h x.2, (0 : Coloring.B 0)) =
      (B.host y.1, cellIndex h y.2, 0)
    rw [B.nav_at p _ _ he.2, he.1]
    rfl

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Rounds
open scoped Classical

variable {F K N : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g : ℕ} {W : ℝ} {P : Input F x y S.h D T R g W}
  {tape : S.format.obj} (U : Printer F K N S.m d S.h ℓ M r t q D k n u j z)
  (pres : S.Presentation tape P.diagram) (data : U.rows.obj) (status : (Children.Header S.m d).obj)
  (f : Val x → Val y → F) (σ : ℕ)

structure Release where
  I : Type
  [finite : Fintype I]
  select : Transcript.Selector I U.selectors.obj
  coeff : I → F
  term : I → LocalTerm F x y S.h u
  value : ∀ x y, ∑ i, coeff i * (term i).diagram.eval x y = f x y
  bound : ∀ i, Concentrated P (term i) (Input.terminalExponent g σ) n σ
  populated : ∀ i, Nonempty (term i).V
  valid : ∀ c, U.score data c = (select.read c).elim 0 coeff
  shows : ∀ i, U.template.Shows (U.advance data status (select.write i)) (term i)
  retains : ∀ i, Payload.Retains pres (shows i).pres U.split U.outer
  reciprocal : Fmt.Reciprocal (.vec S.h (.addr ℓ)) data

instance proofInstance076_1 : ProjectionType (@Release.finite) := @Release.finite

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Assembly
open scoped Classical
variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

private theorem exterior_left (v : G.V) (l : List (slots a))
    (hl : p.left.ports v = l) (i : Fin l.length) :
    let e := (H.presentation.boundary (.inl (l.get i))).val
    e.1 = H.exterior v false ∧ e.2.val = i.val := by
  subst l
  change let e := H.presentation.toSeating.ends (.inl (.inl (p.left.enum.get v i)))
         e.1 = H.exterior v false ∧ e.2.val = i.val
  rw [H.ends_eq, H.left]
  exact ⟨rfl, rfl⟩

private theorem exterior_right (v : G.V) (l : List (slots b))
    (hl : p.right.ports v = l) (i : Fin l.length) :
    let e := (H.presentation.boundary (.inr (l.get i))).val
    e.1 = H.exterior v true ∧ e.2.val = i.val := by
  subst l
  change let e := H.presentation.toSeating.ends (.inr (.inl (p.right.enum.get v i)))
         e.1 = H.exterior v true ∧ e.2.val = i.val
  rw [H.ends_eq, H.right]
  exact ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y S.h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N S.m d S.h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam S.m d S.h} (π : Palette a w q)
  (old : P.V ↪ B S.m) (data : U.rows.obj) (status : (Children.Header S.m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

theorem retains
    {record : U.engine.scheme.format.obj}
    {names : Names _ U.lane U.engine.d}
    (H : Frame U.engine record names (((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u) u)
    (hv : H.vertex = B.vertex p)
    {r₀ : S.format.obj} (portal : S.Presentation r₀ P.diagram)
    (keeps : Keeps Q B.rules.left B.rules.right portal a.coord) :
    Payload.Retains portal H.presentation U.split U.outer := by
  intro e
  obtain ⟨i, hloc, hleft, hright⟩ := keeps e
  let v : Node (Key.share s Q).Position (Sharing.radius k * n) := .inl (.inl (.inl i))
  have addr := B.address p v
  change U.split (B.vertex p v).1 = ((a.coord i.1).1, _) ∧ (B.vertex p v).2.1 = (a.coord i.1).2 at addr
  rw [hloc] at addr
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.vertex_eq, hv, addr.1]
  · rw [H.vertex_eq, hv, addr.2]
  · exact Fin.eq_zero _
  · exact H.exterior_left v _ hleft
  · exact H.exterior_right v _ hright

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

variable (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

def shows : ((U.template)).Shows (B.record p) ((B.term p)) where
  pres := (B.frame p hw).presentation
  host := B.host
  vertex v := by cases v <;> rfl
  directed := (B.frame p hw).directed
  uniform := by
    intro i
    apply (B.frame p hw).uniform
    rw [(B.frame p hw).presentation.wirePin_peer]
    rfl
  index := B.idx
  neighbor v z i l he := by
    refine ((B.frame p hw).neighbor v z i l he).trans ?_
    have hp (i : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n))) : (((B.term p))).frame.place i = ((G.layout U.dyadic U.large p j)).place i := by cases i <;> rfl
    rw [hp, hp]
    rfl
  live i := by
    have ht := Children.live U.slot U.dyadic U.large U.chunks U.degree B.parents i
    rw [← B.record_header p] at ht
    exact ht
  frozen v := by
    have ht := Children.fixed_slot U.slot U.dyadic U.large U.chunks U.degree
      (old:=old) (u:=(a.graph, status)) v
    rw [← B.record_header p] at ht
    exact ht.trans (Children.fixed_iff U.dyadic U.large G v)
  closed v j := by
    have ht := Children.closed U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer v j
    rw [← B.record_header p] at ht
    exact ht
  reciprocal := by
    have ht := Children.reciprocal U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer
    rw [← B.record_header p] at ht
    exact ht
  edge v z := by
    have ht := Children.edge U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer v z
    rw [← B.record_header p] at ht
    exact ht
  core v z := by
    have ht := Children.core U.slot U.dyadic U.large U.chunks U.degree G B.parents B.steer v z
    rw [← B.record_header p] at ht
    exact ht
  charge := B.charge p
  amount := by
    refine U.amount (r':=(B.record p)) (B.frame p hw).presentation _ (B.charge p) (fun _ _ => rfl)
      ?_ (B.read_inactive p)
    intro v
    exact Option.isSome_iff_exists.mpr ⟨_, B.read_active p v⟩

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

open Finset

omit [Finite K] in
theorem populated (hn : Nonempty P.V) : Nonempty (B.term p).V := by
  obtain ⟨v⟩ := hn
  exact ⟨.inl (v, .inr (.inl false))⟩

omit [Finite K] in
theorem value (a : Val x) (b : Val y) :
    ∑ p ∈ @Finset.univ _ (Input.FinalBounds.profileType s.scene.cell s.scene.level), p.sign * (B.term p).diagram.eval a b = ∑ i, s.value j (Q.init a b i) := by
  have he := G.sum_output U.dyadic U.large (e := s.scene.level) j U.pos a b
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro p _
    have h₀ := (G.layout U.dyadic U.large p j).eval_ordered (G.exposed U.dyadic U.large p j) U.pos (B.rules.script p j)
    have h₁ := (G.layout U.dyadic U.large p j).eval_finish (G.exposed U.dyadic U.large p j) U.pos
    exact congrArg (fun f => p.sign * f a b) (h₀.trans h₁.symm)
  · have ht := Key.sum_stack Y (M * t) s.hidden (Q.init a b) (s.scene.value j)
    refine Eq.trans ?_ (ht.trans ?_)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)

omit [Finite K] in
theorem concentrated {σ A : ℕ} (hc : Concentrated P (G.output U.dyadic U.large p j U.pos) A n σ) :
    Concentrated P (B.term p) A n σ :=
  (((G.layout U.dyadic U.large p j)).pad u).drawn_concentrated (G.exposed U.dyadic U.large p j) _ _ P hc

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place)
open scoped Classical

variable {F K N X Z J I : Type} [Field F] {x y : Wire} {S : Scheme F}
    {m d h ℓ M r t q D k n u j z T R g r₀ t₀ : ℕ} {W : ℝ}
    {P : Input F x y S.h D T R g W} {Y : Alphabet P.Occupied}
    {s : Stage F r₀ t₀ Z P.Occupied P.grid.Seam X}
    {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I (B S.k) P.Occupied P.grid.Seam Z X}
    {G : Record F r₀ t₀ P.Occupied P.grid.Seam K (B S.k)} {tape : S.format.obj}

def NamedKeeps (Q : Key.Source Y x y s) (left : Order.Exterior Q.left) (right : Order.Exterior Q.right)
    (hm : Matches R₀.world β s G) (p : S.Presentation tape P.diagram)
    (loc : P.Occupied ↪ B S.m × B S.h) : Prop :=
  ∀ e : slots x ⊕ slots y, let v := Packing.portEnd P.diagram e
    ∃ i : Place s.scene.cell, loc i.1 = ((p.vertex v).1, (p.vertex v).2.1) ∧
      left.ports i = P.diagram.extLeft v ∧ right.ports i = P.diagram.extRight v ∧
      (hm.row i).name = some (p.vertex v).2.2 ∧
      ∀ l, l.1 = i.1 → (hm.row l).name = (hm.row i).name → l = i

theorem NamedKeeps.keeps {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
    {hm : Matches R₀.world β s G} {p : S.Presentation tape P.diagram}
    {loc : P.Occupied ↪ B S.m × B S.h} (hp : NamedKeeps Q left right hm p loc) :
    Keeps Q left right p loc := by
  intro e
  obtain ⟨i, hl, h₁, h₂, _⟩ := hp e
  exact ⟨i, hl, h₁, h₂⟩

namespace Printer
variable (U : Printer F K N m d h ℓ M r t q D k n u j z)

def namesAt (x : B ℓ) :=
  (U.menu x).elim [] (fun c => c.tile.rows.map Entry.name)

def namedIndex (names : List (Option N)) (name : N) : ℕ :=
  if h : ∃ i : Fin names.length, names.get i = some name then h.choose.val else 0

def childFor (x : B ℓ) (name : N) : B U.childBits :=
  U.slot (.inl (.inl (true, ⟨namedIndex (U.namesAt x) name % D ^ k, Nat.mod_lt _ U.positive⟩)))

variable [Finite K] (V : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
  (pres : S.Presentation tape P.diagram) (data : V.rows.obj) (status : (Children.Header S.m d).obj)
  (f : Val x → Val y → F) (σ : ℕ)

structure NamedRelease extends V.Release pres data status f σ where
  nonzero : ∀ i, coeff i ≠ 0
  named : ∀ i e, let v := (pres.boundary e).val.1.1
    (V.split (((shows i).pres.boundary e).val.1.1.1)).2 = V.childFor ((data v.1).2 v.2.1) v.2.2

end Printer
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Coloring Assembly
open scoped Classical

variable {F : Type} [One F] {d e k : ℕ} (a : Outline d e k) (u : ℕ)
    (outer : Bool ↪ B e) (size : Option (B k) → Bool → ℕ) (x : Assembly.Pattern F d 0 e)

def Outline.revise : Assembly.Pattern F d 0 e where
  width _ := a.width u outer size
  peer _ := a.peer
  direction _ := a.direction
  value _ v := if h : a.live = true ∧ a.width u outer size = x.width 0 then
    x.value 0 (fun j i => v j (Fin.cast (congrFun h.2.symm j) i)) else 1

theorem Outline.revise_eq (h : a.Matches u outer size x) (hu : a.live = false → ∀ t, x.value 0 t = 1) :
    a.revise u outer size x = x := by
  obtain ⟨w, o, p, v⟩ := x
  have he (f : B 0 → B e → ℕ) : f = fun _ => f 0 :=
    funext fun i => congrArg f (Fin.eq_zero i)
  have ew : w = fun _ => a.width u outer size := (he w).trans (congrArg (fun g _ => g) h.width.symm)
  have ed : o = fun _ => a.direction := funext fun i => by rw [Fin.eq_zero i]; exact h.direction.symm
  have ep : p = fun _ => a.peer := funext fun i => by rw [Fin.eq_zero i]; exact h.peer.symm
  subst w o p
  unfold revise
  congr 1
  funext i t
  rw [Fin.eq_zero i]
  by_cases hl : a.live = true
  · simp [hl]
  · simpa [hl] using (hu (Bool.eq_false_iff.mpr hl) t).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly Geometry
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)

abbrev Outline := Geometry.Outline (Children.degree d U.childBits) U.spanBits S.k
abbrev Blueprint := B U.childBits → U.Outline S
abbrev planBits := indexBits (U.Outline S)
abbrev addressBits := S.ℓ + (U.labelBits + U.planBits S)
abbrev Ticket := B S.ℓ × B U.labelBits × U.Outline S

def ticket : U.Ticket S ↪ B (U.addressBits S) :=
  ((Function.Embedding.refl _).prodMap
    (((Function.Embedding.refl _).prodMap (indexCode (U.Outline S))).trans
      (Match.rowIndex _ _).symm.toEmbedding)).trans (Match.rowIndex _ _).symm.toEmbedding

def decodeTicket (i : U.Ticket S) :=
  i.2.2.revise u U.outer (S.extWidth i.1) (U.engine.decode i.2.1)

def chargeTicket (i : U.Ticket S) : ℝ :=
  if i.2.2.live then (∑ s, i.2.2.width u U.outer (S.extWidth i.1) s : ℕ) + (u : ℝ) else 0

abbrev revised : Assembly.Template F where
  scheme := {U.engine.scheme with
    ℓ := U.addressBits S
    decode := Function.extend (U.ticket S) (U.decodeTicket S) (fun _ => Star.vacant)}
  count := U.addressBits S
  load := Function.extend (U.ticket S) (U.chargeTicket S) (fun _ => 0)
  park _ := 0
  past _ := 0
  order := Equiv.refl _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer

open Coloring Assembly Rounds Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Node Sharing)
open scoped Classical

variable {F K N X Z : Type} [Field F] [Finite K] {x y : Wire} {m d h ℓ M r t q D k n u j z : ℕ}
  {T R g w : ℕ} {W : ℝ} {P : Input F x y h D T R g W}
  {Y : Alphabet P.Occupied} {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} (U : Printer F K N m d h ℓ M r t q D k n u j z)
  (G : (Key.share s Q).Geo P k) {a : Atlas P.Occupied P.grid.Seam m d h} (π : Palette a w q)
  (old : P.V ↪ B m) (data : U.rows.obj) (status : (Children.Header m d).obj)

namespace Physical
variable {U G π old data status} (B : U.Physical G π old data status)
  (p : Layout.Profile s.scene.cell s.scene.level)

variable (hw : ∀ i, Diagram.padWidth u (((Key.share s Q).backdrop.emitted p j).width i) / u ≤ U.cap)

theorem boundary_child (e : slots x ⊕ slots y) (i : Layout.Place s.scene.cell)
    (he : Sum.elim Q.left Q.right e = i) :
    (U.split ((B.shows p hw).pres.boundary e).val.1.1.1).2 =
      U.slot (.inl (.inl (true, Fin.castLE (G.count i.1) i.2))) := by
  let v : (Node (Sharing.Position (Key.share s Q)) (Sharing.radius k * n)) := .inl (.inl (.inl i))
  have hf : G.frozen i := by
    rw [← he]; cases e with
    | inl e => exact G.left e
    | inr e => exact G.right e
  have hp : Packing.portEnd (B.term p).diagram e = v := by
    refine ((((G.layout U.dyadic U.large p j)).routed (B.rules.script p j) u).drawing.exterior e).trans ?_
    rw [show v = .inl (.inl (.inl (Sum.elim Q.left Q.right e))) by rw [he]]
    cases e <;> rfl
  rw [Payload.owner, hp]
  change (U.split (B.vertex p v).1).2 = _
  rw [(B.address p v).1]
  change U.slot (.inl (.inl (decide (G.frozen i), _))) = _
  rw [decide_eq_true hf]

end Physical
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (y : U.template.format.obj)

structure Graph (V : Type) where
  host : V ↪ B ((U.template)).scheme.m
  adj : V → Finset V
  frozen : V → Prop
  index : V → V → B ((U.template)).scheme.d
  sym : ∀ v w, w ∈ adj v → v ∈ adj w
  separate : ∀ v w, w ∈ adj v → ¬(frozen v ∧ frozen w)
  live : ∀ i, ((U.template)).live y i = true ↔ i ∈ Set.range host
  fixed : ∀ v, ((U.template)).frozen y (host v) = true ↔ frozen v
  closed : ∀ v j, ((U.template)).nav y (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec ((U.template)).scheme.h (.addr ((U.template)).scheme.ℓ)) y.1
  edge : ∀ v w, w ∈ adj v ↔ ∃ j, ((U.template)).nav y (host v) j = host w ∧ (((U.template)).flags y (host v) j).1 = true
  core : ∀ v w, (w ∈ adj v ∧ ¬frozen v ∧ ¬frozen w) ↔
    ∃ j, ((U.template)).nav y (host v) j = host w ∧ (((U.template)).flags y (host v) j).2 = true
  indexed : ∀ v w j, ((U.template)).nav y (host v) j = host w → (((U.template)).flags y (host v) j).1 = true → j = index v w

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Sharing Trie)
open scoped Classical
variable {F K : Type} [Field F] [Finite K] {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g : ℕ} {x y : Wire} {W : ℝ} {P : Input F x y S.h D T R g W}
  (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
  {old : P.V ↪ B S.m} {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  {nav : B S.m → B d → B S.m} (A : Children.Shows P.adj old (nav, status))
  (hdata : ∀ i, (data i).1 = nav i) (hg : g ≤ D ^ k) (c : U.selectors.obj)

private def blank : Alphabet Empty where
  state _ := Unit
  width _ := 0
  code i := i.elim

private def places (M : ℕ) (P : Input F x y S.h D T R g W) :
    P.V → Surface.Cell F (M * 0) (M * 0) Unit Empty Unit :=
  fun _ => ⟨[], [⟨0, 0, 0, (), fun _ _ _ => 1⟩]⟩

private def site (M : ℕ) (P : Input F x y S.h D T R g W) : Sharing (places M P) x y blank where
  src i := i.elim
  dst i := i.elim
  meets _ i := i.1.elim
  seen _ := ∅
  reads _ := ∅
  within _ := Finset.Subset.rfl
  present i := i.elim
  connected i := i.elim
  left i := ⟨(P.place (Packing.portEnd P.diagram (.inl i))).1, ⟨0, by simp [places]⟩⟩
  right i := ⟨(P.place (Packing.portEnd P.diagram (.inr i))).1, ⟨0, by simp [places]⟩⟩
  param _ _ _ := ()
  locality _ _ _ _ _ _ _ _ _ _ := rfl

private def layout : (site M P).Geo P k where
  site := ⟨fun i => (i, 0), fun _ _ e => congrArg Prod.fst e⟩
  near i := i.elim
  count _ := U.positive
  chunks := U.chunks
  degree := hg
  frozen _ := True
  left _ := trivial
  right _ := trivial
  steer := A.steer U.degree

abbrev graphTree : Trie (Bench P.V M D k) (Sharing.radius k * n) :=
  (layout U A hg).tree U.dyadic U.large

include hdata in
private theorem header :
    (((U.template)).nav (U.advance data status c), fun i => ((((U.template)).live (U.advance data status c) i, ((U.template)).frozen (U.advance data status c) i), ((U.template)).flags (U.advance data status c) i)) = (Children.graph U.slot U.dyadic U.large U.chunks U.degree (nav, status)) := by
  change Children.graph _ _ _ _ _ (Children.tape (U.update data status c)) = _
  have eq : Children.tape (U.update data status c) = (nav, status) := Prod.ext (funext hdata) rfl
  rw [eq]

include A hg in
omit [Finite K] in
private theorem indexed (v w : (Host P.V M D k n)) (i : B (Children.degree d U.childBits))
    (he : ((Children.graph U.slot U.dyadic U.large U.chunks U.degree (nav, status))).1 ((Children.host old U.slot) v) i = (Children.host old U.slot) w) (hf : ((((Children.graph U.slot U.dyadic U.large U.chunks U.degree (nav, status))).2 ((Children.host old U.slot) v)).2 i).1 = true) :
    i = (Children.idx old U.slot nav) v w := by
  have h : Children.used U.slot U.dyadic U.large U.chunks U.degree (u:=(nav, status)) ((Children.host old U.slot) v) i := by
    by_contra hn
    rw [(Children.spare U.slot U.dyadic U.large U.chunks U.degree _ _ hn).2] at hf
    cases hf
  obtain ⟨z, hz, rfl⟩ := (Children.columns U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl v i).mp h
  have h' := (Children.used_column U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl v z hz).1
  exact congrArg ((Children.idx old U.slot nav) v) (((Children.host old U.slot)).injective (h'.symm.trans he))

def graph : Graph S U (U.advance data status c) (Host P.V M D k n) where
  host := (Children.host old U.slot)
  adj := ((graphTree U A hg)).adj
  frozen := ((graphTree U A hg)).fixed
  index := (Children.idx old U.slot nav)
  sym _ _ := ((graphTree U A hg)).adj_symm
  separate _ _ := ((graphTree U A hg)).separate
  live i := by
    have he := Children.live U.slot U.dyadic U.large U.chunks U.degree A i
    rw [← header U hdata c] at he
    exact he
  fixed v := by
    have he := Children.fixed_slot U.slot U.dyadic U.large U.chunks U.degree
      (old:=old) (u:=(nav, status)) v
    rw [← header U hdata c] at he
    exact he.trans (Children.fixed_iff U.dyadic U.large ((layout U A hg)) v)
  closed v j := by
    have he := Children.closed U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl v j
    rw [← header U hdata c] at he
    exact he
  reciprocal := by
    have he := Children.reciprocal U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl
    rw [← header U hdata c] at he
    exact he
  edge v w := by
    have he := Children.edge U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl v w
    rw [← header U hdata c] at he
    exact he
  core v w := by
    have he := Children.core U.slot U.dyadic U.large U.chunks U.degree ((layout U A hg)) A rfl v w
    rw [← header U hdata c] at he
    exact Finset.mem_filter.symm.trans he
  indexed v w i := by
    have he := indexed U A hg v w i
    rw [← header U hdata c] at he
    exact he

variable {σ : ℕ} (hk : k = Sharing.allocation g σ)

include U A hg hk in
omit [Finite K] in
theorem graph_cells : Fintype.card (Host P.V M D k n) ≤ D ^ (Input.terminalExponent g σ) * Fintype.card P.V := by
  have hi := (((layout U A hg))).host_count U.large
  have hb := (Layout.Fanout.host_bound (c:=Sharing.radius k) (ℓ:=σ)
    (C:=Input.terminalExponent g σ) U.dyadic U.large (by rw [hk]; rfl)).1
  unfold Host
  rw [Layout.node_count]
  exact (Nat.mul_le_mul_left _ hi).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb)

include hk in
theorem graph_fullDegree (v : (Host P.V M D k n)) : ((((graph U A hdata hg c))).adj v).card ≤ D ^ (Input.terminalExponent g σ) :=
  (((graphTree U A hg)).degree v).trans (Layout.Fanout.host_bound (ℓ:=σ) U.dyadic U.large (by rw [hk]; rfl)).2.2

theorem graph_coreDegree (v : (Host P.V M D k n)) :
    (((((graph U A hdata hg c))).adj v).filter (fun w => ¬(((graph U A hdata hg c))).frozen v ∧ ¬(((graph U A hdata hg c))).frozen w)).card ≤ 3 :=
  ((graphTree U A hg)).core_degree v

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Surface Surface.Local Coloring
open scoped Classical

variable {F K N X Z J I V E : Type} {r t : ℕ} {β : V ⊕ ℕ → K}
    {R₀ : Reference J I N V E Z X} {G : Record F r t V E K N}
    {s : Stage F r t Z V E X} (hm : Matches R₀.world β s G)

theorem named_index (i : Layout.Place s.scene.cell) (n : N) (hn : (hm.row i).name = some n)
    (hu : ∀ l, l.1 = i.1 → (hm.row l).name = (hm.row i).name → l = i) :
    namedIndex ((G.rows i.1).map Entry.name) n = i.2.val := by
  let names := (G.rows i.1).map Entry.name
  have len : names.length = (s.scene.cell i.1).stations.length :=
    (List.length_map ..).trans (hm.rows i.1).length_eq.symm
  have he (j : Fin names.length) : names.get j = (hm.row ⟨i.1, Fin.cast len j⟩).name := by
    simp only [names, List.get_eq_getElem, List.getElem_map, Matches.row, Fin.val_cast]
  have hex : ∃ j : Fin names.length, names.get j = some n := by
    exact ⟨Fin.cast len.symm i.2, (he _).trans hn⟩
  change namedIndex names n = _
  rw [namedIndex, dite_eq_left hex]
  exact congrArg (fun l : Layout.Place s.scene.cell => l.2.val)
    (hu ⟨i.1, Fin.cast len hex.choose⟩ rfl ((he _).symm.trans (hex.choose_spec.trans hn.symm)))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)

abbrev Matrix := B S.m → B S.h → U.Blueprint S
abbrev Actors := U.template.scheme.Vtx

def localAt (A : U.Matrix S) (v : U.Actors S) := A (U.split v.1).1 v.2.1 (U.split v.1).2
def originalAt (x : S.format.obj) (v : U.Actors S) := (x (U.split v.1).1).2 v.2.1
def printedAt (y : U.template.format.obj) (v : U.Actors S) := (y.1 v.1).2 v.2.1

def held (x : B S.ℓ) (i : B S.k) : Bool :=
  decide (∃ b, S.extWidth x (some i) b ≠ 0)

def nameOf (x : B S.ℓ) (data : B ℓ) (child : B U.childBits) : Option (B S.k) :=
  if h : ∃ i, held S x i = true ∧ U.childFor data i = child then some h.choose else none

def centerLabel (v : B U.labelBits) :=
  ((Surface.Local.Design.number U.window).symm ((Match.rowIndex U.window.width U.childBits) v).1 0 0).1

def original (x : B S.ℓ) (y : B U.labelBits) : U.Outline S :=
  Geometry.Outline.read (U.read y).isSome
    (U.nameOf S x (U.centerLabel S y) ((Match.rowIndex _ _) y).2) (U.engine.decode y)

def centerAt (i : B S.m) (t : B S.h) (c : B U.childBits) : U.Actors S :=
  (U.split.symm (i, c), t, 0)

variable (x : S.format.obj) (y : U.template.format.obj)

def canonical : U.Matrix S :=
  fun i t c => U.original S ((x i).2 t) (U.printedAt S y (U.centerAt S i t c))

def atTicket (A : U.Matrix S) (v : U.Actors S) : U.Ticket S :=
  (U.originalAt S x v, U.printedAt S y v, U.localAt S A v)

def overlay (A : U.Matrix S) : (U.revised S).format.obj :=
  let label i j := U.ticket S (U.atTicket S x y A (i, j, 0))
  (fun i => ((y.1 i).1, label i), fun i => ((y.2 i).1, (y.2 i).2.1, label i))

variable (A : U.Matrix S) (v : U.Actors S)

theorem pattern_overlay :
    (U.revised S).scheme.pattern (U.overlay S x y A).1 v = U.decodeTicket S (U.atTicket S x y A v) :=
  (U.ticket S).injective.extend_apply (U.decodeTicket S) (fun _ => Star.vacant) (U.atTicket S x y A v)

theorem load_overlay :
    (U.revised S).load ((U.revised S).counter (U.overlay S x y A) v.1 v.2.1) =
      U.chargeTicket S (U.atTicket S x y A v) :=
  (U.ticket S).injective.extend_apply (U.chargeTicket S) (fun _ => 0) (U.atTicket S x y A v)

theorem local_center (i t c) : U.localAt S A (U.centerAt S i t c) = A i t c := by
  simp only [localAt, centerAt, Equiv.apply_symm_apply]

theorem original_center (i t c) : U.originalAt S x (U.centerAt S i t c) = (x i).2 t := by
  simp only [originalAt, centerAt, Equiv.apply_symm_apply]

theorem local_canonical :
    U.localAt S (U.canonical S x y) v = U.original S (U.originalAt S x v) (U.printedAt S y v) := by
  simp only [localAt, canonical, originalAt, printedAt, centerAt, Prod.mk.eta, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Coloring Assembly
open scoped Classical

variable {F : Type} [Field F] {m h k d e : ℕ}

private abbrev Vertex (m h k : ℕ) := B m × B h × B k
private abbrev PinFromBoardEval (P : Vertex m h k → Assembly.Pattern F d k e) :=
  Σ t : Vertex m h k × B e, Fin ((P t.1).width t.1.2.2 t.2)

private def contraction {I : Type} (P : Vertex m h k → Assembly.Pattern F d k e)
    (nav : B m → B d → B m) (bd : I → PinFromBoardEval P) (input : I → Bool) : F :=
  let peer (t : Vertex m h k × B e) := ((P t.1).peer t.1.2.2 t.2).map
    fun z => ((nav t.1.1 z.1, t.1.2.1, z.2.1), z.2.2)
  ∑ a : PinFromBoardEval P → Bool, if (∀ i, a (bd i) = input i) ∧
      (∀ t s : PinFromBoardEval P, peer t.1 = some s.1 ∧ t.2.val = s.2.val → a t = a s)
    then ∏ v, (P v).value v.2.2 (fun i j => a ⟨(v, i), j⟩) else 0

private theorem presented {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (a : Val x) (b : Val y) :
    G.eval a b = contraction (S.pattern r) (fun i => (r i).1)
      (fun i => (p.boundary i).val) (Sum.elim (bits x a) (bits y b)) := by
  rw [← p.eval]
  have hc (z : S.Pin r → Bool) :
      (∀ t : S.exposed r, z t.val = p.exterior a b t) ↔
      ∀ i, z (p.boundary i).val = Sum.elim (bits x a) (bits y b) i := by
    constructor
    · intro h i
      exact (h _).trans (p.exterior_boundary a b i)
    · intro h q
      obtain ⟨i, rfl⟩ := p.boundary.surjective q
      exact (h i).trans (p.exterior_boundary a b i).symm
  simp only [Scheme.eval, Scheme.Agrees, hc, contraction, Scheme.Joins, Scheme.peer,
    Scheme.table, Scheme.port, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro z _
  congr

private theorem invariant {I : Type} {P Q : Vertex m h k → Assembly.Pattern F d k e}
    (nav : B m → B d → B m) (f : I → PinFromBoardEval P) (g : I → PinFromBoardEval Q) (input : I → Bool)
    (hp : P = Q) (hs : ∀ i, (f i).1 = (g i).1) (hi : ∀ i, (f i).2.val = (g i).2.val) :
    contraction P nav f input = contraction Q nav g input := by
  subst Q
  have he : f = g := by
    funext i
    refine Sigma.ext (hs i) ((Fin.heq_ext_iff ?_).mpr (hi i))
    rw [hs i]
  rw [he]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S)
    {a b : Wire} {G G' : Diagram F a b}

theorem eval_overlay (p : U.template.scheme.Presentation y.1 G)
    (p' : (U.revised S).scheme.Presentation (U.overlay S x y A).1 G')
    (hp : ∀ v, U.template.scheme.pattern y.1 v =
      (U.revised S).scheme.pattern (U.overlay S x y A).1 v)
    (hs : ∀ i, (p.boundary i).val.1 = (p'.boundary i).val.1)
    (hi : ∀ i, (p.boundary i).val.2.val = (p'.boundary i).val.2.val) :
    G.eval = G'.eval := by
  funext c d
  rw [Geometry.presented p, Geometry.presented p']
  exact Geometry.invariant _ _ _ _ (funext hp) hs hi

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj)

theorem pattern_canonical (v : U.Actors S)
    (h : (U.localAt S (U.canonical S x y) v).Matches u U.outer (S.extWidth (U.originalAt S x v))
      (U.engine.decode (U.printedAt S y v))) :
    U.template.scheme.pattern y.1 v =
      (U.revised S).scheme.pattern (U.overlay S x y (U.canonical S x y)).1 v := by
  rw [U.pattern_overlay]
  symm
  apply Geometry.Outline.revise_eq _ _ _ _ _ h
  intro hh
  rw [U.local_canonical] at hh
  have he : U.read (U.printedAt S y v) = none := by
    cases hp : U.read (U.printedAt S y v) <;> simp [original, Geometry.Outline.read, hp] at hh ⊢
  have hd : U.engine.decode (U.printedAt S y v) = Star.vacant := by simp [engine, he]
  rw [hd]
  exact fun _ => rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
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

omit [Finite K] in
include H in
theorem injection (keeps : NamedKeeps Q left right hm pres a.coord) (hd : pres.Directed)
    (count : ∀ i, (s.scene.cell i).stations.length ≤ D ^ k) (v : B S.m) (w : B S.h) :
    Set.InjOn (U.childFor ((data v).2 w)) {i | held S ((tape v).2 w) i = true} := by
  have witness (i) (hi : held S ((tape v).2 w) i = true) :
      ∃ l : Place s.scene.cell, a.coord l.1 = (v, w) ∧ (hm.row l).name = some i ∧
        U.childFor ((data v).2 w) i = U.slot (.inl (.inl (true, Fin.castLE (count l.1) l.2))) := by
    obtain ⟨b, hb⟩ := of_decide_eq_true hi
    obtain ⟨e, he, _⟩ := (pres.extWidth_ne_zero hd (v, w, i) b).mp hb
    obtain ⟨l, hc, _, _, hn, hu⟩ := keeps e
    rw [Payload.owner] at he
    rw [he] at hc hn
    refine ⟨l, hc, hn, ?_⟩
    have hs := eq_of_heq (H.read (a.coord l.1))
    rw [Atlas.fill_at, hc] at hs
    have hx : namedIndex (U.namesAt ((data v).2 w)) i = l.2.val := by
      rw [namesAt, hs, Option.elim_some]
      exact named_index hm l i hn hu
    unfold childFor
    exact congrArg (fun j => U.slot (.inl (.inl (true, j))))
      (Fin.ext (by simp only [Fin.val_castLE, hx, Nat.mod_eq_of_lt (l.2.isLt.trans_le (count l.1))]))
  intro i hi j hj he
  obtain ⟨⟨p, x⟩, hp, hx, h⟩ := witness i hi
  obtain ⟨⟨l, y⟩, hl, hy, h'⟩ := witness j hj
  have eq : p = l := a.coord.injective (hp.trans hl.symm)
  subst l
  have eq := U.slot.injective (h.symm.trans (he.trans h'))
  have hu : x = y := Fin.castLE_injective (count p) (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj eq))).2
  subst y
  exact Option.some.inj (hx.symm.trans hy)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer.Signal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Coloring Assembly
open scoped Classical

variable {d e k w : ℕ}
structure Blueprint.Register (a : Blueprint w d e k) (outer : Bool ↪ B e)
    (eligible : B k → Bool) (live fixed : B w → Bool) : Prop where
  live : ∀ i, (a i).live = true → live i = true
  vacant : ∀ i, (a i).live = false → a i = Outline.empty
  cover : ∀ j, eligible j = true → ∃! i, (a i).name = some j
  named : ∀ i j, (a i).name = some j → eligible j = true ∧ fixed i = true ∧ (a i).live = true
  outer : ∀ i, (a i).name.isSome → ∀ b, (a i).peer (outer b) = none ∧ (a i).direction (outer b) = b

def Outline.Contact (a b : Outline d e k) (j : B d) (flag : Bool) (reverse : B d → Bool) : Prop :=
  ∀ i l, a.peer i = some (j, 0, l) → flag = true ∧ a.live = true ∧ b.live = true ∧
    a.direction i ≠ b.direction l ∧ ∃ t, reverse t = true ∧ b.peer l = some (t, 0, i)

def Blueprint.find (a : Blueprint w d e k) (name : B k) : B w :=
  if h : ∃ i, (a i).name = some name then h.choose else 0

theorem Blueprint.Register.find {a : Blueprint w d e k} {outer elig live fixed}
    (h : a.Register outer elig live fixed) {j i} (hi : (a i).name = some j) : a.find j = i := by
  obtain ⟨w, _, hu⟩ := h.cover j (h.named i j hi).1
  have he : ∃ i, (a i).name = some j := ⟨i, hi⟩
  rw [Blueprint.find, dite_eq_left he]
  exact (hu _ he.choose_spec).trans (hu _ hi).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical
variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S)

def childLive (i : B S.m) (c : B U.childBits) := U.template.live y (U.split.symm (i, c))
def childFixed (i : B S.m) (c : B U.childBits) := U.template.frozen y (U.split.symm (i, c))

def registered := ∀ i t, Geometry.Blueprint.Register (A i t) U.outer (held S ((x i).2 t))
  (U.childLive S y i) (U.childFixed S y i)

def linked := ∀ v b i,
  let w := U.template.nav y v i
  Geometry.Outline.Contact (U.localAt S A (v, b, 0)) (U.localAt S A (w, b, 0)) i
    (U.template.flags y v i).1 (fun j => decide (U.template.nav y w j = v))

def Valid := U.registered S x y A ∧ U.linked S y A

def destination (v : S.Vtx) : U.Actors S :=
  U.centerAt S v.1 v.2.1 (Geometry.Blueprint.find (A v.1 v.2.1) v.2.2)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S)

theorem width_overlay (v : U.Actors S) (i : B U.spanBits) :
    ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i) = (U.localAt S A v).width u U.outer (S.extWidth (U.originalAt S x v)) i := by
  unfold Scheme.width
  rw [U.pattern_overlay]
  rfl

theorem direction_overlay (v : U.Actors S) (i : B U.spanBits) :
    ((Template.scheme (U.revised S))).direction (Prod.fst (U.overlay S x y A)) (v, i) = (U.localAt S A v).direction i := by
  unfold Scheme.direction
  rw [U.pattern_overlay]
  rfl

theorem peer_overlay (v : U.Actors S) (i : B U.spanBits) :
    ((Template.scheme (U.revised S))).peer (Prod.fst (U.overlay S x y A)) (v, i) = ((U.localAt S A v).peer i).map
      (fun a => ((U.template.nav y v.1 a.1, v.2.1, a.2.1), a.2.2)) := by
  unfold Scheme.peer
  rw [U.pattern_overlay]
  rfl

theorem overlay_link (hl : U.linked S y A) (v w : U.Actors S) (i l : B U.spanBits)
    (he : ((Template.scheme (U.revised S))).peer (Prod.fst (U.overlay S x y A)) (v, i) = some (w, l)) :
    ∃ a, (U.localAt S A v).peer i = some (a, 0, l) ∧
      U.template.nav y v.1 a = w.1 ∧ (U.template.flags y v.1 a).1 = true ∧
      ((Template.scheme (U.revised S))).peer (Prod.fst (U.overlay S x y A)) (w, l) = some (v, i) ∧ ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i) = u ∧ ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (w, l) = u ∧
      ((Template.scheme (U.revised S))).direction (Prod.fst (U.overlay S x y A)) (v, i) ≠ ((Template.scheme (U.revised S))).direction (Prod.fst (U.overlay S x y A)) (w, l) := by
  rcases v with ⟨v, b, s⟩
  have hs : s = 0 := Fin.eq_zero s
  subst s
  rw [U.peer_overlay] at he
  obtain ⟨⟨a, c, j'⟩, hp, hw⟩ := Option.map_eq_some_iff.mp he
  have hc : c = 0 := Fin.eq_zero c
  subst c
  obtain ⟨hww, hh⟩ := Prod.mk.inj hw
  change j' = l at hh
  subst l
  change (U.template.nav y v a, b, 0) = w at hww
  subst w
  obtain ⟨hf, _, _, hd, e, he, hb⟩ := hl v b a i j' hp
  refine ⟨a, hp, rfl, hf, ?_, ?_, ?_, ?_⟩
  · rw [U.peer_overlay, hb, Option.map_some]
    exact congrArg (fun z => some ((z, b, 0), i)) (of_decide_eq_true he)
  · exact (U.width_overlay S x y A _ i).trans (ite_eq_left (Option.isSome_iff_exists.mpr ⟨_, hp⟩))
  · exact (U.width_overlay S x y A _ j').trans (ite_eq_left (Option.isSome_iff_exists.mpr ⟨_, hb⟩))
  · rw [U.direction_overlay, U.direction_overlay]
    exact hd

theorem overlay_proper (hl : U.linked S y A) : ((Template.scheme (U.revised S))).Proper (Prod.fst (U.overlay S x y A)) := by
  rintro ⟨v, i⟩ ⟨w, l⟩ he
  obtain ⟨_, _, _, _, hr, hv, hw, hd⟩ := U.overlay_link S x y A hl v w i l he
  exact ⟨hr, hv.trans hw.symm, hd⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly
open scoped Classical

variable {F K : Type} [Field F] [Finite K] (S : Scheme F)
    {d ℓ M r t q D k n u j z : ℕ} (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
    (x : S.format.obj) (y : U.template.format.obj) (A : U.Matrix S) (hv : U.Valid S x y A)

include hv in
private theorem registered_live (v : U.Actors S) (h : (U.localAt S A v).live = true) :
    U.template.live y v.1 = true := by
  have hh := (hv.1 (U.split v.1).1 v.2.1).live (U.split v.1).2 h
  simpa only [childLive, Prod.mk.eta, Equiv.symm_apply_apply] using hh

include hv in
private theorem registered_exterior (p : ((Template.scheme (U.revised S))).exposed (Prod.fst (U.overlay S x y A))) :
    U.template.frozen y p.val.1.1.1 = true := by
  rcases p with ⟨⟨⟨v, i⟩, z⟩, hp⟩
  have hm : (U.localAt S A v).peer i = none := by
    exact Option.map_eq_none_iff.mp ((U.peer_overlay S x y A v i).symm.trans hp)
  have hn : (U.localAt S A v).name ≠ none := by
    intro he
    have ht : 0 < ((Template.scheme (U.revised S))).width (Prod.fst (U.overlay S x y A)) (v, i) := Nat.zero_lt_of_lt z.isLt
    have hh := (U.width_overlay S x y A v i) ▸ ht
    unfold Geometry.Outline.width at hh
    simp [hm, he, Scheme.extWidth] at hh
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hn
  have hh := ((hv.1 (U.split v.1).1 v.2.1).named (U.split v.1).2 l hl).2.1
  simpa only [childFixed, Prod.mk.eta, Equiv.symm_apply_apply] using hh

variable {V : Type} [Fintype V] (H : U.Graph S y V) {a b : Wire}
  (R : (U.revised S).scheme.Realization (U.overlay S x y A).1 a b) (ha : ∀ v, R.active v ↔ (U.localAt S A v).live = true)

include hv ha in
omit [Fintype V] in
private theorem owner_exists (v : R.V) : ∃ w, H.host w = v.val.1 :=
  (H.live _).mp (U.registered_live S x y A hv _ ((ha _).mp v.property))

abbrev board : Geometry.Board (U.revised S) (U.overlay S x y A) a b u where
  realization := R
  single := rfl
  V := V
  host := H.host
  adj := H.adj
  frozen := H.frozen
  index := H.index
  owner v := (U.owner_exists S x y A hv H R ha v).choose
  owns v := (U.owner_exists S x y A hv H R ha v).choose_spec
  sym := H.sym
  exterior := U.registered_exterior S x y A hv
  linked v w i l he _ := by
    obtain ⟨c, _, hn, hf, _, hw, _⟩ := U.overlay_link S x y A hv.2 _ _ _ _ he
    let ov := (U.owner_exists S x y A hv H R ha v)
    let ow := (U.owner_exists S x y A hv H R ha w)
    have had : ow.choose ∈ H.adj ov.choose := by
      apply (H.edge _ _).mpr
      rw [ov.choose_spec, ow.choose_spec]
      exact ⟨c, hn, hf⟩
    exact ⟨had, H.separate _ _ had, hw⟩
  neighbor v w i l he := by
    obtain ⟨c, hp, hn, hf, _⟩ := U.overlay_link S x y A hv.2 _ _ _ _ he
    let ov := (U.owner_exists S x y A hv H R ha v)
    let ow := (U.owner_exists S x y A hv H R ha w)
    have hi : c = H.index ov.choose ow.choose := by
      apply H.indexed
      · rwa [ov.choose_spec, ow.choose_spec]
      · rwa [ov.choose_spec]
    rw [U.pattern_overlay, ← hi]
    exact hp
  live := H.live
  fixed := H.fixed
  closed := H.closed
  reciprocal := H.reciprocal
  edge := H.edge
  core := H.core
  load i l := by
    rw [U.load_overlay S x y A (i, l, 0)]
    simp only [ha, chargeTicket, atTicket]
    exact congrArg (fun n : ℕ => if (U.localAt S A (i, l, 0)).live then (n : ℝ) + u else 0)
      (Finset.sum_congr rfl fun s _ => (U.width_overlay S x y A (i, l, 0) s).symm)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Sparse
open Coloring Finset Transcript
open scoped Classical

variable {J I : Type} {m h k : ℕ} (loc : J ↪ B m × B h) (pad : B k)

def Supported (c : B m → B h → B k) : Prop :=
  ∀ v ∉ Set.range loc, c v.1 v.2 = pad

def pack (c : J → B k) (i : B m) (j : B h) :=
  Function.extend loc c (fun _ => pad) (i, j)

def sample (c : B m → B h → B k) (j : J) := c (loc j).1 (loc j).2

@[simp] theorem sample_pack (c : J → B k) : sample loc (pack loc pad c) = c :=
  funext fun j => loc.injective.extend_apply c (fun _ => pad) j

theorem pack_supported (c : J → B k) : Supported loc pad (pack loc pad c) :=
  fun _ hv => Function.extend_apply' _ _ _ hv

theorem pack_sample {c : B m → B h → B k} (hc : Supported loc pad c) :
    pack loc pad (sample loc c) = c := by
  have he (v : B m × B h) : pack loc pad (sample loc c) v.1 v.2 = c v.1 v.2 := by
    by_cases hv : v ∈ Set.range loc
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun (sample_pack loc pad (sample loc c)) i
    · rw [pack_supported loc pad _ v hv, hc v hv]
  exact funext fun i => funext fun j => he (i, j)

def compress (s : Selector I (B m → B h → B k))
    (ok : ∀ i, Supported loc pad (s.write i)) : Selector I (J → B k) where
  write i := sample loc (s.write i)
  read x := s.read (pack loc pad x)
  valid x i := by
    rw [s.valid]
    exact ⟨fun e => (sample_pack loc pad x).symm.trans (congrArg (sample loc) e),
      fun e => e ▸ pack_sample loc pad (ok i)⟩

theorem of_weight {F : Type} [Zero F] (s : Selector I (B m → B h → B k))
    (ok : ∀ i, Supported loc pad (s.write i)) {w : I → F} {c : B m → B h → B k}
    (hc : (s.read c).elim 0 w ≠ 0) : Supported loc pad c := by
  cases e : s.read c with
  | none => simp [e] at hc
  | some i => rw [(s.valid c i).mp e]; exact ok i

variable [Fintype J]

theorem card_le [Fintype I] (s : Selector I (J → B k)) :
    Fintype.card I ≤ 2 ^ (k * Fintype.card J) := by
  have h := Fintype.card_le_of_injective s.write s.injective
  simpa only [Fintype.card_fun, Fintype.card_fin, pow_mul] using h

theorem sum_pack {F : Type} [CommSemiring F] (weight f : (B m → B h → B k) → F)
    (support : ∀ c, weight c ≠ 0 → Supported loc pad c) :
    (∑ c, weight c * f c) = ∑ x, weight (pack loc pad x) * f (pack loc pad x) := by
  have inj : Function.Injective (pack loc pad) :=
    Function.LeftInverse.injective (sample_pack loc pad)
  let active := univ.image (pack loc pad)
  calc
    _ = ∑ c ∈ active, weight c * f c := (sum_subset (subset_univ _) (by
      intro c _ hc
      have hw : weight c = 0 := by
        by_contra h
        exact hc (mem_image.mpr ⟨sample loc c, mem_univ _, pack_sample loc pad (support c h)⟩)
      rw [hw, zero_mul])).symm
    _ = _ := sum_image inj.injOn

end OAI.LinearAlgebra.MatrixExponent.Sphere.Sparse
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring
open scoped Classical

abbrev entry (e d k w : ℕ) :=
  Format.pair (.addr w) (.pair .bit (.pair .bit (.pair (.addr d) (.pair (.addr k) (.addr e)))))

abbrev name (a e d k w : ℕ) :=
  Format.pair .bit (.pair .bit (.pair (.addr a) (.vec e (entry e d k w))))

abbrev row (a e d k w : ℕ) := Format.vec k (name a e d k w)

theorem row_width (a e d k w : ℕ) :
    (row a e d k w).width = 2 ^ k * (2 + a + 2 ^ e * (w + 2 + d + k + e)) := by
  simp only [row, name, entry, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  ring

variable {F : Type} [Field F] {e d k a w : ℕ} (read : BundleReader F a e)

def blank : ((name a e d k w)).obj := (false, false, 0, fun _ => (0, false, false, 0, 0, 0))

def length (t : ((name a e d k w)).obj) (s : B e) := (t.2.2.2 s).1.val
def side (t : ((name a e d k w)).obj) (s : B e) := (t.2.2.2 s).2.1
def mate (t : ((name a e d k w)).obj) (s : B e) :=
  if (t.2.2.2 s).2.2.1 then some (t.2.2.2 s).2.2.2 else none

def pattern (x : ((row a e d k w)).obj) : Assembly.Pattern F d k e where
  width j := length (x j)
  direction j := side (x j)
  peer j := mate (x j)
  value j z := if (x j).1 then read (x j).2.2.1 (length (x j)) (side (x j))
    (fun i n => if h : n < length (x j) i then z i ⟨n, h⟩ else false) else 1

abbrev scheme (m h d k w : ℕ) : Scheme F :=
  ⟨m, d, h, k, e, (row a e d k w).width, fun i => pattern read ((row a e d k w).serial.symm i)⟩

def mobile (a e d k w : ℕ) (t : B (row a e d k w).width) (i : B k) :=
  ((row a e d k w).serial.symm t i).2.1

variable {read} {x y : Wire} {G : Diagram F x y} (o : BundleOrder G read) {m h : ℕ}

structure Schedule (m h d k w : ℕ) where
  vertex : G.V ↪ B m × B h × B k
  flag : G.V → Bool
  nav : B m → B d → B m
  index : G.V → G.V → B d
  link : ∀ i j, o.peer i = some j →
    (nav (vertex i.1).1 (index i.1 j.1), (vertex i.1).2.1, (vertex j.1).2.2) = vertex j.1
  capacity : ∀ v, G.arity v < 2 ^ w

namespace Schedule
variable {o} (c : o.Schedule m h d k w)

def label (v : G.V) : ((name a e d k w)).obj :=
  (true, c.flag v, o.label v, fun j =>
    (⟨o.width (v, j), (o.size _ _).trans_lt (c.capacity _)⟩, o.dir (v, j),
      (o.peer (v, j)).isSome, (o.peer (v, j)).elim (0, 0, 0) fun u => (c.index v u.1, (c.vertex u.1).2.2, u.2)))

def tags (u : ((scheme read m h d k w)).Vtx) : ((name a e d k w)).obj := Function.extend c.vertex c.label (fun _ => blank) u

def book (i : B m) (b : B h) : ((row a e d k w)).obj := fun j => c.tags (i, b, j)

def tape : ((scheme read m h d k w)).format.obj := fun i => (c.nav i, fun b => ((row a e d k w)).serial (c.book i b))

theorem fetch (u : ((scheme read m h d k w)).Vtx) :
    ((scheme read m h d k w)).pattern c.tape u = pattern read (c.book u.1 u.2.1) :=
  congrArg (pattern read) (((row a e d k w)).serial.symm_apply_apply _)

theorem tags_eq (v : G.V) : c.tags (c.vertex v) = c.label v :=
  c.vertex.injective.extend_apply _ _ v

theorem tags_off {u : ((scheme read m h d k w)).Vtx} (hu : u ∉ Set.range c.vertex) : c.tags u = blank :=
  Function.extend_apply' _ _ _ hu

theorem mobility (v : G.V) :
    mobile a e d k w ((c.tape (c.vertex v).1).2 (c.vertex v).2.1) (c.vertex v).2.2 = c.flag v := by
  unfold mobile tape
  dsimp only
  rw [Equiv.symm_apply_apply]
  change (c.tags (c.vertex v)).2.1 = _
  rw [tags_eq]; rfl

end Schedule
end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring
open scoped Classical
variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e}

abbrev letter (a e n : ℕ) : Format :=
  .pair (.addr a) (.vec e (.pair (.addr n) (.pair .bit (.addr e))))

theorem letter_width (a e n : ℕ) : (letter a e n).width = a + 2 ^ e * (n + (1 + e)) := by
  simp only [letter, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

def traceLabel (o : BundleOrder G read) (n : ℕ) (v : G.V) : B (letter a e n).width :=
  (letter a e n).serial (o.label v, fun j =>
    (Fin.ofNat _ (o.width (v, j)), (o.turn v j).isSome, (o.turn v j).getD 0))

variable {w : B e → ℕ} {d : B e → Bool} {m : B e → Option (B e)}

def location (i : Closed w d m) : B e × ℕ := (i.val.1, i.val.2.val)

theorem location_injective : Function.Injective (location (w := w) (d := d) (m := m)) := by
  intro i j h
  have ⟨ha, hb⟩ := Prod.mk.inj h
  exact Subtype.ext (Sigma.ext ha ((Fin.heq_ext_iff (congrArg w ha)).mpr hb))

def fill (z : B e → ℕ → Bool) (l : Closed w d m → Bool) (i : B e) (t : ℕ) :=
  match m i with
  | none => z i t
  | some j => Function.extend location l (fun _ => false) (if d i then j else i, t)

variable [Field F]

def weight (read : BundleReader F a e) (i : B a) (w : B e → ℕ) (d : B e → Bool)
    (m : B e → Option (B e)) (z : B e → ℕ → Bool) :=
  ∑ l : Closed w d m → Bool, read i w d (fill z l)

def reader (read : BundleReader F a e) (n : ℕ) : BundleReader F (letter a e n).width e :=
  fun i _ d z =>
    let c := (letter a e n).serial.symm i
    weight read c.1 (fun j => (c.2 j).1.val) d
      (fun j => if (c.2 j).2.1 then some (c.2 j).2.2 else none) z

theorem reader_label (o : BundleOrder G read) (n : ℕ) (v : G.V)
    (h : G.arity v < 2 ^ n) (t : B e → ℕ) (d : B e → Bool) (z : B e → ℕ → Bool) :
    reader read n (o.traceLabel n v) t d z =
      weight read (o.label v) (fun j => o.width (v, j)) d (o.turn v) z := by
  unfold reader traceLabel
  simp only [Equiv.symm_apply_apply]
  have hl (j : B e) : (Fin.ofNat (2 ^ n) (o.width (v, j))).val = o.width (v, j) :=
    Nat.mod_eq_of_lt ((o.size v j).trans_lt h)
  have hm (j : B e) : (if (o.turn v j).isSome then some ((o.turn v j).getD 0) else none) = o.turn v j := by
    cases o.turn v j <;> rfl
  simp only [hl, hm]

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame
open scoped Classical
variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)
    (v : G.V) (z : B e → ℕ → Bool)

private theorem fill_loop (l : o.loops v → Bool) (t : G.LocalLoop v) (d : Bool) :
    fill z l (o.lane (tip G t.val d)) (o.offset (tip G t.val d)) = l (o.loopBits v t) := by
  unfold fill
  simp only [o.loop_turn, o.loop_side]
  have hs : o.offset (tip G t.val true) = o.offset (tip G t.val false) := (o.aligned _).symm
  have hx : Function.extend location l (fun _ => false) (location (o.loopBits v t)) = l (o.loopBits v t) :=
    location_injective.extend_apply _ _ _
  cases d
  · exact hx
  · rw [hs]
    exact hx

variable [Field F]

private theorem fill_keep (l : o.loops v → Bool) (i : G.removeLoops.End)
    (h : G.removeLoops.station i = v) :
    fill z l (o.lane (G.embedEnd i)) (o.offset (G.embedEnd i)) = z (o.keep i).1.2 (o.keep i).2.val := by
  have ht := (o.retain (G.embedEnd i)).mpr ⟨i, rfl⟩
  rw [G.station_embedEnd, h] at ht
  unfold fill
  rw [ht]
  rfl

theorem contraction :
    weight read (o.label v) (fun j => o.width (v, j)) (fun j => o.dir (v, j)) (o.turn v) z =
      Transcript.sample (G.removeLoops.table v) (fun i =>
        let t := o.keep (G.removeLoops.portEquiv ⟨v, i⟩)
        z t.1.2 t.2.val) := by
  let E := (o.loopBits v).arrowCongr (Equiv.refl Bool)
  let s (i : G.removeLoops.End) := z (o.keep i).1.2 (o.keep i).2.val
  let t (l : G.LocalLoop v → Bool) (i : G.End) :=
    fill z (E l) (o.lane i) (o.offset i)
  have h := G.loopTable v s t (fun l i hi => o.fill_keep v z (E l) i hi)
    (fun l i b => (o.fill_loop v z (E l) i b).trans (by simp [E]))
  refine Eq.trans ?_ h.symm
  unfold weight
  symm
  refine Fintype.sum_equiv E _ _ fun l => ?_
  exact (o.sample v (fill z (E l))).symm

def contracted (n : ℕ) (h : ∀ v, G.arity v < 2 ^ n) :
    BundleOrder G.removeLoops (reader read n) where
  label := o.traceLabel n
  width := o.keepWidth
  dir := o.dir
  place := o.keep
  station := o.keep_station
  direction := o.keep_direction
  paired := o.keep_paired
  aligned := o.keep_aligned
  sample v z := (o.reader_label n v (h v) _ _ z).trans (o.contraction v z)

abbrev reduced (n : ℕ) (h : ∀ v, G.arity v < 2 ^ n) :
    BundleOrder G.removeLoops.prune (reader read n) :=
  (o.contracted n h).prune

theorem reduced_lane (n : ℕ) (h : ∀ v, G.arity v < 2 ^ n) (i : G.removeLoops.prune.End) :
    (o.reduced n h).lane i = o.lane (G.embedEnd i) := rfl

theorem reduced_offset (n : ℕ) (h : ∀ v, G.arity v < 2 ^ n) (i : G.removeLoops.prune.End) :
    (o.reduced n h).offset i = o.offset (G.embedEnd i) := rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
open Assembly

variable {F : Type} [Field F] {x y : Wire} {D T g h a e : ℕ} {W : ℝ}

abbrev weightBits (D T : ℕ) := Nat.clog 2 (100 * D * T + 1)

abbrev labelSize (D T a e : ℕ) := (BundleOrder.letter a e (weightBits D T)).width

abbrev reader (D T : ℕ) (read : BundleReader F a e) : BundleReader F (labelSize D T a e) e :=
  BundleOrder.reader read (weightBits D T)

variable (Q : Raw F x y h D T g W) {read : BundleReader F a e} (o : BundleOrder Q.diagram read)

def order : BundleOrder Q.reduced.diagram (reader D T read) :=
  o.reduced (weightBits D T) (fun v => (Nat.lt_succ_of_le (Q.arity v)).trans_le (Nat.le_pow_clog (by decide) _))

theorem ordered_boundary (i : slots x ⊕ slots y) :
    let u := boundaryEnd Q.reduced.diagram i
    let v := boundaryEnd Q.diagram i
    (Q.order o).lane u = o.lane v ∧ (Q.order o).offset u = o.offset v := by
  cases i <;> exact ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D T g h a e : ℕ} {W : ℝ}
    (Q : Raw F x y h D T g W)

def coeff : F :=
  ∏ v : {v // ¬0 < Q.diagram.removeLoops.arity v},
    Transcript.sample (Q.diagram.removeLoops.table v.val) (fun _ => false)

private theorem scalar_product (G : Diagram F x y) (i : Val x) (j : Val y) :
    (∏ v : {v // ¬0 < G.arity v}, Transcript.sample (G.table v.val) (fun _ => false)) *
      G.prune.eval i j = G.eval i j := by
  rw [Diagram.eval, Diagram.eval, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_comm, ← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < G.arity v)
    (G.vertex i j z)]
  apply congrArg
  apply prod_congr rfl
  intro v _
  rw [← Transcript.sample_wires]
  apply congrArg
  funext p
  have hp : 0 < Fintype.card (Transcript.Ports (G.table v.val)) := Fintype.card_pos_iff.mpr ⟨p⟩
  simp only [Transcript.Ports, Fintype.card_sum, card_slots] at hp
  exact (v.property hp).elim

theorem identity (i : Val x) (j : Val y) :
    Q.coeff * Q.reduced.diagram.eval i j = Q.diagram.eval i j :=
  (scalar_product Q.diagram.removeLoops i j).trans (congrFun (congrFun Q.diagram.eval_removeLoops i) j)

theorem coeff_order {read : BundleReader F a e} (o : BundleOrder Q.diagram read) :
    Q.coeff = ∏ v : {v // ¬0 < Q.diagram.removeLoops.arity v},
      reader D T read (o.traceLabel (weightBits D T) v.val)
        (fun _ => 0) (fun t => o.dir (v.val, t)) (fun _ _ => false) := by
  unfold coeff
  apply prod_congr rfl
  intro v _
  have hv : Q.diagram.arity v.val < 2 ^ weightBits D T :=
    (Nat.lt_succ_of_le (Q.arity v.val)).trans_le (Nat.le_pow_clog (by decide) _)
  rw [reader, o.reader_label _ _ hv, o.contraction]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
open Coloring Restore Restore.Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y}
  {a e d k w m h : ℕ} {read : BundleReader F a e} {o : BundleOrder G read} (c : o.Schedule m h d k w)

def span (x : G.V × B e) : ((scheme read m h d k w)).Span := (c.vertex x.1, x.2)

theorem width_eq (x : ((scheme read m h d k w)).Span) : ((scheme read m h d k w)).width (c.tape) x = length (c.tags x.1) x.2 := by
  unfold Scheme.width; rw [fetch]; rfl

theorem width (x : G.V × B e) : ((scheme read m h d k w)).width (c.tape) (c.span x) = o.width x := by
  rw [width_eq, span, tags_eq]; rfl

theorem direction (x : G.V × B e) : ((scheme read m h d k w)).direction (c.tape) (c.span x) = o.dir x := by
  unfold Scheme.direction span
  rw [fetch]
  change BundleOrder.side (c.tags (c.vertex x.1)) x.2 = _
  rw [tags_eq]; rfl

theorem peer_eq (x : ((scheme read m h d k w)).Span) :
    ((scheme read m h d k w)).peer (c.tape) x = (mate (c.tags x.1) x.2).map
      (fun j => ((c.nav x.1.1 j.1, x.1.2.1, j.2.1), j.2.2)) := by
  unfold Scheme.peer; rw [fetch]; rfl

theorem peer (x : G.V × B e) : ((scheme read m h d k w)).peer (c.tape) (c.span x) = (o.peer x).map c.span := by
  have eq : mate (c.label x.1) x.2 =
      (o.peer x).map (fun j => (c.index x.1 j.1, (c.vertex j.1).2.2, j.2)) := by
    let value (t : G.V × B e) := (c.index x.1 t.1, (c.vertex t.1).2.2, t.2)
    change (if (o.peer x).isSome then some ((o.peer x).elim (0, 0, 0) value) else none) = _
    cases o.peer x <;> rfl
  rw [peer_eq, span, tags_eq, eq]
  cases hx : o.peer x with
  | none => rfl
  | some t => exact congrArg (fun v => some (v, t.2)) (c.link _ _ hx)

theorem proper : ((scheme read m h d k w)).Proper (c.tape) := by
  rintro ⟨v, j⟩ t ht
  by_cases hmem : v ∈ Set.range c.vertex
  · obtain ⟨w0, rfl⟩ := hmem
    change ((scheme read m h d k w)).peer (c.tape) (c.span (w0, j)) = some t at ht
    rw [peer] at ht
    cases hp : o.peer (w0, j) with
    | none => simp [hp] at ht
    | some q =>
      rw [hp] at ht
      obtain rfl := Option.some.inj ht
      obtain ⟨i, b, hx, hy⟩ := o.peer_source hp
      have rev : o.peer q = some (w0, j) := by rw [← hy, o.peer_edge, Bool.not_not, hx]
      have dir : o.dir (w0, j) ≠ o.dir q := by
        rw [← hx, ← hy, o.direction, o.direction, side_tip, side_tip]
        cases b <;> decide
      change ((scheme read m h d k w)).peer (c.tape) (c.span q) = some (c.span (w0, j)) ∧
        ((scheme read m h d k w)).width (c.tape) (c.span (w0, j)) = ((scheme read m h d k w)).width (c.tape) (c.span q) ∧
        ((scheme read m h d k w)).direction (c.tape) (c.span (w0, j)) ≠ ((scheme read m h d k w)).direction (c.tape) (c.span q)
      rw [peer, rev, width, width, direction, direction]
      exact ⟨rfl, Nat.le_antisymm (o.width_le hp) (o.width_le rev), dir⟩
  · rw [peer_eq, c.tags_off hmem] at ht; cases ht

def entryAt (v : G.V) (i : G.Port v) : ((scheme read m h d k w)).LocalPin (c.tape) (c.vertex v) :=
  let q := G.portEquiv ⟨v, i⟩
  ⟨o.lane q, ⟨o.offset q, by
    have he : (o.place q).1 = (v, o.lane q) := Prod.ext ((o.station q).trans (G.station_port _)) rfl
    exact ((o.place q).2.isLt.trans_eq (congrArg o.width he)).trans_eq (c.width (v, o.lane q)).symm⟩⟩

theorem bijective (v : G.V) : Function.Bijective (c.entryAt v) := by
  constructor
  · intro i j he
    let q := G.portEquiv ⟨v, i⟩
    let q' := G.portEquiv ⟨v, j⟩
    have ha : (o.place q).1 = (o.place q').1 := by
      have hb : o.lane q = o.lane q' := congrArg Sigma.fst he
      rw [o.position, o.position, hb]
      exact Prod.ext ((G.station_port ⟨v, i⟩).trans (G.station_port ⟨v, j⟩).symm) rfl
    have hw : o.offset q = o.offset q' := congrArg (fun p => p.2.val) he
    have hh := o.place.injective (Sigma.ext ha ((Fin.heq_ext_iff (congrArg o.width ha)).mpr hw))
    exact eq_of_heq (Sigma.mk.inj (G.portEquiv.injective hh)).2
  · rintro ⟨j, n⟩
    obtain ⟨t, ht, hn⟩ := o.fills (n.isLt.trans_eq (c.width (v, j)))
    obtain ⟨⟨u, i⟩, rfl⟩ := G.portEquiv.surjective t
    rw [o.position, Diagram.station_port] at ht
    obtain ⟨rfl, he⟩ := Prod.mk.inj ht
    exact ⟨i, Sigma.ext he ((Fin.heq_ext_iff (congrArg (fun a => ((scheme read m h d k w)).width (c.tape) (c.vertex u, a)) he)).mpr hn)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
open Coloring Restore Restore.Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y}
  {a e d k w m h : ℕ} {read : BundleReader F a e} {o : BundleOrder G read} (c : o.Schedule m h d k w)

private theorem value (B' : Assembly.Pattern F d k e) (x : (row a e d k w).obj) (hx : B' = pattern read x)
    (i : B k) (z : ∀ j, Fin (B'.width i j) → Bool) :
    B'.value i z = if (x i).1 then read (x i).2.2.1 (length (x i)) (side (x i))
      (fun j n => if h : n < B'.width i j then z j ⟨n, h⟩ else false) else 1 := by subst B'; rfl

private theorem test (v : ((scheme read m h d k w)).Vtx) (z : ((scheme read m h d k w)).LocalPin (c.tape) v → Bool) :
    ((scheme read m h d k w)).table (c.tape) v z = if (c.tags v).1 then
      read (c.tags v).2.2.1 (length (c.tags v)) (side (c.tags v))
        (fun j n => if h : n < ((scheme read m h d k w)).width (c.tape) (v, j) then z ⟨j, ⟨n, h⟩⟩ else false) else 1 :=
  value _ _ (c.fetch v) v.2.2 (fun j i => z ⟨j, i⟩)

def seats : ((scheme read m h d k w)).Seating (c.tape) G where
  vertex := c.vertex
  pin v := Equiv.ofBijective _ (c.bijective v)
  cover q := by
    by_contra h
    have hp := q.2.pos
    rw [c.width_eq, c.tags_off h] at hp
    exact Nat.lt_irrefl 0 hp
  sample v z := by
    let bits (j : B e) (n : ℕ) := if h : n < ((scheme read m h d k w)).width (c.tape) (c.vertex v, j) then z ⟨j, ⟨n, h⟩⟩ else false
    rw [c.test, c.tags_eq]
    change read (o.label v) (fun j => o.width (v, j)) (fun j => o.dir (v, j)) bits = _
    rw [o.sample]
    apply congrArg (Transcript.sample (G.table v))
    funext i
    change bits (c.entryAt v i).1 (c.entryAt v i).2.val = z (c.entryAt v i)
    unfold bits
    rw [dite_eq_left (c.entryAt v i).2.isLt]
  vacant v hv z := by rw [c.test, c.tags_off hv]; rfl

theorem ends (i : G.End) :
    (c.seats.ends i).1 = c.span (o.place i).1 ∧ (c.seats.ends i).2.val = o.offset i := by
  obtain ⟨⟨v, q⟩, rfl⟩ := G.portEquiv.surjective i
  rw [Scheme.Seating.ends_at, o.position, Diagram.station_port]
  exact ⟨rfl, rfl⟩

def presentation : ((scheme read m h d k w)).Presentation (c.tape) G where
  toSeating := c.seats
  proper := c.proper
  internal i := by
    change ((scheme read m h d k w)).Joins (c.tape) (c.seats.ends (tip G i false)) (c.seats.ends (tip G i true))
    refine ⟨?_, ?_⟩
    · rw [(c.ends _).1, (c.ends _).1, c.peer, o.peer_edge]; rfl
    · rw [(c.ends _).2, (c.ends _).2]; exact o.aligned _
  input _ := by rw [(c.ends _).1, c.peer, o.peer_at]; rfl
  output _ := by rw [(c.ends _).1, c.peer, o.peer_at]; rfl

theorem directed : c.presentation.Directed := by
  intro i
  change ((scheme read m h d k w)).direction (c.tape) (c.seats.ends i).1 = _
  rw [(c.ends i).1, c.direction, o.direction]

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y}
  {a e d k w m h : ℕ} {read : BundleReader F a e} {o : BundleOrder G read} (c : o.Schedule m h d k w)

private theorem arc (v : G.V) (s : B e) :
    ((scheme read m h d k w)).arc (c.tape) (c.vertex v, s) =
      (o.peer (v, s)).map (fun q => (c.index v q.1, (c.vertex q.1).2.2)) := by
  unfold Scheme.arc Pattern.target
  rw [c.fetch]
  change (mate (c.tags (c.vertex v)) s).map (fun u => (u.1, u.2.1)) = _
  rw [c.tags_eq]
  let dest (q : G.V × B e) := (c.index v q.1, (c.vertex q.1).2.2, q.2)
  change ((if (o.peer (v, s)).isSome then some ((o.peer (v, s)).elim (0, 0, 0) dest) else none).map
    (fun u : B d × B k × B e => (u.1, u.2.1))) = _
  cases o.peer (v, s) <;> rfl

theorem resolved : ((scheme read m h d k w)).Resolved (c.tape) := by
  intro u s t hs _ hp
  obtain ⟨v, rfl⟩ : u ∈ Set.range c.vertex := by
    by_contra hn
    rw [c.width_eq, c.tags_off hn] at hs
    exact Nat.lt_irrefl 0 hs
  change (((scheme read m h d k w)).peer (c.tape) (c.span (v, s))).map Prod.fst = (((scheme read m h d k w)).peer (c.tape) (c.span (v, t))).map Prod.fst at hp
  rw [c.peer, c.peer] at hp
  rw [c.arc, c.arc]
  cases hi : o.peer (v, s) <;> cases hj : o.peer (v, t) <;>
    simp only [hi, hj, Option.map_none, Option.map_some, span, Option.some.injEq, reduceCtorEq] at hp ⊢
  rw [c.vertex.injective hp]

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder.Schedule
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Coloring Assembly Finset
open scoped Classical

variable {F K N : Type} {m d h e M r t q D k n u j z : ℕ}
    (U : Printer F K N m d h e M r t q D k n u j z)

def pad : B U.digits := U.ballot (fun _ _ => 0)

variable [Field F] (data : U.rows.obj) (c : U.selectors.obj)

theorem score_away (hn : U.score data c ≠ 0) (v : B m × B h)
    (hv : U.menu ((data v.1).2 v.2) = none) : c v.1 v.2 = U.pad := by
  let w := U.view (((U.around data c) v.1).2 v.2)
  have he : w 0 0 = (none, U.ballot.symm (c v.1 v.2)) := by
    simp only [w, view, around, Fmt.around, Fmt.expand, Fmt.zip, Neighborhood.origin, hv]
  have hw : w.valid U.positive := by
    by_contra ho
    apply hn
    unfold score Fmt.weight
    apply prod_eq_zero (mem_univ v.1)
    apply prod_eq_zero (mem_univ v.2)
    exact ite_eq_right ho
  apply U.ballot.symm.injective
  rw [pad, U.ballot.symm_apply_apply]
  funext i j
  have hz := hw i
  simp [Lens.ask, he, quota] at hz
  have le : (U.ballot.symm (c v.1 v.2) i j).val ≤ tally (U.ballot.symm (c v.1 v.2) i) :=
    single_le_sum (fun l _ => Nat.zero_le (U.ballot.symm (c v.1 v.2) i l).val) (mem_univ j)
  exact Fin.ext (Nat.eq_zero_of_le_zero (le.trans_eq hz))

theorem supported {J : Type} (loc : J ↪ B m × B h)
    (vacant : ∀ v ∉ Set.range loc, U.menu ((data v.1).2 v.2) = none)
    (hn : U.score data c ≠ 0) : Sparse.Supported loc U.pad c :=
  fun v h => U.score_away data c hn v (vacant v h)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Assembly Coloring

namespace Design

variable (a : Design) {e k : ℕ} (start : (a.port e).obj)

def path : (i : ℕ) → (Fin i → (a.selectors k).obj) → (a.port (a.widthAt e k i)).obj
  | 0, _ => start
  | i + 1, c => a.update (path i (Fin.init c)) (c (Fin.last i))

theorem path_snoc {i : ℕ} (c : Fin i → (a.selectors k).obj) (t : (a.selectors k).obj) :
    a.path start (i + 1) (Fin.snoc c t) = a.update (a.path start i c) t := by
  rw [path, Fin.init_snoc, Fin.snoc_last]

variable {F N A : Type} [Field F] [Fintype F] [ExpChar F a.p]
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e)

def totalCharge : (i : ℕ) → i ≤ a.waves → (Fin i → (a.selectors k).obj) → F
  | 0, _, _ => 1
  | i + 1, hi, c =>
    let j : Fin a.waves := ⟨i, hi⟩
    let p := a.path start i (Fin.init c)
    totalCharge i j.isLt.le (Fin.init c) *
      Fmt.weight (a.tariff hF j (a.menuAt hF menu k i j.isLt.le) k) (a.around p (c (Fin.last i)))

theorem charge_snoc {i : ℕ} (hi : i < a.waves) (c : Fin i → (a.selectors k).obj)
    (t : (a.selectors k).obj) :
    a.totalCharge start hF menu (i + 1) hi (Fin.snoc c t) =
      a.totalCharge start hF menu i hi.le c *
        Fmt.weight (a.tariff hF ⟨i, hi⟩ (a.menuAt hF menu k i hi.le) k) (a.around (a.path start i c) t) := by
  rw [totalCharge, Fin.init_snoc, Fin.snoc_last]

end Design

namespace Scenario

variable {F N A : Type} [Field F] {x y : Wire} {a : Design} (w : Scenario F N A a x y)
  {k i : ℕ}

abbrev History (k i : ℕ) := Fin i → w.V → B k

def tapes (c : w.History k i) : Fin i → (a.selectors k).obj :=
  fun j => Sparse.pack w.atlas.coord 0 (c j)

theorem tapes_snoc (c : w.History k i) (t : w.V → B k) :
    w.tapes (Fin.snoc c t) = Fin.snoc (w.tapes c) (Sparse.pack w.atlas.coord 0 t) := by
  funext j
  refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [tapes]

end Scenario
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Sparse
open Coloring Finset
open scoped Classical

theorem prod_occupied {V F : Type} [Fintype V] [CommMonoid F] {m h : ℕ}
    (loc : V ↪ B m × B h) (f : B m × B h → F) (off : ∀ x ∉ Set.range loc, f x = 1) :
    (∏ i, ∏ j, f (i, j)) = ∏ v, f (loc v) := by
  rw [← Fintype.prod_prod_type, ← prod_image loc.injective.injOn]
  symm
  apply prod_subset (subset_univ _)
  intro i _ hi
  exact off i (by simpa using hi)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Sparse

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
open Assembly Coloring Finset
open scoped Classical

variable (a : Design) {e k : ℕ} {F N A : Type} [Field F] [Fintype F] [ExpChar F a.p]
  (start : (a.port e).obj) (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e)

def localCharge : (i : ℕ) → i ≤ a.waves → (Fin i → (a.selectors k).obj) → B a.m × B a.h → F
  | 0, _, _, _ => 1
  | i + 1, hi, c, v =>
    let j : Fin a.waves := ⟨i, hi⟩
    let p := a.path start i (Fin.init c)
    localCharge i j.isLt.le (Fin.init c) v *
      a.tariff hF j (a.menuAt hF menu k i j.isLt.le) k (((a.around p (c (Fin.last i))) v.1).2 v.2)

theorem total_eq_prod (i : ℕ) (hi : i ≤ a.waves) (c : Fin i → (a.selectors k).obj) :
    a.totalCharge start hF menu i hi c = ∏ v, ∏ w, a.localCharge start hF menu i hi c (v, w) := by
  induction i with
  | zero => simp [totalCharge, localCharge]
  | succ i ih =>
    simp only [totalCharge, localCharge, Fmt.weight, prod_mul_distrib]
    rw [ih]

theorem vacant_step (j : Fin a.waves) (c : (a.selectors k).obj) (v : B a.m × B a.h)
    (hv : (menu ((start v.1).2 v.2)).2 = none) (hc : c v.1 v.2 = 0) :
    (a.nextMenu hF j menu k (((a.update start c) v.1).2 v.2)).2 = none ∧
      a.tariff hF j menu k (((a.around start c) v.1).2 v.2) = 1 := by
  have origin : ((a.around start c) v.1).2 v.2 0 0 = ((start v.1).2 v.2, 0) := by
    simp only [around, Fmt.around, Fmt.expand, Fmt.zip, Neighborhood.origin, hc]
  simp [nextMenu, update, Fmt.update, tariff, route, charge, selected, origin, hv]

theorem vacant_path (v : B a.m × B a.h) (hv : (menu ((start v.1).2 v.2)).2 = none)
    (i : ℕ) (hi : i ≤ a.waves) (c : Fin i → (a.selectors k).obj) (hc : ∀ j, c j v.1 v.2 = 0) :
    (a.menuAt hF menu k i hi (((a.path start i c) v.1).2 v.2)).2 = none ∧
      a.localCharge start hF menu i hi c v = 1 := by
  induction i with
  | zero => exact ⟨hv, rfl⟩
  | succ i ih =>
    obtain ⟨empty, unit⟩ := ih (Nat.le_of_succ_le hi) (Fin.init c) (fun j => hc j.castSucc)
    obtain ⟨hm, ht⟩ := a.vacant_step _ hF _ ⟨i, hi⟩ _ v empty (hc (Fin.last i))
    exact ⟨hm, by rw [localCharge, unit, ht, one_mul]⟩

theorem total_occupied {V : Type} [Fintype V] (loc : V ↪ B a.m × B a.h)
    (hv : ∀ v ∉ Set.range loc, (menu ((start v.1).2 v.2)).2 = none)
    (i : ℕ) (hi : i ≤ a.waves) (c : Fin i → (a.selectors k).obj)
    (hc : ∀ j, Sparse.Supported loc 0 (c j)) :
    a.totalCharge start hF menu i hi c = ∏ v, a.localCharge start hF menu i hi c (loc v) := by
  rw [total_eq_prod]
  exact Sparse.prod_occupied loc _ (fun v h =>
    (a.vacant_path start hF menu v (hv v h) i hi c (fun j => hc j v h)).2)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Coloring Transcript

variable {F A N : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {e k : ℕ} {x y : Wire} {menu : a.Menu F N A e}
  (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (s : w.Code j.val menu)
  (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

theorem selector_away (i : Branch w hF j s) (v : B a.m × B a.h) (hv : v ∉ Set.range w.atlas.coord) :
    (w.selector hF j s hk).write i v.1 v.2 = 0 := by
  apply Selector.scatter_away
  rintro ⟨t, ht⟩
  exact hv ⟨_, ht⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end
end
