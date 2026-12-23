import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book026
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book030
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

structure Alphabet (I : Type) where
  state : I → Type
  [fs : ∀ i, Fintype (state i)]
  width : I → ℕ
  code : ∀ i, state i ↪ (Fin (width i) → Bool)

instance proofInstance033_1 : ProjectionType (@Alphabet.fs) := @Alphabet.fs

abbrev Alphabet.State {I : Type} (A : Alphabet I) := ∀ i, A.state i

variable {F I : Type} [Fintype I] {a b : Wire} (A : Alphabet I)

structure Attach (L : Bundled (A.State → F) a b) (R : Bundled (A.State → F) .unit .unit) where
  left : I → L.V
  right : I → R.V
  left_local : ∀ v x y z s t, (∀ i, left i = v → s i = t i) →
    L.station v x y z s = L.station v x y z t
  right_local : ∀ v z s t, (∀ i, right i = v → s i = t i) →
    R.station v () () z s = R.station v () () z t

theorem Bundled.eval_equiv [Field F] {Y : Type} [Fintype Y] (G : Bundled F a b)
    (x : Val a) (y : Val b) (e : G.State ≃ Y) (f : Y → F)
    (h : ∀ s, ∏ v, G.station v x y s = f (e s)) : G.eval x y = ∑ t, f t :=
  Fintype.sum_equiv e _ _ h

namespace Attach

variable {A} {L : Bundled (A.State → F) a b} {R : Bundled (A.State → F) .unit .unit}
  (H : Attach A L R)

abbrev net : Bundled F a b where
  V := L.V ⊕ R.V
  E := L.E ⊕ (R.E ⊕ I)
  src := Sum.elim (.inl ∘ L.src) (Sum.elim (.inr ∘ R.src) (.inl ∘ H.left))
  dst := Sum.elim (.inl ∘ L.dst) (Sum.elim (.inr ∘ R.dst) (.inr ∘ H.right))
  left := .inl ∘ L.left
  right := .inl ∘ L.right
  state := Sum.elim L.state (Sum.elim R.state A.state)
  fs := Sum.rec L.fs (Sum.rec R.fs A.fs)
  width := Sum.elim L.width (Sum.elim R.width A.width)
  code := Sum.rec L.code (Sum.rec R.code A.code)
  station v x y z := Sum.elim
    (fun u => L.station u x y (fun i => z (.inl i)) (fun i => z (.inr (.inr i))))
    (fun u => R.station u () () (fun i => z (.inr (.inl i))) (fun i => z (.inr (.inr i)))) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      have h := L.locality v x y (fun i => z (.inl i)) x' y' (fun i => z' (.inl i))
        (fun i hi => hx i (congrArg Sum.inl hi)) (fun i hi => hy i (congrArg Sum.inl hi))
        (fun i hi => hz (.inl i) (hi.imp (congrArg Sum.inl) (congrArg Sum.inl)))
      exact (congrFun h _).trans (H.left_local _ _ _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inl (congrArg Sum.inl hi)))
    | inr v =>
      have h := R.locality v () () (fun i => z (.inr (.inl i))) () () (fun i => z' (.inr (.inl i)))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun i hi => hz (.inr (.inl i)) (hi.imp (congrArg Sum.inr) (congrArg Sum.inr)))
      exact (congrFun h _).trans (H.right_local _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inr (congrArg Sum.inr hi)))

def split : H.net.State ≃ L.State × R.State × A.State :=
  (Equiv.sumPiEquivProdPi _).trans ((Equiv.refl _).prodCongr (Equiv.sumPiEquivProdPi _))

theorem eval_net [Field F] (x : Val a) (y : Val b) :
    H.net.eval x y = ∑ s : L.State, ∑ t : R.State, ∑ u : A.State,
      (∏ v, L.station v x y s u) * ∏ v, R.station v () () t u := by
  let f (w : L.State × R.State × A.State) :=
    (∏ v, L.station v x y w.1 w.2.2) * ∏ v, R.station v () () w.2.1 w.2.2
  calc
    _ = ∑ w, f w := by
      apply H.net.eval_equiv x y H.split f
      intro s
      exact Fintype.prod_sum_type _
    _ = _ := by simp only [Fintype.sum_prod_type, f]

theorem left_arity (v : L.V) :
    H.net.arity (.inl v) = L.arity v + ∑ i, if H.left i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.card_subtype, Fintype.sum_sum_type, add_assoc, add_comm, add_left_comm]

theorem right_arity (v : R.V) :
    H.net.arity (.inr v) = R.arity v + ∑ i, if H.right i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.sum_sum_type, add_assoc]

end Attach
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ}

structure Backdrop (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) where
  base : Bundled F a b
  owner : Place C → base.V
  param : Val a → Val b → base.State → X
  paramAt : Place C → Val a → Val b → base.State → X
  compatible : ∀ x y z, (∏ v, base.station v x y z) ≠ 0 → ∀ i,
    (item C i).table (paramAt i x y z) = (item C i).table (param x y z)
  local_param : ∀ i x y z x' y' z',
    (∀ j, base.left j = owner i → bits a x j = bits a x' j) →
    (∀ j, base.right j = owner i → bits b y j = bits b y' j) →
    (∀ e, base.src e = owner i ∨ base.dst e = owner i → z e = z' e) →
    (item C i).table (paramAt i x y z) = (item C i).table (paramAt i x' y' z')
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v

abbrev Grid (M : ℕ) (I : Type) := (I × Fin M) ⊕ (I × Fin M)

def Grid.point {I : Type} : Grid M I → I := Sum.elim Prod.fst Prod.fst

def Grid.map {I J : Type} (f : I → J) : Grid M I → Grid M J :=
  Sum.map (Prod.map f id) (Prod.map f id)

namespace Profile
variable (p : Profile C d)

abbrev seam (i : E × Fin M) := Level r ((p.1 (.inl i.1)).val i.2).val

abbrev leg : Grid M (Place C) → Type :=
  Sum.elim (fun i => Level r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Level t ((p.2 i.1).val i.2).val)

instance (i : Grid M (Place C)) : Fintype (p.leg i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Level r _))
  | .inr _ => inferInstanceAs (Fintype (Level t _))

abbrev Seams := ∀ i, p.seam i
abbrev Legs := ∀ i, p.leg i

def first (y : p.Seams) (z : p.Legs) : p.AState
  | .inl i, j => y (i, j)
  | .inr i, j => z (.inl (i, j))

def second (z : p.Legs) : p.BState := fun i j => z (.inr (i, j))

def assignments : p.Seams × p.Legs ≃ p.AState × p.BState where
  toFun s := (p.first s.1 s.2, p.second s.2)
  invFun s := (fun i => s.1 (.inl i.1) i.2,
    Sum.rec (fun i => s.1 (.inr i.1) i.2) (fun i => s.2 i.1 i.2))
  left_inv s := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext i j; cases i <;> rfl
    · rfl

structure Widths where
  seam : E × Fin M → ℕ
  leg : Grid M (Place C) → ℕ
  seam_bound : ∀ i, Fintype.card (p.seam i) ≤ 2 ^ (seam i)
  leg_bound : ∀ i, Fintype.card (p.leg i) ≤ 2 ^ (leg i)

def widths : p.Widths where
  seam i := Chunk.width r ((p.1 (.inl i.1)).val i.2).val
  leg := Sum.elim (fun i => Chunk.width r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Chunk.width t ((p.2 i.1).val i.2).val)
  seam_bound _ := Chunk.card_le _ _
  leg_bound := by rintro (i | i) <;> exact Chunk.card_le _ _

abbrev Widths.alphabet {p : Profile C d} (w : p.Widths) : Alphabet (Grid M (Place C)) where
  state := p.leg
  width := w.leg
  code i := binaryCode _ _ (w.leg_bound i)

def insertion (z : p.Legs) (x : X) (i : Place C) :=
  (item C i).table x (Chunk.states M r _ ⟨p.1 (.inr i), fun j => z (.inl (i, j))⟩)
    (p.joinB (p.second z) i)

def form (P : ℕ) (y : p.Seams) (z : p.Legs) : Grid M V → F
  | .inl (v, j) => read (firstPoint C P) (fun i => (p.first y z (source C i) j).val) (firstList C v)
  | .inr (v, j) => read (secondPoint C) (fun i => (p.second z i j).val) (secondList C v)

end Profile
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Profile
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} (p : Profile C d)

private def signA (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.1 (source C i)).val j).val)
    (List.finRange M) (firstList C v)

private def signB (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.2 i).val j).val)
    (List.finRange M) (secondList C v)

def sign : F := (∏ v, p.signA v) * ∏ v, p.signB v

omit [Fintype E] in
theorem factors_split (P : ℕ) (x : X) (y : p.Seams) (z : p.Legs) :
    factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) =
      p.sign * ((∏ i, p.insertion z x i) * ∏ v, p.form P y z v) := by
  have ha (v : V) :
      read (firstPoint C P) (fun i => (p.joinA (p.first y z) (source C i)).val) (firstList C v) =
        p.signA v * ∏ j, p.form P y z (.inl (v, j)) :=
    Chunk.wick_chunks (firstPoint C P) (fun i => firstEnergy C d (source C i))
      (fun i => p.1 (source C i)) (fun i => p.first y z (source C i)) (firstList C v)
  have hb (v : V) :
      read (secondPoint C) (fun i => (p.joinB (p.second z) i).val) (secondList C v) =
        p.signB v * ∏ j, p.form P y z (.inr (v, j)) :=
    Chunk.wick_chunks (secondPoint C) (secondEnergy C) p.2 (p.second z) (secondList C v)
  have he (i : Place C) : (item C i).table x (p.joinA (p.first y z) (.inr i)) (p.joinB (p.second z) i) =
      p.insertion z x i := rfl
  rw [Fintype.prod_sum_type (p.form P y z), Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [factors, he, ha, hb, prod_mul_distrib, sign]
  ring

theorem value_split (P : ℕ) (x : X) :
    p.value P x = p.sign * ∑ y : p.Seams, ∑ z : p.Legs,
      (∏ i, p.insertion z x i) * ∏ v, p.form P y z v := by
  let f (s : p.AState × p.BState) := factors C P d x (p.joinA s.1) (p.joinB s.2)
  calc
    _ = ∑ s, f s := (Fintype.sum_prod_type f).symm
    _ = ∑ s, f (p.assignments s) := (p.assignments.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change ∑ y, ∑ z, factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) = _
      simp only [factors_split, mul_sum]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} {a b : Wire}

private theorem read_ext {I : Type} {q : ℕ} {f g : I → Wedge q} (l : List I) (z : I → F)
    (h : ∀ i ∈ l, f i = g i) : read z f l = read z g l := by
  unfold read
  congr 1
  exact List.flatMap_congr fun i hi => congrArg (Surface.modes (z i)) (h i hi)

namespace Backdrop

variable (B : Backdrop C a b) (p : Profile C d)

def arm (i : Grid M (Place C)) := B.owner (Grid.point i)

def socket (i : Grid M (Place C)) : Grid M V := Grid.map Sigma.fst i

def seamEnd (s : E → V) (i : E × Fin M) : Grid M V := .inl (s i.1, i.2)

omit [Fintype E] [Fintype V] in
private theorem form_eq (P : ℕ) (v : Grid M V) (s s' : p.Seams) (z z' : p.Legs)
    (hs : ∀ e, seamEnd B.src e = v ∨ seamEnd B.dst e = v → s e = s' e)
    (hz : ∀ i, socket i = v → z i = z' i) :
    p.form P s z v = p.form P s' z' v := by
  rcases v with ⟨v, j⟩ | ⟨v, j⟩
  · apply read_ext
    simp only [firstList, secondList, List.forall_mem_append, List.forall_mem_map]
    constructor
    · intro k _
      exact congrArg Subtype.val (hz (.inl (⟨v, k⟩, j)) rfl)
    · intro k hk
      apply congrArg Subtype.val
      apply hs (k.1, j)
      simpa [seamEnd] using B.meets v k hk
  · apply read_ext
    simp only [secondList, List.forall_mem_map]
    intro k _
    exact congrArg Subtype.val (hz (.inr (⟨v, k⟩, j)) rfl)

abbrev ordinary : Bundled (p.Legs → F) a b where
  V := B.base.V
  E := B.base.E
  state := B.base.state
  width := B.base.width
  code := B.base.code
  left := B.base.left
  right := B.base.right
  src := B.base.src
  dst := B.base.dst
  station v x y s z := B.base.station v x y s *
    ∏ i, if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1
  locality := by
    intro v x y s x' y' s' hx hy hs
    funext z
    rw [B.base.locality _ _ _ _ _ _ _ hx hy hs]
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with h
    · unfold Profile.insertion
      subst v
      rw [B.local_param _ _ _ _ _ _ _ hx hy hs]
    · rfl

abbrev chambers (P : ℕ) (w : p.Widths) : Bundled (p.Legs → F) .unit .unit where
  V := Grid M V
  E := E × Fin M
  state := p.seam
  width := w.seam
  code i := binaryCode _ _ (w.seam_bound i)
  left := Empty.elim
  right := Empty.elim
  src := seamEnd B.src
  dst := seamEnd B.dst
  station v _ _ s z := p.form P s z v
  locality := by
    intro v _ _ s _ _ s' _ _ hs
    funext z
    exact B.form_eq p P v s s' z z hs (fun _ _ => rfl)

abbrev emit (P : ℕ) (w : p.Widths) : Attach w.alphabet (B.ordinary p) (B.chambers p P w) where
  left := B.arm
  right := socket
  left_local := by
    intro v x y s z z' h
    change _ * ∏ i, (if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1) =
      _ * ∏ i, (if B.owner i = v then p.insertion z' (B.paramAt i x y s) i else 1)
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with hi
    · have ha : (fun j => z (.inl (i, j))) = fun j => z' (.inl (i, j)) :=
        funext fun j => h (.inl (i, j)) hi
      have hb : (fun j => z (.inr (i, j))) = fun j => z' (.inr (i, j)) :=
        funext fun j => h (.inr (i, j)) hi
      unfold Profile.insertion
      change _ = (item C i).table _ _ (Chunk.states M t _ ⟨p.2 i, fun j => z' (.inr (i, j))⟩)
      rw [← ha, ← hb]
      rfl
    · rfl
  right_local v s z z' h := B.form_eq p P v s s z z' (fun _ _ => rfl) h

omit [Fintype E] in
private theorem ordinary_prod (x : Val a) (y : Val b) (s : B.base.State) (z : p.Legs) :
    (∏ v, (B.ordinary p).station v x y s z) =
      (∏ v, B.base.station v x y s) * ∏ i, p.insertion z (B.param x y s) i := by
  unfold ordinary
  rw [prod_mul_distrib, prod_comm]
  by_cases h : (∏ v, B.base.station v x y s) = 0
  · simp [h]
  · have eq (i : Place C) : p.insertion z (B.paramAt i x y s) i = p.insertion z (B.param x y s) i := by
      unfold Profile.insertion
      rw [B.compatible x y s h i]
    simp [eq]

theorem profile_eval (P : ℕ) (w : p.Widths) (x : Val a) (y : Val b) :
    p.sign * (B.emit p P w).net.eval x y =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * p.value P (B.param x y s) := by
  rw [Attach.eval_net, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Profile.value_split]
  simp only [mul_sum]
  refine sum_congr (by ext; simp) ?_
  intro t _
  refine sum_congr (by ext; simp) ?_
  intro u _
  change p.sign * ((∏ v, (B.ordinary p).station v x y s u) * ∏ v, p.form P t u v) = _
  rw [B.ordinary_prod]
  ring

theorem expansion (P : ℕ) (w : ∀ p : Profile C d, p.Widths) (x : Val a) (y : Val b) :
    (∑ p : Profile C d, p.sign * (B.emit p P (w p)).net.diagram.eval x y) =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * Surface.eval P C d (B.param x y s) := by
  simp only [Bundled.eval_diagram, profile_eval, eval_shapes, mul_sum]
  rw [sum_comm]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F Y : Type} {a b : Wire} (G : Bundled F a b)

structure Routes (Y : Type) where
  length : G.E → ℕ
  via : ∀ e, Fin (length e) → Y

namespace Routes
variable {G} (R : Routes G Y)

abbrev Hop := Σ e, Fin (R.length e + 1)
abbrev Data := ∀ i : R.Hop, G.state i.1

def src (i : R.Hop) : G.V ⊕ Y :=
  Fin.cases (.inl (G.src i.1)) (fun j => .inr (R.via i.1 j)) i.2

def dst (i : R.Hop) : G.V ⊕ Y :=
  Fin.lastCases (.inl (G.dst i.1)) (fun j => .inr (R.via i.1 j)) i.2

def read (v : G.V) (z : R.Data) : G.State := fun e =>
  if G.src e = v then z ⟨e, 0⟩ else z ⟨e, Fin.last _⟩

def Valid (v : Y) (z : R.Data) : Prop :=
  ∀ e j, R.via e j = v → z ⟨e, j.castSucc⟩ = z ⟨e, j.succ⟩

def copy (z : G.State) : R.Data := fun i => z i.1

theorem copy_injective : Function.Injective R.copy := by
  intro x y h
  exact funext fun i => congrFun h ⟨i, 0⟩

private theorem copy_of_valid {z : R.Data} (h : ∀ v, R.Valid v z) :
    ∃ s, R.copy s = z := by
  refine ⟨fun e => z ⟨e, 0⟩, ?_⟩
  funext i
  obtain ⟨e, j⟩ := i
  change z ⟨e, 0⟩ = z ⟨e, j⟩
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (h _ e j rfl)

variable [Fintype Y] [Field F]

abbrev net : Bundled F a b where
  V := G.V ⊕ Y
  E := R.Hop
  src := R.src
  dst := R.dst
  state i := G.state i.1
  width i := G.width i.1
  code i := G.code i.1
  left := .inl ∘ G.left
  right := .inl ∘ G.right
  station v x y z := Sum.elim (fun u => G.station u x y (R.read u z))
    (fun u => if R.Valid u z then 1 else 0) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      apply G.locality _ _ _ _ _ _ _ (fun i hi => hx i (congrArg Sum.inl hi))
        (fun i hi => hy i (congrArg Sum.inl hi))
      intro e he
      unfold read
      split_ifs with hs
      · exact hz ⟨e, 0⟩ (.inl (by simp [src, hs]))
      · exact hz ⟨e, Fin.last _⟩ (.inr (by simp [dst, he.resolve_left hs]))
    | inr v =>
      have hh : R.Valid v z ↔ R.Valid v z' := by
        unfold Valid
        apply forall_congr'
        intro e
        apply forall_congr'
        intro j
        apply imp_congr_right
        intro hj
        rw [hz ⟨e, j.castSucc⟩ (.inr (by simp [dst, hj])), hz ⟨e, j.succ⟩ (.inl (by simp [src, hj]))]
      simp only [Sum.elim_inr, hh]

theorem copy_prod (x : Val a) (y : Val b) (s : G.State) :
    ∏ v, R.net.station v x y (R.copy s) = ∏ v, G.station v x y s := by
  rw [Fintype.prod_sum_type]
  have hv (v : Y) : R.Valid v (R.copy s) := fun _ _ _ => rfl
  have he (v : G.V) : R.read v (R.copy s) = s := by funext e; simp [read, copy]
  simp [he, hv]

theorem eval_net : R.net.eval = G.eval := by
  funext x y
  symm
  unfold Bundled.eval
  calc
    _ = ∑ z ∈ univ.image R.copy, ∏ v, R.net.station v x y z := by
      rw [sum_image R.copy_injective.injOn]
      exact sum_congr rfl fun s _ => (R.copy_prod x y s).symm
    _ = ∑ z : R.Data, ∏ v, R.net.station v x y z := by
      apply sum_subset (subset_univ _)
      intro z _ hz
      have : ¬∀ v, R.Valid v z := fun h => hz (by
        obtain ⟨s, rfl⟩ := R.copy_of_valid h
        exact mem_image_of_mem _ (mem_univ _))
      obtain ⟨v, hv⟩ := not_forall.mp this
      exact prod_eq_zero (mem_univ (Sum.inr v : G.V ⊕ Y)) (ite_eq_right hv)
    _ = _ := by congr!

def hits (v : G.V ⊕ Y) := ∑ e, ∑ j : Fin (R.length e), if .inr (R.via e j) = v then G.width e else 0

omit [Field F] [Fintype Y] in
private theorem count_src (v : G.V ⊕ Y) :
    (∑ s, if R.src s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.src e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_succ]
  simp only [src, Fin.cases_zero, Fin.cases_succ]
  congr!

omit [Field F] [Fintype Y] in
private theorem count_dst (v : G.V ⊕ Y) :
    (∑ s, if R.dst s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.dst e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_castSucc, add_comm]
  simp only [dst, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem old_arity (v : G.V) : R.net.arity (.inl v) = G.arity v := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [hits, Fintype.card_subtype]

theorem relay_arity (v : Y) : R.net.arity (.inr v) = 2 * R.hits (.inr v) := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [two_mul]

theorem total_relay : ∑ v : Y, R.net.arity (.inr v) = 2 * ∑ e, R.length e * G.width e := by
  simp_rw [relay_arity]
  rw [← mul_sum]
  unfold hits
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp

end Routes
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
open Finset

variable {F T X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}

structure Sharing (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) (Y : Alphabet K) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v
  seen : V → Finset K
  reads : Place C → Finset K
  within : ∀ i, reads i ⊆ seen i.1
  present : ∀ k, ∃ v, k ∈ seen v
  connected : ∀ k v w, k ∈ seen v → k ∈ seen w →
    Relation.EqvGen (fun p q => k ∈ seen p ∧ k ∈ seen q ∧ ∃ e, src e = p ∧ dst e = q) v w
  left : slots a → Place C
  right : slots b → Place C
  param : Val a → Val b → Y.State → X
  locality : ∀ i x y z x' y' z',
    (∀ j, left j = i → bits a x j = bits a x' j) →
    (∀ j, right j = i → bits b y j = bits b y' j) →
    (∀ k ∈ reads i, z k = z' k) →
    (item C i).table (param x y z) = (item C i).table (param x' y' z')

namespace Sharing
variable {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

abbrev Vertex (_ : Sharing C a b Y) := Place C ⊕ V ⊕ V
abbrev Stores (k : K) := {v // k ∈ S.seen v}
abbrev Links (k : K) := {e // k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e)}
abbrev Readers (k : K) := {i // k ∈ S.reads i}
abbrev Line (k : K) := S.Stores k ⊕ S.Links k ⊕ S.Readers k
abbrev Edge := Σ k, S.Line k
abbrev State := ∀ e : S.Edge, Y.state e.1

instance : Fintype S.State :=
  @Pi.instFintype S.Edge (fun e => Y.state e.1) (Classical.typeDecidableEq _) _ (fun e => Y.fs e.1)

def start {k : K} : S.Line k → S.Stores k
  | .inl v => v
  | .inr (.inl e) => ⟨S.src e.val, e.property.1⟩
  | .inr (.inr i) => ⟨i.val.1, S.within i.val i.property⟩

def source (e : S.Edge) : S.Vertex := .inr (.inl (S.start e.2).val)

def target : S.Edge → S.Vertex
  | ⟨_, .inl v⟩ => .inr (.inr v.val)
  | ⟨_, .inr (.inl e)⟩ => .inr (.inl (S.dst e.val))
  | ⟨_, .inr (.inr i)⟩ => .inl i.val

def checks (p : S.Vertex) (z : S.State) : Prop :=
  ∀ k (v : S.Stores k), p = .inr (.inl v.val) → ∀ e : S.Line k,
    S.source ⟨k, e⟩ = p ∨ S.target ⟨k, e⟩ = p → z ⟨k, e⟩ = z ⟨k, .inl v⟩

abbrev base : Bundled F a b where
  V := S.Vertex
  E := S.Edge
  state e := Y.state e.1
  width e := Y.width e.1
  code e := Y.code e.1
  src := S.source
  dst := S.target
  left j := .inl (S.left j)
  right j := .inl (S.right j)
  station p _ _ z := if S.checks p z then 1 else 0
  locality p _ _ z _ _ z' _ _ hz := by
    have same : S.checks p z ↔ S.checks p z' := by
      unfold checks
      refine forall_congr' fun k => forall_congr' fun v => imp_congr_right fun hp =>
        forall_congr' fun e => imp_congr_right fun he => ?_
      rw [hz _ he, hz ⟨k, .inl v⟩ (.inl hp.symm)]
    simp only [same]

def store (k : K) : S.Stores k := ⟨(S.present k).choose, (S.present k).choose_spec⟩

def decode (z : S.State) : Y.State := fun k => z ⟨k, .inl (S.store k)⟩

def encode (x : Y.State) : S.State := fun e => x e.1

omit [Field F] [Fintype K] [Fintype V] [Fintype E] in
private theorem consistent (z : S.State) (ok : ∀ p, S.checks p z) :
    S.encode (S.decode z) = z := by
  have same (k : K) (p q : S.Stores k) : z ⟨k, .inl p⟩ = z ⟨k, .inl q⟩ := by
    let value (v : V) := if h : k ∈ S.seen v then z ⟨k, .inl ⟨v, h⟩⟩ else S.decode z k
    have link (v w : V) (h : Relation.EqvGen
        (fun i j => k ∈ S.seen i ∧ k ∈ S.seen j ∧ ∃ e, S.src e = i ∧ S.dst e = j) v w) :
        value v = value w := by
      induction h with
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
      | rel v w he =>
        obtain ⟨hv, hw, e, rfl, rfl⟩ := he
        let l : S.Line k := .inr (.inl ⟨e, hv, hw⟩)
        simp only [value, dite_eq_left hv, dite_eq_left hw]
        exact (ok _ k ⟨_, hv⟩ rfl l (.inl rfl)).symm.trans (ok _ k ⟨_, hw⟩ rfl l (.inr rfl))
    simpa only [value, dite_eq_left p.property, dite_eq_left q.property] using
      link _ _ (S.connected k _ _ p.property q.property)
  funext ⟨k, e⟩
  exact (same k (S.store k) (S.start e)).trans (ok _ k (S.start e) rfl e (.inl rfl)).symm

def localState (i : Place C) (z : S.State) : Y.State :=
  fun k => if h : k ∈ S.reads i then z ⟨k, .inr (.inr ⟨i, h⟩)⟩ else S.decode z k

private theorem valid (x : Val a) (y : Val b) (z : S.State)
    (hp : (∏ v, S.base.station v x y z) ≠ 0) : S.encode (S.decode z) = z := by
  apply S.consistent
  intro v
  by_contra h
  exact hp (prod_eq_zero (mem_univ v) (ite_eq_right h))

abbrev backdrop : Backdrop C a b where
  base := S.base
  owner := .inl
  param x y z := S.param x y (S.decode z)
  paramAt i x y z := S.param x y (S.localState i z)
  compatible x y z hp i := by
    refine S.locality i x y _ x y _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro k hk
    rw [localState, dite_eq_left hk]
    exact (congrFun (S.valid x y z hp) ⟨k, .inr (.inr ⟨i, hk⟩)⟩).symm
  local_param i x y z x' y' z' hx hy hz := by
    apply S.locality _ _ _ _ _ _ _ (fun j hj => hx j (congrArg Sum.inl hj))
      (fun j hj => hy j (congrArg Sum.inl hj))
    intro k hk
    simp only [localState, dite_eq_left hk]
    exact hz _ (.inr rfl)
  src := S.src
  dst := S.dst
  meets := S.meets

theorem eval (x : Val a) (y : Val b) (f : X → F) :
    ∑ z : S.State, (∏ v, S.backdrop.base.station v x y z) * f (S.backdrop.param x y z) =
      ∑ a, f (S.param x y a) := by
  let g (z : S.State) := (∏ v, S.base.station v x y z) * f (S.param x y (S.decode z))
  have hinj : Function.Injective S.encode := Function.LeftInverse.injective (g := S.decode) (fun _ => rfl)
  have hgood (a : Y.State) : g (S.encode a) = f (S.param x y a) := by
    have h (v : S.Vertex) : S.checks v (S.encode a) := fun _ _ _ _ _ => rfl
    change (∏ v, if S.checks v (S.encode a) then (1 : F) else 0) * f (S.param x y a) = _
    simp [h]
  trans ∑ z ∈ univ.image S.encode, g z
  · symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have he : (∏ v, S.base.station v x y z) = 0 := by
      by_contra hp
      exact hz (mem_image.mpr ⟨S.decode z, mem_univ _, S.valid x y z hp⟩)
    exact mul_eq_zero_of_left he _
  · rw [sum_image hinj.injOn]
    exact sum_congr rfl (fun z _ => hgood z)

end Sharing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b}

private theorem Routes.connect {Y : Type} (R : Routes G Y) (rel : G.V ⊕ Y → G.V ⊕ Y → Prop)
    (pos : ∀ e, 0 < R.length e)
    (first : ∀ e j, j.val = 0 → rel (.inl (G.src e)) (.inr (R.via e j)))
    (last : ∀ e j, j.val + 1 = R.length e → rel (.inr (R.via e j)) (.inl (G.dst e)))
    (mid : ∀ e j k, j.val + 1 = k.val → rel (.inr (R.via e j)) (.inr (R.via e k))) :
    ∀ h, rel (R.src h) (R.dst h) := by
  rintro ⟨e, i⟩
  have h := pos e
  have hs (j : Fin (R.length e + 1)) :
      (j.val = 0 ∧ R.src ⟨e, j⟩ = .inl (G.src e)) ∨
      ∃ k, k.val + 1 = j.val ∧ R.src ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.cases with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, rfl⟩
  have ht (j : Fin (R.length e + 1)) :
      (j.val = R.length e ∧ R.dst ⟨e, j⟩ = .inl (G.dst e)) ∨
      ∃ k, k.val = j.val ∧ R.dst ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.lastCases with
    | last => exact .inl ⟨rfl, by simp [dst]⟩
    | cast k => exact .inr ⟨k, rfl, by simp [dst]⟩
  rcases hs i with ⟨hs, es⟩ | ⟨j, hs, es⟩ <;> rcases ht i with ⟨ht, et⟩ | ⟨k, ht, et⟩
  · omega
  · rw [es, et]; exact first e k (by omega)
  · rw [es, et]; exact last e j (by omega)
  · rw [es, et]; exact mid e j k (by omega)

structure Fanout (G : Bundled F a b) (T : Trie V d) (I : Type) where
  site : G.V → V × I
  one : Function.Injective site
  near : ∀ e, (site (G.dst e)).1 ∈ T.near (site (G.src e)).1
  group : ∀ e, (site (G.src e)).2 = (site (G.dst e)).2

namespace Fanout
variable {T : Trie V d} (H : Fanout G T I)

def place : Node G.V d → Node V d × I
  | .inl v => (.inl (H.site v).1, (H.site v).2)
  | .inr u => (.inr ((H.site u.1).1, u.2), (H.site u.1).2)

theorem injective : Function.Injective H.place := by
  rintro (v|⟨v, i⟩) (w|⟨w, j⟩) h
  all_goals simp only [place, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    false_and] at h
  · rw [H.one (Prod.ext h.1 h.2)]
  · rw [H.one (Prod.ext h.1.1 h.2), h.1.2]

def side (v w : G.V) (i : Fin (d + 1)) : Relay G.V d :=
  (v, i, T.address (H.site v).1 (H.site w).1 i)

abbrev route : Routes G (Relay G.V d) where
  length _ := (d + 1) + (d + 1)
  via e := Fin.append (H.side (G.src e) (G.dst e))
    (fun j => H.side (G.dst e) (G.src e) j.rev)

def linked (x y : Node G.V d) : Prop :=
  (H.place x).2 = (H.place y).2 ∧ (H.place y).1 ∈ T.adj (H.place x).1

private theorem reverse {x y} (h : H.linked x y) : H.linked y x :=
  ⟨h.1.symm, T.adj_symm h.2⟩

private theorem arm (v w : G.V) : H.linked (.inl v) (.inr (H.side v w 0)) :=
  ⟨rfl, T.root _ _⟩

private theorem next (v w : G.V) (j k : Fin (d + 1)) (hj : j.val + 1 = k.val) :
    H.linked (.inr (H.side v w j)) (.inr (H.side v w k)) := by
  let s : Fin d := ⟨j.val, by have := k.isLt; omega⟩
  have h₁ : j = s.castSucc := Fin.ext rfl
  have h₂ : k = s.succ := Fin.ext hj.symm
  rw [h₁, h₂]
  exact ⟨rfl, T.edge _ _ _⟩

private theorem bridge (e : G.E) :
    H.linked (.inr (H.side (G.src e) (G.dst e) (Fin.last d)))
      (.inr (H.side (G.dst e) (G.src e) (Fin.last d))) :=
  ⟨H.group e, T.join (H.near e)⟩

theorem edges (i : H.route.Hop) : H.linked (H.route.src i) (H.route.dst i) := by
  apply Routes.connect H.route H.linked (fun _ => by change 0 < (d + 1) + (d + 1); omega)
  · intro e j hj
    have he : j = Fin.castAdd (d + 1) (0 : Fin (d + 1)) := Fin.ext hj
    simp only [he, Fin.append_left]
    exact H.arm _ _
  · intro e j hj
    have he : j = Fin.natAdd (d + 1) (Fin.last d) := Fin.ext (by
      change j.val + 1 = (d + 1) + (d + 1) at hj
      change j.val = d + 1 + d
      omega)
    simp only [he, Fin.append_right, Fin.rev_last]
    exact H.reverse (H.arm _ _)
  · intro e j k hjk
    change Fin ((d + 1) + (d + 1)) at j k
    induction j using Fin.addCases <;> induction k using Fin.addCases
    all_goals simp only [Fin.append_left, Fin.append_right]
    · exact H.next _ _ _ _ hjk
    · rename_i j k
      change j.val + 1 = d + 1 + k.val at hjk
      have hj : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
      have hk : k = 0 := Fin.ext (by change k.val = 0; have := j.isLt; omega)
      rw [hj, hk, Fin.rev_zero]
      exact H.bridge e
    · rename_i j k
      change d + 1 + j.val + 1 = k.val at hjk
      have := k.isLt
      omega
    · rename_i j k
      apply H.reverse
      apply H.next
      change d + 1 + j.val + 1 = d + 1 + k.val at hjk
      change (d + 1 - (k.val + 1)) + 1 = d + 1 - (j.val + 1)
      have := k.isLt
      omega

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} (G : Bundled F a b)

def Bundled.ties (u v : G.V) :=
  (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0) +
    (∑ e, if G.dst e = u ∧ G.src e = v then G.width e else 0)

theorem Bundled.ties_le (u v : G.V) : G.ties u v ≤ G.arity v := by
  unfold ties arity
  rw [add_comm (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0)]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.le_add_left _ _)
    exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)
  · exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)

namespace Fanout
variable {G} {T : Trie V d} (H : Fanout G T I)

private theorem side_count (u v : G.V) (s : Relay G.V d) (w : ℕ) :
    (∑ j, if H.side u v j = s then w else 0) =
      if H.side u v s.2.1 = s then w else 0 := by
  apply Fintype.sum_eq_single s.2.1
  intro j hj
  exact ite_eq_right (fun h => hj (congrArg (fun x => x.2.1) h))

theorem hits (s : Relay G.V d) :
    H.route.hits (.inr s) =
      (∑ e, if H.side (G.src e) (G.dst e) s.2.1 = s then G.width e else 0) +
      (∑ e, if H.side (G.dst e) (G.src e) s.2.1 = s then G.width e else 0) := by
  unfold Routes.hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Sum.inr.injEq]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hr := Equiv.sum_comp Fin.revPerm
    (fun j => if H.side (G.dst e) (G.src e) j = s then G.width e else 0)
  simp only [Fin.revPerm_apply] at hr
  rw [hr, side_count, side_count]

theorem total [Field F] : ∑ s, H.route.net.arity (.inr s) = 4 * (d + 1)*∑ e, G.width e := by
  rw [Routes.total_relay]
  change 2 * (∑ e, ((d + 1) + (d + 1)) * G.width e) = _
  rw [← mul_sum]
  ring

private theorem sides_le (s : Relay G.V d) (L R : G.E → G.V) (p : G.E → Prop)
    [DecidablePred p] (h : ∀ e, H.side (L e) (R e) s.2.1 = s → p e) :
    (∑ e, if H.side (L e) (R e) s.2.1 = s then G.width e else 0) ≤
      ∑ e, if p e then G.width e else 0 := by
  apply sum_le_sum
  intro e _
  by_cases he : H.side (L e) (R e) s.2.1 = s
  · rw [ite_eq_left he, ite_eq_left (h e he)]
  · rw [ite_eq_right he]; exact Nat.zero_le _

theorem relay_le [Field F] (s : Relay G.V d) :
    H.route.net.arity (.inr s) ≤ 2 * G.arity s.1 := by
  rw [Routes.relay_arity, hits, Bundled.arity]
  have bound (L R : G.E → G.V) := H.sides_le s L R (fun e => L e = s.1)
    (fun _ he => congrArg Prod.fst he)
  have h := bound G.src G.dst
  have i := bound G.dst G.src
  omega

theorem frozen_relay [Field F] (s : Relay G.V d) (hf : T.frozen (H.site s.1).1) :
    ∃ v, H.route.net.arity (.inr s) ≤ 2 * G.ties s.1 v := by
  let p := (T.peer (H.site s.1).1 s.2.2, (H.site s.1).2)
  let v := if h : ∃ v, H.site v = p then h.choose else s.1
  have unique (u w : G.V) (h : H.side u w s.2.1 = s)
      (hn : (H.site w).1 ∈ T.near (H.site u).1) (hg : (H.site u).2 = (H.site w).2) :
      u = s.1 ∧ w = v := by
    have hu : u = s.1 := congrArg Prod.fst h
    subst u
    have he := congrArg (fun x => x.2.2) h
    simp only [side, Trie.address, ite_eq_left hf] at he
    have hw : H.site w = p := Prod.ext (by unfold p; rw [← he, T.peer_code hn]) hg.symm
    have hx : ∃ v, H.site v = p := ⟨w, hw⟩
    exact ⟨rfl, by unfold v; rw [dite_eq_left hx]; exact H.one (hw.trans hx.choose_spec.symm)⟩
  refine ⟨v, ?_⟩
  rw [Routes.relay_arity, hits, Bundled.ties]
  have hl := H.sides_le s G.src G.dst (fun e => G.src e = s.1 ∧ G.dst e = v)
    (fun e he => unique _ _ he (H.near e) (H.group e))
  have hr := H.sides_le s G.dst G.src (fun e => G.dst e = s.1 ∧ G.src e = v)
    (fun e he => unique _ _ he (T.symm _ _ (H.near e)) (H.group e).symm)
  omega

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Finset Classical Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))

def fixed (v : G.V) := T.frozen (H.site v).1

def exterior := (∀ i, H.fixed (G.left i)) ∧ (∀ i, H.fixed (G.right i))

abbrev freeze (he : H.exterior) : Freeze H.route.net.diagram where
  frozen j := T.fixed (H.place j).1
  exterior := by
    rintro (q|q)
    · exact he.1 q
    · exact he.2 q
  separate i := T.separate (H.edges i.1).2

abbrev frame (he : H.exterior) : (H.freeze he).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := (H.edges i.1).1
  edge i := mem_filter.mpr ⟨(H.edges i.val.1).2, i.property⟩
  full i := (H.edges i.1).2

abbrev term (he : H.exterior) (hw : ∀ e, u ∣ G.width e) : Rounds.LocalTerm F a b h u where
  V := Node V d
  diagram := H.route.net.diagram
  freeze := H.freeze he
  frame := H.frame he
  one := H.injective
  width v w := H.route.net.divisible v w u (fun e _ _ => hw e.1)
  charge v := H.route.net.arity v + (u : ℝ)
  cover v := by rw [Bundled.arity_diagram]; exact le_add_of_nonneg_right (by positivity)
  floor v := le_add_of_nonneg_left (by positivity)

variable (he : H.exterior) (hw : ∀ e, u ∣ G.width e)

theorem eval_term : (H.term he hw).diagram.eval = G.eval := by
  rw [Bundled.eval_diagram, Routes.eval_net]

abbrev Frozen := {v // H.fixed v}
abbrev Mobile := {v // ¬ H.fixed v}

def fixedEquiv : H.Frozen ≃ (H.freeze he).Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, hv⟩ => ⟨v, hv⟩
    | ⟨.inr _, hv⟩ => False.elim hv
  left_inv _ := rfl
  right_inv := by rintro ⟨v|v, hv⟩; rfl; exact False.elim hv

def coreEquiv : H.Mobile ⊕ Relay G.V d ≃ (H.freeze he).Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr v => ⟨.inr v, fun h => h⟩
  invFun
    | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inr v, _⟩ => .inr v
  left_inv := by rintro (v | v) <;> rfl
  right_inv := by rintro ⟨v | v, _⟩ <;> rfl

theorem old_charge (v : G.V) : (H.term he hw).charge (.inl v) = G.arity v + (u : ℝ) := by
  change (H.route.net.arity (.inl v) : ℝ) + u = _
  rw [Routes.old_arity]

theorem core_max {B : ℝ} (hB : 0 ≤ B) (hcore : ∀ v : H.Mobile, G.arity v.val ≤ B)
    (hties : ∀ v w : H.Frozen, G.ties v.val w.val ≤ B) (v : (H.freeze he).Core) :
    (H.term he hw).charge v.val ≤ 2 * B + u := by
  obtain ⟨v|v, hv⟩ := v
  · rw [old_charge]
    have := hcore ⟨v, hv⟩
    change (G.arity v : ℝ) ≤ B at this
    linarith
  · have hh : (H.route.net.arity (.inr v) : ℝ) ≤ 2 * B := by
      by_cases h : H.fixed v.1
      · obtain ⟨w, hw⟩ := H.frozen_relay v h
        have hb : (G.ties v.1 w : ℝ) ≤ B := by
          by_cases ht : H.fixed w
          · exact hties ⟨v.1, h⟩ ⟨w, ht⟩
          · exact (Nat.cast_le.mpr (G.ties_le _ w)).trans (hcore ⟨w, ht⟩)
        exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.ties v.1 w : ℝ) by exact_mod_cast hw).trans
          (by gcongr)
      · exact (show (H.route.net.arity (.inr v) : ℝ) ≤ 2 * (G.arity v.1 : ℝ) by
          exact_mod_cast H.relay_le v).trans (mul_le_mul_of_nonneg_left (hcore ⟨v.1, h⟩) (by norm_num))
    exact add_le_add_left hh _

theorem core_sum :
    (∑ v : (H.freeze he).Core, (H.term he hw).charge v.val) =
      (∑ v : H.Mobile, ((G.arity v.val : ℝ) + u)) +
        4 * (d + 1) * (∑ e, (G.width e : ℝ)) + Fintype.card (Relay G.V d) * (u : ℝ) := by
  rw [← (H.coreEquiv he).sum_comp, Fintype.sum_sum_type]
  change (∑ v : H.Mobile, (H.term he hw).charge (.inl v.val)) +
    (∑ v : Relay G.V d, ((H.route.net.arity (.inr v) : ℝ) + u)) = _
  have ht : (∑ v, (H.route.net.arity (.inr v) : ℝ)) = 4 * (d + 1) * (∑ e, (G.width e : ℝ)) := by
    exact_mod_cast H.total
  simp only [Routes.old_arity, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht, add_assoc]

theorem frozen_sum (f : ℝ → ℝ) :
    (∑ v : (H.freeze he).Fixed, f ((H.term he hw).charge v.val)) =
      ∑ v : H.Frozen, f (G.arity v.val + (u : ℝ)) := by
  rw [← (H.fixedEquiv he).sum_comp]
  exact sum_congr rfl (fun v _ => congrArg f (old_charge H he hw v.val))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

variable {F V I : Type} {a b : Wire}

namespace Bundled
variable (G : Bundled F a b) (u : ℕ)

private def paddedCode (e : G.E) : G.state e ↪ (Fin (Diagram.padWidth u (G.width e)) → Bool) where
  toFun s i := if h : i.val < G.width e then G.code e s ⟨i.val, h⟩ else false
  inj' x y h := by
    apply (G.code e).injective
    funext i
    simpa using congrFun h (Fin.castLE (Diagram.le_padWidth u (G.width e)) i)

abbrev pad : Bundled F a b :=
  { G with width := fun e => Diagram.padWidth u (G.width e), code := G.paddedCode u }

theorem eval_pad [Field F] : (G.pad u).eval = G.eval := rfl

theorem divisible_pad (hu : 0 < u) (e : G.E) : u ∣ (G.pad u).width e :=
  Diagram.dvd_padWidth hu _

def degree (v : G.V) :=
  (∑ e, if G.src e = v then 1 else 0) + (∑ e, if G.dst e = v then 1 else 0)

private theorem round_le (p q : G.E → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ e, p e → q e) :
    (∑ e, if p e then Diagram.padWidth u (G.width e) else 0) ≤
      (∑ e, if p e then G.width e else 0) + u * ∑ e, if q e then 1 else 0 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : p e
  · simpa [he, h e he] using Diagram.padWidth_le u (G.width e)
  · simp [he]

theorem arity_pad (v : G.V) : (G.pad u).arity v ≤ G.arity v + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v) _ (fun _ h => h)
  have ht := G.round_le u (fun e => G.dst e = v) _ (fun _ h => h)
  simp only [arity, pad, degree, mul_add]
  omega

theorem ties_pad (v w : G.V) : (G.pad u).ties v w ≤ G.ties v w + u * G.degree v := by
  have hs := G.round_le u (fun e => G.src e = v ∧ G.dst e = w) (fun e => G.src e = v)
    (fun _ h => h.1)
  have ht := G.round_le u (fun e => G.dst e = v ∧ G.src e = w) (fun e => G.dst e = v)
    (fun _ h => h.1)
  simp only [ties, pad, degree, mul_add]
  omega

theorem total_pad : ∑ e, (G.pad u).width e ≤ (∑ e, G.width e) + Fintype.card G.E * u := by
  simpa [sum_add_distrib] using sum_le_sum (fun e (_ : e ∈ univ) => Diagram.padWidth_le u (G.width e))

end Bundled

namespace Fanout
variable {G : Bundled F a b} {d : ℕ} {T : Trie V d}

abbrev pad (H : Fanout G T I) (u : ℕ) : Fanout (G.pad u) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

variable [Field F] [Fintype V] {h u : ℕ} (H : Fanout G T (Packing.Cell h))

abbrev finish (he : H.exterior) (hu : 0 < u) : Rounds.LocalTerm F a b h u :=
  (H.pad u).term he (G.divisible_pad u hu)

theorem eval_finish (he : H.exterior) (hu : 0 < u) : (H.finish he hu).diagram.eval = G.eval :=
  ((H.pad u).eval_term he _).trans (G.eval_pad u)

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))

def exponent (c ℓ : ℕ) := 64 * (c + ℓ + 1) ^ 2

structure Caps (P : Input F a b h D T R g W) (ℓ : ℕ) : Prop where
  cells : Fintype.card V ≤ D ^ c * Fintype.card P.V
  size : ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T ≤ (D : ℝ) ^ c * W
  degree : ∀ v, G.degree v ≤ D ^ c
  frozenCount : (Fintype.card H.Frozen : ℝ) * D * T ≤ c * W
  frozenMax : ∀ v : H.Frozen, (G.arity v.val : ℝ) ≤ c * (D : ℝ) * T
  frozenSquare : (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) ≤ c * W * T
  coreMax : ∀ v : H.Mobile, (G.arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  ties : ∀ v w : H.Frozen, (G.ties v.val w.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2)
  coreSum : (∑ v : H.Mobile, (G.arity v.val : ℝ)) ≤ c * W * (1 + (d : ℝ))
  edges : (∑ e, (G.width e : ℝ)) ≤ c * W * (1 + (d : ℝ))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Bundled
open Classical Finset

variable {F V E : Type} {a b : Wire}

private theorem push_total [Fintype V] [Fintype E] (f : E → V) (w : E → ℕ) :
    (∑ v, ∑ e, if f e = v then w e else 0) = ∑ e, w e := by
  rw [sum_comm]
  simp

variable (G : Bundled F a b)

theorem degree_total : ∑ v, G.degree v = 2 * Fintype.card G.E := by
  unfold degree
  rw [sum_add_distrib, push_total, push_total]
  simp [two_mul]

theorem arity_total : ∑ v, G.arity v = wd a + wd b + 2 * ∑ e, G.width e := by
  unfold arity
  simp only [Fintype.card_subtype, card_filter, sum_add_distrib, push_total, sum_const, card_univ,
    card_slots, smul_eq_mul, mul_one]
  ring

theorem width_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    ∑ e, G.width e ≤ ∑ v, G.arity (f v) := by
  choose j hj using h
  rw [← push_total j G.width]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then G.width e else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right he]; exact Nat.zero_le _
    _ ≤ G.arity (f v) := by unfold arity; omega

theorem count_le_source [Fintype V] (f : V → G.V) (h : ∀ e, G.src e ∈ Set.range f) :
    Fintype.card G.E ≤ ∑ v, G.degree (f v) := by
  choose j hj using h
  rw [show Fintype.card G.E = ∑ _ : G.E, 1 by simp, ← push_total j (fun _ => 1)]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ∑ e, if G.src e = f v then 1 else 0 := by
      apply sum_le_sum
      intro e _
      by_cases he : j e = v
      · rw [← hj e, he, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right he]; exact Nat.zero_le _
    _ ≤ G.degree (f v) := Nat.le_add_right _ _

theorem sum_mobile (p : G.V → Prop) [DecidablePred p] (hl : ∀ i, ¬ p (G.left i))
    (hr : ∀ i, ¬ p (G.right i)) : ∑ v : {v // p v}, G.arity v.val ≤ 2 * ∑ e, G.width e := by
  let cost (v : G.V) := (∑ e, if G.src e = v then G.width e else 0) +
    (∑ e, if G.dst e = v then G.width e else 0)
  have he (v : {v // p v}) : G.arity v.val = cost v.val := by
    have h₁ (i) : G.left i ≠ v.val := fun h => hl i (h.symm ▸ v.property)
    have h₂ (i) : G.right i ≠ v.val := fun h => hr i (h.symm ▸ v.property)
    simp [arity, cost, h₁, h₂]
  simp_rw [he]
  calc
    _ = ∑ v ∈ univ.filter p, cost v := (sum_subtype _ (by simp) cost).symm
    _ ≤ ∑ v, cost v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [show (∑ v, cost v) = _ from sum_add_distrib, push_total, push_total, two_mul]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Bundled
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical Packing Real

def proxy (M r e : ℕ) := 4 * sqrt ((M : ℝ) * r * e) + M

theorem proxy_nonneg (M r e : ℕ) : 0 ≤ proxy M r e := by unfold proxy; positivity

theorem chunk_le {M e : ℕ} (r : ℕ) (s : Chunk.Shape M e) (j : Fin M) :
    Chunk.width r (s.val j).val * sqrt M ≤ proxy M r e := by
  have h : (s.val j).val ≤ e := Nat.le_of_lt_succ (s.val j).isLt
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by have := j.isLt; omega)
  have hm : sqrt (M : ℝ) ≤ M := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    _ ≤ (4 * sqrt ((r : ℝ) * e) + 1) * sqrt M := by
      gcongr
      refine (Chunk.width_le _ _).trans ?_
      gcongr
    _ ≤ _ := by
      unfold proxy
      rw [mul_assoc (M : ℝ), sqrt_mul (by positivity : (0 : ℝ) ≤ M)]
      linarith

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) {a b : Wire}

def seamWidth (_ : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ) (e : E) :=
  proxy M r (d e)

def legWidth (i : Place C) := proxy M r (item C i).a + proxy M t (item C i).b

omit [Field F] [Fintype E] [Fintype V] in
theorem legWidth_nonneg (i : Place C) : 0 ≤ legWidth C i := add_nonneg (proxy_nonneg ..) (proxy_nonneg ..)

namespace Backdrop

variable {C d} (B : Backdrop C a b) (p : Profile C d) (P : ℕ)

abbrev emitted := (B.emit p P p.widths).net

def chamberLoad (d : E → ℕ) (v : V) :=
  push B.src (seamWidth C d) v + push B.dst (seamWidth C d) v +
    push Sigma.fst (legWidth C) v

theorem chamberA (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inl (v, j))) =
      (∑ e, if B.src e = v then p.widths.seam (e, j) else 0) +
      (∑ e, if B.dst e = v then p.widths.seam (e, j) else 0) +
      ∑ i, if i.1 = v then p.widths.leg (.inl (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem chamberB (v : V) (j : Fin M) :
    (B.emitted p P).arity (.inr (.inr (v, j))) =
      ∑ i, if i.1 = v then p.widths.leg (.inr (i, j)) else 0 := by
  rw [Attach.right_arity]
  simp [Bundled.arity, chambers, seamEnd, socket, Grid.map, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

theorem station (v : B.base.V) :
    (B.emitted p P).arity (.inl v) = B.base.arity v +
      ∑ i, if B.owner i = v then
        (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0 := by
  rw [Attach.left_arity]
  simp only [arm, Grid.point, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

private theorem push_est {Y Z : Type} [Fintype Y] (loc : Y → Z) (v : Z) (w : Y → ℕ)
    (cost : Y → ℝ) (x : ℝ) (hw : ∀ i, w i * x ≤ cost i) :
    (∑ i, if loc i = v then w i else 0 : ℕ) * x ≤ push loc cost v := by
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : loc i = v <;> simp [h, hw i]

theorem station_le (v : B.base.V) : ((B.emitted p P).arity (.inl v) : ℝ) ≤
    B.base.arity v + push B.owner (legWidth C) v := by
  rw [station, Nat.cast_add]
  gcongr
  rw [← mul_one (↑(∑ i, if B.owner i = v then
    (∑ j, p.widths.leg (.inl (i, j))) + (∑ j, p.widths.leg (.inr (i, j))) else 0) : ℝ)]
  apply push_est
  intro i
  rw [mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  exact add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem chamber_le (s : Grid M V) :
    (B.emitted p P).arity (.inr s) * sqrt M ≤ B.chamberLoad d (Grid.point s) := by
  have h (v : V) (j : Fin M) (f : E → V) :=
    push_est f v (fun e => p.widths.seam (e, j)) (seamWidth C d) (sqrt M)
      (fun e => chunk_le r (p.1 (.inl e)) j)
  rcases s with ⟨v, j⟩ | ⟨v, j⟩
  · rw [chamberA, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    refine add_le_add (add_le_add (h v j B.src) (h v j B.dst)) ?_
    apply push_est
    intro i
    exact (chunk_le r (p.1 (.inr i)) j).trans (le_add_of_nonneg_right (proxy_nonneg ..))
  · rw [chamberB]
    have hn (f : E → V) := push_nonneg f (seamWidth C d) (fun _ => proxy_nonneg ..) v
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (hn B.src) (hn B.dst)))
    apply push_est
    intro i
    exact (chunk_le t (p.2 i) j).trans (le_add_of_nonneg_left (proxy_nonneg ..))

theorem emitted_width :
    (∑ e, ((B.emitted p P).width e : ℝ)) ≤
      (∑ e, (B.base.width e : ℝ)) + (∑ e, seamWidth C d e) + ∑ i, legWidth C i := by
  simp only [emitted, Attach.net, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  rw [← sum_add_distrib, ← add_assoc]
  refine add_le_add (add_le_add le_rfl (sum_le_sum ?_)) (sum_le_sum ?_)
  · exact fun e _ => Chunk.total_width r (p.1 (.inl e))
  · exact fun i _ => add_le_add (Chunk.total_width r (p.1 (.inr i))) (Chunk.total_width t (p.2 i))

theorem emitted_total : (∑ v, ((B.emitted p P).arity v : ℝ)) ≤
    (∑ v, (B.base.arity v : ℝ)) + 2 * ((∑ e, seamWidth C d e) + ∑ i, legWidth C i) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum, Bundled.arity_total, Bundled.arity_total]
  push_cast
  linarith only [B.emitted_width p P]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g : ℕ} {W : ℝ} (P : Input F a b h D T R g W)

structure Steering {V : Type} (adj : V → Finset V) (n : ℕ) where
  rank : V → V → Fin (n + 1)
  inject : ∀ v, Set.InjOn (rank v) (insert v (adj v) : Finset V)

def Steering.any {V : Type} (adj : V → Finset V) (n : ℕ) (h : ∀ v, (adj v).card ≤ n) :
    Steering adj n := by
  let f (v : V) : ↥(insert v (adj v)) ↪ Fin (n + 1) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact (card_insert_le ..).trans (Nat.add_le_add_right (h v) 1)))
  refine ⟨fun v w => if h : w ∈ insert v (adj v) then f v ⟨w, h⟩ else 0, ?_⟩
  intro v x hx y hy he
  change x ∈ insert v (adj v) at hx
  change y ∈ insert v (adj v) at hy
  simp only [dite_eq_left hx, dite_eq_left hy] at he
  exact congrArg Subtype.val ((f v).injective he)

structure Geo (k : ℕ) where
  site : V ↪ P.V × Cell h
  near : ∀ e, let p := site (S.src e); let q := site (S.dst e)
    p.2 = q.2 ∧ (q.1 = p.1 ∨ q.1 ∈ P.adj p.1)
  count : ∀ v, (C v).stations.length ≤ D ^ k
  chunks : M ≤ D ^ k
  degree : g ≤ D ^ k
  frozen : Place C → Prop
  left : ∀ i, frozen (S.left i)
  right : ∀ i, frozen (S.right i)
  steer : Steering P.adj (D ^ k) := Steering.any _ _ (fun i => (P.degree i).trans degree)

abbrev Position := S.Vertex ⊕ Grid M V

def home : S.Position → V
  | .inl (.inl i) => i.1
  | .inl (.inr (.inl v)) | .inl (.inr (.inr v)) => v
  | .inr s => Grid.point s

abbrev Slot (M D k : ℕ) := (Bool × Fin (D ^ k)) ⊕ (Bool ⊕ (Fin M ⊕ Fin M))

def frozenSlot {M D k : ℕ} : Slot M D k → Prop
  | .inl i => i.1 = true
  | .inr _ => False

def radius (k : ℕ) := 8 * (k + 1)

namespace Geo

variable {S P} {k : ℕ} (G : S.Geo P k)

def slot : S.Position → Slot M D k
  | .inl (.inl i) => .inl (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)
  | .inl (.inr (.inl _)) => .inr (.inl false)
  | .inl (.inr (.inr _)) => .inr (.inl true)
  | .inr (.inl p) => .inr (.inr (.inl p.2))
  | .inr (.inr p) => .inr (.inr (.inr p.2))

def place (x : S.Position) : (P.V × Slot M D k) × Cell h :=
  (((G.site (S.home x)).1, G.slot x), (G.site (S.home x)).2)

theorem one : Function.Injective G.place := by
  intro x y h
  have he : S.home x = S.home y := G.site.injective (congrArg (fun p => (p.1.1, p.2)) h)
  have hf : G.slot x = G.slot y := congrArg (fun p => p.1.2) h
  rcases x with ((⟨v, i⟩ | v | v) | (⟨v, i⟩ | ⟨v, i⟩)) <;>
    rcases y with ((⟨u, j⟩ | u | u) | (⟨u, j⟩ | ⟨u, j⟩))
  all_goals simp only [slot, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hf
  all_goals change v = u at he
  all_goals subst u
  · have : i = j := Fin.ext (congrArg (fun x : Fin (D ^ k) => x.val) hf.2)
    rw [this]
  · rfl
  · rfl
  · rw [hf]
  · rw [hf]

def neighbors (_ : S.Geo P k) (p : P.V × Slot M D k) :=
  insert p.1 (P.adj p.1) ×ˢ (univ : Finset (Slot M D k))

theorem symmetric (x y : P.V × Slot M D k) (h : x ∈ G.neighbors y) : y ∈ G.neighbors x := by
  simp only [neighbors, mem_product, mem_univ, and_true, mem_insert] at h ⊢
  exact h.imp Eq.symm (P.sym _ _)

include G in
theorem slot_count (hD : 4 ≤ D) : Fintype.card (Slot M D k) ≤ 6 * D ^ k := by
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  have := G.chunks
  have : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  omega

theorem polynomial (hD : 4 ≤ D) (k : ℕ) : 64 * (D ^ k) ^ 3 ≤ D ^ radius k := by
  calc
    _ ≤ D ^ 3 * (D ^ k) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 3)
    _ = D ^ (3 + k * 3) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold radius; omega)

include G in
theorem host_count (hD : 4 ≤ D) :
    Fintype.card (P.V × Slot M D k) ≤ D ^ radius k * Fintype.card P.V := by
  rw [Fintype.card_prod, mul_comm]
  apply Nat.mul_le_mul_right
  exact ((G.slot_count hD).trans (Nat.mul_le_mul (by decide : 6 ≤ 64) (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans
    (polynomial hD k)

theorem neighbor_count (hD : 4 ≤ D) (v : P.V × Slot M D k) :
    (G.neighbors v).card ≤ D ^ radius k := by
  rw [neighbors, card_product, card_univ]
  have h₁ := (card_insert_le v.1 (P.adj v.1)).trans (Nat.add_le_add_right ((P.degree _).trans G.degree) 1)
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul h₁ (G.slot_count hD)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD k

variable {d : ℕ} (hD : D = 2 ^ d) (hD' : 4 ≤ D)

def steeringCode (hc : M ≤ D ^ k) : Fin (D ^ k + 1) × Slot M D k ↪ Address (radius k * d) := by
  apply binaryCode
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  rw [mul_comm (radius k), pow_mul, ←hD]
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (D ^ k + 1) * (6 * D ^ k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 64 * (D ^ k) ^ 3 := by nlinarith [Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)]
    _ ≤ _ := polynomial hD' k

abbrev tree : Trie (P.V × Slot M D k) (radius k * d) where
  near := G.neighbors
  symm := G.symmetric
  frozen v := frozenSlot v.2
  code v w := steeringCode hD hD' G.chunks (G.steer.rank v.1 w.1, w.2)
  inject v x hx y hy he := by
    obtain ⟨he, hs⟩ := Prod.mk.inj ((steeringCode hD hD' G.chunks).injective he)
    exact Prod.ext (G.steer.inject _ (mem_product.mp hx).1 (mem_product.mp hy).1 he) hs

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (L : ℕ)

private theorem contacts (i : (S.backdrop.emitted p L).E) :
    let s := G.place ((S.backdrop.emitted p L).src i)
    let t := G.place ((S.backdrop.emitted p L).dst i)
    s.2 = t.2 ∧ (t.1.1 = s.1.1 ∨ t.1.1 ∈ P.adj s.1.1) := by
  rcases i with ⟨i, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near j.val
  · exact ⟨rfl, .inl rfl⟩
  · exact G.near i
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

abbrev layout : Fanout (S.backdrop.emitted p L) (G.tree hD hD') (Cell h) where
  site := G.place
  one := G.one
  group i := (G.contacts p L i).1
  near i := mem_product.mpr ⟨mem_insert.mpr (G.contacts p L i).2, mem_univ _⟩

theorem fixed_item (i : Place C) :
    (G.layout hD hD' p L).fixed (.inl (.inl i)) ↔ G.frozen i := by
  change decide (G.frozen i) = true ↔ _
  simp

theorem exposed : (G.layout hD hD' p L).exterior :=
  ⟨fun i => (G.fixed_item hD hD' p L _).mpr (G.left i),
    fun i => (G.fixed_item hD hD' p L _).mpr (G.right i)⟩

def frozenEquiv : {i // G.frozen i} ≃ (G.layout hD hD' p L).Frozen where
  toFun i := ⟨.inl (.inl i.val), (G.fixed_item hD hD' p L _).mpr i.property⟩
  invFun
    | ⟨.inl (.inl i), hi⟩ => ⟨i, (G.fixed_item hD hD' p L _).mp hi⟩
    | ⟨.inl (.inr (.inl _)), hi⟩ | ⟨.inl (.inr (.inr _)), hi⟩
    | ⟨.inr (.inl _), hi⟩ | ⟨.inr (.inr _), hi⟩ => False.elim hi
  left_inv _ := rfl
  right_inv := by
    rintro ⟨((i | v | v) | (v|v)), hi⟩
    · rfl
    all_goals exact False.elim hi

end Geo
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Finset

variable {c d D T u ℓ C : ℕ}

theorem exponent_bounds (hC : exponent c ℓ ≤ C) :
    3 * c + ℓ + 2 ≤ C ∧ 8 * (c + 1) ^ 2 ≤ C := by
  unfold exponent at hC
  constructor <;> nlinarith [Nat.zero_le (c * ℓ)]

theorem host_bound (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hC : exponent c ℓ ≤ C) :
    (1 + (c * d + 1) * 2 ^ (c * d)) * D ^ c ≤ D ^ C ∧ (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 ∧
      max 3 (2 ^ (c * d)) ≤ D ^ C := by
  have hc := (exponent_bounds hC).1
  have he : 2 ^ (c * d) = D ^ c := by rw [hD, ← pow_mul, mul_comm c]
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hq : c * d + 1 ≤ D ^ c := by rw [← he]; exact Nat.lt_two_pow_self
  have hr : (c * d + 1) * 2 ^ (c * d) ≤ (D ^ c) ^ 2 := by rw [he, pow_two]; gcongr
  have h := Nat.pow_le_pow_right (by omega : 0 < D) (show 3 * c + 1 ≤ C by omega)
  refine ⟨?_, hr, max_le ?_ ?_⟩
  · refine le_trans ?_ h
    rw [pow_succ, mul_comm 3 c, pow_mul D c 3]
    calc
      _ ≤ (1 + (D ^ c) ^ 2) * D ^ c := by gcongr
      _ ≤ (D ^ c) ^ 3 * 2 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ c)]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · exact (show 3 ≤ D by omega).trans (Nat.le_self_pow (by omega) _)
  · rw [he]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem padding_budget (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C) (hs : u * D ^ C ≤ T) :
    (u : ℝ) * ((D : ℝ) ^ c) ^ 3 ≤ T ∧
      ((u : ℝ) * ((D : ℝ) ^ c + 1)) * (4 * (D : ℝ) ^ ℓ) ≤ T := by
  have hc := (exponent_bounds hC).1
  have hp : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hb (n) (hn : n ≤ C) : u * D ^ n ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hn)).trans hs
  have h₁ := hb (c * 3) (by omega)
  rw [pow_mul] at h₁
  have h₂ : u * (D ^ c + 1) * (4 * D ^ ℓ) ≤ T := calc
    _ ≤ u * (D ^ c * 2) * (4 * D ^ ℓ) := by gcongr; omega
    _ = u * D ^ c * D ^ ℓ * 8 := by ring
    _ ≤ u * D ^ c * D ^ ℓ * D ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = u * D ^ (c + ℓ + 2) := by simp [pow_add, mul_assoc]
    _ ≤ T := hb _ (by omega)
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open Classical Finset Rounds Packing

variable {F V : Type} [Field F] [Fintype V] {a b : Wire} {c d h D T R g u C ℓ : ℕ} {W : ℝ}
  {G : Bundled F a b} {S : Trie V (c * d)} (H : Fanout G S (Cell h))
  (P : Input F a b h D T R g W)

omit [Field F] in
private theorem charge_pad (h : H.Caps P ℓ) (u : ℕ) (v : G.V) :
    ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (u : ℝ) * ((D : ℝ) ^ c + 1) := by
  have hh : (G.pad u).arity v ≤ G.arity v + u * D ^ c :=
    (G.arity_pad u v).trans (by gcongr; exact h.degree v)
  have ht : ((G.pad u).arity v : ℝ) ≤ G.arity v + u * (D : ℝ) ^ c := by exact_mod_cast hh
  linarith

omit [Field F] in
private theorem size_pad (h : H.Caps P ℓ) (hD : 4 ≤ D) (hC : exponent c ℓ ≤ C)
    (hs : u * D ^ C ≤ T) :
    ((Fintype.card G.V : ℝ) + Fintype.card G.E) * u * ((D : ℝ) ^ c) ^ 2 ≤ W := by
  have hp : 0 < (D : ℝ) ^ c := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = ((Fintype.card G.V : ℝ) + Fintype.card G.E) * (u * ((D : ℝ) ^ c) ^ 3) := by ring
    _ ≤ ((Fintype.card G.V : ℝ) + Fintype.card G.E) * T := by
      gcongr
      exact (padding_budget hD hC hs).1
    _ ≤ _ := h.size.trans_eq (mul_comm _ _)

private theorem sum_finish (hcap : H.Caps P ℓ) (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) :
    (∑ v : (H.finish he hu).freeze.Core, (H.finish he hu).charge v.val) ≤ C * W * (1 + (d : ℝ)) ^ 2 := by
  let p := (D : ℝ) ^ c
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
  have ht := H.size_pad P hcap hD' hC hs
  have hW : 0 ≤ W := le_trans (by positivity) ht
  have hv : (Fintype.card G.V : ℝ) * u * p ^ 2 ≤ W := le_trans (by gcongr; simp) ht
  have hj : (Fintype.card G.E : ℝ) * u ≤ W := calc
    _ ≤ (Fintype.card G.E : ℝ) * u * p ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
    _ ≤ _ := le_trans (by gcongr; simp) ht
  have hrelay : (Fintype.card (Relay G.V (c * d)) : ℝ) * u ≤ W := by
    have hh : Fintype.card (Relay G.V (c * d)) ≤ Fintype.card G.V * (D ^ c) ^ 2 := by
      simp only [Relay, Address, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      exact Nat.mul_le_mul_left _ (host_bound hD hD' hC).2.1
    calc
      _ ≤ (Fintype.card G.V : ℝ) * p ^ 2 * u := by gcongr; unfold p; exact_mod_cast hh
      _ = (Fintype.card G.V : ℝ) * u * p ^ 2 := by ring
      _ ≤ _ := hv
  have hold : (∑ v : H.Mobile, (((G.pad u).arity v.val : ℝ) + u)) ≤
      c * W * (1 + (d : ℝ)) + 2 * W := by
    have hb : (Fintype.card H.Mobile : ℝ) ≤ Fintype.card G.V :=
      Nat.cast_le.mpr (Fintype.card_subtype_le _)
    calc
      _ ≤ ∑ v : H.Mobile, ((G.arity v.val : ℝ) + u * (p + 1)) :=
        sum_le_sum fun v _ => H.charge_pad P hcap u v.val
      _ = (∑ v : H.Mobile, (G.arity v.val : ℝ)) + Fintype.card H.Mobile * (u * (p + 1)) := by
        simp [sum_add_distrib]
      _ ≤ c * W * (1 + (d : ℝ)) + Fintype.card G.V * (u * (2 * p ^ 2)) := by
        gcongr
        · exact hcap.coreSum
        · nlinarith only [hp]
      _ ≤ _ := by linarith only [hv]
  have hsum : (∑ e, ((G.pad u).width e : ℝ)) ≤ c * W * (1 + (d : ℝ)) + W := by
    have hb := G.total_pad u
    have hh : (∑ e, ((G.pad u).width e : ℝ)) ≤ (∑ e, (G.width e : ℝ)) + Fintype.card G.E * (u : ℝ) := by
      exact_mod_cast hb
    exact hh.trans (add_le_add hcap.edges hj)
  have hh := (H.pad u).core_sum he (G.divisible_pad u hu)
  refine hh.trans_le ?_
  push_cast
  calc
    _ ≤ (c * W * (1 + (d : ℝ)) + 2 * W) + 4 * (c * d + 1) * (c * W * (1 + d) + W) + W := by
      exact add_le_add (add_le_add hold (mul_le_mul_of_nonneg_left hsum (by positivity))) hrelay
    _ ≤ 8 * ((c : ℝ) + 1) ^ 2 * W * (1 + d) ^ 2 := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    _ ≤ _ := by gcongr; exact_mod_cast (exponent_bounds hC).2

private theorem max_finish (hcap : H.Caps P ℓ) (hD : 4 ≤ D)
    (hC : exponent c ℓ ≤ C) (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior)
    (v : (H.finish he hu).freeze.Core) :
    (H.finish he hu).charge v.val * (D : ℝ) ^ ℓ ≤ T := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 2)
  let p := (D : ℝ) ^ c
  have hh := (H.pad u).core_max he (G.divisible_pad u hu) (B := B + u * p)
    (by unfold B p; positivity) (by
      intro w
      exact (show ((G.pad u).arity w.val : ℝ) ≤ G.arity w.val + (u : ℝ) * p by
        have := H.charge_pad P hcap u w.val
        unfold p; linarith).trans (add_le_add_left (hcap.coreMax w) _)) (by
      intro w w'
      have h₁ := (G.ties_pad u w.val w'.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left u (hcap.degree w.val)) _)
      exact (show ((G.pad u).ties w.val w'.val : ℝ) ≤ G.ties w.val w'.val + (u : ℝ) * p by
        unfold p; exact_mod_cast h₁).trans (add_le_add_left (hcap.ties w w') _)) v
  have hD' : 4 ≤ (D : ℝ) := by exact_mod_cast hD
  have h₁ : B * (D : ℝ) ^ ℓ ≤ T / 4 := by
    have h : B * (D : ℝ) ^ ℓ = T / (D : ℝ) ^ 2 := by
      unfold B
      rw [pow_add]
      field_simp
    rw [h]
    gcongr
    nlinarith
  have h₂ : (u : ℝ) * (p + 1) * (4 * (D : ℝ) ^ ℓ) ≤ T := (padding_budget hD hC hs).2
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith only [h₁, h₂, show 0 ≤ (u : ℝ) * (D : ℝ) ^ ℓ by positivity]

theorem concentrated (hD : D = 2 ^ d) (hD' : 4 ≤ D) (hc : 1 ≤ c) (hC : exponent c ℓ ≤ C)
    (hu : 0 < u) (hs : u * D ^ C ≤ T) (he : H.exterior) (hcap : H.Caps P ℓ) :
    Concentrated P (H.finish he hu) C d ℓ := by
  have hC₄ : 4 * c ≤ C := by have := (exponent_bounds hC).2; nlinarith
  have hCc : c ≤ C := by omega
  have hW : 0 ≤ W := le_trans (by positivity) (H.size_pad P hcap hD' hC hs)
  have hscale : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hp : (u : ℝ) * ((D : ℝ) ^ c + 1) ≤ T := by
    refine (le_mul_of_one_le_right (by positivity) ?_).trans (padding_budget hD' hC hs).2
    have : 1 ≤ (D : ℝ) ^ ℓ := one_le_pow₀ hscale
    linarith
  have charge (v : G.V) : ((G.pad u).arity v : ℝ) + u ≤ G.arity v + (T : ℝ) :=
    (H.charge_pad P hcap u v).trans (add_le_add_right hp _)
  have host := host_bound hD hD' hC
  let H' := H.pad u
  have hw := G.divisible_pad u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, H.max_finish P hcap hD' hC hu hs he,
    H.sum_finish P hcap hD hD' hc hC hu hs he⟩
  · change Fintype.card (Node V (c * d)) ≤ _
    rw [node_count]
    calc
      _ ≤ (1 + (c * d + 1) * 2 ^ (c * d)) * (D ^ c * Fintype.card P.V) := Nat.mul_le_mul_left _ hcap.cells
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ host.1
  · intro v
    exact (S.core_degree v).trans (by omega)
  · intro v
    exact (S.degree v).trans host.2.2
  · rw [← Fintype.card_congr (H'.fixedEquiv he)]
    exact hcap.frozenCount.trans (by gcongr)
  · intro v
    obtain ⟨w, rfl⟩ := (H'.fixedEquiv he).surjective v
    change (H'.term he hw).charge (.inl w.val) ≤ _
    rw [H'.old_charge he hw]
    calc
      _ ≤ G.arity w.val + (T : ℝ) := charge w.val
      _ ≤ (c : ℝ) * D * T + D * T := add_le_add (hcap.frozenMax w)
        (le_mul_of_one_le_left (by positivity) hscale)
      _ = ((c : ℝ) + 1) * D * T := by ring
      _ ≤ _ := by gcongr; exact_mod_cast (show c + 1 ≤ C by omega)
  · refine (H'.frozen_sum he hw (fun t => t ^ 2)).trans_le ?_
    have hsum : (Fintype.card H.Frozen : ℝ) * T ≤ c * W := calc
      _ ≤ Fintype.card H.Frozen * (D : ℝ) * T := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hscale
      _ ≤ _ := hcap.frozenCount
    calc
      _ ≤ ∑ v : H.Frozen, (2 * (G.arity v.val : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2) := by
        apply sum_le_sum
        intro v _
        have hb := pow_le_pow_left₀ (by positivity) (charge v.val) 2
        nlinarith only [hb, sq_nonneg ((G.arity v.val : ℝ) - T)]
      _ = 2 * (∑ v : H.Frozen, (G.arity v.val : ℝ) ^ 2) + 2 * (Fintype.card H.Frozen * T) * T := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ 4 * (c : ℝ) * W * T := by
        linarith only [hcap.frozenSquare, mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg T)]
      _ ≤ _ := by gcongr; exact_mod_cast hC₄

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Packing Classical
variable {F : Type} {x y : Wire} {h u d e : ℕ}

abbrev Short (h d : ℕ) := Fin d ⊕ Fin h

def tag (c : Fin d) (s : Cell h) : Short h d → Bool :=
  Sum.elim (fun j => decide (j = c)) (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell]) s)

theorem tag_injective {c c' : Fin d} {s s' : Cell h} (ht : tag c s = tag c' s') :
    c = c' ∧ s = s' := by
  have h₁ := congrFun ht (.inl c)
  have h₂ := congrArg (fun f => f ∘ Sum.inr) ht
  refine ⟨by simpa [tag] using h₁.symm, ?_⟩
  exact (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell])).injective h₂

structure Record (S : Scheme F) (h d e : ℕ) where
  short : S.Span → Short h d → Bool
  long : B S.m → Fin d → Fin e → Bool

abbrev format (S : Scheme F) (h d e : ℕ) : Format where
  obj := Record S h d e
  pins := (S.Span × Short h d) ⊕ (B S.m × Fin d × Fin e)
  code :=
    { toFun := fun t => Sum.elim (fun v => t.short v.1 v.2) (fun v => t.long v.1 v.2.1 v.2.2)
      invFun := fun x => ⟨fun a b => x (.inl (a, b)), fun a b c => x (.inr (a, b, c))⟩
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; cases i <;> rfl }

variable [Field F] {S : Scheme F} {r : S.format.obj}
  {G : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))} (p : S.Presentation r G)
  (name : Stack.Outer x y ↪ (Fin e → Bool)) (data : Record S h d e)

def Marked (lane : B S.m → Stack.Outer x y → Fin d) : Prop :=
  ∀ (i : Stack.Outer x y) (s : Cell h), ∃ a : S.Span,
    S.width r a = u ∧ data.short a = tag (lane a.1.1 i) s ∧
    data.long a.1.1 (lane a.1.1 i) = name i ∧ ∀ t : Fin u,
      let v := (p.boundary (Stack.bit h u x y ((s, t), i))).val
      v.1 = a ∧ v.2.val = t.val

def Tracks : Prop := ∃ lane, Marked p name data lane

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical
variable {F : Type} {S U : Scheme F} {k : ℕ}

abbrev Stub (S : Scheme F) := B S.h × B S.k × B S.e

def locate (i : B S.m) (q : Stub S) : S.Span := ((i, q.1, q.2.1), q.2.2)
def stub (x : S.Span) : Stub S := (x.1.2.1, x.1.2.2, x.2)

structure Move (S U : Scheme F) (k : ℕ) where
  nav : B U.m → B k → B S.m
  read : U.Span → Option (B k × Stub S)

namespace Move
variable (M : Move S U k)

def previous (q : U.Span) := (M.read q).map (fun p => locate (M.nav q.1.1 p.1) p.2)

variable [Field F] {x y : Wire} {G G' : Diagram F x y} {r : S.format.obj} {R : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation R G')

structure Agrees : Prop where
  mapped : ∀ j,
    let a := (p.boundary j).val
    let b := (q.boundary j).val
    M.previous b.1 = some a.1 ∧ U.width R b.1 = S.width r a.1 ∧ b.2.val = a.2.val
  active : ∀ w, (M.read w).isSome → ∃ j, (q.boundary j).val.1 = w

variable {M p q}

theorem Agrees.same (h : M.Agrees p q) {a b : slots x ⊕ slots y}
    (hs : (p.boundary a).val.1 = (p.boundary b).val.1) :
    (q.boundary a).val.1 = (q.boundary b).val.1 := by
  let n := (p.boundary b).val.2.val
  have hn : n < U.width R (q.boundary a).val.1 := by
    rw [(h.mapped a).2.1, hs]
    exact (p.boundary b).val.2.isLt
  let t : U.exposed R := ⟨⟨_, ⟨n, hn⟩⟩, (q.boundary a).property⟩
  obtain ⟨c, hc⟩ := q.boundary.surjective t
  have hc' : (q.boundary c).val.1 = (q.boundary a).val.1 := congrArg (fun x => x.val.1) hc
  have he : (p.boundary c).val.1 = (p.boundary b).val.1 := by
    apply Eq.trans _ hs
    apply Option.some.inj
    rw [← (h.mapped c).1, ← (h.mapped a).1, hc']
  have hd : (p.boundary c).val.2.val = (p.boundary b).val.2.val := by
    rw [← (h.mapped c).2.2, hc]
  have : c = b := p.boundary.injective (Subtype.ext (Sigma.ext he
    ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr hd)))
  exact this ▸ hc'.symm

end Move
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

abbrev Candidate (k d : ℕ) := B k × Fin d
abbrev Bits (J K : Type) (h e : ℕ) := (J × (K ⊕ Fin h)) ⊕ (K × Fin e)
abbrev Local {F : Type} (S : Scheme F) (h d e : ℕ) := Bits (Stub S) (Fin d) h e

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def Record.row (a : Record S h d e) (v : B S.m) : Local S h d e → Bool :=
  Sum.elim (fun i => a.short (locate v i.1) i.2) (fun t => a.long v t.1 t.2)

def mark (p : B k) (x : Short h d → Bool) : Candidate k d ⊕ Fin h → Bool
  | .inl (j, i) => if j = p then x (.inl i) else false
  | .inr t => x (.inr t)

def flagged (c : Candidate k d) (s : Cell h) : Candidate k d ⊕ Fin h → Bool
  | .inl j => decide (j = c)
  | .inr t => tag c.2 s (.inr t)

theorem mark_tag (p : B k) (c : Fin d) (s : Cell h) :
    mark p (tag c s) = flagged (p, c) s := by
  funext q
  rcases q with ⟨j, i⟩ | t
  · by_cases he : j = p <;> simp [mark, tag, flagged, he]
  · rfl

def Move.marked (M : Move S U k) (a : Record S h d e) (q : U.Span) :=
  (M.read q).elim (fun _ => false) (fun t =>
    mark t.1 (a.short (locate (M.nav q.1.1 t.1) t.2)))

def Move.incoming (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun t => M.marked a (locate v t.1) t.2)
    (fun t => a.long (M.nav v t.1.1) t.1.2 t.2)

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

theorem Tracks.incoming (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    (i : Stack.Outer x y) (s : Cell h) :
    ∃ v c, U.width R v = u ∧ M.marked a v = flagged c s ∧
      a.long (M.nav v.1.1 c.1) c.2 = name i ∧ ∀ t : Fin u,
        let b := (q.boundary (Stack.bit h u x y ((s, t), i))).val
        b.1 = v ∧ b.2.val = t.val := by
  obtain ⟨lane, ht⟩ := hT
  obtain ⟨o, hw, ho, he, hb⟩ := ht i s
  let bit (t : Fin u) := Stack.bit h u x y ((s, t), i)
  let j : Fin u := ⟨0, hu⟩
  let v := (q.boundary (bit j)).val.1
  have h₀ := hM.mapped (bit j)
  have hv : M.previous v = some o := h₀.1.trans (congrArg some (hb j).1)
  obtain ⟨⟨w, t⟩, hr, hs⟩ := Option.map_eq_some_iff.mp hv
  have hloc : locate (M.nav v.1.1 w) t = o := hs
  have hname : M.nav v.1.1 w = o.1.1 := congrArg (fun z => z.1.1) hloc
  refine ⟨v, (w, lane o.1.1 i), h₀.2.1.trans ?_, ?_, ?_, fun t => ?_⟩
  · rw [(hb j).1, hw]
  · simp only [Move.marked, hr, Option.elim_some, hloc, ho, mark_tag]
  · exact hname ▸ he
  · exact ⟨hM.same ((hb t).1.trans (hb j).1.symm), ((hM.mapped _).2.2).trans (hb t).2⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Coloring Assembly

variable {F : Type}

abbrev pointer (S : Scheme F) (k : ℕ) :=
  Format.pair .bit (.pair (.addr k) (.pair (.addr S.h) (.pair (.addr S.k) (.addr S.e))))

def point {k : ℕ} (S : Scheme F) : Option (B k × Stub S) → (pointer S k).obj
  | none => (false, 0, 0, 0, 0)
  | some p => (true, p)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical
variable {F : Type} (S U : Scheme F) (k : ℕ)

def addressWidth := 1 + max (k + S.h + S.k + S.e) (U.h + U.k + U.e)

private def pointerSlot : (pointer S k).pins ↪ slots (word (addressWidth S U k)) :=
  choice (Function.Embedding.nonempty_of_card_le (by
    change (pointer S k).width ≤ Fintype.card (slots (word (addressWidth S U k)))
    rw [card_slots, wd_word]
    simp only [pointer, Format.width_pair, Format.width_addr, addressWidth]
    change 1 + (k + (S.h + (S.k + S.e))) ≤ _
    omega))

def projection : slots (word (addressWidth S U k)) → (pointer S k).pins ⊕ Bool :=
  Function.extend (pointerSlot S U k) Sum.inl (fun _ => .inr false)

def addresses : Option (B k × Stub S) ↪ B (addressWidth S U k) where
  toFun p := Control.decode _ (Sum.elim ((pointer S k).code (point S p)) id ∘ projection S U k)
  inj' := by
    intro x y he
    have h := (Control.decode _).injective he
    have hx : point S x = point S y := by
      apply (pointer S k).code.injective
      funext j
      have hh := congrFun h (pointerSlot S U k j)
      simpa only [Function.comp_apply, projection, (pointerSlot S U k).injective.extend_apply,
        Sum.elim_inl] using hh
    cases x <;> cases y <;> simp [point] at hx ⊢
    exact hx

abbrev Controls := Stub U × slots (word (addressWidth S U k))

variable {S U k}

def Move.control (M : Move S U k) (v : B U.m) (q : Controls S U k) : Bool :=
  (Control.decode _).symm (addresses S U k (M.read (locate v q.1))) q.2

theorem Move.control_eq (M : Move S U k) (v : B U.m) (q : Controls S U k) :
    M.control v q = Sum.elim ((pointer S k).code (point S (M.read (locate v q.1)))) id
      (projection S U k q.2) :=
  congrFun ((Control.decode _).symm_apply_apply _) q.2

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

abbrev rowFormat (S : Scheme F) (h d e : ℕ) : Format :=
  ⟨Local S h d e → Bool, Local S h d e, .refl _⟩

abbrev localCommands (S U : Scheme F) (k : ℕ) : Format :=
  .vec U.h (.vec U.k (.vec U.e (pointer S k)))

abbrev controls (S U : Scheme F) (k : ℕ) := (localCommands S U k).vec U.m

abbrev receipts (S U : Scheme F) (k h d e : ℕ) :=
  Format.vec U.m (.vec k (rowFormat S h d e))

def Move.commands (M : Move S U k) : (controls S U k).obj :=
  fun a b c d => point S (M.read ((a, b, c), d))

def Move.received (M : Move S U k) (data : Record S h d e) : (receipts S U k h d e).obj :=
  fun a b => data.row (M.nav a b)

theorem width_row (S : Scheme F) (h d e : ℕ) :
    (rowFormat S h d e).width = 2 ^ (S.h + S.k + S.e) * (d + h) + d * e := by
  simp [rowFormat, Format.width, Local, Bits, Stub, pow_add, mul_assoc]

theorem width_format (S : Scheme F) (h d e : ℕ) :
    (format S h d e).width = 2 ^ S.m * (rowFormat S h d e).width := by
  simp only [format, rowFormat, Format.width, Local, Bits, Stub, Short, Scheme.Span, Scheme.Vtx,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem width_controls (S U : Scheme F) (k : ℕ) :
    (controls S U k).width = 2 ^ U.m * 2 ^ (U.h + U.k + U.e) * (1 + k + S.h + S.k + S.e) := by
  simp only [controls, localCommands, pointer, Format.width_vec, Format.width_pair,
    Format.width_addr, pow_add]
  rw [Format.width_bit]
  ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Coloring Assembly

def hop (k : ℕ) : Option (B k) → B (k + 1)
  | some i => ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
  | none => ⟨2 ^ k, by have := Nat.two_pow_pos k; rw [pow_succ]; omega⟩

def subroundNav {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : B (S.d + 1)) : B S.m :=
  if hj : j.val < 2 ^ S.d then (r (parent i)).1 ⟨j.val, hj⟩ else parent i

theorem nav_hop {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : Option (B S.d)) :
    subroundNav (U := U) parent r i (hop S.d j) = j.elim (parent i) (r (parent i)).1 := by
  cases j <;> simp [subroundNav, hop]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical Install
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev ReadInput := (B k × Local S h d e) ⊕ Controls S U k
private abbrev Flag := Candidate k d ⊕ Fin h
private abbrev Column (w : ℕ) := B w ⊕ B w × slots (word w)

private theorem stub_card : Fintype.card (Stub S) = 2 ^ (S.h + S.k + S.e) := by
  simp [Stub, B, pow_add, mul_assoc]

private theorem target_le : Fintype.card (Stub U) ≤ 2 ^ addressWidth S U k := by
  rw [stub_card]
  exact Nat.pow_le_pow_right (by decide) (by unfold addressWidth; omega)

private def target : Stub U ↪ B (addressWidth S U k) :=
  choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact target_le S U k))

private def tap (q : Flag k h d) : Option (B k × Stub S) → ReadInput S U k h d e ⊕ Bool
  | none => .inr false
  | some (j, i) => match q with
    | .inl (p, b) => if p = j then .inl (.inl (j, .inl (i, .inl b))) else .inr false
    | .inr b => .inl (.inl (j, .inl (i, .inr b)))

private def collect : Flag k h d × Column (addressWidth S U k) → ReadInput S U k h d e ⊕ Bool
  | (j, .inl i) => tap S U k h d e j (Function.invFun (addresses S U k) i)
  | (_, .inr (i, b)) => .inl (.inr (Function.invFun (target S U k) i, b))

private def select (q : Stub U × Flag k h d) := (q.2, target S U k q.1)

private def longTap (q : Candidate k d × Fin e) : ReadInput S U k h d e :=
  .inl (q.1.1, .inr (q.1.2, q.2))

private def incoming (x : ReadInput S U k h d e → Bool) : Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun q => Control.read (addressWidth S U k)
    (fun j => Sum.elim x id (collect S U k h d e (q.2, j))) (target S U k q.1))
    (x ∘ longTap S U k h d e)

private theorem incoming_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    incoming S U k h d e (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) =
      M.incoming a v := by
  funext t
  rcases t with ⟨i, j⟩|⟨⟨p, i⟩, z⟩
  · have hi := Function.leftInverse_invFun (target S U k).injective i
    have ha (p) := Function.leftInverse_invFun (addresses S U k).injective p
    simp only [incoming, Sum.elim_inl, Control.read, collect, hi, Sum.elim_inr, Move.control,
      Equiv.apply_symm_apply, ha, Move.incoming, Move.marked]
    cases hp : M.read (locate v i) with
    | none => rfl
    | some q =>
      rcases j with ⟨p, b⟩|b
      · by_cases h : p = q.1 <;> simp [tap, mark, h, Record.row, locate]
      · rfl
  · rfl

private theorem total {x f o l w n m : ℕ} (hw : w + 1 ≤ m) (hm : 100 ≤ m)
    (hc : 2 ^ w ≤ n) (hx : x ≤ 4 * n * m ^ 2) (hf : f ≤ m ^ 2) (ho : o ≤ n) (hl : l ≤ n * m ^ 2) :
    5 * x + (x + 34 * (f * (2 ^ w + 2 ^ w * w)) + f * (10000 * 2 ^ w * (w + 1) ^ 3) +
      (f * 2 ^ w + 2 * (o * f) + o * f)) + (x + 2 * l + l) ≤ n * m ^ 8 := by
  have hw' : w ≤ m := by omega
  have hpow (j : ℕ) (hj : j ≤ 5) : m ^ j ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) hj
  calc
    _ ≤ 5 * (4 * n * m ^ 2) + (4 * n * m ^ 2 + 34 * (m ^ 2 * (n + n * m)) + m ^ 2 * (10000 * n * m ^ 3) +
       (m ^ 2 * n + 2 * (n * m ^ 2) + n * m ^ 2)) + (4 * n * m ^ 2 + 2 * (n * m ^ 2) + n * m ^ 2) := by gcongr
    _ = n * (69 * m ^ 2 + 34 * m ^ 3 + 10000 * m ^ 5) := by ring
    _ ≤ n * (10103 * m ^ 5) := Nat.mul_le_mul_left _ (by have := hpow 2 (by decide); have := hpow 3 (by decide); omega)
    _ ≤ _ := by
      have h : 10103 ≤ m ^ 3 := (by decide : 10103 ≤ 100 ^ 3) |>.trans (Nat.pow_le_pow_left hm _)
      rw [show m ^ 8 = m ^ 3 * m ^ 5 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

variable (F : Type) [Field F]

theorem incoming_net (S U : Scheme F) (k h d e : ℕ) :
    let w := addressWidth S U k
    ∃ f : (ReadInput S U k h d e → Bool) → Bits (Stub U) (Candidate k d) h e → Bool,
      BNet F f ((2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8) ∧
      ∀ (M : Move S U k) (a : Record S h d e) (v : B U.m),
        f (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) = M.incoming a v := by
  intro w
  refine ⟨incoming S U k h d e, ?_, incoming_eq S U k h d e⟩
  have prep := (tap_depends (collect S U k h d e)).bnet F
  have read := (Control.read_net F w).copies (Flag k h d)
  have out := (BNet.id F (Stub U × Flag k h d)).pull (select S U k h d)
  have long := (BNet.id F (Candidate k d × Fin e)).pull (longTap S U k h d e)
  apply (((prep.comp read).comp out).pair long).mono
  let n := 2 ^ w + e
  let m := 100 + w + 2 ^ k + h + d
  have hkpos : 0 < 2 ^ k := by positivity
  have hwpos : 0 < 2 ^ w := by positivity
  have hc : 2 ^ w ≤ n := by omega
  have hm : 100 ≤ m := by omega
  have hk : 2 ^ k * d + h ≤ m ^ 2 := by
    calc
      _ ≤ (2 ^ k + h) * (d + 1) := by rw [mul_add, add_mul, mul_one]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have ho := (target_le S U k).trans hc
  have hs : 2 ^ k * Fintype.card (Stub S) ≤ n := by
    rw [stub_card, ← pow_add]
    apply le_trans _ hc
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hl : Fintype.card (Candidate k d × Fin e) ≤ n * m ^ 2 := by
    simp only [Candidate, B, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hf : Fintype.card (Flag k h d) ≤ m ^ 2 := by simpa [Flag, Candidate, B] using hk
  have hx : Fintype.card (ReadInput S U k h d e) ≤ 4 * n * m ^ 2 := by
    have hz := Nat.le_pow (a := m) (by decide : 0 < 2)
    have hb : d + h ≤ m ^ 2 := by omega
    have hw : w ≤ m ^ 2 := by omega
    calc
      _ = (2 ^ k * Fintype.card (Stub S)) * (d + h) + Fintype.card (Candidate k d × Fin e) +
          Fintype.card (Stub U) * w := by
        simp only [ReadInput, Local, Bits, Controls, Candidate, Fintype.card_sum, Fintype.card_prod,
          B, Fintype.card_fin, card_slots, wd_word, w]
        ring
      _ ≤ n * m ^ 2 + n * m ^ 2 + n * m ^ 2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  have H := total (by omega : w + 1 ≤ m) hm hc hx hf ho hl
  simpa only [Column, B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    card_slots, wd_word, show localCost 1 = 34 by decide, n, m, w] using H

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} (S U : Scheme F) (k h d d' e : ℕ)

def cost :=
  let w := addressWidth S U k
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  2 ^ U.m * (2 ^ w * m ^ 10 + (m + e) ^ 104)

private theorem overhead (m e n : ℕ) (hm : 100 ≤ m) :
    160 * (n * m ^ 8 + (m + e) ^ 102) ≤ n * m ^ 10 + (m + e) ^ 104 := by
  have h (x j : ℕ) (hx : 100 ≤ x) : 160 * x ^ j ≤ x ^ (j + 2) := by
    rw [pow_add, mul_comm (x ^ j)]
    exact Nat.mul_le_mul_right _ ((by decide : 160 ≤ 100 ^ 2) |>.trans (Nat.pow_le_pow_left hx 2))
  rw [mul_add, mul_left_comm 160 n]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (h m 8 hm)) (h (m + e) 102 (by omega))

private theorem mixed (m e n : ℕ) (hm : 100 ≤ m) :
    (n + e) * m ^ 8 ≤ n * m ^ 8 + (m + e) ^ 102 := by
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ (m + e) * (m + e) ^ 8 := by gcongr <;> omega
    _ = (m + e) ^ 9 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem execute_bound :
    let w := addressWidth S U k
    let readCost := (2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8
    let x := 100 + Fintype.card (Candidate k d) + d' + h
    let updateCost := Fintype.card (Stub U) * x ^ 8 + (x + e) ^ 102
    ((receipts S U k h d e).pair (controls S U k)).width +
      34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e)) +
      2 ^ U.m * (readCost + updateCost) + 3 * (format U h d' e).width ≤ cost S U k h d d' e := by
  intro w readCost x updateCost
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  let T := 2 ^ w * m ^ 8 + (m + e) ^ 102
  have hm : 100 + w + 2 ^ k + 2 ^ k * d + h + d + d' = m := by unfold m; ring
  have hp : 1 ≤ 2 ^ k := by exact Nat.one_le_pow _ _ (by decide)
  have hm' : 100 ≤ m := by omega
  have ho : 2 ^ (U.h + U.k + U.e) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hi : 2 ^ k * 2 ^ (S.h + S.k + S.e) ≤ 2 ^ w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hmix : (2 ^ w + e) * m ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0 < 8))).trans (mixed m e (2 ^ w) hm')
  have hr : readCost ≤ T := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)).trans (mixed m e (2 ^ w) hm')
  have hc : updateCost ≤ T := by
    have h₁ : Fintype.card (Stub U) ≤ 2 ^ w := by simpa [Stub, B, pow_add, mul_assoc] using ho
    have h₂ : x ≤ m := by
      simp only [x, Candidate, B, Fintype.card_prod, Fintype.card_fin]
      omega
    unfold updateCost T
    gcongr
  have ha : 2 ^ k * (rowFormat S h d e).width ≤ T := by
    rw [width_row]
    calc
      _ = (2 ^ k * 2 ^ (S.h + S.k + S.e)) * (d + h) + e * (2 ^ k * d) := by ring
      _ ≤ 2 ^ w * m + e * m := Nat.add_le_add (Nat.mul_le_mul hi (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ T := by rw [← add_mul]; exact hmix
  have hb : 2 ^ (U.h + U.k + U.e) * w ≤ T :=
    (Nat.mul_le_mul (ho.trans (Nat.le_add_right _ _)) (by omega)).trans hmix
  have hin : Fintype.card (ReadInput S U k h d e) ≤ 2 * T := by
    rw [Fintype.card_sum, Fintype.card_prod (B k), Fintype.card_fin,
      Fintype.card_prod (Stub U), card_slots, wd_word,
      show Fintype.card (Stub U) = 2 ^ (U.h + U.k + U.e) by simp [Stub, B, pow_add, mul_assoc], two_mul]
    exact Nat.add_le_add ha hb
  have hfeed : ((receipts S U k h d e).pair (controls S U k)).width ≤ 2 ^ U.m * (2 * T) := by
    rw [Format.width_pair, width_controls, Format.width_vec, Format.width_vec, mul_assoc, ← mul_add, two_mul]
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add ha ((Nat.mul_le_mul_left _ (by unfold w addressWidth; omega)).trans hb)
  have hout : (format U h d' e).width ≤ 2 ^ U.m * T := by
    rw [width_format, width_row, mul_comm d']
    apply Nat.mul_le_mul_left
    refine le_trans ?_ hmix
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ho (by omega)) (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2 ^ U.m * (2 * T) + 34 * (2 ^ U.m * (2 * T)) + 2 ^ U.m * (T + T) + 3 * (2 ^ U.m * T) := by gcongr
    _ ≤ 2 ^ U.m * (160 * T) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (overhead m e _ hm')

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical Finset

variable {F J K : Type} [Fintype J] [Fintype K] {S U : Scheme F} {k h d e : ℕ}

def pool (x : Bits J K h e → Bool) : Compact.Input K e → Bool
  | (c, none) => decide (∃ j, x (.inl (j, .inl c)) = true)
  | (c, some i) => x (.inr (c, i))

def rename (x : Bits J K h e → Bool) (y : Compact.Output K d e → Bool) :
    Bits J (Fin d) h e → Bool
  | .inl (j, .inl i) => decide (∃ c, x (.inl (j, .inl c)) = true ∧ y (.inr (c, i)) = true)
  | .inl (j, .inr t) => x (.inl (j, .inr t))
  | .inr (i, s) => y (.inl (i, s))

def update (d : ℕ) (x : Bits J K h e → Bool) := rename x (Compact.run d (pool x))

def fromRows (x : B S.m → Local S h d e → Bool) : Record S h d e where
  short j t := x j.1.1 (.inl (stub j, t))
  long j c p := x j (.inr (c, p))

def Move.update (M : Move S U k) (d' : ℕ) (a : Record S h d e) : Record U h d' e :=
  fromRows (fun v => Trail.update d' (M.incoming a v))

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

def origins (q : U.Presentation R H) (v : B U.m) :=
  univ.filter (fun j : Stack.Outer x y => ∃ s t, (q.boundary (Stack.bit h u x y ((s, t), j))).val.1.1.1 = v)

private theorem names_subset (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u) (v : B U.m) :
    Compact.names (pool (M.incoming a v)) ⊆ (origins q v).image name := by
  rintro _ hname
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hname
  obtain ⟨j, hj⟩ := of_decide_eq_true (mem_filter.mp hc).2
  change M.marked a (locate v j) (.inl c) = true at hj
  have has : (M.read (locate v j)).isSome := by
    cases hp : M.read (locate v j) with
    | none => simp [Move.marked, hp] at hj
    | some v => rfl
  obtain ⟨t, ht⟩ := hM.active _ has
  obtain ⟨⟨⟨s, t⟩, i⟩, rfl⟩ := (Stack.bit h u x y).surjective t
  obtain ⟨v', c', _, hm, he, hb⟩ := hT.incoming hM hu i s
  have hv := (hb t).1.symm.trans ht
  rw [hv] at hm he
  rw [hm] at hj
  have : c = c' := of_decide_eq_true hj
  subst c'
  refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, s, t, ?_⟩, he.symm⟩
  exact congrArg (fun v => v.1.1) ht

theorem Tracks.update (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    {d' : ℕ} (hd : 0 < d') (cap : ∀ v, (origins q v).card ≤ d') :
    Tracks q name (M.update d' a) := by
  let b v := M.incoming a v
  have hc (v) : (Compact.names (pool (b v))).card ≤ d' :=
    (card_le_card (names_subset hT hM hu v)).trans (card_image_le.trans (cap v))
  choose f hf using fun v => Compact.correct hd (pool (b v)) (hc v)
  refine ⟨fun z i => f z (name i), fun i s => ?_⟩
  obtain ⟨v, c, hw, hv, he, hb⟩ := hT.incoming hM hu i s
  let z := v.1.1
  have ht (t) : b z (.inl (stub v, t)) = flagged c s t := congrFun hv t
  have hp : pool (b z) (c, none) = true :=
    decide_eq_true ⟨stub v, by rw [ht]; simp [flagged]⟩
  have hn : Compact.name (pool (b z)) c = name i := he
  obtain ⟨hl, hs⟩ := hf z c hp
  rw [hn] at hl hs
  refine ⟨v, hw, ?_, funext hl, hb⟩
  funext t
  change Trail.update d' (b z) (.inl (stub v, t)) = tag (f z (name i)) s t
  cases t with
  | inl t =>
    simp only [Trail.update, rename, ht, flagged, decide_eq_true_eq, exists_eq_left, hs, tag, Sum.elim_inl]
  | inr t => exact ht (.inr t)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Classical Install

variable {F I J K : Type} [Field F] [Fintype I] [Fintype J] [Fintype K]

private theorem any_gate (p : (I → Bool) → J × K → Bool) (hp : Depends p 2) :
    BNet F (fun x j => decide (∃ k, p x (j, k) = true))
      (Fintype.card I + Fintype.card J * (70 * Fintype.card K + 1)) := by
  have h := (hp.bnet F).comp ((BNet.any F K).copies J)
  apply (h.rename (.refl _) (Equiv.prodUnique J Unit)).mono
  rw [Fintype.card_prod, show localCost 2 = 68 by decide]
  exact le_of_eq (by ring)

private theorem join_gate {p : (I → Bool) → K → Bool} {m : ℕ} (hp : BNet F p m)
    (e : J → I ⊕ K) :
    BNet F (fun x => Sum.elim x (p x) ∘ e)
      (7 * Fintype.card I + Fintype.card K + 3 * Fintype.card J + m) := by
  have h := ((BNet.id F I).pair hp).comp ((BNet.id F J).pull e)
  apply h.mono
  rw [Fintype.card_sum]
  omega

variable {h e d : ℕ}

def poolCost (J K : Type) [Fintype J] [Fintype K] (h e : ℕ) :=
  8 * Fintype.card (Bits J K h e)+ 3 * Fintype.card (Compact.Input K e) +
    Fintype.card K * (70 * Fintype.card J + 2)

theorem pool_net : BNet F (pool (J := J) (K := K) (h := h) (e := e)) (poolCost J K h e) := by
  let p (x : Bits J K h e → Bool) (k : K × J) := x (.inl (k.2, .inl k.1))
  have hd : Depends p 2 := by
    intro k
    exact ⟨{.inl (k.2, .inl k.1)}, by simp, fun _ _ H => H _ (by simp)⟩
  let f : Compact.Input K e → Bits J K h e ⊕ K
    | (k, none) => .inr k
    | (k, some j) => .inl (.inr (k, j))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x j
    rcases j with ⟨k, _|t⟩ <;> rfl
  · unfold poolCost
    ring

abbrev Join (J K : Type) (h d e : ℕ) := Bits J K h e ⊕ Compact.Output K d e

def renameCost (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :=
  8 * Fintype.card (Join J K h d e) + 3 * Fintype.card (Bits J (Fin d) h e) +
    Fintype.card (J × Fin d) * (70 * Fintype.card K + 2)

theorem rename_net :
    BNet F (fun x : Join J K h d e → Bool => rename (x ∘ Sum.inl) (x ∘ Sum.inr))
      (renameCost J K h d e) := by
  let p (x : Join J K h d e → Bool) (k : (J × Fin d) × K) :=
    x (.inl (.inl (k.1.1, .inl k.2))) && x (.inr (.inr (k.2, k.1.2)))
  have hd : Depends p 2 := by
    intro k
    let a : Join J K h d e := .inl (.inl (k.1.1, .inl k.2))
    let b : Join J K h d e := .inr (.inr (k.2, k.1.2))
    exact ⟨{a, b}, Finset.card_le_two, fun _ _ H => congrArg₂ Bool.and (H a (by simp)) (H b (by simp))⟩
  let f : Bits J (Fin d) h e → Join J K h d e ⊕ (J × Fin d)
    | .inl (j, .inl t) => .inr (j, t)
    | .inl (j, .inr t) => .inl (.inl (.inl (j, .inr t)))
    | .inr p => .inl (.inr (.inl p))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x t
    rcases t with ⟨j, i|i⟩|⟨k, u⟩
    · simp only [rename, Function.comp_apply, f, Sum.elim_inr, p, Bool.and_eq_true]
    · rfl
    · rfl
  · unfold renameCost
    ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Install

private theorem update_bound (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :
    5 * Fintype.card (Bits J K h e) + Fintype.card (Bits J K h e) +
      (poolCost J K h e + (Fintype.card K + d + e + 2) ^ 100) + renameCost J K h d e ≤
      Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102 := by
  let k := Fintype.card K
  let T := 100 + k + d + h
  let U := T + e
  let per := 22 * (k + h) + 70 * k + 3 * (d + h) + d * (70 * k + 2)
  let common := 22 * k * e + 3 * k * (e + 1) + 2 * k + 8 * (d * e + k * d) + 3 * d * e
  have hp : per ≤ 200 * T ^ 2 := by unfold per T; ring_nf; omega
  have he : common ≤ 200 * U ^ 2 := by unfold common U T; ring_nf; omega
  have aux (m : ℕ) (hm : 100 ≤ m) : 200 * m ^ 2 ≤ m ^ 4 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 from pow_add m 2 2]
    exact Nat.mul_le_mul_right _ ((by decide : 200 ≤ 100 ^ 2).trans (Nat.pow_le_pow_left hm _))
  have hp' : per ≤ T ^ 8 :=
    (hp.trans (aux T (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he' : common ≤ U ^ 100 :=
    (he.trans (aux U (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ = Fintype.card J * per + (common + (k + d + e + 2) ^ 100) := by
      simp only [poolCost, renameCost, Join, Bits, Compact.Input, Compact.Output,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      unfold per common k
      generalize (Fintype.card K + d + e + 2) ^ 100 = c
      ring
    _ ≤ Fintype.card J * T ^ 8 + (U ^ 100 + U ^ 100) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp')
        (Nat.add_le_add he' (Nat.pow_le_pow_left (by omega) _))
    _ ≤ _ := by
      apply Nat.add_le_add_left
      change U ^ 100 + U ^ 100 ≤ U ^ 102
      rw [← mul_two, show U ^ 102 = U ^ 100 * U ^ 2 from pow_add U 100 2]
      exact Nat.mul_le_mul_left _ ((by omega : 2 ≤ U).trans (Nat.le_pow (by decide)))

theorem update_net (F J K : Type) [Field F] [Fintype J] [Fintype K] (h d e : ℕ) :
    BNet F (Trail.update (J := J) (K := K) (h := h) (e := e) d)
      (Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102) := by
  have hc := (pool_net (J := J) (h := h)).comp (Compact.net F K d e)
  exact (((BNet.id F _).pair hc).comp rename_net).mono (update_bound J K h d e)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Install Classical
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev feed := (receipts S U k h d e).pair (controls S U k)
private abbrev inputRow : Format := ⟨ReadInput S U k h d e → Bool, _, .refl _⟩

private def wires : B U.m × ReadInput S U k h d e → (feed S U k h d e).pins ⊕ Bool
  | (v, .inl a) => .inl (.inl (v, a))
  | (v, .inr (a, b)) => Sum.map (fun j => .inr (v, a.1, a.2.1, a.2.2, j)) id (projection S U k b)

private def prepare (x : (feed S U k h d e).obj) (v : B U.m) (i : ReadInput S U k h d e) :=
  Sum.elim ((feed S U k h d e).code x) id (wires S U k h d e (v, i))

private theorem prepare_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    prepare S U k h d e (M.received a, M.commands) v =
      Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v) := by
  funext i
  rcases i with ⟨j, b⟩ | ⟨⟨j, p, q⟩, b⟩
  · rfl
  · simp only [prepare, wires, Sum.elim_inr, Move.control_eq]
    cases projection S U k b <;> rfl

private theorem prepare_net [Field F] :
    Circuit F (feed S U k h d e) (.vec U.m (inputRow S U k h d e)) (prepare S U k h d e)
      ((feed S U k h d e).width + 34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e))) := by
  have ht := (tap_depends (wires S U k h d e)).bnet F
  unfold Circuit
  convert ht using 1
  · funext x ⟨v, i⟩
    change Sum.elim ((feed S U k h d e).code ((feed S U k h d e).code.symm x)) id _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [Fintype.card_prod (B U.m), Fintype.card_fin, show localCost 1 = 34 by decide]

private theorem fromRows_net [Field F] :
    Circuit F (.vec U.m (rowFormat U h d e)) (format U h d e) fromRows
      (3 * (format U h d e).width) := by
  let p : (format U h d e).pins → B U.m × Local U h d e
    | .inl (j, b) => (j.1.1, .inl (stub j, b))
    | .inr (v, j, b) => (v, .inr (j, b))
  have q := Circuit.project (F := F) (A := .vec U.m (rowFormat U h d e))
    (D := format U h d e) (f := fromRows) p (by rintro x (j | j) <;> rfl)
  apply q.mono
  rw [width_format, Format.width_vec]
  omega

theorem execute_net (F : Type) [Field F] (S U : Scheme F) (k h d d' e : ℕ) :
    ∃ f, Circuit F (feed S U k h d e) (format U h d' e) f (cost S U k h d d' e) ∧
      ∀ (M : Move S U k) (a : Record S h d e), f (M.received a, M.commands) = M.update d' a := by
  obtain ⟨r, hr, he⟩ := incoming_net F S U k h d e
  have up := update_net F (Stub U) (Candidate k d) h d' e
  have step := Circuit.map (F := F) (A := inputRow S U k h d e) (D := rowFormat U h d' e)
    (fun _ : B U.m => Trail.update d' ∘ r) (fun _ => hr.comp up)
  have net := ((prepare_net S U k h d e).comp step).comp (fromRows_net U h d' e)
  refine ⟨_, net.mono (execute_bound S U k h d d' e), fun M a => ?_⟩
  unfold Move.update
  apply congrArg fromRows
  funext i
  exact congrArg (Trail.update d') ((congrArg r (prepare_eq S U k h d e M a i)).trans (he M a i))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end
end
