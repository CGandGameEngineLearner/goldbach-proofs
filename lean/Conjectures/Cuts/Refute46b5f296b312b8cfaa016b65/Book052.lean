import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book044
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book046
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book049
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

def kind (size : V → ℕ) (ns : List ℕ) : V ⊕ ℕ → ℕ ⊕ ℕ
  | .inl j => .inl (size j)
  | .inr j => .inr (degree ns (.inr j : V ⊕ ℕ))

theorem degree_order (ns : List ℕ) (j : Fin ns.length) :
    degree ns (.inr j.val : V ⊕ ℕ) = Layout.Key.order ns j := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last => simp [degree, Layout.Key.order]
    | cast i =>
      simp only [degree, Fin.val_castSucc, List.reverse_cons, Layout.Key.order, Fin.snoc_castSucc]
      rw [List.getElem?_append_left (by simp)]
      exact ih i

def catalog [DecidableEq K] (size : V → ℕ) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (v : V) :=
  (s.footprint v).image (fun j => (β j, kind size s.hidden j))

theorem kind_congr (size : V → ℕ) {ns ms : List ℕ} {j : V ⊕ ℕ}
    (h : degree ns j = degree ms j) : kind size ns j = kind size ms j := by
  cases j with
  | inl => rfl
  | inr => exact congrArg Sum.inr h

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

theorem Origins.catalog (o : Origins C a s q β γ) (sep : Separate C)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (size : V → ℕ) (v : V) (j : Stamp Q W U) (w : ℕ ⊕ ℕ) :
    (j, w) ∈ Local.catalog size γ q v ↔ j ∈ (q.footprint v).image γ ∧
      ((∃ x, Together C v x ∧ (j, w) ∈ Local.catalog size β s x) ∨
        ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, w = .inr h ∧
          (j, h) ∈ (C i).action.fresh (a i)) := by
  classical
  let possible (k : ℕ ⊕ ℕ) :=
    (∃ x, Together C v x ∧ (j, k) ∈ Local.catalog size β s x) ∨
      ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, k = .inr h ∧ (j, h) ∈ (C i).action.fresh (a i)
  have forward (k : ℕ ⊕ ℕ) (hm : (j, k) ∈ Local.catalog size γ q v) :
      j ∈ (q.footprint v).image γ ∧ possible k := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    refine ⟨mem_image.mpr ⟨z, hz, he₁⟩, ?_⟩
    obtain ⟨offset, ho⟩ := o
    rcases ho v z hz with ⟨x, hx, hz', hj, hkind⟩|⟨i, hi, l, hl, hk⟩
    · refine .inl ⟨x, hx, mem_image.mpr ⟨z, hz', ?_⟩⟩
      exact Prod.ext (hj.symm.trans he₁) ((kind_congr size hkind).symm.trans he₂)
    · refine .inr ⟨i, hi, degree q.hidden z, ?_, ?_⟩
      · rw [← he₂, hl]; rfl
      · rw [← he₁, hk]
        exact List.get_mem ..
  have named (i) (u : ℕ) (hu : (j, u) ∈ (C i).action.fresh (a i)) :
      ∃ k : Fin ((C i).action.fresh (a i)).length,
        k.val < U ∧ j = created color wave (root i) k.val ∧
          u = (((C i).action.fresh (a i)).get k).2 := by
    obtain ⟨k, hk⟩ := List.get_of_mem hu
    obtain ⟨hl, he⟩ := fresh i (a i)
    simp only [zero_add] at hl he
    exact ⟨k, k.isLt.trans_le hl, (congrArg Prod.fst hk).symm.trans (he k), (congrArg Prod.snd hk).symm⟩
  have mixed {x i l h} (hx : (j, l) ∈ Local.catalog size β s x)
      (hi : (j, h) ∈ (C i).action.fresh (a i)) : False := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hx
    obtain ⟨k, _, he', _⟩ := named i h hi
    exact earlier.ne_created color wave (old.old _ _ hz) _ _ ((congrArg Prod.fst he).trans he')
  have uniq {k l} (hk : possible k) (hl : possible l) : k = l := by
    rcases hk with ⟨x, hx, hm⟩|⟨i, hi, u, rfl, hu⟩ <;>
      rcases hl with ⟨y, hy, hn⟩|⟨i', hi', u', rfl, hu'⟩
    · obtain ⟨z, hz, he⟩ := mem_image.mp hm
      obtain ⟨w, hw, he'⟩ := mem_image.mp hn
      have e := old.distinct _ _ (room v x y hx hy) z hz w hw
        ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
      subst w
      exact (congrArg Prod.snd he).symm.trans (congrArg Prod.snd he')
    · exact (mixed hm hu').elim
    · exact (mixed hn hu).elim
    · have e : i = i' := by
        by_contra hn
        exact Set.disjoint_left.mp (sep.vertex i i' hn) hi hi'
      subst i'
      obtain ⟨k, hk, hj, he⟩ := named i u hu
      obtain ⟨k', hk', hj', he'⟩ := named i u' hu'
      have hu := congrArg (fun p => p.2.val) (Option.some.inj (congrArg Prod.snd (hj.symm.trans hj')))
      change min k.val U = min k'.val U at hu
      rw [min_eq_left hk.le, min_eq_left hk'.le] at hu
      rw [he, he', Fin.ext hu]
  refine ⟨forward _, fun ⟨h, hp⟩ => ?_⟩
  obtain ⟨z, hz, hj⟩ := mem_image.mp h
  have hm : (j, kind size q.hidden z) ∈ Local.catalog size γ q v :=
    mem_image.mpr ⟨z, hz, Prod.ext hj rfl⟩
  rwa [uniq (forward _ hm).2 hp] at hm

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X K N J L : Type} {r t P g H U M D n Q W : ℕ}

abbrev Catalog (K : Type) := Finset (K × (ℕ ⊕ ℕ))

def collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ)) :
    Catalog K :=
  ((univ.biUnion old) ∪ (fresh.toFinset.image (fun k => (k.1, .inr k.2)))).filter
    (fun p => p.1 ∈ seen)

theorem mem_collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ))
    (k : K) (w : ℕ ⊕ ℕ) :
    (k, w) ∈ collect seen old fresh ↔ k ∈ seen ∧
      ((∃ j, (k, w) ∈ old j) ∨ ∃ h, w = .inr h ∧ (k, h) ∈ fresh) := by
  simp only [collect, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_image,
    List.mem_toFinset, Prod.exists, Prod.mk.injEq]
  aesop

namespace Wave
variable [Field F] {key : V → X → ℕ}
  {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

theorem Separate.index (h : Separate C) {i j : Fin n} {v : V}
    (hi : v ∈ Set.range (C i).ref.vertex) (hj : v ∈ Set.range (C j).ref.vertex) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (h.vertex i j hn) hi hj

theorem Separate.together (h : Separate C) {i : Fin n} {v w : V} (hi : v ∈ Set.range (C i).ref.vertex) :
    Together C v w ↔ w ∈ Set.range (C i).ref.vertex := by
  constructor
  · rintro (rfl|⟨j, hj, hj'⟩)
    · exact hi
    · rwa [h.index hi hj]
  · exact fun hw => .inr ⟨i, hi, hw⟩

variable (C) [∀ i, Fintype (C i).vertices]

def carryInfo (a : Index C) (q : V → Catalog K) : V → Catalog K :=
  write (fun i => (C i).ref.vertex) q (fun i v =>
    collect (((C i).action.result (a i)).footprint v) (q ∘ (C i).ref.vertex)
      ((C i).action.fresh (a i)))

end Wave
namespace Wave

variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key}
  [∀ i, Fintype (C i).vertices] {a : Index C}

theorem Finish.catalog (h : Finish C s q β γ a) (sep : Separate C) (o : Origins C a s q β γ)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (new : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (valid : Known s) (size : V → ℕ) :
    Local.catalog size γ q = carryInfo C a (Local.catalog size β s) := by
  funext v
  unfold carryInfo
  by_cases hv : v ∈ vertices C
  · obtain ⟨i, z, rfl⟩ := hv
    let v := (C i).ref.vertex z
    have hv : v ∈ Set.range (C i).ref.vertex := ⟨z, rfl⟩
    rw [write_at _ _ _ sep.vertex i z]
    ext ⟨j, w⟩
    rw [mem_collect, o.catalog sep color wave old room root new size]
    have e := (h.result i).footprint z
    simp only [← e, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨he, ⟨x, hx, hm⟩|⟨l, hl, hc⟩⟩
      · obtain ⟨x, rfl⟩ := (sep.together hv).mp hx
        exact ⟨he, .inl ⟨x, hm⟩⟩
      · have := sep.index hv hl
        subst l
        exact ⟨he, .inr hc⟩
    · rintro ⟨he, ⟨x, hx⟩|hc⟩
      · exact ⟨he, .inl ⟨_, (sep.together hv).mpr ⟨x, rfl⟩, hx⟩⟩
      · exact ⟨he, .inr ⟨i, hv, hc⟩⟩
  · rw [write_away _ _ _ v hv]
    unfold Local.catalog
    rw [h.outside.footprint v hv]
    apply image_congr
    intro j hj
    have hj' := valid v j hj
    exact Prod.ext (h.outside.old j hj') (kind_congr size (h.outside.degree_old hj'))

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere
open scoped Classical

abbrev PathStep (A r : ℕ) := Bool × Option (Fin A × Fin r)

def nextStep {A r : ℕ} (p : PathStep A r) : PathStep A r :=
  (p.1, p.2.map fun t => (t.1, finRotate r t.2))

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

theorem packet_mem (v : P.diagram.V) (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) : (P.packets.bits e).1 ∈ P.grid.uses v := by
  simp only [Grid.uses, mem_filter, mem_univ, true_and]
  simpa only [grid, P.packets.left, P.packets.right] using P.diagram.wireAt_incident v i he

variable (ha : ∀ v, (P.grid.uses v).card ≤ A) (v : P.diagram.V)

def path (i : Fin (P.diagram.arity v)) : PathStep A r :=
  ((P.diagram.peer v i).1, (P.diagram.wireAt v i).elim (fun _ => none) fun e =>
    if he : (P.packets.bits e).1 ∈ P.grid.uses v then
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm ⟨(P.packets.bits e).1, he⟩),
        (P.packets.bits e).2) else none)

theorem path_internal (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) :
    P.path ha v i = ((P.diagram.peer v i).1,
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm
        ⟨(P.packets.bits e).1, P.packet_mem v i he⟩), (P.packets.bits e).2)) := by
  simp only [path, he, Sum.elim_inr, dite_eq_left (P.packet_mem v i he)]

theorem path_exterior (i : Fin (P.diagram.arity v)) {z : Transcript.Boundary x y}
    (he : P.diagram.wireAt v i = .inl z) :
    P.path ha v i = ((P.diagram.peer v i).1, none) := by
  simp only [path, he, Sum.elim_inl]

private theorem runs {n R : ℕ} (f : Fin n → Fin R) (hf : Monotone f) :
    ∃ s : Finset (Fin n), s.card ≤ R ∧ ∀ i j, i.val + 1 = j.val → i ∉ s → f i = f j := by
  let s := univ.filter fun i => ∀ j, i < j → f i < f j
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((mem_filter.mp hi).2 j h).ne he |>.elim
    · exact h
    · exact ((mem_filter.mp hj).2 i h).ne he.symm |>.elim
  refine ⟨s, ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using
      card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  · intro i j hij hn
    simp only [s, mem_filter_univ] at hn
    push Not at hn
    obtain ⟨k, hk, hk'⟩ := hn
    exact le_antisymm (hf (by omega)) ((hf (by omega : j ≤ k)).trans hk')

private def packetEnds := univ.filter fun i : Fin (P.diagram.arity v) =>
  ∃ e, P.diagram.wireAt v i = .inr e ∧ (P.packets.bits e).2.val + 1 = r

private theorem ends_le : (P.packetEnds v).card ≤ (P.grid.uses v).card := by
  let s := P.packetEnds v
  choose edge wire last using fun i : s => (mem_filter.mp i.property).2
  let pkt (i : s) : P.grid.uses v := ⟨(P.packets.bits (edge i)).1, P.packet_mem v i.val (wire i)⟩
  have inj : Function.Injective pkt := by
    intro i j he
    have heq : edge i = edge j := P.packets.bits.injective (Prod.ext (congrArg Subtype.val he)
      (Fin.ext (Nat.add_right_cancel ((last i).trans (last j).symm))))
    apply Subtype.ext
    apply P.diagram.wireAt_inj P.loopless
    rw [wire i, wire j, heq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pkt inj

theorem path_sparse {R : ℕ} (ho : P.diagram.PortOrder R) (v : P.diagram.V) :
    Sphere.Control.Sparse nextStep (P.path ha v) (R + A) := by
  obtain ⟨b, hb, hstep⟩ := ho v
  obtain ⟨s, hs, same⟩ := runs b hb
  refine ⟨s ∪ P.packetEnds v, (card_union_le _ _).trans
    (Nat.add_le_add hs ((P.ends_le v).trans (ha v))), ?_⟩
  intro i j hij hi
  have hpeer := hstep _ _ hij (same i j hij (fun hi' => hi (mem_union_left _ hi')))
  have side : (P.diagram.peer v j).1 = (P.diagram.peer v i).1 := by rw [hpeer]; rfl
  rcases P.diagram.wireAt_next v hij hpeer with ⟨_, _, he, hf⟩ | ⟨e, f, he, hf, hu, hv, ht⟩
  · rw [P.path_exterior ha v i he, P.path_exterior ha v j hf, side]
    rfl
  · have hh : (P.packets.bits e).2.val + 1 < r := by
      have hn : (P.packets.bits e).2.val + 1 ≠ r := fun eq =>
        hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he, eq⟩))
      have := (P.packets.bits e).2.isLt
      omega
    obtain ⟨ep, es⟩ := P.packets_succ hu hv ht hh
    have er : finRotate r (P.packets.bits e).2 = (P.packets.bits f).2 := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add]
      change (_ + 1 % r) % r = _
      rw [Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt hh, es]
    rw [P.path_internal ha v i he, P.path_internal ha v j hf, side]
    simp only [nextStep, Option.map_some, ep, er]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Plant
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}

private def packetReadFromPathLabel {w : ℕ} (s : bitsAt w r) (i : Fin A × Fin r) : Bool :=
  if h : i.1.val < w then s i.2 ⟨i.1.val, h⟩ else false

def pathLabel [Field F] (w : ℕ) (S : Table F)
    (p : Fin (wd S.1 + wd S.2.1) → PathStep A r) (l t : List Bool) (v : Wedge r) : F :=
  ∑ z : bitsAt w r, if (markCode w r z).val = v then
    Diagram.fromList S (Diagram.restore (packetReadFromPathLabel z) (List.ofFn p) l t) else 0

variable (P : Input F x y h D T r g W) (ha : ∀ v, (P.grid.uses v).card ≤ A)

private theorem weight_restore (j : P.diagram.V) (s : Finset P.Edges) (hs : s = P.grid.uses j)
    (q : Val x × Val y) (z : bitsAt s.card r) :
    P.weight j q (fun e t => Grid.read P.grid.packetRank s (z t) e) =
      Diagram.fromList (P.diagram.table j)
        (Diagram.restore (packetReadFromPathLabel z) (List.ofFn (P.path ha j))
          ((P.diagram.extLeft j).map (bits x q.1)) ((P.diagram.extRight j).map (bits y q.2))) := by
  subst s
  apply P.diagram.vertex_restore
  · intro i e he
    rw [P.path_internal ha j i he]
    refine ⟨_, rfl, ?_⟩
    change Grid.read P.grid.packetRank (P.grid.uses j) (z (P.packets.bits e).2) (P.packets.bits e).1 = _
    simp [Grid.read, P.packet_mem j i he, packetReadFromPathLabel]
  · intro i a he
    rw [P.path_exterior ha j i he, P.diagram.exterior_side j i he]

theorem pathLabel_eq [Field F] (K : Type) [Field K] (v : P.Occupied)
    (i : Fin (P.grid.stations v).card) (q : Val x × Val y)
    (s : Level r ((P.grid.template K P.weight v).level ((P.grid.template K P.weight v).old i))) :
    (P.grid.template K P.weight v).stationWeight q i s =
      pathLabel (P.grid.uses (P.grid.label v i)).card (P.diagram.table (P.grid.label v i))
        (P.path ha (P.grid.label v i)) ((P.diagram.extLeft (P.grid.label v i)).map (bits x q.1))
        ((P.diagram.extRight (P.grid.label v i)).map (bits y q.2)) s.val := by
  rw [← P.grid.mark_label v i]
  unfold Template.stationWeight pathLabel
  apply sum_congr rfl
  intro z _
  apply if_congr Subtype.ext_iff _ rfl
  exact P.weight_restore ha _ _ (P.grid.mark_label v i) q z

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key

open Surface.Stage
open scoped Classical

variable {V X : Type} {t : ℕ}

private theorem copy_val {k j : ℕ} (h : k = j) (x : Level t k) :
    (Equiv.cast (congrArg (Level t) h) x).val = x.val := by subst j; rfl

private theorem left_nest (key : V → X → ℕ) (x : X) (v : V) (ns : List ℕ) (z : Values t ns) :
    lookup key ns (.inl v) (nest x ns z) = .inl (key v x) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [lookup_previous key (ns := ns) (.inl v) trivial]; exact ih _

private theorem right_nest (key : V → X → ℕ) (x : X) (ns : List ℕ)
    (z : Values t ns) (j : Fin ns.length) :
    lookup key ns (.inr j.val) (nest x ns z) = .inr (z j).val := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.val_last, lookup_fresh]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z (Fin.last ns.length)))
    | cast j =>
      rw [Fin.val_castSucc, lookup_previous key (ns := ns) (.inr j.val) j.isLt]
      change lookup key ns (.inr j.val) (nest x ns (cut n ns z).1) = _
      rw [ih]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z j.castSucc))

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ) (t : ℕ) (ns : List ℕ)

def symbol : (k : Key V ns) → (alphabet Y t ns).state k ↪ Symbol t
  | .inl v => (index v).trans ⟨.inl, Sum.inl_injective⟩
  | .inr _ => ⟨fun x => .inr x.val, Sum.inr_injective.comp Subtype.val_injective⟩

theorem lookup_stack (key : V → X → ℕ) (init : Y.State → X)
    (hi : ∀ v a, key v (init a) = index v (a v)) (z : (alphabet Y t ns).State) (k : Key V ns) :
    lookup key ns (name ns k) (stack Y t ns init z) = symbol index t ns k (z k) := by
  cases k with
  | inl i =>
    exact (left_nest key _ i ns _).trans (congrArg Sum.inl (hi i (old Y t ns z)))
  | inr j => exact right_nest key _ ns _ j

def residueDecoder (k : ℕ) : Order.Decoder (Symbol t) :=
  Order.decode (Level t k) (Chunk.width t k)
    (binaryCode _ _ (Chunk.card_le _ _)) (fun x => .inr x.val)

def decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) : Finset (Order.Decoder (Symbol t)) :=
  D.image (.map Sum.inl ·) ∪ (Finset.range (N + 1)).image (residueDecoder t)

theorem card_decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) :
    (decoders t N D).card ≤ D.card + (N + 1) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem decode_symbol (N : ℕ) (D : Finset (Order.Decoder ℕ))
    (hd : ∀ i, Order.decode _ _ (Y.code i) (index i) ∈ D) (hk : ∀ i ∈ ns, i ≤ N)
    (k : Key V ns) :
    Order.decode _ _ ((alphabet Y t ns).code k) (symbol index t ns k) ∈ decoders t N D := by
  cases k with
  | inl v =>
    apply Finset.mem_union_left
    change Order.decode _ _ (Y.code v) (Sum.inl ∘ index v) ∈ _
    rw [Order.decode_comp]
    exact Finset.mem_image_of_mem _ (hd v)
  | inr i =>
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _ (order_mem ns i))))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key

open scoped Classical
open Surface Stage
variable {V X E T F : Type} {r t M : ℕ} {a b : Wire} {Y : Alphabet V}

private theorem lift_names (ns : List ℕ) (u : List (V ⊕ ℕ))
    (h : ∀ j ∈ u, Surface.available ns.length j) :
    ∃ q : List (Key V ns), q.map (name ns) = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons j u ih =>
    obtain ⟨i, hi⟩ := exists_name ns j (h _ (by simp))
    obtain ⟨l, hl⟩ := ih (fun k hk => h k (.tail _ hk))
    exact ⟨i::l, by simp [hi, hl]⟩

structure Book (s : Stage F r t T V E X) (Q : Source Y a b s)
    (labels : Finset (Label F r t)) (dec : Finset (Order.Decoder ℕ)) (n : ℕ) where
  left : Order.Exterior Q.left
  right : Order.Exterior Q.right
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  index : ∀ v, Y.state v ↪ ℕ
  key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v)
  ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
    ((left.ports i).map (bits a x), (right.ports i).map (bits b y))
  decoder : ∀ v, Order.decode _ _ (Y.code v) (index v) ∈ dec
  recorded : ∀ i, Tabulated key ext s.hidden (item s.scene.cell i) labels n

variable [Fintype V] {s : Stage F (M * r) (M * t) T V E X} {Q : Source Y a b s}
  {labels : Finset (Label F (M * r) (M * t))} {dec : Finset (Order.Decoder ℕ)} {n N : ℕ}

theorem rules_of_describes (left : Order.Exterior Q.left) (right : Order.Exterior Q.right)
    (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (index : ∀ v, Y.state v ↪ ℕ) (key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v))
    (ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y)))
    (f : Place s.scene.cell → Label F (M * r) (M * t)) (u : Place s.scene.cell → List (V ⊕ ℕ))
    (hd : ∀ i, Describes key ext s.hidden (item s.scene.cell i) (f i) (u i)) :
    ∃ W : Order.Rules (share s Q), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ W.label = f ∧
        ∀ i, (W.reads i).map (name s.hidden) = u i := by
  have valid (i : Place s.scene.cell) (j) (hj : j ∈ u i) : Surface.available s.hidden.length j := by
    have hv := (Q.controls i.1 _ (List.get_mem _ i.2)).within
    apply (Q.tracks.present _).mp
    exact ⟨_, hv ((hd i).1 ▸ List.mem_toFinset.mpr hj)⟩
  choose k hk using fun i => lift_names s.hidden (u i) (valid i)
  let W : Order.Rules (share s Q) :=
    { left := left, right := right, tag := symbol index (M * t) s.hidden, label := f
      reads := k
      seen := by
        intro i j hj
        apply mem_filter.mpr
        rw [← (hd i).1, ← hk i, List.mem_toFinset]
        exact List.mem_map_of_mem hj
      run := by
        intro i x y z a' b'
        change (item s.scene.cell i).table (stack Y (M * t) s.hidden (Q.init x y) z) a' b' = _
        rw [(hd i).2, base_stack, ext_init, ← hk i, List.map_map]
        simp only [Function.comp_def, lookup_stack index (M * t) s.hidden key (Q.init x y)
          (fun j w => key_init j x y w)] }
  exact ⟨W, rfl, rfl, rfl, rfl, hk⟩

theorem Book.rules (L : Book s Q labels dec n) (hN : ∀ j ∈ s.hidden, j ≤ N) :
    ∃ W : Order.Rules (share s Q),
      (∀ i, W.label i ∈ labels) ∧ (∀ i, (W.reads i).length ≤ n) ∧
        ∀ j, W.signal j ∈ decoders (M * t) N dec := by
  choose f hf u hn hd using L.recorded
  obtain ⟨W, _, _, ht, hl, hr⟩ := rules_of_describes L.left L.right L.key L.ext L.index
    L.key_init L.ext_init f u hd
  refine ⟨W, hl.symm ▸ hf, fun i => ?_, ?_⟩
  · have h := hn i
    rwa [← hr i, List.length_map] at h
  · intro j
    rw [Order.Rules.signal, ht]
    exact decode_symbol _ _ _ _ _ L.decoder hN j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Surface Surface.Stage Surface.Local
open scoped Classical
variable {F T V E X J L K N : Type} {r t M : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

namespace Surface.Local.Matches

variable {G : Record F r t V E K N} {s : Stage F r t T V E X}
  (h : Matches R.world β s G)

def row (i : Layout.Place s.scene.cell) : Entry F r t K N :=
  (G.rows i.1).get ⟨i.2.val, (h.rows i.1).length_eq ▸ i.2.isLt⟩

theorem represents (i : Layout.Place s.scene.cell) :
    Represents R.world β s.hidden (Layout.item s.scene.cell i) (h.row i) :=
  (h.rows i.1).get i.2.isLt _

end Surface.Local.Matches
namespace Layout.Key

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ)

def info (t : ℕ) : ℕ ⊕ ℕ → ℕ × Order.Decoder (Symbol t)
  | .inl n => (Nat.clog 2 n, Order.decode (Fin n) (Nat.clog 2 n)
      (binaryCode _ _ (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) n))
      (fun v => .inl v.val))
  | .inr n => (Chunk.width t n, residueDecoder t n)

theorem symbol_info (size : V → ℕ)
    (sel : ∀ v, (Y.width v, Order.decode _ _ (Y.code v) (Sum.inl ∘ index v)) =
      info t (.inl (size v)))
    (ns : List ℕ) (j : Key V ns) :
    ((alphabet Y t ns).width j, Order.decode _ _ ((alphabet Y t ns).code j) (symbol index t ns j)) =
      info t (kind size ns (name ns j)) := by
  cases j with
  | inl v => exact sel v
  | inr i =>
    change _ = info t (.inr (Local.degree ns (.inr i.val : V ⊕ ℕ)))
    rw [degree_order]
    rfl

variable [Fintype V] {a b : Wire} {G : Record F (M * r) (M * t) V E K N}
  {s : Stage F (M * r) (M * t) T V E X} {A : Source Y a b s}

theorem intrinsic (h : Matches R.world β s G)
    (left : Order.Exterior A.left) (right : Order.Exterior A.right)
    (hi : ∀ v x y z, R.key v (A.init x y z) = index v (z v))
    (he : ∀ i x y z, R.ext (item s.scene.cell i).label.name (A.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y))) :
    ∃ W : Order.Rules (share s A), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ ∀ i, W.label i = (h.row i).label ∧
        (W.reads i).map (β ∘ name s.hidden) = (h.row i).reads := by
  choose u hu hv using fun i => (h.represents i).label
  obtain ⟨W, hw, hw', hk, hl, hr⟩ := rules_of_describes left right R.key R.ext index hi he _ _ hv
  exact ⟨W, hw, hw', hk, fun i => ⟨congrFun hl i, by rw [← List.map_map, hr, hu]⟩⟩

end Layout.Key
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W : ℝ} {ε : ℝ} (P : Input F x y h D T (d * b) g W)

def kit (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : P.Tools K ℓ m :=
  fun v => SphereScale.canonical hK (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

theorem kit_mem [Fintype K] (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) (v : P.Occupied) :
    (P.kit sc hK v).program ∈ SphereScale.pool F hK :=
  mem_image_of_mem _ (mem_univ (SphereScale.pattern (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)))

variable (p : P.Kits K m n ε)

def key (v : P.Occupied) (s : P.Parameters p) := (s.2 v).val

def exposed (v : Option P.diagram.V) (s : P.Parameters p) : List Bool × List Bool :=
  match v with
  | none => ([], [])
  | some v => ((P.diagram.extLeft v).map (bits x s.1.1), (P.diagram.extRight v).map (bits y s.1.2))

def auxLabel (q : Program F n b d) (s : Shape n b d) (j : Option (Fin n)) :
    Stage.Label F (d * b) d := fun _ _ u a b =>
  match u with
  | [.inl i] =>
      if h : i < q.labels then
        match j with
        | none => q.scalar s ⟨i, h⟩
        | some j =>
            if he : Sphere.energy a.val = (s.1 j).val ∧ Sphere.energy b.val = (s.2 j).val then
              q.table s ⟨i, h⟩ j ⟨a, he.1⟩ ⟨b, he.2⟩
            else 0
      else 0
  | _ => 0

def auxMenu (S : Finset (Program F n b d)) : Finset (Stage.Label F (d * b) d) :=
  univ.image fun i : ↥S × Shape n b d × Option (Fin n) => auxLabel i.1.val i.2.1 i.2.2

theorem card_auxMenu (S : Finset (Program F n b d)) :
    (auxMenu S).card ≤ S.card * (((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  unfold auxMenu
  refine card_image_le.trans_eq ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_option,
    Fintype.card_fun, Fintype.card_fin, mul_pow]

theorem mem_auxMenu (S : Finset (Program F n b d)) (q : Program F n b d) (hq : q ∈ S)
    (e : Shape n b d) (i : Option (Fin n)) : auxLabel q e i ∈ auxMenu S :=
  mem_image_of_mem _ (mem_univ ((⟨q, hq⟩ : ↥S), e, i))

variable (s : P.Occupied → Shape n b d) (v : P.Occupied)

theorem collector_label :
    Stage.Describes (P.key p) (P.exposed p) [] (Template.collectorAt p P.tag s v)
      (auxLabel (p v).program (s v) none) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change (p v).program.scalar (s v) (a.2 v) =
    auxLabel (p v).program (s v) none [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel]

theorem auxiliary_label (j : Fin n) :
    Stage.Describes (P.key p) (P.exposed p) [] (Template.auxAt p P.tag s v j)
      (auxLabel (p v).program (s v) (some j)) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change Level (d * b) ((s v).1 j).val at u
  change Level d ((s v).2 j).val at w
  change (p v).program.table (s v) (a.2 v) j u w =
    auxLabel (p v).program (s v) (some j) [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel, u.property, w.property]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

private def collectPorts {X : Type} (side : X → slots x ⊕ slots y)
    (l : P.diagram.V → List X) (nd : ∀ v, (l v).Nodup)
    (hm : ∀ v i, i ∈ l v ↔ Packing.portEnd P.diagram (side i) = v) :
    Order.Exterior (P.draw p s hz ∘ side) where
  ports i := (item z.scene.cell i).label.name.elim [] l
  nodup i := by cases (item z.scene.cell i).label.name <;> simp [nd]
  mem i j := by
    have hd : P.draw p s hz (side j) = i ↔
        (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram (side j)) :=
      ⟨fun h => h ▸ P.draw_name p s hz (side j), P.draw_eq p s hz (side j) i⟩
    rw [Function.comp_apply, hd]
    cases (item z.scene.cell i).label.name <;> simp [hm, eq_comm]

def inputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inl) :=
  P.collectPorts p s hz Sum.inl P.diagram.extLeft P.diagram.extLeft_nodup P.diagram.mem_extLeft

def outputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inr) :=
  P.collectPorts p s hz Sum.inr P.diagram.extRight P.diagram.extRight_nodup P.diagram.mem_extRight

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W ε : ℝ}

private abbrev Route (L : Table F) (r n R : ℕ) :=
  {p : Fin (wd L.1 + wd L.2.1) → PathStep n r // Control.Sparse nextStep p (R + n)}

private def fromPath (L : Table F) (r t n R : ℕ) (v : Fin (n + 1) × Route L r n R) :
    Stage.Label F r t :=
  fun x y _ a _ => pathLabel v.1.val L v.2.val x y a

def oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) : Finset (Stage.Label F r t) :=
  (S.filter fun L => wd L.1 + wd L.2.1 ≤ Z).biUnion fun L => univ.image (fromPath L r t n R)

theorem card_oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) :
    (oldMenu S r t n R Z).card ≤ S.card * ((n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1)) := by
  let a := S.filter fun L => wd L.1 + wd L.2.1 ≤ Z
  unfold oldMenu
  calc
    _ ≤ ∑ L ∈ a, (univ.image (fromPath L r t n R)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ a, (n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1) := by
      apply sum_le_sum
      intro L hL
      have h := Control.card_sparse (@nextStep n r) (wd L.1 + wd L.2.1) (R + n)
      have hz := (mem_filter.mp hL).2
      have he : Fintype.card (PathStep n r) = 2 * (n * r + 1) := by simp [PathStep]
      rw [he] at h
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (h.trans (by gcongr))
    _ ≤ _ := by
      rw [sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)

variable (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

theorem exposed_original (v : P.Occupied) (j : P.diagram.V) (s : P.Parameters p) :
    P.exposed p (P.tag (n := n) v (.inl j)).name s =
      ((P.diagram.extLeft j).map (bits x s.1.1), (P.diagram.extRight j).map (bits y s.1.2)) := by
  by_cases hm : P.mobile j
  · have hl : P.diagram.extLeft j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inl i) ((P.diagram.mem_extLeft _ _).mp hi ▸ hm)
    have hr : P.diagram.extRight j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inr i) ((P.diagram.mem_extRight _ _).mp hi ▸ hm)
    simp [tag, hm, exposed, hl, hr]
  · simp [tag, hm, exposed]

theorem original_label (ha : ∀ v, (P.grid.uses v).card ≤ n) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) {R Z : ℕ} (ho : P.diagram.PortOrder R)
    (hZ : ∀ v, P.diagram.arity v ≤ Z) (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    ∃ L ∈ oldMenu S (d * b) d n R Z,
      Stage.Describes (P.key p) (P.exposed p) [] (Template.originalAt p P.tag c i) L [] := by
  let j := P.grid.label c i
  let t := P.diagram.table j
  let v : Fin (n + 1) × Route t (d * b) n R :=
    (⟨_, Nat.lt_succ_of_le (ha j)⟩, ⟨P.path ha j, P.path_sparse ha ho j⟩)
  refine ⟨fromPath t (d * b) d n R v, ?_, ?_, ?_⟩
  · apply mem_biUnion.mpr
    exact ⟨t, mem_filter.mpr ⟨hS j, hZ j⟩, mem_image_of_mem _ (mem_univ v)⟩
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a b
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card t (P.path ha j)
        (P.exposed p (P.tag (n := n) c (.inl j)).name x).1
        (P.exposed p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [exposed_original]
    exact P.pathLabel_eq ha K c i _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] [Fintype K] {x y : Wire}
  {h D T b d g m ℓ R : ℕ} {W : ℝ}

def initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :=
  oldMenu S (d * b) d (probes ℓ D) R (100 * D * T) ∪ auxMenu (pool F hK)

theorem card_initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :
    let n := probes ℓ D
    (initialMenu hK S T R).card ≤
      S.card * ((n + 1) * (100 * D * T * (2 * (n * (d * b) + 1)) + 1) ^ (R + n + 1)) +
      Fintype.card (Pattern K D g n) *
        (((d * b + 1) * (d * (Routing.Private.energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_oldMenu ..)
  exact (card_auxMenu _).trans (Nat.mul_le_mul_right _ (pool_bound F hK))

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

omit [Field F] in
theorem maxArity (v : P.diagram.V) : P.diagram.arity v ≤ 100 * D * T := by
  have hb : (P.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

omit [Field F] in
theorem maxPackets (sc : Scales g ℓ D T m b d) (v : P.diagram.V) :
    (P.grid.uses v).card ≤ probes ℓ D := by
  apply Nat.le_of_mul_le_mul_left _ sc.Rpos
  calc
    _ ≤ P.diagram.arity v := P.uses_card v
    _ ≤ 100 * D * T := P.maxArity v
    _ ≤ 100 * D * (2 * (d * b * size ℓ D)) := Nat.mul_le_mul_left _ sc.upper
    _ = d * b * (200 * D * size ℓ D) := by ring
    _ ≤ _ := by unfold probes; gcongr; decide

theorem plant_tabulated (hK : Ready K ℓ D g m b d) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) (ho : P.diagram.PortOrder R)
    (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d) :
    let p := P.kit sc hK
    ∀ c, ∀ u ∈ ((P.plant p s).scene.cell c).stations,
      Stage.Tabulated (P.key p) (P.exposed p) [] u (initialMenu hK S T R) 1 := by
  intro p c u hu
  have aux (i : Option (Fin (probes ℓ D))) :
      auxLabel (p c).program (s c) i ∈ initialMenu hK S T R :=
    mem_union_right _ (mem_auxMenu _ _ (P.kit_mem sc hK c) (s c) i)
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, aux none, _, le_rfl, P.collector_label p s c⟩
  · exact ⟨_, aux (some i), _, le_rfl, P.auxiliary_label p s c i⟩
  · obtain ⟨L, hL, h⟩ := P.original_label p (P.maxPackets sc) S hS ho P.maxArity c i
    exact ⟨L, mem_union_left _ hL, [], Nat.zero_le _, h⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

structure LocalRanks : Prop where
  supplied : P.ranks.isSome
  stations : ∀ a b, P.place a = P.place b → P.stationRank a = P.stationRank b → a = b
  hosts : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)

def atHost (c : P.Occupied) (v : P.diagram.V) :=
  (P.place v).2 = c.val.2 ∧ (P.place v).1 ∈ insert c.val.1 (P.adj c.val.1)

def incidentPacket (c : P.Occupied) (e : P.Edges) :=
  P.grid.cell (P.grid.src e) = c ∨ P.grid.cell (P.grid.dst e) = c

theorem endpoints_atHost (hr : 0 < r) (c : P.Occupied) (e : P.Edges) (he : P.incidentPacket c e) :
    P.atHost c (P.grid.src e) ∧ P.atHost c (P.grid.dst e) := by
  obtain ⟨block, edge⟩ := P.contact hr e
  rcases he with h|h
  · have h' : P.place (P.grid.src e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨True.intro, .inl True.intro⟩, block, edge⟩
  · have h' : P.place (P.grid.dst e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨block.symm, edge.imp Eq.symm (P.sym _ _)⟩, True.intro, .inl True.intro⟩

variable {P}

theorem LocalRanks.node (H : P.LocalRanks) {c : P.Occupied} {a b : P.diagram.V}
    (ha : P.atHost c a) (hb : P.atHost c b) (he : P.nodeRank a = P.nodeRank b) : a = b := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp he
  exact H.stations a b (Prod.ext (H.hosts _ ha.2 hb.2 h₁) (ha.1.trans hb.1.symm)) h₂

theorem LocalRanks.station (H : P.LocalRanks) (c : P.Occupied) :
    Set.InjOn P.grid.stationRank (P.grid.stations c) := by
  intro a ha b hb h
  simp only [Grid.stations, mem_coe, mem_filter, mem_univ, true_and] at ha hb
  exact H.stations a b (congrArg Subtype.val (ha.trans hb.symm)) h

variable (P)

private def first (hr : 0 < r) (e : P.Edges) := P.packets.bits.symm (e, ⟨0, hr⟩)

private theorem first_eq (hr : 0 < r) (e : P.Edges) : (P.packets.bits (P.first hr e)).1 = e :=
  congrArg Prod.fst (P.packets.bits.apply_symm_apply _)

theorem packetRank_eq (hr : 0 < r) (hs : P.ranks.isSome) (e : P.diagram.E) :
    P.packetRank (P.packets.bits e).1 = Nat.pair (P.nodeRank (P.diagram.source e))
      (Nat.pair (P.nodeRank (P.diagram.target e)) (ordinal P.diagram e / r)) := by
  let u := P.first hr (P.packets.bits e).1
  have hp : (P.packets.bits u).1 = (P.packets.bits e).1 := P.first_eq hr _
  have h₁ : P.diagram.source u = P.diagram.source e := by rw [← P.packets.left, hp, P.packets.left]
  have h₂ : P.diagram.target u = P.diagram.target e := by rw [← P.packets.right, hp, P.packets.right]
  have he := (P.packets_numbered.2 u e h₁ h₂).mp hp
  unfold packetRank
  rw [dite_eq_left (And.intro hs hr)]
  dsimp only
  rw [P.packets.left, P.packets.right, ← he]
  rfl

variable {P}

theorem LocalRanks.packet (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.packetRank {e | P.incidentPacket c e} := by
  intro i hi j hj he
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  change P.packetRank i = P.packetRank j at he
  unfold packetRank at he
  simp only [dite_eq_left (And.intro H.supplied hr), Nat.pair_eq_pair] at he
  have hs := H.node a a' he.1
  have ht := H.node b b' he.2.1
  let u := P.first hr i
  let v := P.first hr j
  have h₁ : P.diagram.source u = P.diagram.source v := by
    rw [← P.packets.left u, ← P.packets.left v, P.first_eq, P.first_eq]
    exact hs
  have h₂ : P.diagram.target u = P.diagram.target v := by
    rw [← P.packets.right u, ← P.packets.right v, P.first_eq, P.first_eq]
    exact ht
  have hh := (P.packets_numbered.2 u v h₁ h₂).mpr he.2.2
  simpa only [u, v, first_eq] using hh

theorem LocalRanks.mark (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) (i : P.grid.Index c) :
    Set.InjOn P.grid.packetRank (P.grid.mark c i) :=
  (H.packet hr c).mono (fun _ h => P.grid.touches c i h)

theorem LocalRanks.seam (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.seamRank (P.grid.ports c) := by
  let next (v : P.Occupied) := v.val.2 = c.val.2 ∧ v.val.1 ∈ insert c.val.1 (P.adj c.val.1)
  have eq {u v : P.Occupied} (hu : next u) (hv : next v) (h : P.grid.cellRank u = P.grid.cellRank v) :
      u = v := Subtype.ext (Prod.ext (H.hosts _ hu.2 hv.2 h) (hu.1.trans hv.1.symm))
  have inside (i : P.grid.Seam) (hi : i ∈ P.grid.ports c) : next i.val.1 ∧ next i.val.2 := by
    obtain ⟨e, he, he'⟩ := i.property.2
    simp only [Grid.ports, mem_filter, mem_univ, true_and, ← he, ← he'] at hi
    rw [← he, ← he']
    exact P.endpoints_atHost hr c e hi
  intro i hi j hj e
  obtain ⟨a, b⟩ := inside i hi
  obtain ⟨a', b'⟩ := inside j hj
  obtain ⟨e, e'⟩ := Nat.pair_eq_pair.mp e
  exact Subtype.ext (Prod.ext (eq a a' e) (eq b b' e'))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset
open scoped Classical
theorem number_idxOf {A : Type} {s : Finset A} {f : A → ℕ} (hf : Set.InjOn f s) (x : s) :
    ((number f s).symm x).val = ((s.image f).sort (· ≤ ·)).idxOf (f x.val) := by
  let g i := f (number f s i).val
  have h : (List.ofFn g).Nodup := by rw [number_keys hf]; exact Finset.sort_nodup _ _
  have h' := h.idxOf_getElem ((number f s).symm x).val
    (by simp : ((number f s).symm x).val < (List.ofFn g).length)
  simp only [List.getElem_ofFn] at h'
  rw [← number_keys hf]
  simpa [g] using h'.symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

abbrev Peer := Bool × Option (ℕ × ℕ)
abbrev Line := (ℕ × ℕ) × ℕ

def line (v i : ℕ) (p : Peer) : Option Line :=
  p.2.map fun t => if p.1 then ((t.1, v), t.2) else ((v, t.1), i)

structure StationView (F : Type) where
  table : Table F
  mobile : Bool
  route : List Peer

def StationView.pin {F : Type} (v : StationView F) (i : ℕ) : Peer :=
  v.route[i]?.getD (false, none)

def StationView.line {F : Type} (v : StationView F) (k i : ℕ) := Input.line k i (v.pin i)

def rankEdge (i : Line) := Nat.pair i.1.1 (Nat.pair i.1.2 i.2)

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)

def inspect (v : P.diagram.V) : StationView F where
  table := P.diagram.table v
  mobile := decide (P.mobile v)
  route := List.ofFn (fun i => ((P.diagram.peer v i).1,
    (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)))

theorem inspect_pin (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).pin i = ((P.diagram.peer v i).1, (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)) := by
  simp [inspect, StationView.pin]

def wireKey (e : P.diagram.E) : Line :=
  ((P.nodeRank (P.diagram.source e), P.nodeRank (P.diagram.target e)), P.diagram.srcOffset e)

private theorem at_port (v : P.diagram.V) (j : Transcript.Ports (P.diagram.table v)) :
    let G := P.diagram
    let i := Transcript.positions (.pair (G.table v).1 (G.table v).2.1) j
    (P.inspect v).line (P.nodeRank v) i.val =
      (Transcript.wires G v j).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  intro G i
  unfold StationView.line
  rw [inspect_pin P v i]
  have h : G.peer v i = G.portPeer v j := by simp [Diagram.peer, i]
  rw [h]
  cases j with
  | inl j =>
    cases he : G.src ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.src.symm (.inr e) = ⟨v, j⟩ := G.src.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        Bool.false_eq_true, ↓reduceIte, id_eq]
      unfold wireKey Diagram.source Diagram.srcOffset
      rw [h]
      rfl
  | inr j =>
    cases he : G.dst ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.dst.symm (.inr e) = ⟨v, j⟩ := G.dst.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        ↓reduceIte, id_eq]
      unfold wireKey Diagram.target
      rw [h]
      rfl

theorem inspect_line (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).line (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  let a := Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1)
  have h := P.at_port v (a.symm i)
  dsimp only at h
  rw [show Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1) (a.symm i) = i from a.apply_symm_apply i] at h
  exact h

theorem has_slot (v : P.diagram.V) (e : P.diagram.E)
    (he : P.diagram.source e = v ∨ P.diagram.target e = v) :
    ∃ i, P.diagram.wireAt v i = .inr e := by
  have go (z : P.diagram.End) (h : P.diagram.station z = v) (hz : P.diagram.endWire z = .inr e) :
      ∃ i, P.diagram.wireAt v i = .inr e := by
    obtain ⟨⟨w, i⟩, hi⟩ := P.diagram.endAt.surjective z
    rw [← hi, P.diagram.station_endAt] at h
    change w = v at h
    subst w
    exact ⟨i, by rw [Diagram.wireAt_eq, hi, hz]⟩
  exact he.elim (fun h => go (.inl (.inr e)) h rfl) (fun h => go (.inr (.inr e)) h rfl)

def earlier (a b : Option Line) : Prop :=
  ∃ i j, a = some i ∧ b = some j ∧ i.1 = j.1 ∧ i.2 < j.2

def StationView.arity (v : StationView F) := wd v.table.1 + wd v.table.2.1

def StationView.ord (v : StationView F) (k i : ℕ) :=
  (univ.filter (fun j : Fin v.arity => earlier (v.line k j.val) (v.line k i))).card

theorem inspect_ord (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V) (i : Fin (P.diagram.arity v))
    {e : P.diagram.E} (he : P.diagram.wireAt v i = .inr e) :
    (P.inspect v).ord (P.nodeRank v) i = ordinal P.diagram e := by
  let earlier' (j : Fin (P.diagram.arity v)) :=
    earlier ((P.inspect v).line (P.nodeRank v) j) ((P.inspect v).line (P.nodeRank v) i)
  let before (f : P.diagram.E) := (P.diagram.source f, P.diagram.target f) =
    (P.diagram.source e, P.diagram.target e) ∧ P.diagram.srcOffset f < P.diagram.srcOffset e
  have inside (t : Fin (P.diagram.arity v)) (f : P.diagram.E) (hf : P.diagram.wireAt v t = .inr f) :
      P.atHost (P.grid.cell v) (P.diagram.source f) ∧ P.atHost (P.grid.cell v) (P.diagram.target f) := by
    have h := P.endpoints_atHost hr (P.grid.cell v) (P.packets.bits f).1
      (by simpa [incidentPacket, grid, P.packets.left, P.packets.right] using
        (P.diagram.wireAt_incident v t hf).imp (congrArg P.grid.cell) (congrArg P.grid.cell))
    simpa only [grid, P.packets.left, P.packets.right] using h
  have iff' (j) : earlier' j ↔ ∃ f, P.diagram.wireAt v j = .inr f ∧ before f := by
    unfold earlier'
    rw [inspect_line, inspect_line, he]
    cases hf : P.diagram.wireAt v j with
    | inl _ => simp [earlier]
    | inr f =>
      have h₁ := inside _ _ he
      have h₂ := inside _ _ hf
      have hk : (P.wireKey f).1 = (P.wireKey e).1 ↔
          (P.diagram.source f, P.diagram.target f) = (P.diagram.source e, P.diagram.target e) := by
        constructor
        · intro h
          exact Prod.ext (H.node h₂.1 h₁.1 (congrArg Prod.fst h)) (H.node h₂.2 h₁.2 (congrArg Prod.snd h))
        · exact fun h => congrArg (Prod.map P.nodeRank P.nodeRank) h
      simp [earlier, before, hk]
      intro _ _; rfl
  change (univ.filter earlier').card = (univ.filter before).card
  let f (j) (h : j ∈ univ.filter earlier') := ((iff' j).mp (mem_filter.mp h).2).choose
  have spec j h : P.diagram.wireAt v j = .inr (f j h) ∧ before (f j h) :=
    ((iff' j).mp (mem_filter.mp h).2).choose_spec
  refine card_bij f (fun j h => mem_filter.mpr ⟨mem_univ _, (spec j h).2⟩) ?_ ?_
  · intro a ha b hb h
    apply P.diagram.wireAt_inj P.loopless
    rw [(spec a ha).1, (spec b hb).1, h]
  · intro z hz
    have h := (mem_filter.mp hz).2
    obtain ⟨j, hj⟩ := P.has_slot v z (by
      obtain ⟨a, b⟩ := Prod.mk.inj h.1
      rw [a, b]; exact P.diagram.wireAt_incident _ _ he)
    have hm : j ∈ univ.filter earlier' := mem_filter.mpr ⟨mem_univ _, (iff' j).mpr ⟨z, hj, h⟩⟩
    exact ⟨j, hm, Sum.inr.inj ((spec j hm).1.symm.trans hj)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private
open scoped Classical
variable {F K B A : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m n : ℕ} {W ε : ℝ} (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

def reference (name : P.diagram.V → A) :
    Reference P.Occupied P.grid.Seam A P.Occupied P.grid.Seam P.diagram.V (P.Parameters p) :=
  ⟨.refl _, .refl _, name, P.key p, P.exposed p, fun _ => rfl⟩

variable (ha : ∀ v, (P.grid.uses v).card ≤ n)

def stationLabel (j : P.diagram.V) : Stage.Label F (d * b) d :=
  fun x y _ a _ => pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j) x y a

private theorem stationLabel_spec (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    Stage.Describes (P.key p) (P.exposed p) [] (Template.originalAt p P.tag c i)
      (P.stationLabel ha (P.grid.label c i)) [] := by
  let j := P.grid.label c i
  constructor
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a _
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j)
        (P.exposed p (P.tag (n := n) c (.inl j)).name x).1
        (P.exposed p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [exposed_original]
    exact P.pathLabel_eq ha K c i _ _

variable (name : P.diagram.V → A) (code : P.Occupied → B) (s : P.Occupied → Shape n b d)

def initialCopy (c : P.Occupied) (i : Fin (P.grid.stations c).card) : Entry F (d * b) d B A :=
  let j := P.grid.label c i
  let u := Template.originalAt p P.tag c i
  ⟨u.pos, u.a, 0, u.label.role, u.label.name.map name, [], P.stationLabel ha j⟩

def initialAux (c : P.Occupied) (i : Option (Fin n)) : Entry F (d * b) d B A :=
  match i with
  | none => ⟨(p c).pos (.inr none), 0, 0, .collector, none, [code c], auxLabel (p c).program (s c) none⟩
  | some j => ⟨(p c).pos (.inr (some j)), ((s c).1 j).val, ((s c).2 j).val, .residue, none, [code c],
      auxLabel (p c).program (s c) (some j)⟩

def originRecord : Record F (d * b) d P.Occupied P.grid.Seam B A where
  rows c := P.initialAux p code s c none ::
    (List.ofFn (fun i => P.initialAux p code s c (some i)) ++ List.ofFn (P.initialCopy p ha name c))
  ports := (P.plant p s).ports
  level := (P.plant p s).scene.level
  footprint c := {code c}

private theorem rel_ofFn {α β : Type} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  simp only [List.forall₂_iff_get, List.length_ofFn, List.get_ofFn, true_and]
  exact fun i _ _ => h ⟨i, by assumption⟩

theorem matches_origin (β : P.Occupied ⊕ ℕ → B) (hb : ∀ c, β (.inl c) = code c) :
    Matches (P.reference p name).world β (P.plant p s) (P.originRecord p ha name code s) := by
  let R := (P.reference p name).world
  let G := P.originRecord p ha name code s
  refine ⟨fun v => ?_, fun v => ?_, fun _ => rfl, fun v => ?_, fun v j hj => ?_⟩
  · change List.Forall₂ (Represents R β []) ((P.plant p s).scene.cell v).stations (G.rows v)
    rw [plant_stations]
    refine .cons ?_ (List.rel_append (rel_ofFn fun i => ?_) (rel_ofFn fun i => ?_))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.collector_label p s v⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.auxiliary_label p s v i⟩
    · have e := P.stationLabel_spec p ha v i
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, [], rfl, e⟩
      · change (P.tag (n := n) v (.inl (P.grid.label v i))).role ≠ .collector →
          (P.tag (n := n) v (.inl (P.grid.label v i))).name = none
        by_cases h : P.mobile (P.grid.label v i) <;> simp [tag, h]
      · intro j hj
        rw [← e.1] at hj
        simp at hj
  · change (P.plant p s).ports v = ((P.plant p s).ports v).map id
    rw [List.map_id]
  · change ({.inl v} : Finset _).image β = {code v}
    rw [image_singleton, hb]
  · change j ∈ {Sum.inl v} at hj
    rw [mem_singleton.mp hj]; trivial

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g n : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

def StationView.address (s : StationView F) (r k i : ℕ) : Option (ℕ × ℕ) :=
  (s.line k i).map fun p => (rankEdge (p.1, s.ord k i / r), s.ord k i % r)

def StationView.packets (s : StationView F) (r k : ℕ) : Finset ℕ :=
  ((List.finRange s.arity).filterMap fun i => (s.address r k i.val).map Prod.fst).toFinset

def StationView.step (s : StationView F) (r k n i : ℕ) : PathStep n r :=
  ((s.pin i).1, (s.address r k i).bind fun p =>
    let j := ((s.packets r k).sort (· ≤ ·)).idxOf p.1
    if h : j < n ∧ p.2 < r then some (⟨j, h.1⟩, ⟨p.2, h.2⟩) else none)

variable (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V)
include H hr

theorem inspect_address (i : Fin (P.diagram.arity v)) :
    (P.inspect v).address r (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none)
        (fun e => some (P.packetRank (P.packets.bits e).1, (P.packets.bits e).2.val)) := by
  unfold StationView.address
  rw [inspect_line]
  cases he : P.diagram.wireAt v i with
  | inl _ => rfl
  | inr e =>
    simp only [Sum.elim_inr, Option.map_some, P.inspect_ord H hr _ _ he,
      P.packets_numbered.1, P.packetRank_eq hr H.supplied, rankEdge, wireKey]

theorem inspect_packets :
    (P.inspect v).packets r (P.nodeRank v) = (P.grid.uses v).image P.packetRank := by
  ext k
  simp only [StationView.packets, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and, mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Fin (P.diagram.arity v) at i
    rw [P.inspect_address H hr v i] at hi
    cases he : P.diagram.wireAt v i with
    | inl x => simp [he] at hi
    | inr e =>
      exact ⟨_, P.packet_mem v i he, by simpa [he] using hi⟩
  · rintro ⟨p, hp, rfl⟩
    let e := P.packets.bits.symm (p, ⟨0, hr⟩)
    have he : (P.packets.bits e).1 = p := congrArg Prod.fst (P.packets.bits.apply_symm_apply _)
    obtain ⟨i, hi⟩ := P.has_slot v e (by
      rw [← P.packets.left, ← P.packets.right, he]
      exact (mem_filter.mp hp).2)
    exact ⟨i, by rw [P.inspect_address H hr, hi, Sum.elim_inr, Option.map_some, he]⟩

theorem LocalRanks.uses : Set.InjOn P.packetRank (P.grid.uses v) := by
  apply (H.packet hr (P.grid.cell v)).mono
  intro i hi
  exact ((mem_filter.mp hi).2).imp (congrArg P.grid.cell) (congrArg P.grid.cell)

theorem inspect_step (ha : ∀ v, (P.grid.uses v).card ≤ n) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).step r (P.nodeRank v) n i = P.path ha v i := by
  unfold StationView.step
  simp only [inspect_pin, inspect_address P H hr, inspect_packets P H hr]
  cases he : P.diagram.wireAt v i with
  | inl _ => rw [P.path_exterior _ _ _ he]; rfl
  | inr e =>
    rw [P.path_internal _ _ _ he]
    have key := Grid.number_idxOf (H.uses P hr v) ⟨_, P.packet_mem v i he⟩
    have bound := ((Grid.number P.packetRank (P.grid.uses v)).symm ⟨_, P.packet_mem v i he⟩).isLt
    simp only [Sum.elim_inr, Option.bind_some, ← key, dite_eq_left (And.intro (bound.trans_le (ha v))
      (P.packets.bits e).2.isLt)]
    rfl

omit H hr
variable [Field F]

def StationView.label (s : StationView F) (r t n k : ℕ) : Surface.Stage.Label F r t :=
  fun x y _ a _ => pathLabel (s.packets r k).card s.table (fun i => s.step r k n i.val) x y a

theorem inspect_label {b d : ℕ} (P : Input F x y h D T (d * b) g W)
    (H : P.LocalRanks) (hr : 0 < d * b) (ha : ∀ v, (P.grid.uses v).card ≤ n) (v : P.diagram.V) :
    (P.inspect v).label (d * b) d n (P.nodeRank v) = P.stationLabel ha v := by
  have step : (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) =
      P.path ha v := funext (P.inspect_step H hr _ ha)
  unfold StationView.label
  rw [P.inspect_packets H hr, card_image_iff.mpr (H.uses P hr v)]
  change (fun x y _ a _ => pathLabel _ (P.diagram.table v)
    (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) x y a) = _
  rw [step]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

structure Seed (F : Type) where
  color : ℕ
  rows : List (ℕ × StationView F)

def Seed.use (s : Seed F) (r : ℕ) (v : ℕ × StationView F) :=
  v.2.packets r (Nat.pair s.color v.1)

def Seed.pool (s : Seed F) (r : ℕ) := s.rows.toFinset.biUnion (s.use r)

def homes (e : ℕ) := (e.unpair.1.unpair.1, e.unpair.2.unpair.1.unpair.1)

def seamKey (e : ℕ) := Nat.pair (homes e).1 (homes e).2

def Seed.seams (s : Seed F) (r : ℕ) :=
  ((s.pool r).filter fun e => (homes e).1 ≠ (homes e).2).image seamKey

def Seed.carry (s : Seed F) (r i : ℕ) := (s.pool r).filter fun e => seamKey e = i

variable (P : Input F x y h D T r g W)

def entry (v : P.diagram.V) := (P.stationRank v, P.inspect v)

def seed (c : P.Occupied) : Seed F :=
  ⟨P.hostRank c.val.1, List.ofFn fun i => P.entry (P.grid.label c i)⟩

theorem seed_rows (c : P.Occupied) : (P.seed c).rows.toFinset = (P.grid.stations c).image P.entry := by
  ext v
  simp only [seed, List.mem_toFinset, List.mem_ofFn, mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (Grid.number _ _ i).property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Grid.number P.grid.stationRank _).symm ⟨i, hi⟩, by simp [Grid.label]⟩

private theorem carried (e : P.Edges) (j : P.grid.Seam) : e ∈ P.grid.carries j ↔
    P.grid.cell (P.grid.src e) = j.val.1 ∧ P.grid.cell (P.grid.dst e) = j.val.2 := by
  simp [Grid.carries]

private theorem belongs (e : P.grid.Seam) (c : P.Occupied) :
    e ∈ P.grid.ports c ↔ e.val.1 = c ∨ e.val.2 = c := by simp [Grid.ports]

variable (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem seed_use (v : P.diagram.V) (hv : P.grid.cell v = c) :
    (P.seed c).use r (P.entry v) = (P.grid.uses v).image P.packetRank := by
  subst c
  exact P.inspect_packets H hr v

theorem seed_pool (e : ℕ) :
    e ∈ (P.seed c).pool r ↔ ∃ i, P.incidentPacket c i ∧ P.packetRank i = e := by
  simp only [Seed.pool, seed_rows, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have eq : P.grid.cell v = c := by simpa [Grid.stations] using hv
    rw [P.seed_use H hr c v eq] at he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    refine ⟨i, ?_, rfl⟩
    rcases (mem_filter.mp hi).2 with ht|ht
    · exact .inl ((congrArg P.grid.cell ht).trans eq)
    · exact .inr ((congrArg P.grid.cell ht).trans eq)
  · rintro ⟨i, hi, rfl⟩
    have go (v : P.diagram.V) (hv : P.grid.cell v = c) (ht : i ∈ P.grid.uses v) :
        ∃ z, (∃ j ∈ P.grid.stations c, P.entry j = z) ∧ P.packetRank i ∈ (P.seed c).use r z := by
      refine ⟨P.entry v, ⟨v, by simp [Grid.stations, hv], rfl⟩, ?_⟩
      rw [P.seed_use H hr _ _ hv]; exact mem_image_of_mem _ ht
    exact hi.elim (fun h => go _ h (by simp [Grid.uses])) (fun h => go _ h (by simp [Grid.uses]))

theorem packet_homes (e : P.Edges) : homes (P.packetRank e) =
    (P.grid.cellRank (P.grid.cell (P.grid.src e)), P.grid.cellRank (P.grid.cell (P.grid.dst e))) := by
  simp [homes, packetRank, nodeRank, H.supplied, hr, grid]

private theorem seam_nodes {i j : P.Edges} (hi : P.incidentPacket c i) (hj : P.incidentPacket c j)
    (e : seamKey (P.packetRank i) = seamKey (P.packetRank j)) :
    P.grid.cell (P.grid.src i) = P.grid.cell (P.grid.src j) ∧ P.grid.cell (P.grid.dst i) = P.grid.cell (P.grid.dst j) := by
  simp only [seamKey, P.packet_homes H hr, Nat.pair_eq_pair] at e
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  exact ⟨Subtype.ext (Prod.ext (H.hosts _ a.2 a'.2 e.1) (a.1.trans a'.1.symm)),
    Subtype.ext (Prod.ext (H.hosts _ b.2 b'.2 e.2) (b.1.trans b'.1.symm))⟩

theorem packet_seam {i : P.Edges} {e : P.grid.Seam} (hi : i ∈ P.grid.carries e) :
    seamKey (P.packetRank i) = P.grid.seamRank e := by
  obtain ⟨h₁, h₂⟩ := ((P.carried _ _).mp hi)
  simp only [seamKey, P.packet_homes H hr, h₁, h₂, Grid.seamRank]

theorem seed_seams : (P.seed c).seams r = (P.grid.ports c).image P.grid.seamRank := by
  ext i
  simp only [Seed.seams, mem_image, mem_filter, seed_pool P H hr c]
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, ne⟩, rfl⟩
    rw [P.packet_homes H hr] at ne
    let v := P.grid.cell (P.grid.src e)
    let w := P.grid.cell (P.grid.dst e)
    let j : P.grid.Seam := ⟨(v, w), fun eq => ne (congrArg P.grid.cellRank eq), e, rfl, rfl⟩
    exact ⟨j, (P.belongs _ _).mpr he, (P.packet_seam H hr ((P.carried _ _).mpr ⟨rfl, rfl⟩)).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have use : P.incidentPacket c j := by
      unfold incidentPacket; rw [hj, hj']; exact (P.belongs _ _).mp he
    refine ⟨_, ⟨⟨j, use, rfl⟩, ?_⟩, P.packet_seam H hr ((P.carried _ _).mpr ⟨hj, hj'⟩)⟩
    obtain ⟨a, b⟩ := P.endpoints_atHost hr c j use
    rw [P.packet_homes H hr]
    intro eq
    apply e.property.1
    rw [← hj, ← hj']
    exact Subtype.ext (Prod.ext (H.hosts _ a.2 b.2 eq) (a.1.trans b.1.symm))

theorem seed_carry (e : P.grid.Seam) (he : e ∈ P.grid.ports c) :
    (P.seed c).carry r (P.grid.seamRank e) = (P.grid.carries e).image P.packetRank := by
  have hit (i : P.Edges) (hi : i ∈ P.grid.carries e) : P.incidentPacket c i := by
    unfold incidentPacket
    rw [((P.carried _ _).mp hi).1, ((P.carried _ _).mp hi).2]
    exact (P.belongs _ _).mp he
  ext x
  simp only [Seed.carry, mem_filter, seed_pool P H hr c, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have hm : j ∈ P.grid.carries e := (P.carried _ _).mpr ⟨hj, hj'⟩
    obtain ⟨a, b⟩ := P.seam_nodes H hr c hi (hit j hm) (h.trans (P.packet_seam H hr hm).symm)
    exact ⟨i, (P.carried _ _).mpr ⟨a.trans hj, b.trans hj'⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hit i hi, rfl⟩, P.packet_seam H hr hi⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Finset
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def arrange (color : ℕ) (rows : Finset (ℕ × StationView F)) : Seed F :=
  ⟨color, List.ofFn fun i => (Grid.number Prod.fst rows i).val⟩

theorem seed_arrange (P : Input F x y h D T r g W) (H : P.LocalRanks) (c : P.Occupied) :
    P.seed c = arrange (P.hostRank c.val.1) ((P.grid.stations c).image P.entry) := by
  let A := (P.grid.stations c).image P.entry
  let f := Grid.number Prod.fst A
  have inj : Set.InjOn Prod.fst (↑A : Set (ℕ × StationView F)) := by
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact congrArg P.entry (H.station c hi hj e)
  have h₁ : (P.seed c).rows.Pairwise (fun x y => x.1 < y.1) := by
    apply List.pairwise_ofFn.mpr
    exact fun _ _ h => (Grid.number_lt (H.station c) _ _).mpr h
  have h₂ : (List.ofFn fun i => (f i).val).Pairwise (fun x y => x.1 < y.1) :=
    List.pairwise_ofFn.mpr fun _ _ h => (Grid.number_lt inj _ _).mpr h
  have eqn : (P.seed c).rows = List.ofFn (fun i => (f i).val) := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) h₁ h₂
    apply (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr
    intro x
    rw [← List.mem_toFinset, seed_rows, List.mem_ofFn]
    exact ⟨fun h => ⟨f.symm ⟨x, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (f i).property⟩
  exact congrArg (Seed.mk _) eqn

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def Seed.ordered (s : Seed F) (r : ℕ) := (s.seams r).sort (· ≤ ·)

def Seed.lists (s : Seed F) (r : ℕ) :=
  s.rows.map (s.use r) ++ (s.ordered r).map (s.carry r)

def Seed.names (s : Seed F) (r i : ℕ) := ((s.lists r).getD i ∅).sort (· ≤ ·)

def Seed.agree (s : Seed F) (r : ℕ) {k : ℕ} (w : Fin k → ℕ) (f : Plant.Bits w) : Prop :=
  ∀ i j (u : Fin (w i)) (v : Fin (w j)),
    (s.names r i).getD u 0 = (s.names r j).getD v 0 → f i u = f j v

variable (P : Input F x y h D T r g W) (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem ordered_seams : (P.seed c).ordered r = List.ofFn (fun i => P.grid.seamRank (P.grid.seam c i)) := by
  rw [Seed.ordered, P.seed_seams H hr c, ← Grid.number_keys (H.seam hr c)]
  rfl

private theorem seed_lists : (P.seed c).lists r = List.ofFn (fun i => (P.grid.mark c i).image P.packetRank) := by
  unfold Seed.lists
  rw [P.ordered_seams H hr c]
  simp only [seed, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Grid.mark_label]
    exact P.seed_use H hr c _ (P.grid.label_cell c i)
  | right i =>
    rw [Fin.append_right, Grid.mark_seam]
    exact P.seed_carry H hr c _ (Grid.number _ _ i).property

theorem seed_names (i : P.grid.Index c) :
    (P.seed c).names r i = List.ofFn (fun j => P.packetRank (Grid.number P.packetRank (P.grid.mark c i) j).val) := by
  rw [Seed.names, P.seed_lists H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some]
  exact (Grid.number_keys (H.mark hr c i)).symm

theorem seed_width (i : P.grid.Index c) :
    ((P.seed c).names r i).length = P.grid.width c i := by
  rw [P.seed_names H hr, List.length_ofFn]; rfl

theorem seed_agree (f : Plant.Bits (P.grid.width c)) :
    P.grid.Agree c f ↔ (P.seed c).agree r (P.grid.width c) f := by
  let n (i : P.grid.Index c) := Grid.number P.grid.packetRank (P.grid.mark c i)
  have key (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      ((P.seed c).names r i).getD u 0 = P.grid.packetRank (n i u).val := by
    have he : u.val < (P.grid.mark c i).card := u.isLt
    rw [P.seed_names H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left he, Option.getD_some]
    rfl
  have read (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      Grid.read P.grid.packetRank (P.grid.mark c i) (f i) (n i u).val = f i u := by
    unfold Grid.read
    erw [dite_eq_left (n i u).property]
    exact congrArg (f i) ((n i).symm_apply_apply u)
  constructor
  · intro h i j u v e
    rw [key, key] at e
    have eq : (n i u).val = (n j v).val := H.packet hr c
      (P.grid.touches c i (n i u).property) (P.grid.touches c j (n j v).property) e
    rw [← read i u, ← read j v, ← eq]
    exact h _ _ _ (n i u).property (eq.symm ▸ (n j v).property)
  · intro h i j e he hf
    simp only [Grid.read, dite_eq_left he, dite_eq_left hf]
    apply h
    erw [key, key]
    simp [n]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g ℓ n m : ℕ} {W : ℝ}

structure Seed.Identifies (s : Seed F) (r : ℕ) (p : Pattern K D g n) : Prop where
  stations : p.1.val = s.rows.length
  ports : p.2.1.val = (s.ordered r).length
  width : ∀ i, (p.2.2.1.val i).val = (s.names r i.val).length
  rule : ∀ x, p.2.2.2 x = if s.agree r _ x then 1 else 0

omit [Field F] [Algebra K F] in
theorem Seed.Identifies.unique {s : Seed F} {r : ℕ} {p q : Pattern K D g n}
    (a : s.Identifies r p) (c : s.Identifies r q) : p = q := by
  obtain ⟨i, j, u, f⟩ := p
  obtain ⟨k, l, v, h⟩ := q
  have e : i = k := Fin.ext (a.stations.trans c.stations.symm)
  subst k
  have e : j = l := Fin.ext (a.ports.trans c.ports.symm)
  subst l
  have e : u = v := Subtype.ext (funext fun i => Fin.ext ((a.width i).trans (c.width i).symm))
  subst v
  have e : f = h := funext fun x => (a.rule x).trans (c.rule x).symm
  rw [e]

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

def planAt (K : Type) [Field K] (c : P.Occupied) : Pattern K D g (probes ℓ D) :=
  pattern (P.grid.template K P.weight c) (P.probe_width sc c)
    (P.stations_bound c) (P.ports_bound sc.Rpos c)

omit [Field F] [Algebra K F] in
theorem seed_identifies (hc : P.LocalRanks) (c : P.Occupied) :
    (P.seed c).Identifies (d * b) (P.planAt sc K c) := by
  refine ⟨?_, ?_, fun i => (P.seed_width hc sc.Rpos c i).symm, ?_⟩
  · exact List.length_ofFn.symm
  · rw [P.ordered_seams hc sc.Rpos, List.length_ofFn]; rfl
  · intro f
    change (if P.grid.Agree c f then (1 : K) else 0) = _
    simp only [P.seed_agree hc sc.Rpos c f]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
open Finset
open scoped Classical

variable {V G I : Type} {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
    (P : Plan sw G I)

abbrev length (w s : ℕ) := Detour.steps w + Nat.clog 2 s

def walk (i : I) (k : ℕ) :=
  if k < Detour.steps w then (P.group i, sw.path (P.ok i) k)
  else P.climb (k - Detour.steps w) i

theorem low (i : I) {k : ℕ} (h : k ≤ Detour.steps w) :
    P.walk i k = (P.group i, sw.path (P.ok i) k) := by
  unfold walk
  rcases h.eq_or_lt with rfl|hk
  · simp [climb]
  · exact ite_eq_left hk

theorem high (i : I) (k : ℕ) : P.walk i (Detour.steps w + k) = P.climb k i := by
  simp [walk]

@[simp] theorem walk_first (i : I) : P.walk i 0 = P.terminal i := by
  rw [low _ _ (Nat.zero_le _), Detour.Switch.path_zero]; rfl

@[simp] theorem walk_last (i : I) : P.walk i (length w s) = P.frozen i := by
  unfold length
  rw [high, climb, Tree.climb_top]; rfl

theorem walk_step (i : I) (k : Fin (length w s)) :
    (P.walk i k.val, P.walk i (k.val + 1)) =
      P.supply ((finSumFinEquiv.symm k).map (fun t => (t, i)) (fun t => (t, i))) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  rcases t with t|t
  · change (P.walk i t.val, P.walk i (t.val + 1)) = P.cold (t, i)
    rw [low _ _ t.isLt.le, low _ _ t.isLt]; rfl
  · change (P.walk i (Detour.steps w + t.val), P.walk i (Detour.steps w + t.val + 1)) = P.hot (t, i)
    rw [Nat.add_assoc, high, high]; rfl

theorem walk_simple (i : I) {k l : ℕ} (hk : k ≤ length w s) (hl : l ≤ length w s)
    (he : P.walk i k = P.walk i l) : k = l := by
  have cold {j q : ℕ} (hj : j ≤ Detour.steps w) (hq : q ≤ Detour.steps w)
      (h : P.walk i j = P.walk i q) : j = q := by
    rw [low _ _ hj, low _ _ hq] at h
    have e := (Prod.mk.inj h).2
    apply sw.path_inj _ hj hq _ e
    have ho := congrArg Detour.owner e
    rw [sw.path_owner, sw.path_owner] at ho
    cases a : Detour.Switch.side w j <;> cases b : Detour.Switch.side w q <;> simp_all
  have tip {j q : ℕ} (hj : j < Detour.steps w) (hq : Detour.steps w ≤ q)
      (h : P.walk i j = P.walk i q) : False := by
    have ho := congrArg (fun t => Detour.owner t.2) h
    simp only [walk, ite_eq_left hj, ite_eq_right hq.not_gt, climb, sw.path_owner] at ho
    cases e : Detour.Switch.side w j
    · simp [e, Detour.owner] at ho
    · have hu : P.walk i q = P.walk i (Detour.steps w) := by
        rw [walk, ite_eq_right hq.not_gt, low _ _ le_rfl, sw.path_last]
        unfold climb
        have ht : (Sum.inr (P.src i, Tree.tip (P.pin i)) : End V r s) =
            .inr (P.src i, Tree.climb (P.pin i) (q - Detour.steps w)) := by
          simpa [e, Detour.owner] using ho
        rw [ht]
      exact hj.ne (cold hj.le le_rfl (h.trans hu))
  by_cases a : k < Detour.steps w <;> by_cases b : l < Detour.steps w
  · exact cold a.le b.le he
  · exact (tip a (by omega) he).elim
  · exact (tip b (by omega) he.symm).elim
  · simp only [walk, ite_eq_right a, ite_eq_right b, climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at he
    unfold length at hk hl
    have eq := congrArg Fin.val (Tree.climb_injective (P.pin i)
      (a₁ := ⟨k - Detour.steps w, by omega⟩) (a₂ := ⟨l - Detour.steps w, by omega⟩) he)
    change k - Detour.steps w = l - Detour.steps w at eq
    omega

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

private theorem length_pos : 0 < (Tether.Plan.length (Tether.width D r s) s) := by unfold Tether.Plan.length Detour.steps; omega

def travel (i : slots x ⊕ slots y) (j : ℕ) :=
  A.plan.walk i (if i.isRight then (Tether.Plan.length (Tether.width D r s) s) - j else j)

private theorem travel_start (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i 0 = A.owner (((B.attach G.diagram)).source (.inr i)) := by
  cases i with
  | inl i => exact A.plan.walk_first _
  | inr j =>
    change A.plan.walk (.inr j) (Tether.Plan.length (Tether.width D r s) s) = A.toFrozen (B.tensor (.inr j))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]

private theorem travel_last (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i (Tether.Plan.length (Tether.width D r s) s) = A.owner (((B.attach G.diagram)).target (.inr i)) := by
  cases i with
  | inl i =>
    change A.plan.walk (.inl i) (Tether.Plan.length (Tether.width D r s) s) = A.toFrozen (B.tensor (.inl i))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]
  | inr j =>
    change A.plan.walk (.inr j) ((Tether.Plan.length (Tether.width D r s) s) - (Tether.Plan.length (Tether.width D r s) s)) = A.plan.terminal (.inr j)
    rw [Nat.sub_self, Tether.Plan.walk_first]

def route : Chain (B.attach G.diagram) (Cell h × A.Space) where
  owner := A.owner
  turns := Sum.elim (fun _ => 0) (fun _ => (Tether.Plan.length (Tether.width D r s) s) - 1)
  node := Sum.elim (fun e i => if i = 0 then (A.oldCore e).1 else (A.oldCore e).2) A.travel
  start
    | .inl _ => rfl
    | .inr i => A.travel_start B i he
  finish
    | .inl _ => rfl
    | .inr i => by
      change A.travel i ((Tether.Plan.length (Tether.width D r s) s) - 1 + 1) = _
      rw [Nat.sub_add_cancel length_pos]
      exact A.travel_last B i he

private def index (i : slots x ⊕ slots y) : Fin ((Tether.Plan.length (Tether.width D r s) s) - 1 + 1) ≃ Fin (Tether.Plan.length (Tether.width D r s) s) :=
  (finCongr (Nat.sub_add_cancel length_pos)).trans (if i.isRight then Fin.revPerm else .refl _)

private def into : ((A.route B he)).Edge → A.Wires
  | ⟨.inl e, _⟩ => .inr e
  | ⟨.inr i, j⟩ =>
    .inl ((finSumFinEquiv.symm (index i j)).map (fun k => (k, i)) (fun k => (k, i)))

private def pick : A.Wires → ((A.route B he)).Edge
  | .inr e => ⟨.inl e, ⟨0, Nat.zero_lt_succ _⟩⟩
  | .inl (.inl (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inl j))⟩
  | .inl (.inr (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inr j))⟩

def arrows : ((A.route B he)).Edge ≃ A.Wires where
  toFun := A.into B he
  invFun := A.pick B he
  left_inv := by
    rintro ⟨e|i, j⟩
    · have hz : (j : Fin 1) = 0 := Fin.eq_zero j
      cases hz; rfl
    · obtain ⟨k, hk⟩ := ((index (D := D) (r := r) (s := s) i).symm).surjective j
      subst j
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      cases k <;> simp [pick, into]
  right_inv := by rintro ((⟨k, i⟩|⟨k, i⟩)|e) <;> simp [pick, into]

theorem links (e : ((A.route B he)).Edge) :
    (((A.route B he)).src (.inr e), ((A.route B he)).dst (.inr e)) = A.supply (A.arrows B he e) ∨
    (((A.route B he)).src (.inr e), ((A.route B he)).dst (.inr e)) = (A.supply (A.arrows B he e)).swap := by
  rcases e with ⟨e|i, k⟩
  · have hz : (k : Fin 1) = 0 := Fin.eq_zero k
    cases hz; exact .inl rfl
  · let j : Fin (Tether.Plan.length (Tether.width D r s) s) := index i k
    let g := A.plan.supply ((finSumFinEquiv.symm j).map (fun k => (k, i)) (fun k => (k, i)))
    have eq : g = (A.plan.walk i j.val, A.plan.walk i (j.val + 1)) := (A.plan.walk_step i j).symm
    change (A.travel i k.val, A.travel i (k.val + 1)) = g ∨
      (A.travel i k.val, A.travel i (k.val + 1)) = g.swap
    rw [eq]
    cases i with
    | inl i => exact .inl rfl
    | inr i =>
      right
      have hk : k.val < (Tether.Plan.length (Tether.width D r s) s) - 1 + 1 := k.isLt
      have hp : 0 < (Tether.Plan.length (Tether.width D r s) s) := length_pos
      have eqj : j.val = (Tether.Plan.length (Tether.width D r s) s) - (k.val + 1) := rfl
      change (A.plan.walk _ ((Tether.Plan.length (Tether.width D r s) s) - k.val), A.plan.walk _ ((Tether.Plan.length (Tether.width D r s) s) - (k.val + 1))) =
        (A.plan.walk _ (j.val + 1), A.plan.walk _ j.val)
      rw [eqj, show (Tether.Plan.length (Tether.width D r s) s) - (k.val + 1) + 1 = (Tether.Plan.length (Tether.width D r s) s) - k.val by omega]

theorem simple (hc : ∀ e, (A.oldCore e).1 ≠ (A.oldCore e).2)
    {e : ((B.attach G.diagram)).E} {i j : ℕ} (hi : i ≤ ((A.route B he)).turns e + 1) (hj : j ≤ ((A.route B he)).turns e + 1)
    (hij : ((A.route B he)).node e i = ((A.route B he)).node e j) : i = j := by
  cases e with
  | inl e =>
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact (hc e hij).elim | exact (hc e hij.symm).elim
  | inr t =>
    change i ≤ (Tether.Plan.length (Tether.width D r s) s) - 1 + 1 at hi
    change j ≤ (Tether.Plan.length (Tether.width D r s) s) - 1 + 1 at hj
    rw [Nat.sub_add_cancel length_pos] at hi hj
    change A.travel t i = A.travel t j at hij
    unfold travel at hij
    split_ifs at hij
    · have := A.plan.walk_simple t (Nat.sub_le _ _) (Nat.sub_le _ _) hij
      omega
    · exact A.plan.walk_simple t hi hj hij

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)
  (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)

theorem route_support (e : ((A.route B he)).graph.E) :
    (((A.route B he)).graph.target e).1 = (((A.route B he)).graph.source e).1 ∧
      (((A.route B he)).graph.target e).2 ∈ A.adj (((A.route B he)).graph.source e).2 := by
  let P (z : (Cell h × A.Space) × (Cell h × A.Space)) :=
    z.2.1 = z.1.1 ∧ z.2.2 ∈ A.adj z.1.2
  change P (((A.route B he)).src (.inr e), ((A.route B he)).dst (.inr e))
  have l := A.support (A.arrows B he e)
  rcases A.links B he e with hh|hh <;> rw [hh]
  · exact ⟨l.1.symm, l.2⟩
  · exact ⟨l.1, Tether.adj_symm _ _ G.cs _ _ l.2⟩

theorem route_loopless (hl : ∀ e, G.src e ≠ G.dst e) (e : ((A.route B he)).graph.E) :
    ((A.route B he)).graph.source e ≠ ((A.route B he)).graph.target e := by
  have hc (e : G.diagram.E) : (A.oldCore e).1 ≠ (A.oldCore e).2 := by
    intro hp
    have h := A.core_injective hp
    rw [G.units.left, G.units.right] at h
    exact hl _ (congrArg Prod.fst h)
  intro hh
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (A.simple B he hc e.2.isLt.le e.2.isLt hh)

theorem route_arity (v : Cell h × A.Space) :
    ((A.route B he)).graph.arity v = exterior (B.attach G.diagram) A.owner v + Packing.degree A.supply v := by
  let pair := fun e : ((A.route B he)).Edge => (((A.route B he)).src (.inr e), ((A.route B he)).dst (.inr e))
  have eq : Packing.degree pair v = Packing.degree A.supply v := by
    simp only [degree_sum]
    apply Fintype.sum_equiv (A.arrows B he)
    intro e
    unfold pair
    rcases A.links B he e with he|he <;> rw [he]
    exact Nat.add_comm _ _
  have push_id {X : Type} [Fintype X] (l : X → ℝ) (x : X) : push id l x = l x := by simp [push]
  have hh := site_arity ((A.route B he)).graph id v
  rw [push_id] at hh
  change (((A.route B he)).graph.arity v : ℝ) = (exterior (B.attach G.diagram) A.owner v : ℝ) + Packing.degree pair v at hh
  rw [eq] at hh
  exact_mod_cast hh

abbrev board : Rounds.Board F a b h where
  V := A.Space
  diagram := ((A.route B he)).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := A.adj
  sym := Tether.adj_symm A.sw G.C G.cs
  edge := A.route_support B he
  charge := A.charge
  cover v := by
    rw [A.route_arity B he, Nat.cast_add]
    exact add_le_add_left (A.exterior_covers B cap v) _

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

def root (v : Cell h × A.Space) : Cell h × A.Space :=
  (v.1, (Detour.owner v.2).elim Tether.core (fun p => Tether.member p.1))

omit [Fintype T] in
theorem root_owner (v : G.diagram.V ⊕ T) : A.root (A.owner v) = A.owner v := by cases v <;> rfl

omit [Fintype T] in
theorem owner_inj (hp : Function.Injective G.units.place) : Function.Injective A.owner := by
  rintro (v|t) (w|z) e
  · exact congrArg Sum.inl (hp (A.core_injective e))
  · cases (congrArg Prod.snd e)
  · cases (congrArg Prod.snd e)
  · exact congrArg Sum.inr (A.frozen_injective e)

omit [Fintype T] in
theorem root_walk (i : slots x ⊕ slots y) (k : ℕ) :
    A.root (A.plan.walk i k) = A.plan.terminal i ∨ A.root (A.plan.walk i k) = A.plan.frozen i := by
  unfold Tether.Plan.walk
  split
  · unfold root
    simp only [Detour.Switch.path_owner]
    split <;> first | exact .inl rfl | exact .inr rfl
  · exact .inr rfl

omit [Fintype T] in
theorem travel_eq {i j : slots x ⊕ slots y} (hi : i.isRight = j.isRight)
    (hc : portEnd G.diagram i = portEnd G.diagram j) (ht : L.tensor i = L.tensor j) :
    A.travel i = A.travel j := by
  have hf : G.far i = G.far j := congrArg G.units.place hc
  have hp := (A.outlet i j ht).mpr hf
  funext k
  simp only [travel, hi, Tether.Plan.walk, Tether.Plan.climb, plan, ht, hf, hp]

theorem agree (e e' : ((B.attach G.diagram)).E) (hv : ((B.attach G.diagram)).source e = ((B.attach G.diagram)).source e')
    (hw : ((B.attach G.diagram)).target e = ((B.attach G.diagram)).target e') :
    ((A.route B he)).turns e = ((A.route B he)).turns e' ∧ ((A.route B he)).node e = ((A.route B he)).node e' := by
  rcases e with e|i|j <;> rcases e' with e'|i'|j' <;>
    try (first | exact (Sum.inl_ne_inr hv).elim | exact (Sum.inr_ne_inl hv).elim |
      exact (Sum.inl_ne_inr hw).elim | exact (Sum.inr_ne_inl hw).elim)
  · have es : G.diagram.source e = G.diagram.source e' := Sum.inl.inj hv
    have et : G.diagram.target e = G.diagram.target e' := Sum.inl.inj hw
    exact ⟨rfl, by simp [route, oldCore, es, et]⟩
  · refine ⟨rfl, A.travel_eq (i := .inl i) (j := .inl i') rfl (Sum.inl.inj hv) ?_⟩
    rw [he]; exact Sum.inr.inj hw
  · refine ⟨rfl, A.travel_eq (i := .inr j) (j := .inr j') rfl (Sum.inl.inj hw) ?_⟩
    rw [he]; exact Sum.inr.inj hv

def frame (hp : Function.Injective G.units.place) (hl : ∀ e, G.src e ≠ G.dst e) : ((A.route B he)).Frame where
  root := A.root
  one := A.owner_inj hp
  fix := A.root_owner
  agrees := A.agree B he
  simple := by
    intro e i j hi hj hij
    refine A.simple B he ?_ hi hj hij
    intro e he
    have hh := A.core_injective he
    rw [G.units.left, G.units.right] at hh
    exact hl _ (congrArg Prod.fst hh)
  atJoint := by
    rintro ⟨e|q, j⟩
    · exact Fin.elim0 j
    · let k := if q.isRight then Tether.Plan.length (Tether.width D r s) s - (j.val + 1) else j.val + 1
      have ht := A.root_walk q k
      rw [A.frozen_eq, he] at ht
      cases q
      · exact ht
      · exact ht.symm

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Packing Coloring Finset
open History.Reset
open scoped Classical

def Template.Encodes.fullChart {F T : Type} [Field F] [Fintype T] {x y : Wire}
    {L : Fringe x y T} {u : ℕ} {D : Template F} {G : HostNet F L D.scheme.h u}
    {r : D.format.obj} (p : D.Encodes r G) (full : D.full = true) : Chart G.N D.scheme.d :=
  chart p.post.nav fun v w he => by
    have hm : w ∈ D.adj G v := by simpa [Template.adj, full] using he
    obtain ⟨i, hi, _⟩ := (p.edge v w).mp hm
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

namespace Restore
variable {V V' : Type} {r s w d m D : ℕ}

def ends : Tether.End V r s ≃ V × Tether.End Unit r s where
  toFun
    | .inl v => (v, .inl ())
    | .inr ((v, i), p) => (v, .inr (((), i), p))
  invFun
    | (v, .inl _) => .inl v
    | (v, .inr ((_, i), p)) => .inr ((v, i), p)
  left_inv := by rintro (v|⟨⟨v, i⟩, p⟩) <;> rfl
  right_inv := by rintro ⟨v, _|⟨⟨_, i⟩, p⟩⟩ <;> rfl

def cells : Tether.Host V r s w ≃ V × Tether.Host Unit r s w where
  toFun
    | .inl x => ((ends x).1, .inl (ends x).2)
    | .inr (x, i) => ((ends x).1, .inr ((ends x).2, i))
  invFun
    | (v, .inl x) => .inl (ends.symm (v, x))
    | (v, .inr (x, i)) => .inr (ends.symm (v, x), i)
  left_inv := by rintro (x|⟨x, i⟩) <;> simp
  right_inv := by rintro ⟨v, x|⟨x, i⟩⟩ <;> simp

def bits (r s w : ℕ) := Nat.clog 2 (Fintype.card (Tether.Host Unit r s w))

def suffix (r s w : ℕ) : Tether.Host Unit r s w ↪ B (bits r s w) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _))

def host (e : V ↪ B m) (r s w : ℕ) : Tether.Host V r s w ↪ B (m + bits r s w) :=
  cells.toEmbedding.trans ((e.prodMap (suffix r s w)).trans (Match.rowIndex _ _).symm.toEmbedding)

theorem host_parts (e : V ↪ B m) (x : Tether.Host V r s w) :
    Match.rowIndex _ _ (host e r s w x) = (e (cells x).1, suffix r s w (cells x).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem near_iff (N : V → Finset V) (x y : Tether.End V r s) :
    y ∈ Tether.near N r s x ↔ (ends y).1 ∈ N (ends x).1 ∧ (ends y).2.isLeft ≠ (ends x).2.isLeft := by
  rcases x with v | ⟨⟨v, i⟩, k⟩ <;> rcases y with u | ⟨⟨u, j⟩, l⟩ <;> simp [Tether.near, ends]

variable {N : V → Finset V} (H : Chart N d)

def pinKey (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Option (B d) × Tether.End Unit r s where
  toFun y := (H.label (ends x).1 (ends y.val).1, (ends y.val).2)
  inj' p q eq := by
    obtain ⟨hl, hp⟩ := Prod.mk.inj eq
    exact Subtype.ext (ends.injective (Prod.ext (H.inj _ (mem_insert_of_mem ((near_iff ..).mp p.property).1)
      (mem_insert_of_mem ((near_iff ..).mp q.property).1) hl) hp))

def pins (hd : ∀ v, (N v).card ≤ D) (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Fin (Tether.width D r s) :=
  rank (pinKey H x) (by simpa using Tether.near_card N D hd x)

variable {N' : V' → Finset V'} (K : Chart N' d)
  {x : Tether.End V r s} {x' : Tether.End V' r s}

private theorem pin_maps (hs : H.Maps K (ends x).1 (ends x').1) (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) :
    ∃ y' : ↥(Tether.near N' r s x'), pinKey H x y = pinKey K x' y' := by
  obtain ⟨hy, hc⟩ := (near_iff ..).mp y.property
  obtain ⟨v, hv, hk⟩ := hs _ hy
  let z := ends.symm (v, (ends y.val).2)
  have hz : ends z = (v, (ends y.val).2) := ends.apply_symm_apply _
  refine ⟨⟨z, (near_iff ..).mpr ?_⟩, ?_⟩
  · rw [hz, ←he]; exact ⟨hv, hc⟩
  · change (_, _) = (K.label _ (ends z).1, (ends z).2)
    rw [hz, hk]

theorem pins_eq (hd : ∀ v, (N v).card ≤ D) (hd' : ∀ v, (N' v).card ≤ D)
    (hs : H.Maps K (ends x).1 (ends x').1) (hs' : K.Maps H (ends x').1 (ends x).1)
    (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) (y' : ↥(Tether.near N' r s x'))
    (hk : pinKey H x y = pinKey K x' y') : pins H hd x y = pins K hd' x' y' :=
  rank_eq (pin_maps H K hs he) (pin_maps K H hs' he.symm) hk

end Restore
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring History.Reset Finset
open scoped Classical

variable {V V' : Type} {r s d D : ℕ} {N : V → Finset V}

def sw (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D) :
    Detour.Switch (Tether.End V r s) (Tether.width D r s) :=
  ⟨Tether.near N r s, Tether.near_symm N hn, pins H hd⟩

theorem sw_eq {F T : Type} {a b : Wire} {h u : ℕ} {L : Fringe a b T}
    {G : HostNet F L h u} (H : Chart G.N d) (A : G.Restore D r s) (hpin : A.pins = pins H A.degree) :
    A.sw = sw H G.ns A.degree := by
  unfold HostNet.Restore.sw sw
  rw [hpin]

variable [Fintype V] (C : V → Finset V) (q : Detour.Switch (Tether.End V r s) (Tether.width D r s))

private def branch : Tether.End V r s → Tether.End V r s → Prop
  | .inl v, .inl w => w ∈ C v
  | .inr (i, p), .inr (j, t) => i = j ∧ t ∈ Tree.adj p
  | _, _ => False

private def linked : Tether.Host V r s (Tether.width D r s) → Tether.Host V r s (Tether.width D r s) → Prop
  | .inl x, .inl y => branch C x y
  | .inl x, .inr (y, t) => x = y ∧ t = Tree.root (Tether.width D r s)
  | .inr (x, p), .inl y => x = y ∧ p = Tree.root (Tether.width D r s)
  | .inr (x, p), .inr (y, t) => (x = y ∧ t ∈ Tree.adj p) ∨ ∃ h : y ∈ q.near x,
      Tree.tip (q.pin x ⟨y, h⟩) = p ∧ Tree.tip (q.pin y ⟨x, q.sym _ _ h⟩) = t

private theorem linked_iff (x y : Tether.Host V r s (Tether.width D r s)) :
    y ∈ Tether.adj q C x ↔ linked C q x y := by
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with x|⟨x, i⟩ <;> rcases y with y|⟨y, j⟩ <;>
      simp [Tether.adj, linked, branch]
    · change Sum.inl y ∈ (C x).image Sum.inl ↔ _
      simp
    · change Sum.inr (y, j) ∉ (C x).image Sum.inl
      simp
    · change Sum.inl y ∉ (Tree.adj i).image (fun k => Sum.inr (x, k))
      simp
    · change Sum.inr (y, j) ∈ (Tree.adj i).image (fun k => Sum.inr (x, k)) ↔ _
      simp [and_comm]
  · simp [Tether.adj, linked, eq_comm]
  · by_cases hp : p = Tree.root (Tether.width D r s) <;> simp [Tether.adj, Detour.Switch.adj, hp, linked, eq_comm]
  · by_cases hp : p = Tree.root (Tether.width D r s) <;> simp [Tether.adj, Detour.Switch.adj, hp, linked]
    all_goals
      refine or_congr (by tauto) ?_
      let : DecidableEq (Tether.End V r s) := Classical.typeDecidableEq _
      exact mem_filter_univ _

variable {C} (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D)

theorem project (hc : ∀ v, C v ⊆ N v) {x y : Tether.Host V r s (Tether.width D r s)}
    (h : y ∈ Tether.adj (sw H hn hd) C x) :
    (cells y).1 ∈ insert (cells x).1 (N (cells x).1) := by
  rw [linked_iff] at h
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with v|⟨⟨v, i⟩, p⟩ <;> rcases y with u|⟨⟨u, j⟩, t⟩
    · exact mem_insert_of_mem (hc v h)
    · exact h.elim
    · exact h.elim
    · exact mem_insert.mpr (.inl (congrArg (fun z : V × Fin r => z.1) h.1.symm))
  · rw [h.1]; exact mem_insert_self _ _
  · rw [h.1]; exact mem_insert_self _ _
  · rcases h with ⟨rfl, _⟩|⟨hy, _⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((near_iff N x y).mp hy).1

variable [Fintype V'] {N' C' : V' → Finset V'} (K : Chart N' d)
  (hn' : ∀ v u, u ∈ N' v → v ∈ N' u) (hd' : ∀ v, (N' v).card ≤ D)

structure LocalPair (v u : V) (v' u' : V') : Prop where
  same : v = u ↔ v' = u'
  full : u ∈ N v ↔ u' ∈ N' v'
  label : H.label v u = K.label v' u'
  forth : H.Maps K v v'
  back : K.Maps H v' v

omit [Fintype V] [Fintype V'] in
theorem LocalPair.pin {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (x y : Tether.End Unit r s)
    (e : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)))
    (e' : ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x))) :
    pins H hd _ ⟨_, e⟩ = pins K hd' _ ⟨_, e'⟩ := by
  apply pins_eq
  · simpa using h.forth
  · simpa using h.back
  · simp
  · change (H.label _ _, _) = (K.label _ _, _)
    simp [h.label]

theorem links_eq {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (h' : LocalPair H K u v u' v') (hc : u ∈ C v ↔ u' ∈ C' v')
    (x y : Tether.Host Unit r s (Tether.width D r s)) :
    cells.symm (u, y) ∈ Tether.adj (sw H hn hd) C (cells.symm (v, x)) ↔
      cells.symm (u', y) ∈ Tether.adj (sw K hn' hd') C' (cells.symm (v', x)) := by
  have heq (i j : Tether.End Unit r s) :
      ends.symm (v, i) = ends.symm (u, j) ↔ ends.symm (v', i) = ends.symm (u', j) := by
    simp [h.same]
  rw [linked_iff, linked_iff]
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with _|⟨⟨_, i⟩, p⟩ <;> rcases y with _|⟨⟨_, j⟩, t⟩ <;>
      simp [cells, ends, linked, branch, h.same, hc]
  · exact and_congr (heq x y) Iff.rfl
  · exact and_congr (heq x y) Iff.rfl
  · refine or_congr (and_congr (heq x y) Iff.rfl) ?_
    have hm : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)) ↔
        ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x)) := by simp [near_iff, h.full]
    constructor
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mp e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y e _)).symm.trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).symm.trans r
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mpr e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y _ e)).trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).trans r

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing History.Reset

variable {V I U : Type} {r s w : ℕ} {q : Detour.Switch (Tether.End V r s) w}
  (P : Tether.Plan q U I)

private def front (i : I) := q.pin (.inl (P.dst i)) ⟨_, P.ok i⟩
private def back (i : I) := q.pin (.inr (P.src i, Tree.tip (P.pin i))) ⟨_, q.sym _ _ (P.ok i)⟩

private def arm (x : Tether.End V r s) (p : Fin w) (k : ℕ) : Tether.Host V r s w :=
  if k ≤ Nat.clog 2 w then .inr (x, Tree.climb p k) else .inl x

private theorem arm_cells (x : Tether.End V r s) (p : Fin w) (k : ℕ) :
    cells (arm x p k) = ((ends x).1, arm (ends x).2 p k) := by
  unfold arm
  split_ifs <;> rfl

private def position (j : Fin r) (x : Fin s) (p p' : Fin w) (k : ℕ) :
    Tether.Host Unit r s w :=
  if k ≤ Nat.clog 2 w + 1 then arm (.inl ()) p (Nat.clog 2 w + 1 - k)
  else if k < Detour.steps w then arm (.inr (((), j), Tree.tip x)) p' (k - (Nat.clog 2 w + 2))
  else .inl (.inr (((), j), Tree.climb x (k - Detour.steps w)))

private theorem split_walk (i : I) (k : ℕ) :
    cells (P.walk i k).2 =
      ((if k ≤ Nat.clog 2 w + 1 then P.dst i else (P.src i).1),
        position (P.src i).2 (P.pin i) (front P i) (back P i) k) := by
  have hc : q.path (P.ok i) k =
      if k ≤ Nat.clog 2 w + 1 then arm (.inl (P.dst i)) (front P i) (Nat.clog 2 w + 1 - k)
      else arm (.inr (P.src i, Tree.tip (P.pin i))) (back P i) (k - (Nat.clog 2 w + 2)) := rfl
  unfold Tether.Plan.walk position
  by_cases h : k < Detour.steps w
  · simp only [ite_eq_left h, hc]
    split_ifs <;> rw [arm_cells] <;> rfl
  · have hn : ¬k ≤ Nat.clog 2 w + 1 := by unfold Detour.steps at h; omega
    simp only [ite_eq_right h, ite_eq_right hn]
    rfl

variable {F T F' T' : Type} {a b a' b' : Wire} {h u h' u' D d : ℕ}
  {L : Fringe a b T} {L' : Fringe a' b' T'}
  {G : HostNet F L h u} {G' : HostNet F' L' h' u'}
  (A : G.Restore D r s) (A' : G'.Restore D r s)

theorem travel_base (i : slots a ⊕ slots b) (k : ℕ) :
    (cells (A.travel i k).2).1 =
      if (if i.isRight then Tether.Plan.length (Tether.width D r s) s - k else k) ≤ Nat.clog 2 (Tether.width D r s) + 1
      then A.plan.dst i else (A.plan.src i).1 := by
  unfold HostNet.Restore.travel
  rw [split_walk]

theorem travel_suffix (H : Chart G.N d) (H' : Chart G'.N d)
    (pin : A.pins = pins H A.degree) (pin' : A'.pins = pins H' A'.degree)
    (i : slots a ⊕ slots b) (j : slots a' ⊕ slots b')
    (forward : LocalPair H H' (A.plan.dst i) (A.plan.src i).1 (A'.plan.dst j) (A'.plan.src j).1)
    (reverse : LocalPair H H' (A.plan.src i).1 (A.plan.dst i) (A'.plan.src j).1 (A'.plan.dst j))
    (hs : (A.plan.src i).2 = (A'.plan.src j).2) (hp : A.pin i = A'.pin j)
    (hi : i.isRight = j.isRight) (k : ℕ) :
    (cells (A.travel i k).2).2 = (cells (A'.travel j k).2).2 := by
  let x : Tether.End Unit r s := .inl ()
  let y : Tether.End Unit r s := .inr (((), (A.plan.src i).2), Tree.tip (A.pin i))
  have yh : ends.symm ((A'.plan.src j).1, y) = .inr (A'.plan.src j, Tree.tip (A'.pin j)) := by
    unfold y
    rw [hs, hp]
    rfl
  have e : ends.symm ((A.plan.src i).1, y) ∈ Tether.near G.N r s (ends.symm (A.plan.dst i, x)) := A.plan.ok i
  have e' : ends.symm ((A'.plan.src j).1, y) ∈ Tether.near G'.N r s (ends.symm (A'.plan.dst j, x)) := by
    rw [yh]; exact A'.plan.ok j
  have hf := forward.pin H A.degree H' A'.degree x y e e'
  have hb := reverse.pin H A.degree H' A'.degree y x (Tether.near_symm _ G.ns _ _ e)
    (Tether.near_symm _ G'.ns _ _ e')
  simp only [← pin, ← pin', yh] at hf hb
  change front A.plan i = front A'.plan j at hf
  have hb : back A.plan i = back A'.plan j := by
    let z : Tether.End G'.V r s := .inl (A'.plan.dst j)
    have aux (a b : Tether.End G'.V r s) (h : a = b)
        (e : z ∈ Tether.near G'.N r s a) (e' : z ∈ Tether.near G'.N r s b) :
        A'.pins a ⟨z, e⟩ = A'.pins b ⟨z, e'⟩ := by subst b; rfl
    exact hb.trans (aux _ _ yh _ _)
  have out : A.plan.pin i = A'.plan.pin j := hp
  simp only [HostNet.Restore.travel, split_walk, hi, hs, hf, hb, out]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing History.Reset
open scoped Classical

abbrev radius (d : ℕ) := (d + 1) * 2
abbrev Equalities (d : ℕ) := Format.vec (radius d) (.vec (radius d) .bit)
abbrev Preview (d : ℕ) := Format.pair (Equalities d) (.vec (radius d) (Group.Flags d))

variable {F : Type} {D : Template F}

def preview (D : Template F) (r : D.format.obj) (v : B D.scheme.m) : (Preview D.scheme.d).obj :=
  let walk := Neighborhood.walks 2 (D.nav r) v
  (fun i j => decide (walk i = walk j), fun i => D.flags r (walk i))

def step {V : Type} {n : ℕ} (f : V → B n → V) (v : V) (j : Option (B n)) := j.elim v (f v)

def address {n : ℕ} (i j : Option (B n)) : B (radius n) :=
  (Neighborhood.path_surjective n 2 (i, j, ())).choose

variable [Field F] {T T' : Type} [Fintype T] [Fintype T'] {x y x' y' : Wire} {u u' : ℕ}
  {L : Fringe x y T} {L' : Fringe x' y' T'} {r r' : D.format.obj}
  {G : HostNet F L D.scheme.h u} {G' : HostNet F L' D.scheme.h u'}
  (p : D.Encodes r G) (p' : D.Encodes r' G') (v : G.V) (v' : G'.V)

def hop := step p.post.nav v

theorem follows (i j : Option (B (D.scheme.d))) :
    Neighborhood.walks 2 (D.nav r) (p.post.host v) (address i j) =
      p.post.host (hop p (hop p v i) j) := by
  have ht : Neighborhood.path (D.scheme.d) 2 (address i j) = (i, j, ()) :=
    (Neighborhood.path_surjective (D.scheme.d) 2 (i, j, ())).choose_spec
  unfold Neighborhood.walks
  rw [ht]
  cases i <;> cases j <;> simp [Neighborhood.run, hop, step, p.host_nav]

structure Agree : Prop where
  names : ∀ i j k l, hop p (hop p v i) j = hop p (hop p v k) l ↔
    hop p' (hop p' v' i) j = hop p' (hop p' v' k) l
  flags : ∀ i, D.flags r (p.post.host (hop p v i)) = D.flags r' (p'.post.host (hop p' v' i))

theorem agree (h : preview D r (p.post.host v) = preview D r' (p'.post.host v')) :
    Agree p p' v v' := by
  constructor
  · intro i j k l
    have he := congrArg (fun t => t.1 (address i j) (address k l)) h
    simpa only [preview, follows, decide_eq_decide, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff] using he
  · intro i
    have he := congrArg (fun t => t.2 (address i none)) h
    simp only [preview, follows] at he
    exact he

variable {p p' v v'} (h : Agree p p' v v')

include h in
theorem Agree.symm : Agree p' p v' v := ⟨fun i j k l => (h.names i j k l).symm, fun i => (h.flags i).symm⟩

variable (full : D.full = true)

include full in
private theorem links (p : D.Encodes r G) (v w : G.V) :
    w ∈ G.N v ↔ ∃ j, p.post.nav v j = w ∧ (D.flags r (p.post.host v) j).1 = true := by
  have hh := p.edge v w
  simp only [Template.adj, full, ite_true, ← p.host_nav, p.post.host.injective.eq_iff] at hh
  exact hh

include h in
theorem Agree.code (i j l : Option (B (D.scheme.d))) :
    (p.fullChart full).label (hop p v i) (hop p (hop p v j) l) =
      (p'.fullChart full).label (hop p' v' i) (hop p' (hop p' v' j) l) :=
  label_eq (h.names i none j l) (fun z => h.names i (some z) j l)

include h full in
theorem Agree.edge (i j l : Option (B (D.scheme.d))) :
    hop p (hop p v j) l ∈ G.N (hop p v i) ↔ hop p' (hop p' v' j) l ∈ G'.N (hop p' v' i) := by
  rw [links full p, links full p', h.flags i]
  exact exists_congr fun k => and_congr_left' (h.names i (some k) j l)

include h in
theorem Agree.maps (i : Option (B (D.scheme.d))) :
    (p.fullChart full).Maps (p'.fullChart full) (hop p v i) (hop p' v' i) := by
  intro t ht
  obtain ⟨j, rfl, _⟩ := (links full p _ _).mp ht
  exact ⟨_, (h.edge full i i (some j)).mp ht, h.code full i i (some j)⟩

include h in
theorem Agree.pair (i j : Option (B (D.scheme.d))) :
    LocalPair (p.fullChart full) (p'.fullChart full) (hop p v i) (hop p v j) (hop p' v' i) (hop p' v' j) :=
  ⟨h.names i none j none, h.edge full i j none, h.code full i j none, h.maps full i, h.symm.maps full i⟩

include h in
theorem Agree.core (i j : Option (B (D.scheme.d))) :
    hop p v j ∈ G.C (hop p v i) ↔ hop p' v' j ∈ G'.C (hop p' v' i) := by
  rw [p.core, p'.core, h.flags i]
  apply exists_congr
  intro k
  rw [← p.host_nav, ← p'.host_nav, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff]
  exact and_congr_left' (h.names i (some k) j none)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
end
