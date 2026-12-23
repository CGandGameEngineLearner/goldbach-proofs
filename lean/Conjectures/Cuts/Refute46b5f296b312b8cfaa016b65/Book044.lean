import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book038
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book039
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book042
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
open Finset Surface

abbrev Key (V : Type) (ns : List ℕ) := V ⊕ Fin ns.length

namespace Key
variable {V : Type}

def name (ns : List ℕ) : Key V ns ↪ V ⊕ ℕ :=
  (Function.Embedding.refl _).sumMap ⟨Fin.val, Fin.val_injective⟩

theorem available (ns : List ℕ) (i : Key V ns) : Surface.available ns.length (name ns i) := by
  cases i with
  | inl _ => exact trivial
  | inr i => exact i.isLt

theorem exists_name (ns : List ℕ) (i : V ⊕ ℕ) (hi : Surface.available ns.length i) :
    ∃ j, name ns j = i := by
  cases i with
  | inl i => exact ⟨.inl i, rfl⟩
  | inr i => exact ⟨.inr ⟨i, hi⟩, rfl⟩

def filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) : Finset (Key V ns) :=
  univ.filter fun i => name ns i ∈ s

@[simp] theorem mem_filter [Fintype V] {ns : List ℕ} {s : Finset (V ⊕ ℕ)} {i : Key V ns} :
    i ∈ filter ns s ↔ name ns i ∈ s := by simp [filter]

theorem card_filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) :
    (filter ns s).card ≤ s.card := by
  rw [← card_map (name ns)]
  apply card_le_card
  rintro _ he
  obtain ⟨i, hi, rfl⟩ := mem_map.mp he
  exact mem_filter.mp hi

def order : (ns : List ℕ) → Fin ns.length → ℕ
  | [] => Fin.elim0
  | n :: ns => Fin.snoc (order ns) n

theorem order_mem (ns : List ℕ) (i : Fin ns.length) : order ns i ∈ ns := by
  induction ns with
  | nil => exact i.elim0
  | cons n ns ih =>
    induction i using Fin.lastCases with
    | last => simp [order]
    | cast i => simp [order, ih i]

def alphabet (Y : Alphabet V) (t : ℕ) (ns : List ℕ) : Alphabet (Key V ns) where
  state := Sum.elim Y.state fun j => Level t (order ns j)
  fs := Sum.rec Y.fs (fun j => inferInstanceAs (Fintype (Level t (order ns j))))
  width := Sum.elim Y.width fun j => Chunk.width t (order ns j)
  code := Sum.rec Y.code (fun j => binaryCode (Level t (order ns j)) _ (Chunk.card_le t (order ns j)))

@[simp] theorem width_inl (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (v : V) :
    (alphabet Y t ns).width (.inl v) = Y.width v := rfl

@[simp] theorem width_inr (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (j : Fin ns.length) :
    (alphabet Y t ns).width (.inr j) = Chunk.width t (order ns j) := rfl

theorem width_le (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (J : ℝ)
    (original : ∀ v, (Y.width v : ℝ) ≤ J)
    (residue : ∀ b ∈ ns, (Chunk.width t b : ℝ) ≤ J) (i : Key V ns) :
    ((alphabet Y t ns).width i : ℝ) ≤ J := by
  cases i with
  | inl v => exact original v
  | inr j => exact residue _ (order_mem ns j)

end Key
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
open Surface
open scoped Classical

variable {V X F : Type} {t : ℕ}

abbrev Values (t : ℕ) (ns : List ℕ) := ∀ i : Fin ns.length, Level t (order ns i)

def cut (n : ℕ) (ns : List ℕ) : Values t (n::ns) ≃ Values t ns × Level t n :=
  (Fin.snocEquiv (fun i => Level t (order (n::ns) i))).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.piCongrRight fun i => Equiv.cast (by simp [order])).prodCongr
      (Equiv.cast (by simp [order]))))

def nest (x : X) : (ns : List ℕ) → Values t ns → Stack X t ns
  | [], _ => x
  | n::ns, z => (nest x ns (cut n ns z).1, (cut n ns z).2)

private theorem trace_nest [Field F] (x : X) (ns : List ℕ) (f : Stack X t ns → F) :
    traceStack t x ns f = ∑ z, f (nest x ns z) := by
  induction ns with
  | nil => simp [traceStack, nest, Values]
  | cons n ns ih =>
    rw [traceStack, ih, ← (cut (t := t) n ns).symm.sum_comp, Fintype.sum_prod_type]
    simp only [nest, Equiv.apply_symm_apply]

private theorem observe_nest (keys : V → X → X → Prop) (x y : X) (ns : List ℕ)
    (u : V ⊕ ℕ) (z z' : Values t ns)
    (orig : ∀ i, u = .inl i → keys i x y)
    (fresh : ∀ i : Fin ns.length, u = .inr i.val → z i = z' i) :
    Stage.Observe keys ns u (nest x ns z) (nest y ns z') := by
  induction ns with
  | nil => cases u with
    | inl i => exact orig i rfl
    | inr _ => exact trivial
  | cons n ns ih =>
    refine ⟨ih _ _ ?_, ?_⟩
    · intro i hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) i.castSucc) ≃ _)
        (fresh i.castSucc hi)
    · intro hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) (Fin.last ns.length)) ≃ _)
        (fresh (Fin.last ns.length) hi)

private theorem base_nest (x : X) (ns : List ℕ) (z : Values t ns) :
    Stage.base ns (nest x ns z) = x := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih _

variable (Y : Alphabet V) (t : ℕ) (ns : List ℕ)

def old (z : (alphabet Y t ns).State) : Y.State := fun i => z (.inl i)

def stack (init : Y.State → X) (z : (alphabet Y t ns).State) : Stack X t ns :=
  nest (init (old Y t ns z)) ns (fun i => z (.inr i))

@[simp] theorem base_stack (init : Y.State → X) (z : (alphabet Y t ns).State) :
    Stage.base ns (stack Y t ns init z) = init (old Y t ns z) := base_nest _ _ _

theorem observe_stack (keys : V → X → X → Prop) (init init' : Y.State → X)
    (old_keys : ∀ v x y, x v = y v → keys v (init x) (init' y))
    (z z' : (alphabet Y t ns).State) (k : Key V ns) (hz : z k = z' k) :
    Stage.Observe keys ns (name ns k) (stack Y t ns init z) (stack Y t ns init' z') := by
  refine observe_nest _ _ _ _ _ _ _ ?_ ?_
  · intro i hi
    have he : k = .inl i := (name ns).injective hi
    subst k
    exact old_keys i _ _ hz
  · intro i hi
    have he : k = .inr i := (name ns).injective hi
    subst k
    exact hz

theorem sum_stack [Field F] [Fintype V] (init : Y.State → X) (f : Stack X t ns → F) :
    (∑ z, f (stack Y t ns init z)) = ∑ x : Y.State, traceStack t (init x) ns f := by
  let e : (alphabet Y t ns).State ≃ Y.State × Values t ns :=
    Equiv.sumPiEquivProdPi (alphabet Y t ns).state
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_nest]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
open Surface Finset
open scoped Classical

variable {V E T F X : Type} {r t M : ℕ}

structure Source (Y : Alphabet V) (a b : Wire) (S : Stage F r t T V E X) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (S.scene.cell v).ports → src j.1 = v ∨ dst j.1 = v
  tracks : Tracks src dst S.footprint S.hidden.length
  left : slots a → Place S.scene.cell
  right : slots b → Place S.scene.cell
  init : Val a → Val b → Y.State → X
  keys : V → X → X → Prop
  ext : T → X → X → Prop
  controls : S.Controls keys ext
  original : ∀ i x y z x' y' z', z i = z' i → keys i (init x y z) (init x' y' z')
  exterior : ∀ i j, (item S.scene.cell i).label.name = some j → ∀ x y z x' y' z',
    (∀ k, left k = i → bits a x k = bits a x' k) →
    (∀ k, right k = i → bits b y k = bits b y' k) → ext j (init x y z) (init x' y' z')

variable {Y : Alphabet V} {a b : Wire} [Fintype V]
  (S : Stage F (M * r) (M * t) T V E X) (A : Source Y a b S)

def share : Sharing S.scene.cell a b (alphabet Y (M * t) S.hidden) where
  src := A.src
  dst := A.dst
  meets := A.meets
  seen v := filter S.hidden (S.footprint v)
  reads i := filter S.hidden (item S.scene.cell i).label.reads
  within i _ h := mem_filter.mpr
    ((A.controls i.1 _ (List.get_mem _ i.2)).within (mem_filter.mp h))
  present k := by
    obtain ⟨v, hv⟩ := (A.tracks.present _).mpr (available S.hidden k)
    exact ⟨v, mem_filter.mpr hv⟩
  connected k v w hv hw := by
    simp only [mem_filter]
    exact A.tracks.connected _ _ _ (mem_filter.mp hv) (mem_filter.mp hw)
  left := A.left
  right := A.right
  param x y := stack Y (M * t) S.hidden (A.init x y)
  locality i x y z x' y' z' hx hy hz := by
    have ctrl := A.controls i.1 _ (List.get_mem _ i.2)
    apply ctrl.respects
    · intro j hj
      have hav := (A.tracks.present j).mp ⟨_, ctrl.within hj⟩
      obtain ⟨k, rfl⟩ := exists_name S.hidden j hav
      exact observe_stack Y (M * t) S.hidden A.keys _ _
        (fun v a b => A.original v x y a x' y' b) z z' k (hz k (mem_filter.mpr hj))
    · intro j hj
      rw [base_stack, base_stack]
      exact A.exterior i j hj _ _ _ _ _ _ hx hy

theorem eval_share [Field F] [Fintype E] (P : ℕ) (x : Val a) (y : Val b) :
    let B := (share S A).backdrop
    (∑ z : (share S A).State, (∏ v, B.base.station v x y z) * S.scene.value P (B.param x y z)) =
      ∑ i : Y.State, S.value P (A.init x y i) := by
  refine ((share S A).eval x y (S.scene.value P)).trans ?_
  refine Eq.trans ?_ (sum_stack Y (M * t) S.hidden (A.init x y) (S.scene.value P))
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Key
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)

abbrev Line (S : Sharing C a b Y) := S.Edge ⊕ (E × Fin M) ⊕ Layout.Grid M (Place C)
abbrev Vertex (S : Sharing C a b Y) := S.Vertex ⊕ Layout.Grid M V

def keyTag (k : K) : Y.state k ↪ Signal M r t :=
  (L.tag k).trans ⟨.key, fun _ _ h => Signal.key.inj h⟩

def frontTag (e : ℕ) : Level r e ↪ Signal M r t :=
  ⟨fun x => .front x.val, fun _ _ h => Subtype.ext (Signal.front.inj h)⟩

def backTag (e : ℕ) : Level t e ↪ Signal M r t :=
  ⟨fun x => .back x.val, fun _ _ h => Subtype.ext (Signal.back.inj h)⟩

def tagAt : (i : Line S) → (S.backdrop.emitted p P).state i ↪ Signal M r t
  | .inl e => L.keyTag e.1
  | .inr (.inl _) | .inr (.inr (.inl _)) => frontTag _
  | .inr (.inr (.inr _)) => backTag _

def program : Vertex S → Program F (Signal M r t)
  | .inl (.inl i) => load (L.label i)
  | .inl (.inr (.inl _)) => checkPairs
  | .inl (.inr (.inr _)) => fun _ _ _ => 1
  | .inr (.inl (v, _)) => chamber Signal.first ((firstList C v).map (firstPoint C P))
  | .inr (.inr (v, _)) => chamber Signal.second ((secondList C v).map (secondPoint C))

def reader (i : Place C) (j : {k // k ∈ L.reads i}) : Line S :=
  .inl ⟨j.val, .inr (.inr ⟨i, L.seen i j.val j.property⟩)⟩

def front (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inl (i, j)))
def back (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inr (i, j)))

def first (j : Fin M) : Marked C → Line S
  | .inl i => .inr (.inl (i.1, j))
  | .inr i => front i j

def operands : Vertex S → List (Line S)
  | .inl (.inl i) => (L.reads i).attach.map (L.reader i) ++ List.ofFn (front i) ++ List.ofFn (back i)
  | .inl (.inr (.inl v)) => (hubReads S v).map .inl
  | .inl (.inr (.inr _)) => []
  | .inr (.inl (v, j)) => (firstList C v).map (first j)
  | .inr (.inr (v, j)) => (secondList C v).map (fun i => back i j)

theorem incident (v : Vertex S) : ∀ i ∈ L.operands v,
    (S.backdrop.emitted p P).src i = v ∨ (S.backdrop.emitted p P).dst i = v := by
  rcases v with ((i|v|v) | (⟨v, j⟩|⟨v, j⟩))
  · simp only [operands, List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact ⟨⟨fun _ _ => .inr rfl, fun _ => .inl rfl⟩, fun _ => .inl rfl⟩
  · simp only [operands, List.forall_mem_map]
    exact fun i hi => (hub_meets S v i hi).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · simp [operands]
  · simp only [operands, firstList, secondList, List.forall_mem_map, List.forall_mem_append]
    refine ⟨fun _ _ => .inr rfl, fun k hk => ?_⟩
    let f (v : V) : Vertex S := .inr (.inl (v, j))
    exact (S.meets v k hk).imp (congrArg f) (congrArg f)
  · simp only [operands, secondList, List.forall_mem_map]
    exact fun _ _ => .inr rfl

variable (z : (S.backdrop.emitted p P).State)

private def value (j : Line S) := L.tagAt p P j (z j)

private def ordinary : S.State := fun i => z (.inl i)

private def links : p.Legs := fun i => z (.inr (.inr i))

private def seam : p.Seams := fun i => z (.inr (.inl i))

private def args (i : Place C) : Args M r t :=
  ((L.reads i).map (fun k => L.tag k (S.localState i (ordinary p P z) k)),
    fun j => ((links p P z) (.inl (i, j))).val, fun j => ((links p P z) (.inr (i, j))).val)

private theorem operands_item (i : Place C) :
    (L.operands (.inl (.inl i))).map (L.value p P z) = symbols (L.args p P z i) := by
  simp only [operands, symbols, args, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Sharing.localState, dite_eq_left (L.seen i k.val k.property)]
  rfl

private theorem insert_eq (i : Place C) (x : Val a) (y : Val b) :
    p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i =
      load (L.label i) ((L.left.ports i).map (bits a x)) ((L.right.ports i).map (bits b y))
        (symbols (L.args p P z i)) := by
  rw [load_symbols]
  exact L.run i x y (S.localState i (ordinary p P z))
    (p.joinA (p.first (seam p P z) (links p P z)) (.inr i)) (p.joinB (p.second (links p P z)) i)

abbrev script : Script (S.backdrop.emitted p P) (Signal M r t) where
  left := (L.left.lift (V ⊕ V)).lift (Layout.Grid M V)
  right := (L.right.lift (V ⊕ V)).lift (Layout.Grid M V)
  tag := L.tagAt p P
  program := L.program P
  reads := L.operands
  incident := L.incident p P
  run := by
    rintro ((i|v|v)|(⟨v, j⟩|⟨v, j⟩)) x y z
    · have he : (S.backdrop.emitted p P).station (.inl (.inl i)) x y z =
          p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i := by
        simp [Sharing.checks]
        rfl
      rw [he, L.insert_eq]
      exact congrArg (load (L.label i) _ _) (L.operands_item p P z i).symm
    · have he : (S.backdrop.emitted p P).station (.inl (.inr (.inl v))) x y z =
          if S.checks (.inr (.inl v)) (ordinary p P z) then 1 else 0 := by
        simp
        rfl
      rw [he]
      change _ = checkPairs [] [] (((hubReads S v).map Sum.inl).map (L.value p P z))
      rw [List.map_map]
      exact (hub_eval S v L.keyTag (ordinary p P z) [] []).symm
    · change (S.backdrop.emitted p P).station (.inl (.inr (.inr v))) x y z = 1
      simp [Sharing.checks]
    · change p.form P (seam p P z) (links p P z) (.inl (v, j)) =
        chamber Signal.first ((firstList C v).map (firstPoint C P)) [] []
          (((firstList C v).map (first j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      simp only [Profile.form]
      congr 1
      funext h
      cases h <;> rfl
    · change p.form P (seam p P z) (links p P z) (.inr (v, j)) =
        chamber Signal.second ((secondList C v).map (secondPoint C)) [] []
          (((secondList C v).map (fun i => back i j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Finset Classical Surface.Stage OAI.LinearAlgebra.MatrixExponent.Sphere.Layout OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage.Layout

variable {F : Type} [Field F] [Fintype F] {M r t : ℕ}

def operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    Finset (Program F (Signal M r t)) :=
  (book.image load) ∪ {checkPairs, fun _ _ _ => 1} ∪
    ((strings univ k).image (chamber Signal.first)) ∪
      ((strings univ k).image (chamber Signal.second))

def frontDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le r e)) (Rules.frontTag e)

def backDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le t e)) (Rules.backTag e)

def signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N : ℕ) :
    Finset (Decoder (Signal M r t)) :=
  (codes.image (Decoder.map Signal.key)) ∪ ((range (N + 1)).image (frontDecode M r t)) ∪
    ((range (N + 1)).image (backDecode M r t))

def paddedSignals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :=
  ((range (N + 1)) ×ˢ signals r codes N).image fun i => Decoder.pad u i.1 i.2

def dictionary (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t))))
    (k N u : ℕ) : Finset (Table F) :=
  menu (operations book k) (paddedSignals r codes N u) k N

theorem count_operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    (operations book k).card ≤ book.card + 2 + 2 * (Fintype.card F + 1) ^ k := by
  unfold operations
  have hh := card_strings (univ : Finset F) k
  simp only [card_univ] at hh
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  exact (card_insert_le _ _).trans_eq (by rw [card_singleton])

theorem count_signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :
    (paddedSignals r codes N u).card ≤ (N + 1) * (codes.card + 2 * (N + 1)) := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  unfold signals
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq (card_range _)))
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (card_range _)))

private theorem polynomial (B N k A S H : ℕ) (hB : 4 ≤ B)
    (hN : N + 2 ≤ B) (hA : A ≤ B) (hS : S ≤ B) (hH : H + 1 ≤ B) :
    ((N + 1) * (N + 2) ^ k) ^ 2 * (A + 2 + 2 * (H + 1) ^ k) * ((2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1) ^ k) ^ 2 ≤
      B ^ ((k + 12) ^ 3) := by
  have hb : 0 < B := by omega
  have he : 1 ≤ B ^ k := Nat.one_le_pow _ _ hb
  have hk : k ≤ B ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₁ : (N + 1) * (N + 2) ^ k ≤ B ^ (k + 1) := by rw [pow_succ']; gcongr; omega
  have h₂ : A + 2 + 2 * (H + 1) ^ k ≤ B ^ (k + 2) := by
    have := Nat.pow_le_pow_left hH k
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (B ^ k) (show 4 * B ≤ B ^ 2 by nlinarith)]
  have h₃ : (N + 1) * (S + 2 * (N + 1)) ≤ B ^ 3 := calc
    _ ≤ B * (B + 2 * B) := by gcongr <;> omega
    _ ≤ B ^ 3 := by nlinarith [Nat.mul_le_mul_right (B ^ 2) hB]
  have h₄ : 2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1 ≤ B ^ (k + 4) := calc
    _ ≤ 2 * B ^ k * B ^ 3 + 1 := by gcongr
    _ ≤ B ^ (k + 4) := by
      rw [pow_add]
      nlinarith [Nat.mul_le_mul_right (B ^ k * B ^ 3) hB, Nat.one_le_pow 3 B hb]
  calc
    _ ≤ (B ^ (k + 1)) ^ 2 * B ^ (k + 2) * ((B ^ (k + 4)) ^ k) ^ 2 := by gcongr
    _ = B ^ ((k + 1) * 2 + (k + 2) + (k + 4) * (k * 2)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb (by nlinarith [Nat.zero_le (k ^ 3)])

theorem dictionary_count (book : Finset (Label F (M * r) (M * t)))
    (codes : Finset (Decoder (Symbol (M * t)))) (k N u : ℕ) :
    (dictionary book codes k N u).card ≤
      (N + 2 + Fintype.card F + book.card + codes.card) ^ ((k + 12) ^ 3) := by
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  refine (menu_count _ _ _ _).trans (le_trans ?_ (polynomial _ N k book.card codes.card
    (Fintype.card F) (by omega) (by omega) (by omega) (by omega) (by omega)))
  gcongr
  · exact count_operations _ _
  · exact count_signals _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order Finset Classical Packing Rounds

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hw : ∀ e, u ∣ G.width e) (D : Drawing H.route.net)

private abbrev drawnFreeze : Freeze D.diagram where
  frozen v := T.fixed (H.place v).1
  exterior i := by rw [D.exterior]; cases i with
    | inl i => exact he.1 i
    | inr i => exact he.2 i
  separate i := by rw [D.source, D.target]; exact T.separate (H.edges i.1).2

private abbrev drawnFrame : (drawnFreeze H he D).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := by rw [D.source, D.target]; exact (H.edges i.1).1
  edge i := mem_filter.mpr ⟨by rw [D.source, D.target]; exact (H.edges i.val.1).2, i.property⟩
  full i := by rw [D.source, D.target]; exact (H.edges i.1).2

abbrev drawn : LocalTerm F a b h u where
  V := Node V d
  diagram := D.diagram
  freeze := drawnFreeze H he D
  frame := drawnFrame H he D
  one := H.injective
  width v w := by
    have h := H.route.net.divisible v w u (fun e _ _ => hw e.1)
    convert h using 1
    refine @Fintype.card_congr _ _ ?_ ?_ ?_
    exact Equiv.subtypeEquivRight fun i => by rw [D.source, D.target]; rfl
  charge := (H.term he hw).charge
  cover v := by rw [D.arity]; exact le_add_of_nonneg_right (by positivity)
  floor := (H.term he hw).floor

theorem drawn_concentrated {n c K A R g ℓ : ℕ} {W : ℝ} (P : Input F a b h n A R g W)
    (hP : Concentrated P (H.term he hw) K c ℓ) : Concentrated P (H.drawn he hw D) K c ℓ :=
  ⟨hP.cells, hP.coreDegree, hP.fullDegree, hP.frozenCount, hP.frozenMax, hP.frozenSquare,
    hP.coreMax, hP.coreSum⟩

abbrev routed (s : Script G α) (u : ℕ) := (s.pad u).route (H.pad u).route

abbrev ordered (hu : 0 < u) (s : Script G α) : LocalTerm F a b h u :=
  (H.pad u).drawn he (G.divisible_pad u hu) (H.routed s u).drawing

theorem eval_ordered (hu : 0 < u) (s : Script G α) : (H.ordered he hu s).diagram.eval = G.eval :=
  (H.routed s u).eval.trans ((H.pad u).route.eval_net.trans (G.eval_pad u))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds
open SphereScale (Scales size budget q)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)
  (hk : allocation g ℓ ≤ k)

include s hk in
theorem slots_fit : SphereScale.probes ℓ D + D ^ 5 ≤ D ^ k ∧
    SphereScale.chunks ℓ D ≤ D ^ k ∧ g ≤ D ^ k := by
  have h := s.bound
  have hpos := s.Dpos
  have he : 8 * (ℓ + 32) + 10 ≤ k :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) 10).trans hk
  have hx : 1600 * D ≤ D ^ 2 := by nlinarith
  have hn : SphereScale.probes ℓ D ≤ D ^ (2 + (ℓ + 32) * 8) := by
    rw [SphereScale.probes, size, q, pow_add D 2, pow_mul]
    exact Nat.mul_le_mul_right _ hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * D ^ (2 + (ℓ + 32) * 8) := by
        rw [two_mul]
        exact Nat.add_le_add hn (Nat.pow_le_pow_right hpos (by omega))
      _ ≤ D ^ (2 + (ℓ + 32) * 8 + 1) := by rw [pow_succ']; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  · rw [SphereScale.chunks, q, ← pow_mul]
    exact Nat.pow_le_pow_right hpos (by omega)
  · exact (show g ≤ D by have := s.degree; omega).trans (Nat.le_self_pow (by omega) _)

include hr s hM in
omit [Field F] [Fintype K] in
theorem term_count (hroom : ∀ v, (C v).stations.length ≤ SphereScale.room ℓ D g) :
    Fintype.card (Profile C e) ≤ (SphereScale.depth ℓ D g L (m * B) + 1) ^
      (SphereScale.chunks ℓ D * (Fintype.card E + 2 * SphereScale.room ℓ D g * Fintype.card V)) := by
  let N := SphereScale.depth ℓ D g L (m * B)
  have he (i : E) : e i ≤ N := (hr.seamEnergy i).trans (by
    unfold N SphereScale.depth
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ s.pos))
  have h₁ (i : Place C) : (item C i).a ≤ N :=
    ((Nat.le_mul_of_pos_left _ s.pos).trans (Nat.le_add_right _ _)).trans (hr.energy i)
  have h₂ (i : Place C) : (item C i).b ≤ N := (Nat.le_add_left _ _).trans (hr.energy i)
  refine (card_profile C e N he h₁ h₂).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) ?_)
  have hc : Fintype.card (Place C) ≤ SphereScale.room ℓ D g * Fintype.card V := by
    rw [Fintype.card_sigma, mul_comm (SphereScale.room ℓ D g)]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) _ (fun v _ => hroom v)
  rw [← hM, mul_assoc]
  gcongr

include hr s ha hb hM hk

theorem budgets (d : ℕ) : G.Budgets d ℓ e := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hD := s.Dpos
  have hbig : 122 * budget g ≤ k ∧ 17 * (budget g) ^ 2 ≤ k ∧ 14 ≤ k := by
    unfold allocation at hk
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hk]
  have hk' : budget g ≤ k := by omega
  refine ⟨?_, ?_, ?_, hr.ordinary_small s, ?_, ?_, ?_, ?_, hr.chamber_load s ha hb hM, ?_⟩
  · refine le_trans ?_ hr.occupied
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD)
  · exact fun v => (hr.keys v).trans (Nat.pow_le_pow_right s.Dpos hbig.2.2)
  · exact fun v => ((hr.seams v).trans (show budget g ≤ D by have := s.large; omega)).trans
      (Nat.le_self_pow (by omega) _)
  · exact hr.collectors.trans (by gcongr)
  · intro i hi
    have hx : (S.exteriorLoad i : ℝ) ≤ budget g * (D : ℝ) * T := by exact_mod_cast hr.exterior i hi
    calc
      _ ≤ 11 * (budget g : ℝ) * D * T := by unfold stationLoad; linarith only [hx, hr.leg_le s ha hb hM i]
      _ ≤ _ := by gcongr; exact_mod_cast (show 11 * budget g ≤ k by omega)
  · refine (hr.frozen_square s ha hb hM).trans ?_
    gcongr
    exact_mod_cast hbig.1
  · exact fun i hi => (hr.residue_le s ha hb hM i hi).trans (room hD (by decide))
  · refine (hr.total_load s ha hb hM).trans ?_
    calc
      _ ≤ (k : ℝ) * W := by gcongr; exact_mod_cast hbig.2.1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
open Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)
  (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t)))) (k N : ℕ)

theorem signal_mem (h : ∀ i, L.signal i ∈ codes)
    (hd : ∀ i, d i ≤ N) (ha : ∀ i, (item C i).a ≤ N) (hb : ∀ i, (item C i).b ≤ N)
    (e : Line S) : (L.script p P).signal e ∈ signals r codes N := by
  have ma (j : ℕ) (hj : j ≤ N) : frontDecode M r t j ∈ signals r codes N :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))
  have mb (j : ℕ) (hj : j ≤ N) : backDecode M r t j ∈ signals r codes N :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))
  rcases e with e | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · change decode _ _ (Y.code e.1) (Signal.key ∘ L.tag e.1) ∈ _
    rw [decode_comp]
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h e.1)))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inl i)).val j).isLt).trans (hd i))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inr i)).val j).isLt).trans (ha i))
  · exact mb _ ((Nat.le_of_lt_succ ((p.2 i).val j).isLt).trans (hb i))

variable (hl : ∀ v, (C v).stations.length + (C v).ports.length ≤ k)
include hl

theorem program_mem [Fintype F] (h : ∀ i, L.label i ∈ book) (v : Vertex S) :
    (L.script p P).program v ∈ operations book k := by
  have hm (l : List F) (hn : l.length ≤ k) : l ∈ strings univ k :=
    mem_strings _ _ _ hn (fun _ _ => mem_univ _)
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h i))))
  · simp [operations, program]
  · simp [operations, program]
  · apply mem_union_left
    apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [firstList, secondList] using hl v
  · apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [secondList] using (Nat.le_add_right _ _).trans (hl v)

theorem reads_bound (h : ∀ i, (L.reads i).length + 2 * M ≤ k)
    (hg : ∀ v, 2 * (S.backdrop.emitted p P).degree v ≤ k) (v : Vertex S) :
    ((L.script p P).reads v).length ≤ k := by
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · simpa [operands, two_mul, add_assoc] using h i
  · have hh := hg (.inl (.inr (.inl v)))
    rw [Backdrop.base_degree] at hh
    have hle : 2 * S.base.degree (.inr (.inl v)) ≤ k := (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hh
    simpa [operands] using (length_hubReads S v).trans hle
  · simp [operands]
  · simpa [operands, firstList, secondList] using hl v
  · simpa [operands, secondList] using (Nat.le_add_right _ _).trans (hl v)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Rules
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order Packing Rounds Classical Finset

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hu : 0 < u)

omit [Fintype V] [Field F] in
theorem source_arity (G : Bundled F a b) (e : G.E) : G.width e ≤ G.arity (G.src e) := by
  have h := single_le_sum (f := fun j => if G.src j = G.src e then G.width j else 0)
    (fun _ (_ : _ ∈ univ) => Nat.zero_le _) (mem_univ e)
  rw [ite_eq_left rfl] at h
  unfold Bundled.arity
  omega

variable {D W₀ R g C z ℓ : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  (hc : Concentrated P (H.finish he hu) C z ℓ) (hD : 1 ≤ D) (hC : 1 ≤ C)

include hc hD hC in
theorem arity_max (v : Node G.V d) : (H.pad u).route.net.arity v ≤ C * D * W₀ := by
  have hl : ((H.pad u).route.net.arity v : ℝ) ≤ (H.finish he hu).charge v :=
    le_add_of_nonneg_right (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine hl.trans ?_
  by_cases hv : (H.finish he hu).freeze.frozen v
  · exact hc.frozenMax ⟨v, hv⟩
  · calc
      _ ≤ (H.finish he hu).charge v * (D : ℝ) ^ ℓ := le_mul_of_one_le_right
        ((Nat.cast_nonneg _).trans hl) (one_le_pow₀ (by exact_mod_cast hD))
      _ ≤ W₀ := hc.coreMax ⟨v, hv⟩
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos hC hD)

include hc hD hC in
theorem ordered_properties (s : Script G α) (k N K : ℕ)
    (ops : Finset (Program F α)) (signals : Finset (Decoder α))
    (h₀ : checkPairs ∈ ops) (hop : ∀ v, s.program v ∈ ops)
    (hs : ∀ e, s.signal e ∈ signals) (hr : ∀ v, (s.reads v).length ≤ k)
    (hk : ∀ v, G.degree v ≤ K) (hR : 4 * K ≤ k) (hN : C * D * W₀ ≤ N) :
    Concentrated P (H.ordered he hu s) C z ℓ ∧
      (H.ordered he hu s).diagram.PortOrder (k + 2) ∧
      ∀ v, (H.ordered he hu s).diagram.table v ∈ menu ops
        (((range (N + 1)) ×ˢ signals).image fun i => Decoder.pad u i.1 i.2) k N := by
  let q := H.routed s u
  have ha (v) := (H.arity_max he hu hc hD hC v).trans hN
  have hd (v) : (H.pad u).route.net.degree v ≤ 2 * K := (H.pad u).fan_degree hk v
  have hdeg (v) : (H.pad u).route.net.degree v ≤ k := (hd v).trans (by omega)
  refine ⟨(H.pad u).drawn_concentrated he _ _ P hc, q.drawing.order (fun v => Nat.add_le_add_right (hdeg v) 2), ?_⟩
  apply q.menu_mem _ _ _ _ _ _ ha hdeg
  · rintro (v|v)
    · simpa [q] using hr v
    · exact ((s.pad u).length_route (H.pad u).route v).trans (by have := hd (.inr v); omega)
  · rintro (v|v)
    · exact hop v
    · exact h₀
  · intro e
    have hh : G.width e.1 ≤ N := calc
      _ ≤ (G.pad u).width e.1 := Diagram.le_padWidth _ _
      _ ≤ (G.pad u).arity (G.src e.1) := source_arity (G.pad u) _
      _ = (H.pad u).route.net.arity (.inl (G.src e.1)) := (Routes.old_arity _ _).symm
      _ ≤ N := ha _
    exact mem_image.mpr ⟨(G.width e.1, s.signal e.1), mem_product.mpr ⟨mem_range.mpr (by omega), hs e.1⟩,
      (s.signal_pad u e.1).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Fanout
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
open Routing.Private

variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
private theorem constants (c : ℕ) :
    200 + 1600 * (c + 1) ≤ 2000 * (c + 1) ∧ 2000 * (c + 1) + 16 ≤ 10000000 * (c + 1) := by
  constructor <;> omega

include s

private theorem block_le : b ≤ m * size ℓ D := by
  rw [s.block]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right s.qpos (by decide))

theorem reserve_bound :
    Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      2000 * (energyConstant + 1) * D * m * energy ℓ D (d * b) := by
  let R := d * b
  let A := size ℓ D
  let H := R * A ^ 2
  have h₁ : m * R ≤ m * R * A := Nat.le_mul_of_pos_right _ s.apos
  have h₂ : d * (energyConstant * b ^ 2) ≤ energyConstant * m * R * A := calc
    _ = (energyConstant * R) * b := by unfold R; ring
    _ ≤ (energyConstant * R) * (m * A) := Nat.mul_le_mul_left _ s.block_le
    _ = _ := by ring
  unfold Input.reserve probes
  change 2 * m * H * (100 * D) + 1600 * D * A * (m * R + d * (energyConstant * b ^ 2)) ≤ _
  calc
    _ ≤ 2 * m * H * (100 * D) + 1600 * D * A * (m * R * A + energyConstant * m * R * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)) _
    _ = (200 + 1600 * (energyConstant + 1)) * (D * m * H) := by unfold H; ring
    _ ≤ (2000 * (energyConstant + 1)) * (D * m * H) := Nat.mul_le_mul_right (D * m * H)
      (constants energyConstant).1
    _ = _ := by change _ = 2000 * (energyConstant + 1) * D * m * H; ring

private theorem square_upper :
    (T : ℝ) ^ 2 ≤ 4 * (d * b : ℕ) * energy ℓ D (d * b) := by
  have ht : T ^ 2 ≤ 4 * (d * b) * energy ℓ D (d * b) := calc
    _ ≤ (2 * (d * b * size ℓ D)) ^ 2 := Nat.pow_le_pow_left s.upper _
    _ = _ := by unfold energy; ring
  exact_mod_cast ht

theorem initial_bound :
    (1 + 4 * g : ℕ) * Input.initialEnergy D T b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      (budget g * D ^ 2 * m * energy ℓ D (d * b) : ℕ) := by
  let H := energy ℓ D (d * b)
  have ht : 8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ) ≤ (1280000 * D ^ 2 * H : ℕ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ = (320000 * (D : ℝ) ^ 2) * T ^ 2 := by ring
      _ ≤ (320000 * (D : ℝ) ^ 2) * (4 * (d * b : ℕ) * H) :=
        mul_le_mul_of_nonneg_left s.square_upper (by positivity)
      _ = _ := by push_cast; ring
  let A := 2000 * (energyConstant + 1)
  have r : Input.reserve D b d (probes ℓ D) m H ≤ A * D ^ 2 * m * H :=
    s.reserve_bound.trans (by gcongr; exact Nat.le_self_pow (by decide) _)
  have hx : Input.initialEnergy D T b d (probes ℓ D) m H ≤
      (A * D ^ 2 * m * H + m * (1280000 * D ^ 2 * H) : ℕ) := by
    rw [Input.initialEnergy, Nat.cast_add, Nat.cast_mul m]
    exact add_le_add (Nat.cast_le.mpr r) (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
  rw [← Nat.cast_mul, Nat.cast_le]
  change _ ≤ budget g * D ^ 2 * m * H
  calc
    _ = (A + 1280000) * ((1 + 4 * g) * D ^ 2 * m * H) := by ring
    _ ≤ (10000000 * (energyConstant + 1)) * ((1 + 4 * g) * D ^ 2 * m * H) :=
      Nat.mul_le_mul_right _ (by unfold A; omega)
    _ = _ := by unfold budget; ring

theorem global_bound (N : ℕ) (W : ℝ) (hN : (N : ℝ) * D * T ≤ W) :
    (1 + 4 * g : ℕ) * (N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) +
      m * (8 * W * T / (d * b : ℕ))) ≤ budget g * (m : ℝ) * size ℓ D * W := by
  have hw : 0 ≤ W := le_trans (by positivity) hN
  let A := size ℓ D
  let Q := 2000 * (energyConstant + 1)
  have hr : Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤ Q * D * m * (T * A) :=
    s.reserve_bound.trans (Nat.mul_le_mul_left _ s.smallH)
  have hx : N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) ≤ (Q : ℝ) * m * A * W := calc
    _ ≤ (N : ℝ) * (Q * D * m * (T * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)
    _ = (Q : ℝ) * m * A * (N * D * T) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  have ht : 8 * W * T / (d * b : ℕ) ≤ 16 * W * A := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ ≤ 8 * W * (2 * (d * b * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.upper) (by positivity)
      _ = _ := by push_cast; ring
  apply (mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)))
    (Nat.cast_nonneg _)).trans
  have h : (1 + 4 * g) * (Q + 16) ≤ budget g := by
    rw [budget, mul_comm 10000000, mul_assoc]
    exact Nat.mul_le_mul_left (1 + 4 * g) (constants energyConstant).2
  calc
    _ = ((1 + 4 * g) * (Q + 16) : ℕ) * ((m : ℝ) * A * W) := by push_cast; ring
    _ ≤ (budget g : ℝ) * ((m : ℝ) * A * W) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    _ = _ := by unfold A; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere.Layout.Sharing
variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
include s

theorem Scales.budget_le : budget g ≤ D := by have := s.large; omega

theorem Scales.hits_le : budget g * D ^ 2 ≤ D ^ 3 := calc
  _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ s.budget_le
  _ = _ := by ring

theorem Scales.room_le : room ℓ D g ≤ D ^ allocation g ℓ := by
  let a := size ℓ D
  have ha : 1 ≤ a := s.apos
  have hD := s.bound
  have hl : 100 * D + 2 * g + 1 ≤ 200 * D := by have := s.degree; omega
  have hD' : 1800 * D ≤ D ^ 2 := by nlinarith
  calc
    _ = (100 * D + 2 * g + 1) + 1600 * D * a + budget g * D ^ 2 := by unfold room slots probes a; ring
    _ ≤ 200 * D * a + 1600 * D * a + D ^ 3 * a := Nat.add_le_add
      (Nat.add_le_add_right (hl.trans (Nat.le_mul_of_pos_right _ ha)) _)
      (s.hits_le.trans (Nat.le_mul_of_pos_right _ ha))
    _ = (1800 * D + D ^ 3) * a := by ring
    _ ≤ D ^ 4 * a := by
      apply Nat.mul_le_mul_right
      have h₂ := hD'.trans (Nat.pow_le_pow_right s.Dpos (by decide : 2 ≤ 3))
      have h₃ := Nat.mul_le_mul_right (D ^ 3) (by omega : 2 ≤ D)
      rw [show D * D ^ 3 = D ^ 4 by ring] at h₃
      omega
    _ = D ^ (4 + (ℓ + 32) * 8) := by unfold a size q; rw [pow_add D 4, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.chunks_le : chunks ℓ D ≤ D ^ allocation g ℓ := by
  unfold chunks q
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.footprint_le :
    budget g * D ^ 2 * Sphere.Surface.Stage.loadLimit (D ^ 5) (budget g * D ^ 2) + 1 ≤ D ^ 14 := by
  have hd := s.bound
  have h₁ := Nat.le_self_pow (by decide : 5 ≠ 0) D
  have h₂ := Nat.le_self_pow (by decide : 3 ≠ 0) D
  have h₃ := Nat.le_self_pow (by decide : 8 ≠ 0) D
  have hp := s.hits_le
  unfold Sphere.Surface.Stage.loadLimit
  calc
    _ ≤ D ^ 3 * ((2 * D ^ 5) * (2 * D ^ 3) + 1) + 1 := by gcongr <;> omega
    _ = 4 * D ^ 11 + D ^ 3 + 1 := by ring
    _ ≤ 6 * D ^ 11 := by have := Nat.pow_le_pow_right s.Dpos (by decide : 3 ≤ 11); omega
    _ ≤ D ^ 3 * D ^ 11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open SphereScale (Scales size budget probes room depth)
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g ℓ m U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m (probes ℓ D) ε)
  (s : P.Occupied → Shape (probes ℓ D) b d)

variable (sc : Scales g ℓ D T m b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}
  (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) U z)

include sc

private theorem initial_local (c : P.Occupied) :
    let a := (P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))
    (1 + 2 * (2 * g)) * (a.mobile c + a.collected c + ∑ e ∈ (P.plant p s).edges c, a.seam e) ≤ (depth ℓ D g m (d * b)) := by
  rw [show 2 * (2 * g) = 4 * g by omega]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (P.plant_local_energy p s sc.Rpos (SphereScale.energy ℓ D (d * b)) c)
    (Nat.cast_nonneg _)).trans sc.initial_bound

private theorem initial_seam_bound (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))).seam e) ≤ (depth ℓ D g m (d * b)) :=
  (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
    (P.initial_local p s sc c))

include reach

theorem moved_room : z.Room (room ℓ D g) (depth ℓ D g m (d * b)) := by
  refine P.plant_room p s sc.Rpos sc.pos sc.Hpos _ _ ?_ sc.initial_bound reach
  let e := initialEnergy D T b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b))
  have h₀ : 0 ≤ e := by unfold e initialEnergy; positivity
  have he : e ≤ ((depth ℓ D g m (d * b)) : ℝ) := (le_mul_of_one_le_left h₀ (by norm_cast; omega)).trans sc.initial_bound
  have h₁ : 2 * m * (SphereScale.energy ℓ D (d * b)) * (100 * D + probes ℓ D + 1 + 2 * g) + (depth ℓ D g m (d * b)) ≤ 2 * m * (SphereScale.energy ℓ D (d * b)) * room ℓ D g := by
    conv_rhs => rw [room, SphereScale.slots, mul_add]
    rw [show 100 * D + 2 * g + probes ℓ D + 1 = 100 * D + probes ℓ D + 1 + 2 * g by omega]
    apply Nat.add_le_add_left
    change budget g * D ^ 2 * m * (SphereScale.energy ℓ D (d * b)) ≤ _
    rw [show 2 * m * (SphereScale.energy ℓ D (d * b)) * (budget g * D ^ 2) = 2 * (budget g * D ^ 2 * m * (SphereScale.energy ℓ D (d * b))) by ring]
    omega
  exact (add_le_add_right he _).trans (by exact_mod_cast h₁)

theorem moved_visits (c : P.Occupied) : z.visits c ≤ budget g * D ^ 2 := by
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s (SphereScale.energy ℓ D (d * b))) rfl).2.2.1 c
  have hb := ht.trans (P.initial_seam_bound p s sc c)
  have hv : 2 * m * (SphereScale.energy ℓ D (d * b)) * z.visits c ≤ (depth ℓ D g m (d * b)) := by
    unfold Stage.visits
    rw [reach.edges_eq]
    exact hb
  have pos : 0 < m * (SphereScale.energy ℓ D (d * b)) := Nat.mul_pos sc.pos sc.Hpos
  apply Nat.le_of_mul_le_mul_left _ pos
  exact ((Nat.mul_le_mul_right _ (show m * (SphereScale.energy ℓ D (d * b)) ≤ 2 * m * (SphereScale.energy ℓ D (d * b)) by rw [mul_assoc]; omega)).trans hv).trans_eq
    (by unfold depth; ring)

theorem moved_seam (e : P.grid.Seam) : z.scene.level e ≤ budget g * D ^ 2 * (SphereScale.energy ℓ D (d * b)) := by
  let c := e.val.1
  have he : e ∈ (P.plant p s).edges c := by
    rw [P.plant_edges]
    simp [Grid.ports, c]
  have hi : ((P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))).seam e ≤ (depth ℓ D g m (d * b)) :=
    (single_le_sum (fun _ _ => Nat.zero_le _) he).trans (P.initial_seam_bound p s sc c)
  have ht := reach.budget.edge e
  change m * z.scene.level e + _ ≤ ((P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))).seam e + 2 * m * (SphereScale.energy ℓ D (d * b)) * 0 at ht
  rw [mul_zero, add_zero] at ht
  apply Nat.le_of_mul_le_mul_left _ sc.pos
  exact ((Nat.le_add_right _ _).trans (ht.trans hi)).trans_eq (by unfold depth; ring)

omit reach sc in
private theorem item_sum (v : P.Occupied) :
    (∑ i : Fin (z.scene.cell v).stations.length, energyOf m (Layout.item z.scene.cell ⟨v, i⟩)) ≤
      (z.ledger m (SphereScale.energy ℓ D (d * b))).mobile v + (z.ledger m (SphereScale.energy ℓ D (d * b))).collected v := by
  refine le_trans ?_ (z.energy_le m (SphereScale.energy ℓ D (d * b)) v)
  dsimp only [Layout.item, energyOf]
  rw [sum_add_distrib, ← mul_sum]
  have he (f : z.St → ℕ) : ∑ i, f ((z.scene.cell v).stations.get i) =
      ((z.scene.cell v).stations.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ (z.scene.cell v).stations.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he Station.a, he Station.b]
  exact le_rfl

theorem moved_energy (i : Layout.Place z.scene.cell) :
    energyOf m (Layout.item z.scene.cell i) ≤ (depth ℓ D g m (d * b)) := by
  rcases i with ⟨v, i⟩
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s (SphereScale.energy ℓ D (d * b))) rfl).2.1 v
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((P.item_sum p (z := z) v).trans (ht.trans (P.initial_local p s sc v)))

theorem moved_total (frozen : Layout.Place z.scene.cell → Prop) :
    (∑ i : {i // frozen i}, (energyOf m (Layout.item z.scene.cell i.val) : ℝ)) ≤
      budget g * (m : ℝ) * size ℓ D * W := by
  let f (i : Layout.Place z.scene.cell) := energyOf m (Layout.item z.scene.cell i)
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s (SphereScale.energy ℓ D (d * b))) rfl).1
  have hs : (∑ i : {i // frozen i}, f i.val) ≤ ∑ i, f i := by
    rw [← sum_subtype (univ.filter frozen) (fun _ => mem_filter_univ _) f]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sigma] at hs
  have h₁ := (hs.trans (sum_le_sum fun c _ => P.item_sum p (z := z) c)).trans ht
  have hc : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    rw [show Fintype.card P.Occupied = (univ.image P.place).card from Fintype.card_coe _]
    exact P.occupied
  rw [← Nat.cast_sum]
  apply ((Nat.cast_le (α := ℝ)).mpr h₁).trans
  rw [Nat.cast_mul, show 2 * (2 * g) = 4 * g by omega]
  exact (mul_le_mul_of_nonneg_left (P.plant_global_energy p s sc.Rpos (SphereScale.energy ℓ D (d * b))) (Nat.cast_nonneg _)).trans
    (sc.global_bound _ _ hc)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

abbrev Tools (K : Type) [Field K] [Algebra K F] (ℓ m : ℕ) :=
  P.Kits K m (SphereScale.probes ℓ D) (SphereScale.rate ℓ D)

abbrev Configuration (p : P.Tools K ℓ m) :=
  Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)

def termsBound (ℓ m : ℕ) :=
  (SphereScale.depth ℓ D g m (d * b) + 1) ^
    (SphereScale.chunks ℓ D * (Fintype.card P.grid.Seam + 2 * SphereScale.room ℓ D g *
      Fintype.card P.Occupied))

def Emitted (p : P.Tools K ℓ m) (z : P.Configuration p) (u C a : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ P.termsBound ℓ m ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m ((x, y), j)) ∧
    ∀ i, Concentrated P (Q i) C a ℓ

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open Sphere.Layout (Place item)
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

include hz in
private theorem name_unique {v : P.diagram.V} (i j : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some v)
    (hj : (item z.scene.cell j).label.name = some v) : i = j := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  have hab : a = b := (P.reached_name p s hz (List.get_mem _ i) hi).2.symm.trans
    (P.reached_name p s hz (List.get_mem _ j) hj).2
  subst b
  have hn := (hz.names (P.plant_controls p s) a).nodup_iff.mpr (P.plant_nodup p s a)
  have hp := List.pairwise_iff_get.mp (List.pairwise_filterMap.mp hn)
  rcases lt_trichotomy i j with he | rfl | he
  · exact (hp i j he _ hi _ hj rfl).elim
  · rfl
  · exact (hp j i he _ hj _ hi rfl).elim

include hz in
private theorem exists_named (q : slots x ⊕ slots y) :
    ∃ i : Place z.scene.cell, (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) := by
  obtain ⟨⟨c, a⟩, ⟨hm, he⟩, _⟩ := P.reached_unique p s hz _ (P.ext q)
  change a ∈ (z.scene.cell c).stations at hm
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  exact ⟨⟨c, j⟩, he⟩

def draw (q : slots x ⊕ slots y) : Place z.scene.cell := (P.exists_named p s hz q).choose

theorem draw_name (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.name = some (Packing.portEnd P.diagram q) :=
  (P.exists_named p s hz q).choose_spec

theorem draw_eq (q : slots x ⊕ slots y) (i : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q)) :
    P.draw p s hz q = i :=
  P.name_unique p s hz _ _ (P.draw_name p s hz q) hi

theorem draw_collector (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.role = .collector :=
  (hz.controls (P.plant_controls p s) _ _ (List.get_mem ..)).named
    (fun h => by have := (P.draw_name p s hz q).symm.trans h; cases this)

def drawLoad (i : Place z.scene.cell) :=
  Fintype.card {j // P.draw p s hz (.inl j) = i} + Fintype.card {j // P.draw p s hz (.inr j) = i}

private theorem draw_load (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤
    ((item z.scene.cell i).label.name.elim 0 P.diagram.arity : ℕ) := by
  have he q : P.draw p s hz q = i ↔ (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) :=
    ⟨fun h => h ▸ P.draw_name p s hz q, P.draw_eq p s hz q i⟩
  cases hn : (item z.scene.cell i).label.name with
  | none => simp [drawLoad, he, hn]
  | some v =>
    have ho : P.drawLoad p s hz i = Packing.exterior P.diagram id v := by
      simp only [drawLoad, Packing.exterior, Fintype.card_subtype, he, hn, Option.some.injEq,
        Packing.portEnd, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm (a := v)]
    have hw := Packing.site_arity P.diagram id v
    simp only [Packing.push, id_eq, sum_ite_eq', mem_univ, ite_true] at hw
    simpa [ho] using (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq hw.symm

theorem draw_max (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤ 100 * D * T := by
  refine (P.draw_load p s hz i).trans ?_
  cases hn : (item z.scene.cell i).label.name with
  | none => simp; positivity
  | some v =>
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)

theorem draw_squares :
    (∑ i : Place z.scene.cell, (P.drawLoad p s hz i : ℝ) ^ 2) ≤ W * T := by
  calc
    _ ≤ ∑ i : Place z.scene.cell, ∑ v,
        if (item z.scene.cell i).label.name = some v then (P.diagram.arity v : ℝ) ^ 2 else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (P.draw_load p s hz i) 2
      cases hn : (item z.scene.cell i).label.name <;> simpa [hn] using hd
    _ ≤ ∑ v, (P.diagram.arity v : ℝ) ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases he : ∃ i, (item z.scene.cell i).label.name = some v
      · obtain ⟨i, hi⟩ := he
        have hq j : (item z.scene.cell j).label.name = some v ↔ j = i :=
          ⟨fun hj => P.name_unique p s hz j i hj hi, fun h => h ▸ hi⟩
        simp only [hq, sum_ite_eq', mem_univ, ite_true, le_refl]
      · push Not at he
        simp [he]
    _ ≤ _ := P.squares

theorem draw_fixed_squares :
    (∑ i : {i : Place z.scene.cell // (item z.scene.cell i).label.role = .collector},
      (P.drawLoad p s hz i.val : ℝ) ^ 2) ≤ W * T := by
  refine le_trans ?_ (P.draw_squares p s hz)
  rw [← sum_subtype (univ.filter fun i => (item z.scene.cell i).label.role = .collector)
    (by simp) (fun i => (P.drawLoad p s hz i : ℝ) ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Finset Surface
open Sphere.Layout (Place item Alphabet)
open SphereScale (budget room depth size probes q)
open scoped Classical

variable {F T X : Type} [Field F] {x y : Wire} {h D u b d g r t : ℕ} {W : ℝ}
  (P : Input F x y h D u (d * b) g W) {Y : Alphabet P.Occupied}
  {z : Stage F r t T P.Occupied P.grid.Seam X} (A : Layout.Key.Source Y x y z)

def fixed (i : Place z.scene.cell) := (item z.scene.cell i).label.role = .collector

def exterior (i : Place z.scene.cell) :=
  Fintype.card {j // A.left j = i} + Fintype.card {j // A.right j = i}

structure FinalBounds (ℓ m : ℕ) : Prop where
  near : ∀ e, let v := (A.src e).val; let w := (A.dst e).val
    w.2 = v.2 ∧ (w.1 = v.1 ∨ w.1 ∈ P.adj v.1)
  left : ∀ i, P.fixed (A.left i)
  right : ∀ i, P.fixed (A.right i)
  positions : ∀ v, (z.scene.cell v).stations.length ≤ room ℓ D g
  seams : ∀ v, Packing.degree (fun e => (A.src e, A.dst e)) v ≤ budget g
  seamEnergy : ∀ i, z.scene.level i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (d * b)
  energy : ∀ i, energyOf m (item z.scene.cell i) ≤ depth ℓ D g m (d * b)
  collected : (∑ i : {i : Place z.scene.cell // P.fixed i}, (energyOf m (item z.scene.cell i.val) : ℝ)) ≤
    budget g * (m : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i : Place z.scene.cell // P.fixed i} : ℝ) * D * u ≤ budget g * W
  extMax : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * u
  extSquare : (∑ i : {i : Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
    budget g * W * u
  light : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    thinStation (item z.scene.cell ⟨v, i⟩)} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    ¬thinStation (item z.scene.cell ⟨v, i⟩)} ≤ D ^ 5
  aux : ∀ i, thinStation (item z.scene.cell i) →
    (item z.scene.cell i).a ≤ d * b ∧ (item z.scene.cell i).b ≤ d * (Routing.Private.energyConstant * b ^ 2)
  residue : ∀ i, ¬thinStation (item z.scene.cell i) → ¬P.fixed i → (item z.scene.cell i).a = 0
  keys : ∀ v, (z.footprint v).card ≤ D ^ 14
  hidden : ∀ j ∈ z.hidden, j ≤ depth ℓ D g m (d * b)
  selector : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)

def terminalExponent (g ℓ : ℕ) :=
  Layout.Fanout.exponent (Layout.Sharing.radius (Layout.Sharing.allocation g ℓ)) ℓ

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface
open SphereScale (q budget room depth probes)
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seam_degree (hr : 0 < d * b) (v : P.Occupied) :
    Packing.degree (fun e : P.grid.Seam => e.val) v ≤ budget g := by
  have side (f : P.grid.Seam → P.Occupied)
      (hf : ∀ e, f e = e.val.1 ∨ f e = e.val.2) : Fintype.card {e // f e = v} ≤ 2 * g := by
    refine le_trans ?_ (P.ports_bound hr v)
    rw [Fintype.card_subtype]
    apply card_le_card
    intro e he
    have hv := (mem_filter.mp he).2
    simp only [Grid.ports, mem_filter_univ]
    rcases hf e with h|h
    · exact .inl (h.symm.trans hv)
    · exact .inr (h.symm.trans hv)
  have h₁ := side (fun e => e.val.1) (fun _ => .inl rfl)
  have h₂ := side (fun e => e.val.2) (fun _ => .inr rfl)
  have hh : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Packing.degree, ← Nat.card_eq_fintype_card] at h₁ h₂ ⊢
  omega

variable [Field F] [Field K] [Algebra K F] (p : P.Tools K ℓ m)
  (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
  (sc : SphereScale.Scales g ℓ D T m b d) {z : P.Configuration p}
  (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)

include sc hz in
theorem reached_bounds (hs : z.Stopped) {Y : Layout.Alphabet P.Occupied}
    (A : Layout.Key.Source Y x y z) (hsrc : ∀ e, A.src e = e.val.1) (hdst : ∀ e, A.dst e = e.val.2)
    (hl : ∀ i, P.fixed (A.left i)) (hr : ∀ i, P.fixed (A.right i))
    (hm : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * T)
    (he : (∑ i : {i : Layout.Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
      budget g * W * T)
    (hy : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)) :
    P.FinalBounds A ℓ m := by
  have hv := P.moved_visits p s sc hz
  obtain ⟨hlight, hheavy, haux, hres⟩ := P.plant_final p s sc hz hs hv
  refine ⟨?_, hl, hr, ?_, ?_, P.moved_seam p s sc hz, P.moved_energy p s sc hz,
    P.moved_total p s sc hz _, ?_, hm, he, hlight, hheavy, haux, hres, ?_, ?_, hy⟩
  · intro e
    obtain ⟨i, hi, hj⟩ := e.property.2
    rw [hsrc, hdst, ← hi, ← hj]
    exact P.contact sc.Rpos i
  · intro v
    have h := (P.moved_room p s sc hz v).1
    simp only [Cell.positions, List.length_append, List.length_map] at h
    exact (Nat.le_add_right _ _).trans h
  · simp only [hsrc, hdst, Prod.mk.eta]
    exact P.seam_degree sc.Rpos
  · have h : Fintype.card {i : Layout.Place z.scene.cell // P.fixed i} = z.collectors := by
      refine Eq.trans ?_ (Stage.card_collectors z)
      exact Fintype.card_congr (Equiv.refl _)
    rw [h]
    exact P.final_count p s sc hz hv
  · intro v
    refine (hz.footprint_bound (Stage.init_load (P.plant_controls p s) (fun _ => rfl))
      (fun _ reach => P.moved_visits p s sc reach) v).trans sc.footprint_le
  · apply Stage.Reach.hidden_le hz (by simp [plant])
    intro z hz v a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact (Nat.le_add_left _ _).trans (P.moved_energy p s sc hz ⟨v, i⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

omit [Field F] in
theorem probe_width (sc : SphereScale.Scales g ℓ D T m b d) (v : P.Occupied) :
    ∑ i, 4 * P.grid.width v i ≤ SphereScale.probes ℓ D := by
  apply Nat.le_of_mul_le_mul_right _ sc.Rpos
  rw [← mul_sum, mul_assoc]
  calc
    _ ≤ 4 * (200 * D * T) := Nat.mul_le_mul_left _ (P.grid_width v)
    _ ≤ 4 * (200 * D * (2 * (d * b * SphereScale.size ℓ D))) := by gcongr; exact sc.upper
    _ = _ := by unfold SphereScale.probes; ring

theorem tools_exist (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : Nonempty (P.Tools K ℓ m) := by
  refine ⟨fun v => Classical.choice ?_⟩
  exact hK F _ _ _ inferInstance inferInstance (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere SphereScale

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)

abbrev selectors : Layout.Alphabet P.Occupied where
  state i := Fin (p i).program.labels
  width i := Nat.clog 2 (p i).program.labels
  code i := Layout.binaryCode (Fin (p i).program.labels) _ (by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _)

theorem selector_le (hc : Scales g ℓ D T m b d) (i : P.Occupied) :
    ((P.selectors p).width i : ℝ) ≤ d * b / (q ℓ D : ℝ) := by
  let n := d * m * q ℓ D ^ 3
  have hn : d * b = n * q ℓ D := by unfold n; rw [hc.block]; ring
  have hq : (0 : ℝ) < q ℓ D := Nat.cast_pos.mpr hc.qpos
  have hd : (d : ℝ) * b = n * (q ℓ D : ℝ) := by exact_mod_cast hn
  have hr : rate ℓ D * d * b = (n : ℝ) / 4 := by
    unfold rate
    rw [mul_assoc, hd]
    field_simp
  have hlog : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have bound : ((p i).program.labels : ℝ) ≤ (2 : ℝ) ^ n := calc
    _ ≤ Real.exp (rate ℓ D * d * b) := (p i).small
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := by
      rw [hr, div_eq_mul_one_div]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hd, mul_div_cancel_right₀ _ hq.ne']
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow (by exact_mod_cast bound))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface SphereScale Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)
  (s : P.Occupied → Shape (probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

def shared (hR : 0 < d * b) :
    Layout.Key.Source (P.selectors p) x y z where
  src e := e.val.1
  dst e := e.val.2
  meets v j hj := by
    apply ((P.plant_layout p s hR).incident v j.1).mp
    rw [← hz.ports_eq]
    exact List.mem_map_of_mem hj
  tracks := hz.tracks (P.plant_layout p s hR) (P.plant_controls p s) tracks_init
  left i := P.draw p s hz (.inl i)
  right i := P.draw p s hz (.inr i)
  init a b c := ((a, b), c)
  keys := P.keyEq p
  ext := P.extEq p
  controls := hz.controls (P.plant_controls p s)
  original := fun _ _ _ _ _ _ _ h => h
  exterior i j he _ _ _ _ _ _ hl hr k hk := by
    have hh := P.draw_eq p s hz k i (he.trans (congrArg some hk.symm))
    cases k with
    | inl k => exact hl k hh
    | inr k => exact hr k hh

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g m ℓ u C a : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seams_bound (hr : 0 < d * b) :
    Fintype.card P.grid.Seam ≤ 2 * g * Fintype.card P.Occupied := by
  let f (e : P.grid.Seam) : Σ v, ↥(P.grid.ports v) :=
    ⟨e.val.1, e, by simp [Grid.ports]⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun x : Σ v, ↥(P.grid.ports v) => x.2.val) h
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_sigma]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.ports_bound hr i)

private theorem terminal_bound (hr : 0 < d * b) :
    P.termsBound ℓ m ≤ finalChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
  unfold termsBound finalChoices
  rw [← pow_mul, mul_assoc (chunks ℓ D) _ (Fintype.card P.Occupied), add_mul]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (P.seams_bound hr) _))

variable [Field F] [Field K] [Algebra K F] (kit : P.Tools K ℓ m)

private theorem potential_bound (s : P.Occupied → Shape (probes ℓ D) b d) :
    (P.plant kit s).potential (D ^ 5) ≤ ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1)) * Fintype.card P.Occupied := by
  refine ((P.plant kit s).potential_le _).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.plant_length kit s i)

def SumOf (good : LocalTerm F x y h u → Prop) (n : ℕ) (f : Val x → Val y → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ n ∧ (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = f x y) ∧
      ∀ i, good (Q i)

variable {good : LocalTerm F x y h u → Prop}

private theorem SumOf.mono {n n' : ℕ} {f} (hs : SumOf good n f) (hn : n ≤ n') :
    SumOf good n' f := by
  obtain ⟨I, fi, Q, c, hc, he, hq⟩ := hs
  exact ⟨I, fi, Q, c, hc.trans hn, he, hq⟩

private theorem combine {I : Type} [Fintype I] {n : ℕ} (k : I → F)
    (f : I → Val x → Val y → F) (hs : ∀ i, SumOf good n (f i)) :
    SumOf good (Fintype.card I * n) (fun x y => ∑ i, k i * f i x y) := by
  unfold SumOf at hs ⊢
  choose J fj Q c hc he hq using hs
  let _ := fj
  refine ⟨Σ i, J i, inferInstance, fun i => Q i.1 i.2, fun i => k i.1 * c i.1 i.2,
    ?_, fun x y => ?_, fun i => hq _ _⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hc i)
  · simp only [Fintype.sum_sigma, mul_assoc, ← mul_sum, he]

def ordinary (z : P.Configuration kit) (v : Val x) (w : Val y) := ∑ i, z.value m ((v, w), i)

variable (sc : Scales g ℓ D T m b d)
variable (terminal : ∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g)
    (SphereScale.energy ℓ D (d * b)) (D ^ 5) z → z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z))

include sc terminal in
private theorem emit_stage (s : P.Occupied → Shape (probes ℓ D) b d)
    (hs : Stage.Terms m (fun z => (P.plant kit s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z ∧
      z.Valid (D ^ 5) ∧ z.Stopped) (branches m (2 * g) (SphereScale.energy ℓ D (d * b)) (room ℓ D g)
        (depth ℓ D g m (d * b)) ^ (P.plant kit s).potential (D ^ 5)) ((P.plant kit s).value m)) :
    SumOf good ((moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) ^ Fintype.card P.Occupied)
      (P.ordinary kit (P.plant kit s)) := by
  obtain ⟨I, fi, k, z, hc, hz, he⟩ := hs
  have hc' : Fintype.card I ≤ moveChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
    rw [moveChoices, ← pow_mul]
    exact hc.trans (Nat.pow_le_pow_right (branches_pos _ _ _ _ _) (P.potential_bound kit s))
  have emit (i : I) : SumOf good (P.termsBound ℓ m) (P.ordinary kit (z i)) :=
    terminal s (z i) (hz i).1 (hz i).2.1 (hz i).2.2
  have eqn : P.ordinary kit (P.plant kit s) = fun x y => ∑ i, k i * P.ordinary kit (z i) x y := by
    funext v w
    simp only [ordinary, he, mul_sum]
    rw [sum_comm]
  rw [eqn, mul_pow]
  exact (combine k _ emit).mono (Nat.mul_le_mul hc' (P.terminal_bound sc.Rpos))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Finset Sphere.Surface Routing.Private
open scoped Classical

theorem stack_with (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u : ℕ) (good : LocalTerm F x y h u → Prop),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z)) →
      Input.SumOf good (2 ^ (A * (1 + Nat.clog 2 (T + 1)) * (univ.image P.place).card)) P.diagram.eval := by
  obtain ⟨A, hA⟩ := choice_bound g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u good terminal
  subst m
  obtain ⟨hroom, hindex⟩ := hA sc
  let I := P.Occupied → Shape (probes ℓ D) b d
  let n := (moveChoices g ℓ D (p ^ l) b d * finalChoices g ℓ D (p ^ l) b d) ^ Fintype.card P.Occupied
  have terms (s : I) : Input.SumOf good n (P.ordinary kit (P.plant kit s)) := by
    apply P.emit_stage kit sc terminal s
    exact (P.plant kit s).complete p l (P.plant_layout kit s sc.Rpos)
      (P.plant_valid kit s _) (fun _ reach => P.moved_room kit s sc reach) (hroom.trans_le hF)
  have total := Input.combine (fun _ : I => 1) _ terms
  simp only [one_mul] at total
  have eqn : (fun v w => ∑ s : I, P.ordinary kit (P.plant kit s) v w) = P.diagram.eval :=
    funext fun v => funext fun w => P.eval_plant kit v w
  rw [eqn] at total
  apply total.mono
  have hI : Fintype.card I = initialChoices ℓ D b d ^ Fintype.card P.Occupied := by
    unfold I
    rw [Fintype.card_fun, card_shape]
    rfl
  unfold n
  rw [hI, ← mul_pow, ← mul_assoc, pow_mul, ← Fintype.card_coe (univ.image P.place)]
  exact Nat.pow_le_pow_left hindex _

theorem stack (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u C a : ℕ),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → P.Emitted kit z u C a) →
      LocalExpansion P u C a ℓ A := by
  obtain ⟨A, hA⟩ := stack_with g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u C a terminal
  exact hA sc F K p l hm hF P kit u (fun Q => Concentrated P Q C a ℓ) terminal

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Finset Transcript Coloring

abbrev Digits (M z : ℕ) := Fin M → B z

def tally {M z : ℕ} (p : Digits M z) := ∑ i, (p i).val

namespace Pick
variable {M z : ℕ} {J X : Type} (seat : J ↪ X) (cost : J → ℕ)

def target := Function.extend seat cost (fun _ => 0)

def accepts (p : X → Digits M z) := ∀ x, tally (p x) = target seat cost x

variable (h : ∀ i, cost i < 2 ^ z)

def write (w : Layout.Shapes M cost) : X → Digits M z :=
  Function.extend seat (fun i j => ⟨((w i).val j).val,
    (Nat.le_of_lt_succ ((w i).val j).isLt).trans_lt (h i)⟩) (fun _ _ => 0)

theorem write_at (w : Layout.Shapes M cost) (i : J) (j : Fin M) :
    (write seat cost h w (seat i) j).val = ((w i).val j).val := by
  unfold write
  rw [seat.injective.extend_apply]

theorem accepts_write (w : Layout.Shapes M cost) : accepts seat cost (write seat cost h w) := by
  intro x
  by_cases hx : ∃ j, seat j = x
  · obtain ⟨j, rfl⟩ := hx
    unfold target tally
    rw [seat.injective.extend_apply]
    simp only [write_at]
    exact (w j).property
  · simp [write, target, Function.extend, hx, tally]

def read (p : X → Digits M z) (hp : accepts seat cost p) : Layout.Shapes M cost :=
  fun i =>
    have he : tally (p (seat i)) = cost i := (hp _).trans (seat.injective.extend_apply _ _ i)
    ⟨fun j => ⟨(p (seat i) j).val, Nat.lt_succ_of_le ((single_le_sum
      (fun k _ => Nat.zero_le (p (seat i) k).val) (mem_univ j)).trans_eq he)⟩, he⟩

theorem write_read (p : X → Digits M z) (hp : accepts seat cost p) :
    write seat cost h (read seat cost p hp) = p := by
  funext x j
  by_cases hx : ∃ k, seat k = x
  · obtain ⟨k, rfl⟩ := hx
    exact Fin.ext (write_at _ _ _ _ _ _)
  · have he : tally (p x) = 0 := (hp _).trans (Function.extend_apply' _ _ _ hx)
    have hj : (p x j).val ≤ tally (p x) := single_le_sum (fun i _ => Nat.zero_le (p x i).val) (mem_univ j)
    have hz : p x j = 0 := Fin.ext (by change (p x j).val = 0; omega)
    simp [write, Function.extend, hx, hz]

def selector : Selector (Layout.Shapes M cost) (X → Digits M z) where
  write := write seat cost h
  read p := if hp : accepts seat cost p then some (read seat cost p hp) else none
  valid p w := by
    constructor
    · split_ifs with hp
      · intro e; rw [← Option.some.inj e, write_read]
      · simp
    · rintro rfl
      rw [dite_eq_left (accepts_write _ _ _ _), Option.some.injEq]
      funext i
      apply Subtype.ext
      funext j
      exact Fin.ext (write_at _ _ _ _ _ _)

end Pick
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Script
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Transcript Finset

variable {F α : Type} [Field F] {a b : Wire} {G : Bundled F a b}
  (p : Script G α) (v : G.V)

def localValue (x y : List Bool) (f : G.E → Option α) : F :=
  if (∀ e, G.src e = v → f e ≠ none) ∧ (∀ e ∈ p.reads v, f e ≠ none) then
    p.program v x y ((p.reads v).filterMap f) else 0

theorem recipe_eq (x y : View) (f : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → (p.call v e).read x y = f e) :
    p.drawing.recipe v x y = p.localValue v x.1 y.1 f := by
  let q := p.call v
  have ag (es : List G.E) (he : ∀ e ∈ es, G.src e = v ∨ G.dst e = v) :
      (∀ c ∈ es.map q, c.read x y ≠ none) ↔ ∀ e ∈ es, f e ≠ none := by
    rw [List.forall_mem_map]
    exact forall₂_congr fun e hi => by rw [h e (he _ hi)]
  have he : ((p.reads v).map q).filterMap (fun c => c.read x y) = (p.reads v).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun i hi => h i (p.incident _ _ hi)
  change render _ _ _ x y = _
  unfold render localValue
  have hc := ag (checks v) (fun i hi => .inl (mem_filter.mp (mem_toList.mp hi)).2)
  have hr := ag _ (p.incident v)
  unfold q at hc hr he
  simp only [List.forall_mem_append, hc, hr, he]
  simp only [checks, mem_toList, mem_filter, mem_univ, true_and]

def token (w : p.drawing.diagram.End → Bool) (e : G.E) :=
  p.signal e (List.ofFn (fun i => if G.src e = v then w (.inl (.inr ⟨e, i⟩))
    else w (.inr (.inr ⟨e, i⟩))))

theorem weight_eq (w : p.drawing.diagram.End → Bool) :
    p.drawing.diagram.weight v (w ∘ .inl) (w ∘ .inr) =
      p.localValue v ((p.left.ports v).map fun i => w (.inl (.inl i)))
        ((p.right.ports v).map fun i => w (.inr (.inl i))) (p.token v w) := by
  let l₀ := fun i => w (.inl (.inl i))
  let r₀ := fun i => w (.inr (.inl i))
  let l₁ := fun i => w (.inl (.inr i))
  let r₁ := fun i => w (.inr (.inr i))
  let l := p.source.view G.width v l₀ l₁
  let r := p.target.view G.width v r₀ r₁
  have hl : w ∘ Sum.inl = Sum.elim l₀ l₁ := funext fun i => by cases i <;> rfl
  have hr : w ∘ Sum.inr = Sum.elim r₀ r₁ := funext fun i => by cases i <;> rfl
  have he (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = p.token v w e := by
    unfold l r token
    by_cases h : G.src e = v
    · subst v
      simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
      rw [read_side]
    · have ht := he.resolve_left h
      subst v
      simp only [call, ite_eq_right h, Call.read, ite_true]
      rw [read_side]
  rw [hl, hr]
  calc
    _ = p.drawing.recipe v l r := congrArg₂ (p.drawing.recipe v)
      (p.source.read G.width v l₀ l₁) (p.target.read G.width v r₀ r₁)
    _ = p.localValue v l.1 r.1 (p.token v w) := p.recipe_eq v l r _ he
    _ = _ := congrArg₂ (fun a b => p.localValue v a b _) (p.left.values v l₀) (p.right.values v r₀)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Script
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring

variable {F α A : Type} {a b : Wire} {d : ℕ}

def side (G : Bundled F a b) (s : Bool) : G.E → G.V := cond s G.dst G.src

structure Names (G : Bundled F a b) (A : Type) (d : ℕ) where
  lane : G.E → A
  unique : ∀ s i j, side G s i = side G s j → lane i = lane j → i = j
  near : G.V → G.V → B d

namespace Names
variable {G : Bundled F a b} (N : Names G A d)

def resident (v : G.V) (s : Bool) (k : A) : Option G.E :=
  if h : ∃ i, side G s i = v ∧ N.lane i = k then some h.choose else none

theorem resident_at (s : Bool) (i : G.E) :
    N.resident (side G s i) s (N.lane i) = some i := by
  have h : ∃ j, side G s j = side G s i ∧ N.lane j = N.lane i := ⟨i, rfl, rfl⟩
  rw [resident, dite_eq_left h, N.unique s _ _ h.choose_spec.1 h.choose_spec.2]

theorem resident_spec {v : G.V} {s : Bool} {k : A} {i : G.E}
    (he : N.resident v s k = some i) : side G s i = v ∧ N.lane i = k := by
  unfold resident at he
  split_ifs at he with h
  exact (Option.some.inj he) ▸ h.choose_spec

def target (s : Bool) (i : G.E) := N.near (side G s i) (side G (!s) i)

variable [Field F] (p : Order.Script G α)

def extSize (v : G.V) (s : Bool) := cond s (p.right.ports v).length (p.left.ports v).length

def star (v : G.V) : Star F A d where
  ext := extSize p v
  link s k := (N.resident v s k).map (fun i => (N.target s i, G.width i))
  value x y r := p.localValue v x y (fun e => p.signal e (r (decide (G.src e ≠ v)) (N.lane e)))

theorem link_at (s : Bool) (i : G.E) :
    (N.star p (side G s i)).link s (N.lane i) = some (N.target s i, G.width i) := by
  simp only [star, N.resident_at, Option.map_some]

theorem link_spec {v s k w n} (h : (N.star p v).link s k = some (w, n)) :
    ∃ i, side G s i = v ∧ N.lane i = k ∧ N.target s i = w ∧ G.width i = n := by
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, (N.resident_spec hi).1, (N.resident_spec hi).2, Prod.mk.inj he⟩

end Names
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

structure Engine (F A : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  e : ℕ
  ℓ : ℕ
  cap : ℕ
  ix : Band A cap ↪ B e
  decode : B ℓ → Assembly.Pattern F d 0 e

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}

abbrev Engine.scheme (U : Engine F A) : Scheme F :=
  ⟨U.m, U.d, U.h, 0, U.e, U.ℓ, U.decode⟩

structure Frame (U : Engine F A) (r : U.scheme.format.obj) (N : Names G A U.d)
    (p : Order.Script G α) (u : ℕ) where
  vertex : G.V ↪ U.scheme.Vtx
  pos : 0 < u
  width : ∀ i, u ∣ G.width i
  bound : ∀ i, G.width i / u ≤ U.cap
  active : ∀ v, U.scheme.pattern r (vertex v) = (N.star p v).pattern U.ix u
  inactive : ∀ v ∉ Set.range vertex, U.scheme.pattern r v = Star.vacant
  address : ∀ s i, let v := vertex (side G s i)
    ((r v.1).1 (N.target s i), v.2.1, (0 : B 0)) = vertex (side G (!s) i)

namespace Frame

variable {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev exterior (v : G.V) (s : Bool) : U.scheme.Span := (H.vertex v, U.ix (s, none))
abbrev unit (s : Bool) (i : G.E) (j : Fin U.cap) : U.scheme.Span :=
  (H.vertex (side G s i), U.ix (s, some (N.lane i, j)))

theorem exterior_info (v : G.V) (s : Bool) :
    U.scheme.width r (H.exterior v s) = Names.extSize p v s ∧
      U.scheme.direction r (H.exterior v s) = s ∧ U.scheme.peer r (H.exterior v s) = none := by
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, Star.desc_ext,
    Option.map_none, and_true]
  rfl

theorem unit_info (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    U.scheme.width r (H.unit s i j) = u ∧ U.scheme.direction r (H.unit s i j) = s ∧
      U.scheme.peer r (H.unit s i j) = some (H.unit (!s) i j) := by
  have h := Star.desc_link _ U.ix u (N.link_at p s i) j hj
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, h,
    true_and, Option.map_some, H.address]

theorem unit_local (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    (U.scheme.pattern r (H.vertex (side G s i))).peer 0 (H.unit s i j).2 =
      some (N.target s i, 0, (H.unit (!s) i j).2) := by
  rw [H.active]
  exact congrArg (fun a => a.2.2) (Star.desc_link _ U.ix u (N.link_at p s i) j hj)

theorem classify (q : U.scheme.Span)
    (h : 0 < U.scheme.width r q ∨ U.scheme.peer r q ≠ none) :
    (∃ v s, q = H.exterior v s) ∨ ∃ s i j, j.val < G.width i / u ∧ q = H.unit s i j := by
  obtain ⟨v, q⟩ := q
  by_cases hv : v ∈ Set.range H.vertex
  swap
  · simp [Scheme.width, Scheme.peer, H.inactive v hv, Star.vacant] at h
  obtain ⟨v, rfl⟩ := hv
  have hh : 0 < ((N.star p v).desc U.ix u q).1 ∨ ((N.star p v).desc U.ix u q).2.2 ≠ none := by
    simpa only [Scheme.width, Scheme.peer, H.active, Star.pattern, ne_eq, Option.map_eq_none_iff] using h
  rcases Star.active _ _ _ hh with ⟨s, rfl⟩|⟨s, l, j, k, w, rfl, he, hj⟩
  · exact .inl ⟨v, s, rfl⟩
  · obtain ⟨i, rfl, rfl, _, rfl⟩ := N.link_spec p he
    exact .inr ⟨s, i, j, hj, rfl⟩

theorem peer_spec (a b : U.scheme.Span) (h : U.scheme.peer r a = some b) :
    ∃ s i j, j.val < G.width i / u ∧ a = H.unit s i j ∧ b = H.unit (!s) i j := by
  rcases H.classify a (.inr (by rw [h]; simp)) with ⟨v, s, rfl⟩ | ⟨s, i, j, hj, rfl⟩
  · rw [(H.exterior_info v s).2.2] at h; cases h
  · exact ⟨s, i, j, hj, rfl, Option.some.inj (h.symm.trans (H.unit_info s i j hj).2.2)⟩

include H in
theorem proper : U.scheme.Proper r := by
  intro a b h
  obtain ⟨s, i, j, hj, rfl, rfl⟩ := H.peer_spec a b h
  obtain ⟨h₁, h₂, _⟩ := H.unit_info s i j hj
  obtain ⟨h₃, h₄, h₅⟩ := H.unit_info (!s) i j hj
  refine ⟨by simpa using h₅, h₁.trans h₃.symm, ?_⟩
  rw [h₂, h₄]
  cases s <;> decide

end Frame
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev SidePin (p : Order.Script G α) (s : Bool) := (Σ v, Fin (Names.extSize p v s)) ⊕ G.Bit
abbrev SourcePin (p : Order.Script G α) := Σ s : Bool, SidePin p s

private def boolIndex (X : Bool → Type) : (Σ s, X s) ≃ X false ⊕ X true where
  toFun
    | ⟨false, x⟩ => .inl x
    | ⟨true, x⟩ => .inr x
  invFun
    | .inl x => ⟨false, x⟩
    | .inr x => ⟨true, x⟩
  left_inv := by rintro ⟨_|_, _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def toEnds (p : Order.Script G α) : SourcePin p ≃ p.drawing.diagram.End :=
  (boolIndex (SidePin p)).trans ((p.left.enum.full.sumCongr (.refl _)).sumCongr
    (p.right.enum.full.sumCongr (.refl _)))

include H in
theorem unit_lt (e : G.E) (j : Fin (G.width e)) : j.val / u < G.width e / u := by
  apply (Nat.div_lt_iff_lt_mul H.pos).mpr
  rw [Nat.div_mul_cancel (H.width e)]
  exact j.isLt

def unitIndex (e : G.E) (j : Fin (G.width e)) : Fin U.cap :=
  ⟨j.val / u, (H.unit_lt e j).trans_le (H.bound e)⟩

def outer (v : G.V) (s : Bool) (j : Fin (Names.extSize p v s)) : U.scheme.Pin r :=
  ⟨H.exterior v s, ⟨j.val, by rw [(H.exterior_info v s).1]; exact j.isLt⟩⟩

def inner (s : Bool) (e : G.E) (j : Fin (G.width e)) : U.scheme.Pin r :=
  ⟨H.unit s e (H.unitIndex e j), ⟨j.val % u, by
    rw [(H.unit_info s e (H.unitIndex e j) (H.unit_lt e j)).1]
    exact Nat.mod_lt _ H.pos⟩⟩

def put : SourcePin p → U.scheme.Pin r
  | ⟨s, .inl ⟨v, j⟩⟩ => H.outer v s j
  | ⟨s, .inr ⟨e, j⟩⟩ => H.inner s e j

theorem put_dir (q : SourcePin p) : U.scheme.direction r (H.put q).1 = q.1 := by
  rcases q with ⟨s, ⟨v, j⟩ | ⟨e, j⟩⟩
  · exact (H.exterior_info v s).2.1
  · exact (H.unit_info s e _ (H.unit_lt e j)).2.1

private theorem injective : Function.Injective H.put := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have ht : s = t := (H.put_dir ⟨s, i⟩).symm.trans (h ▸ H.put_dir ⟨t, j⟩)
  subst t
  have hv := congrArg (fun p => p.1.1) h
  have hk := congrArg (fun p => p.1.2) h
  have ho := congrArg (fun p => p.2.val) h
  rcases i with ⟨v, i⟩|⟨e, i⟩ <;> rcases j with ⟨w, j⟩|⟨f, j⟩
  · have he : v = w := H.vertex.injective hv
    subst w
    have hi : i = j := Fin.ext ho
    rw [hi]
  · cases U.ix.injective hk
  · cases U.ix.injective hk
  · have hkey := Prod.mk.inj (Option.some.inj (Prod.mk.inj (U.ix.injective hk)).2)
    have he : e = f := N.unique s _ _ (H.vertex.injective hv) hkey.1
    subst f
    have hdiv : i.val / u = j.val / u := congrArg Fin.val hkey.2
    change i.val % u = j.val % u at ho
    have hij : i = j := Fin.ext (by
      rw [← Nat.mod_add_div i.val u, ho, hdiv, Nat.mod_add_div])
    rw [hij]

omit [Field F] in
private theorem pin_ext {x y : U.scheme.Pin r} (h : x.1 = y.1) (hv : x.2.val = y.2.val) : x = y :=
  Sigma.ext h ((Fin.heq_ext_iff (congrArg (U.scheme.width r) h)).mpr hv)

private theorem surjective : Function.Surjective H.put := by
  rintro ⟨q, j⟩
  rcases H.classify q (.inl (Nat.zero_lt_of_lt j.isLt)) with ⟨v, s, rfl⟩|⟨s, e, i, hi, rfl⟩
  · let k : Fin (Names.extSize p v s) := ⟨j.val, lt_of_lt_of_eq j.isLt (H.exterior_info v s).1⟩
    exact ⟨⟨s, .inl ⟨v, k⟩⟩, pin_ext rfl rfl⟩
  · have hj : j.val < u := lt_of_lt_of_eq j.isLt (H.unit_info s e i hi).1
    let k : Fin (G.width e) := ⟨u * i.val + j.val, by
      have h := Nat.mul_le_mul_right u hi
      rw [Nat.div_mul_cancel (H.width e), Nat.succ_mul, mul_comm i.val] at h
      omega⟩
    have hk : H.unitIndex e k = i := Fin.ext (by
      change (u * i.val + j.val) / u = i.val
      rw [Nat.mul_add_div H.pos, Nat.div_eq_of_lt hj, add_zero])
    refine ⟨⟨s, .inr ⟨e, k⟩⟩, pin_ext (congrArg (H.unit s e) hk) ?_⟩
    change (u * i.val + j.val) % u = j.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

def ends : p.drawing.diagram.End ≃ U.scheme.Pin r :=
  (toEnds p).symm.trans (Equiv.ofBijective _ ⟨H.injective, H.surjective⟩)

theorem at_end (q : SourcePin p) : H.ends (toEnds p q) = H.put q := by
  rw [ends, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem directed_end (q : p.drawing.diagram.End) : U.scheme.direction r (H.ends q).1 = q.isRight := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end, H.put_dir]
  cases s <;> rfl

theorem owner (q : p.drawing.diagram.End) : (H.ends q).1.1 = H.vertex (p.drawing.diagram.station q) := by
  obtain ⟨⟨s, q⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end]
  rcases q with ⟨v, j⟩|⟨e, j⟩
  · cases s
    · exact congrArg H.vertex ((p.source.owner G.width (.inl (p.left.enum.get v j))).trans
        (p.left.enum.owner v j)).symm
    · exact congrArg H.vertex ((p.target.owner G.width (.inl (p.right.enum.get v j))).trans
        (p.right.enum.owner v j)).symm
  · cases s
    · exact congrArg H.vertex (p.drawing.source ⟨e, j⟩).symm
    · exact congrArg H.vertex (p.drawing.target ⟨e, j⟩).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

abbrev Policy (F α A : Type) := List Bool → List Bool → (A → Option α) → F
variable {F α A B : Type} [Field F]

def operation (p : Program F α) (xs : List A) : Policy F α A :=
  fun x y f => if ∀ i ∈ xs, f i ≠ none then p x y (xs.filterMap f) else 0

def tests (s : Set (A × A)) : Policy F α A :=
  fun _ _ f => if ∀ i ∈ s, f i.1 ≠ none ∧ f i.1 = f i.2 then 1 else 0

theorem operation_reindex (p : Program F α) (xs : List A) (g : A → B) (f : B → Option α)
    (x y : List Bool) :
    operation p (xs.map g) x y f = operation p xs x y (f ∘ g) := by
  simp only [operation, List.forall_mem_map, List.filterMap_map, Function.comp_apply]

theorem operation_congr (p : Program F α) (xs : List A) (x y : List Bool)
    (f g : A → Option α) (h : ∀ i ∈ xs, f i = g i) :
    operation p xs x y f = operation p xs x y g := by
  have ht : (∀ i ∈ xs, f i ≠ none) ↔ ∀ i ∈ xs, g i ≠ none :=
    forall₂_congr fun i hi => by rw [h i hi]
  simp only [operation, ht, List.filterMap_congr h]

private theorem test_cons (a b : α) (l : List α) (x y : List Bool) :
    checkPairs x y (a :: b :: l) = if a = b then checkPairs (F := F) x y l else 0 := by
  by_cases h : a = b <;> simp [checkPairs, equalPairs, h]

private theorem op_cons (a b : A) (l : List A) (x y : List Bool) (f : A → Option α) :
    operation checkPairs (a :: b :: l) x y f =
      if f a ≠ none ∧ f a = f b then operation (F := F) checkPairs l x y f else 0 := by
  unfold operation
  simp only [List.forall_mem_cons, List.filterMap_cons]
  cases f a <;> cases f b <;> simp [test_cons]
  split_ifs <;> simp_all

theorem operation_pairs (l : List (A × A)) :
    operation (F := F) (α := α) checkPairs (pairs l) = tests {i | i ∈ l} := by
  funext x y f
  induction l with
  | nil => simp [pairs, operation, tests, checkPairs, equalPairs]
  | cons p l ih =>
    change operation checkPairs (p.1 :: p.2 :: pairs l) x y f = _
    rw [op_cons, ih]
    simp only [tests, Set.mem_ofPred_eq, List.forall_mem_cons, ite_and]
    congr!

theorem reindex_pairs (l : List (A × A)) (id : A → B) :
    operation (F := F) (α := α) checkPairs ((pairs l).map id) =
      tests {i | ∃ j ∈ l, Prod.map id id j = i} := by
  have h : (pairs l).map id = pairs (l.map (Prod.map id id)) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (fun xs => id a.1 :: id a.2 :: xs) ih
  rw [h, operation_pairs]
  simp only [List.mem_map]

def policy {a b : Wire} {G : Bundled F a b} (p : Script G α) (lane : G.E → A) (v : G.V) :=
  operation (p.program v) ((p.reads v).map lane)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

structure Arc (α A X : Type) where
  key : A
  side : Bool → X
  width : ℕ
  decoder : Decoder α

variable {F α A X : Type} [Field F] {a b : Wire} {G : Bundled F a b} {d : ℕ}

def touches (G : Bundled F a b) (v : G.V) (e : G.E) : Prop := G.src e = v ∨ G.dst e = v

omit [Field F] in
theorem touches_side (G : Bundled F a b) (s : Bool) (e : G.E) : touches G (side G s e) e := by
  cases s <;> simp [touches, side]

def Unique (G : Bundled F a b) (lane : G.E → A) :=
  ∀ v e f, touches G v e → touches G v f → lane e = lane f → e = f

def Unique.names (lane : G.E → A) (h : Unique G lane) (near : G.V → G.V → B d) : Names G A d :=
  ⟨lane, fun s i j he => h _ i j (touches_side _ s i) (he ▸ touches_side _ s j), near⟩

def arc (p : Script G α) (lane : G.E → A) (name : G.V → X) (e : G.E) : Arc α A X :=
  ⟨lane e, fun s => name (side G s e), G.width e, p.signal e⟩

def cloud (p : Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :=
  arc p lane name '' {e | touches G v e}

def lookup (s : Set (Arc α A X)) (k : A) :=
  if h : ∃ c ∈ s, c.key = k then some h.choose else none

theorem lookup_at {s : Set (Arc α A X)} (h : Set.InjOn Arc.key s) {c : Arc α A X} (hc : c ∈ s) :
    lookup s c.key = some c := by
  have he : ∃ a ∈ s, a.key = c.key := ⟨c, hc, rfl⟩
  rw [lookup, dite_eq_left he, h he.choose_spec.1 hc he.choose_spec.2]

theorem lookup_mem {s : Set (Arc α A X)} {c : Arc α A X} {k} (h : lookup s k = some c) :
    c ∈ s ∧ c.key = k := by
  unfold lookup at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def printStar (v : X) (s : Set (Arc α A X)) (near : X → X → B d)
    (ext : Bool → ℕ) (policy : Policy F α A) : Star F A d where
  ext := ext
  link b k := (lookup s k).bind fun c =>
    if c.side b = v then some (near v (c.side (!b)), c.width) else none
  value x y r :=
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ v)) k)
    if ∀ c ∈ s, c.side false = v → f c.key ≠ none then policy x y f else 0

theorem star_eq (N : Names G A d) (p : Script G α) (v : G.V) (name : G.V → X)
    (hu : Unique G N.lane)
    (hd : ∀ e, touches G v e → ∀ b, name (side G b e) = name v → side G b e = v)
    (near : X → X → B d)
    (hn : ∀ b e, side G b e = v → near (name v) (name (side G (!b) e)) = N.target b e) :
    N.star p v = printStar (name v) (cloud p N.lane name v) near
      (Names.extSize p v) (policy p N.lane v) := by
  let s := cloud p N.lane name v
  let t := arc p N.lane name
  have inj : Set.InjOn Arc.key s := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    rw [hu v e f he hf h]
  have atKey (e) (he : touches G v e) : lookup s (N.lane e) = some (t e) :=
    lookup_at inj ⟨e, he, rfl⟩
  have side_eq (e) (he : touches G v e) (b) : (t e).side b = name v ↔ side G b e = v :=
    ⟨hd e he b, congrArg name⟩
  unfold Names.star printStar
  congr 1
  · funext b k
    change (N.resident v b k).map _ = (lookup s k).bind _
    cases he : N.resident v b k with
    | some e =>
      obtain ⟨hq, rfl⟩ := N.resident_spec he
      have hv : touches G v e := hq ▸ touches_side G b e
      rw [atKey _ hv, Option.bind_some, ite_eq_left ((side_eq _ hv b).mpr hq)]
      simp only [Option.map_some, t, arc, hn b e hq]
    | none =>
      cases hk : lookup s k with
      | none => rfl
      | some q =>
        obtain ⟨⟨e, hv, rfl⟩, rfl⟩ := lookup_mem hk
        have hx : (t e).side b ≠ name v := by
          intro h
          have hv' := (side_eq _ hv _).mp h
          have := N.resident_at b e
          change N.resident v b (N.lane e) = none at he
          rw [hv', he] at this
          contradiction
        exact (ite_eq_right hx).symm
  · funext x y r
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ name v)) k)
    let g e := p.signal e (r (decide (G.src e ≠ v)) (N.lane e))
    have hf (e) (he : touches G v e) : f (N.lane e) = g e := by
      unfold f
      rw [atKey _ he, Option.bind_some]
      simp only [ne_eq, side_eq e he]
      rfl
    have hc : (∀ c ∈ s, c.side false = name v → f c.key ≠ none) ↔
        ∀ e, G.src e = v → g e ≠ none := by
      constructor
      · intro h e he
        rw [← hf e (.inl he)]
        exact h (t e) ⟨e, .inl he, rfl⟩ (congrArg name he)
      · rintro h _ ⟨e, he, rfl⟩ ht
        exact (hf e he).symm ▸ h e (hd e he _ ht)
    change p.localValue v x y g =
      if ∀ c ∈ s, c.side false = name v → f c.key ≠ none then policy p N.lane v x y f else 0
    have hv := operation_congr (p.program v) (p.reads v) x y (f ∘ N.lane) g
      (fun i hi => hf i (p.incident _ _ hi))
    simp only [hc, policy, operation_reindex, hv]
    simp only [Script.localValue, operation, ite_and]
    congr!

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F X Y A α I V : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b} {T : Trie V d}

abbrev legs (d : ℕ) := (d + 1) + (d + 1)
abbrev Layer (A : Type) (d : ℕ) := A × Fin (legs d + 1)
abbrev Branch (X : Type) (d : ℕ) := X → X → Fin (d + 1) → Address d

def root : Node X d → X := Sum.elim id Prod.fst

def lift (f : X → Y) : Node X d → Node Y d := Sum.map f (Prod.map f id)

theorem lift_eq {f : X → Y} {u v : Node X d} (h : f (root u) = f (root v) → root u = root v)
    (he : lift f u = lift f v) : u = v := by
  rcases u with u|⟨u, i⟩ <;> rcases v with v|⟨v, j⟩
  · exact congrArg Sum.inl (h (Sum.inl.inj he))
  · cases he
  · cases he
  · obtain ⟨hu, hi⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact congrArg Sum.inr (Prod.ext (h hu) hi)

namespace Arc
variable (c : Arc α A X) (w : Branch X d)

def branch (s : Bool) (j : Fin (d + 1)) : Relay X d :=
  (c.side s, j, w (c.side s) (c.side (!s)) j)

def via := Fin.append (c.branch w false) (fun j => c.branch w true j.rev)

def endAt (i : Fin (legs d + 1)) : Bool → Node X d
  | false => Fin.cases (.inl (c.side false)) (fun j => .inr (c.via w j)) i
  | true => Fin.lastCases (.inl (c.side true)) (fun j => .inr (c.via w j)) i

def hop (u : ℕ) (i : Fin (legs d + 1)) : Arc α (Layer A d) (Node X d) :=
  ⟨(c.key, i), c.endAt w i, Diagram.padWidth u c.width, Order.Decoder.pad u c.width c.decoder⟩

end Arc

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)

def layer (i : (H.pad u).route.Hop) : Layer A d := (lane i.1, i.2)

theorem via_root (e : G.E) (i : Fin (legs d)) :
    touches G ((H.pad u).route.via e i).1 e := by
  induction i using Fin.addCases
  · simp only [Fin.append_left]; exact .inl rfl
  · simp only [Fin.append_right]; exact .inr rfl

variable [Field F]

theorem end_root (s : Bool) (i : (H.pad u).route.Hop) :
    touches G (root (side (H.pad u).route.net s i)) i.1 := by
  obtain ⟨e, j⟩ := i
  cases s
  · induction j using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact via_root H u e j
  · change touches G (root ((H.pad u).route.dst ⟨e, j⟩)) e
    induction j using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last]; exact .inr rfl
    | cast j => simp only [Routes.dst, Fin.lastCases_castSucc]; exact via_root H u e j

theorem contact_root {v : Node G.V d} {i : (H.pad u).route.Hop}
    (h : touches (H.pad u).route.net v i) : touches G (root v) i.1 := by
  rcases h with rfl | rfl
  · exact end_root H u false i
  · exact end_root H u true i

theorem unique_layer (hu : Unique G lane) : Unique (H.pad u).route.net (layer H u lane) := by
  rintro v ⟨e, i⟩ ⟨f, j⟩ he hf eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  have heq : e = f := hu _ _ _ (contact_root H u he) (contact_root H u hf) h₁
  subst f
  exact congrArg (Sigma.mk e) h₂

variable (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

def Follows (e : G.E) : Prop :=
  ∀ s, w (name (side G s e)) (name (side G (!s) e)) =
    T.address (H.site (side G s e)).1 (H.site (side G (!s) e)).1

omit [Field F] in
theorem map_via (e : G.E) (h : Follows H name w e) (i : Fin (legs d)) :
    Prod.map name id ((H.pad u).route.via e i) = (arc p lane name e).via w i := by
  unfold Follows at h
  induction i using Fin.addCases
  all_goals simp only [Arc.via, Fin.append_left, Fin.append_right, Arc.branch, arc, h]
  all_goals rfl

theorem map_end (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) (s : Bool) :
    lift name (side (H.pad u).route.net s ⟨e, i⟩) = (arc p lane name e).endAt w i s := by
  cases s
  · induction i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Sum.inr (map_via H u lane p name w e h j)
  · change lift name ((H.pad u).route.dst ⟨e, i⟩) = _
    induction i using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last, Arc.endAt]; rfl
    | cast j =>
      simp only [Routes.dst, Fin.lastCases_castSucc, Arc.endAt]
      exact congrArg Sum.inr (map_via H u lane p name w e h j)

theorem map_arc (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) :
    arc ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) ⟨e, i⟩ =
      (arc p lane name e).hop w u i := by
  apply congrArg₂ (fun side dec => Arc.mk (lane e, i) side (Diagram.padWidth u (G.width e)) dec)
  · exact funext (map_end H u lane p name w e h i)
  · exact p.signal_pad u e

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def Same (name : G.V → X) (v : G.V) :=
  ∀ e, touches G v e → ∀ s, name (side G s e) = name v → side G s e = v

omit [Field F] in
theorem Same.ends {name : G.V → X} {v q : G.V} (h : Same name v)
    (e : G.E) (hv : touches G v e) (hq : touches G q e) (he : name q = name v) : q = v := by
  rcases hq with rfl | rfl
  · exact h e hv false he
  · exact h e hv true he

def channels (z : Node X d) (w : Branch X d) (u : ℕ) (s : Set (Arc α A X)) :=
  {c | ∃ a ∈ s, ∃ i, a.hop w u i = c ∧ (c.side false = z ∨ c.side true = z)}

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

theorem reflect_end (v : Node G.V d) (hs : Same name (root v))
    (e : G.E) (he : touches G (root v) e) (i : Fin (legs d + 1)) (b : Bool)
    (hh : lift name (side (H.pad u).route.net b ⟨e, i⟩) = lift name v) :
    side (H.pad u).route.net b ⟨e, i⟩ = v :=
  lift_eq (hs.ends e he (end_root H u b ⟨e, i⟩)) hh

theorem same_layer (v : Node G.V d) (hs : Same name (root v)) :
    Same (G := (H.pad u).route.net) (lift name) v := by
  rintro ⟨e, i⟩ he b hh
  exact reflect_end H u name v hs e (contact_root H u he) i b hh

theorem routed_cloud (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    cloud ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) v =
      channels (lift name v) w u (cloud p lane name (root v)) := by
  ext c
  constructor
  · rintro ⟨⟨e, i⟩, he, rfl⟩
    have h := contact_root H u he
    refine ⟨_, ⟨e, h, rfl⟩, i, (map_arc H u lane p name w e (hf e h) i).symm, ?_⟩
    exact he.imp (congrArg (lift name)) (congrArg (lift name))
  · rintro ⟨_, ⟨e, he, rfl⟩, i, rfl, h⟩
    have heq := map_arc H u lane p name w e (hf e he) i
    refine ⟨⟨e, i⟩, ?_, heq⟩
    rw [← heq] at h
    exact h.imp (reflect_end H u name v hs e he i false) (reflect_end H u name v hs e he i true)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def endpoint (x : X) (s : Set (Arc α A X)) (i : A) : Layer A d :=
  (i, if ∃ c ∈ s, c.key = i ∧ c.side false = x then 0 else Fin.last _)

def through (x : Relay X d) (w : Branch X d) (s : Set (Arc α A X)) :
    Set (Layer A d × Layer A d) :=
  {p | ∃ c ∈ s, ∃ i, c.via w i = x ∧ ((c.key, i.castSucc), (c.key, i.succ)) = p}

def routePolicy (x : Node X d) (w : Branch X d) (s : Set (Arc α A X))
    (p : Policy F α A) : Policy F α (Layer A d) :=
  match x with
  | .inl v => fun l r f => p l r (f ∘ endpoint v s)
  | .inr v => tests (through v w s)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

omit [Field F] in
private theorem endpoint_eq (hu : Unique G lane) (v : G.V) (hs : Same name v)
    (e : G.E) (he : touches G v e) :
    layer H u lane (Script.endpoint (H.pad u).route v e) =
      endpoint (name v) (cloud p lane name v) (lane e) := by
  have eq : (∃ c ∈ cloud p lane name v, c.key = lane e ∧ c.side false = name v) ↔ G.src e = v := by
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hk, hp⟩
      rw [hu _ _ _ hi he hk] at hp
      exact hs e he false hp
    · intro h
      exact ⟨_, ⟨e, he, rfl⟩, rfl, congrArg name h⟩
  unfold endpoint Script.endpoint
  simp only [eq]
  split_ifs <;> rfl

omit [Field F] in
private theorem through_eq (v : Relay G.V d) (hs : Same name v.1)
    (hf : ∀ e, touches G v.1 e → Follows H name w e) :
    {i | ∃ j ∈ Script.matched (H.pad u).route v, Prod.map (layer H u lane) (layer H u lane) j = i} =
      through (Prod.map name id v) w (cloud p lane name v.1) := by
  ext i
  constructor
  · rintro ⟨_, hh, rfl⟩
    obtain ⟨⟨e, j⟩, hj, rfl⟩ := List.mem_map.mp hh
    have he : (H.pad u).route.via e j = v := by simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hv : touches G v.1 e := by rw [← he]; apply via_root
    exact ⟨_, ⟨e, hv, rfl⟩, j, (map_via H u lane p name w e (hf e hv) j).symm.trans
      (congrArg (Prod.map name id) he), rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, j, hj, rfl⟩
    have e' := (map_via H u lane p name w e (hf e he) j).trans hj
    have eq : (H.pad u).route.via e j = v := Prod.ext
      (hs.ends e he (via_root H u e j) (congrArg Prod.fst e')) (congrArg (fun t : Relay X d => t.2) e')
    refine ⟨Script.ends (H.pad u).route ⟨e, j⟩, List.mem_map_of_mem ?_, rfl⟩
    simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using eq

theorem policy_routed (hu : Unique G lane) (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    policy ((p.pad u).route (H.pad u).route) (layer H u lane) v =
      routePolicy (lift name v) w (cloud p lane name (root v)) (policy p lane (root v)) := by
  cases v with
  | inl v =>
    have eq : ((p.reads v).map (Script.endpoint (H.pad u).route v)).map (layer H u lane) =
        ((p.reads v).map lane).map (endpoint (name v) (cloud p lane name v)) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun i hi => endpoint_eq H u lane p name hu v hs i (p.incident _ _ hi))
    funext x y f
    change operation (p.program v) (((p.reads v).map (Script.endpoint (H.pad u).route v)).map _) x y f = _
    rw [eq, operation_reindex]
    rfl
  | inr v =>
    change operation checkPairs ((pairs (Script.matched (H.pad u).route v)).map (layer H u lane)) = _
    rw [reindex_pairs, through_eq H u lane p name w v hs hf]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end
end
