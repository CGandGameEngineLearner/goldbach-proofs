import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M02WireBasic

/-!
`Ready` instances, subtype/Option cost rules, and `decode?` for `FlatsIndstepDeployApiV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Wire/Bus.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open Conjectures.Bsd.ShaFlatsIndstepV1

variable {σ ι α β : Type} [Bus α] [Bus β] {D : Deck σ} {k : ℕ}

lemma ReadyAux.test [Ready α] :
    Gates (Valid α) (1024 * width α) := by
  have h1 := CostAux.map
    (CostAux.pair (CostAux.own (Bus.Pin α → Bool))
      (CostAux.const (.own (Bus.Pin α → Bool)) (True, True)))
    (Ready.step (α := α))
  have h2 : Gates (fun u => (updated α u (True, True)).1) (1024 * width α) :=
    CostAux.le (CostAux.fst h1) (by omega)
  simpa [updated] using h2

lemma tally_zero [Finite ι] : tally (fun _ : ι => 0) = 0 := by
  cases nonempty_fintype ι
  simp [tally_eq]

lemma ReadyAux.empty [IsEmpty (Bus.Pin α)] : Ready α := by
  constructor
  by_cases h : Nonempty α
  · have hv : ∀ u, Valid α u := fun u => ⟨h.some, Subsingleton.elim ..⟩
    rw [show updated α = fun _ p => p by funext u p; simp [updated, hv]]
    exact CostAux.le (CostAux.snd (CostAux.own _)) (Nat.zero_le _)
  · have hv : ∀ u, ¬Valid α u := fun u ⟨a, _⟩ => h ⟨a⟩
    rw [show updated α = fun _ p => (False, p.2) by funext u p; simp [updated, hv]]
    exact CostAux.le
      (CostAux.pair (CostAux.const _ False) (CostAux.snd (CostAux.snd (CostAux.own _))))
      (Nat.zero_le _)

lemma ReadyAux.of_test [Finite (Bus.Pin α)]
    (h : Gates (Valid α) (64 * width α)) : Ready α := by
  cases isEmpty_or_nonempty (Bus.Pin α)
  · exact ReadyAux.empty
  have hp : 1 ≤ width α := Nat.card_pos
  cases nonempty_fintype (Bus.Pin α)
  constructor
  let D0 := Deck.own ((Bus.Pin α → Bool) × (Prop × Prop))
  have hu : Cost D0 (fun p => p.1) 0 := CostAux.fst (CostAux.own _)
  have hp1 : Cost D0 (fun p => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own _))
  have hp2 : Cost D0 (fun p => p.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own _))
  have hv : Cost D0 (fun p => Valid α p.1) (0 + 64 * width α) := CostAux.map hu h
  have hc1 : Cost D0 (fun p => p.2.1 ∧ Valid α p.1) ((0 + (0 + 64 * width α)) + 1) :=
    CostAux.map (CostAux.pair hp1 hv) GatesAux.andProp
  have hfeq : Cost D0 (fun p i => p.1 i = false) (∑ _i : Bus.Pin α, (2 * width Bool)) :=
    CostAux.pi fun i => by
      have h1 := CostAux.map (CostAux.pair (CostAux.eval hu i) (CostAux.const D0 false))
        GatesAux.eq_pin
      exact CostAux.le h1 (by omega)
  have hall : Cost D0 (fun p => ∀ i, p.1 i = false)
      ((∑ _i : Bus.Pin α, (2 * width Bool)) + Nat.card (Bus.Pin α)) :=
    CostAux.map hfeq GatesAux.allFin
  have hc2 : Cost D0 (fun p => p.2.2 ∧ ∀ i, p.1 i = false)
      ((0 + ((∑ _i : Bus.Pin α, (2 * width Bool)) + Nat.card (Bus.Pin α))) + 1) :=
    CostAux.map (CostAux.pair hp2 hall) GatesAux.andProp
  have htot := CostAux.pair hc1 hc2
  have hle : ((0 + (0 + 64 * width α)) + 1) +
      ((0 + ((∑ _i : Bus.Pin α, (2 * width Bool)) + Nat.card (Bus.Pin α))) + 1) ≤
      1024 * width α := by
    rw [width_bool]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    change (0 + (0 + 64 * width α) + 1) + (0 + (width α * (2 * 1) + width α) + 1) ≤ 1024 * width α
    omega
  exact CostAux.le htot hle

lemma ReadyAux.full [Finite (Bus.Pin α)] (h : ∀ u, Valid α u) : Ready α :=
  ReadyAux.of_test (by
    rw [show Valid α = fun _ => True by ext; simp [h]]
    exact CostAux.le (CostAux.const _ True) (Nat.zero_le _))

instance readyBool : Ready Bool :=
  ReadyAux.full (fun u => ⟨u (), funext (fun | () => rfl)⟩)

instance readyProp : Ready Prop := by
  apply ReadyAux.full
  intro u
  refine ⟨u (), ?_⟩
  funext i; cases i
  change @decide (u () = true) (Classical.propDecidable _) = _
  simp

instance readyUnit : Ready Unit :=
  letI : IsEmpty (Bus.Pin Unit) := inferInstanceAs (IsEmpty Empty)
  ReadyAux.empty

lemma ReadyAux.equiv {δ : Type} (e : δ ≃ α) [Ready α] :
    @Ready δ (Bus.equiv e) := by
  let _ : Bus δ := Bus.equiv e
  have hv : Valid δ = Valid α := by
    ext u; constructor
    · rintro ⟨d, rfl⟩; exact ⟨e d, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, congrArg Bus.send (e.apply_symm_apply a)⟩
  constructor
  unfold updated
  rw [hv]
  exact Ready.step (α := α)

instance readyProd [Finite (Bus.Pin α)] [Finite (Bus.Pin β)] [Ready α] [Ready β] :
    Ready (α × β) := by
  let S := (Bus.Pin (α × β) → Bool) × (Prop × Prop)
  let f (p : S) :=
    updated α (fun i => p.1 (Sum.inl i))
      (updated β (fun j => p.1 (Sum.inr j)) p.2)
  constructor
  let D0 := Deck.own S
  have hu : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hp : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have huL : Cost D0 (fun (p : S) (i : Bus.Pin α) => p.1 (Sum.inl i)) 0 := by
    have h := CostAux.pi' (D := D0) (fun (p : S) (i : Bus.Pin α) => p.1 (Sum.inl i)) (fun _ => 0)
      (fun i => CostAux.eval hu (Sum.inl i))
    rwa [tally_zero] at h
  have huR : Cost D0 (fun (p : S) (j : Bus.Pin β) => p.1 (Sum.inr j)) 0 := by
    have h := CostAux.pi' (D := D0) (fun (p : S) (j : Bus.Pin β) => p.1 (Sum.inr j)) (fun _ => 0)
      (fun j => CostAux.eval hu (Sum.inr j))
    rwa [tally_zero] at h
  have hB : Cost D0 (fun p : S => updated β (fun j => p.1 (Sum.inr j)) p.2) (1024 * width β) :=
    CostAux.le (CostAux.map (CostAux.pair huR hp) (Ready.step (α := β))) (by omega)
  have hA : Cost D0 f (1024 * width (α × β)) := by
    have h1 := CostAux.map (CostAux.pair huL hB) (Ready.step (α := α))
    exact CostAux.le h1 (by rw [width_prod]; omega)
  apply CostAux.congr hA
  rintro ⟨u, p⟩
  apply Prod.ext
  · apply propext
    constructor
    · rintro ⟨⟨h, b, hb⟩, a, ha⟩
      exact ⟨h, (a, b), funext (fun | .inl i => congrFun ha i | .inr j => congrFun hb j)⟩
    · rintro ⟨h, ⟨a, b⟩, rfl⟩; exact ⟨⟨h, b, rfl⟩, a, rfl⟩
  · apply propext
    exact ⟨fun ⟨⟨h, hb⟩, ha⟩ => ⟨h, fun | .inl i => ha i | .inr j => hb j⟩,
      fun ⟨h, hz⟩ => ⟨⟨h, fun _ => hz _⟩, fun _ => hz _⟩⟩

instance readyPi {A : ι → Type} [∀ i, Bus (A i)] [∀ i, Ready (A i)] [Finite ι]
    [∀ i, Finite (Bus.Pin (A i))] : Ready (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  let S := (Bus.Pin (∀ i, A i) → Bool) × (Prop × Prop)
  let D0 := Deck.own S
  let f (s : Finset ι) (u : Bus.Pin (∀ i, A i) → Bool) (p : Prop × Prop) :=
    (p.1 ∧ ∀ i ∈ s, Valid (A i) (fun j => u ⟨i, j⟩),
     p.2 ∧ ∀ i ∈ s, ∀ j, u ⟨i, j⟩ = false)
  have h (s : Finset ι) :
      Gates (fun p : S => f s p.1 p.2) (1024 * ∑ i ∈ s, width (A i)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show f ∅ = fun _ p => p by funext u p; simp [f]]
      exact CostAux.le (CostAux.snd (CostAux.own S)) (Nat.zero_le _)
    | @insert i s hi ih =>
      have hu : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
      have hui : Cost D0 (fun (p : S) (j : Bus.Pin (A i)) => p.1 ⟨i, j⟩) 0 := by
        have h1 := CostAux.pi' (D := D0) (fun (p : S) (j : Bus.Pin (A i)) => p.1 ⟨i, j⟩) (fun _ => 0)
          (fun j => CostAux.eval hu ⟨i, j⟩)
        rwa [tally_zero] at h1
      have q1 := CostAux.map (CostAux.pair hui ih) (Ready.step (α := A i))
      have q : Gates (fun p : S =>
          updated (A i) (fun j => p.1 ⟨i, j⟩) (f s p.1 p.2))
          (1024 * ∑ j ∈ insert i s, width (A j)) :=
        CostAux.le q1 (by rw [Finset.sum_insert hi]; omega)
      exact CostAux.congr q (by simp [f, updated, and_assoc, and_comm, and_left_comm])
  constructor
  rw [width_pi, tally_eq]
  apply CostAux.congr (h Finset.univ)
  rintro ⟨u, p⟩
  have hv : Valid (∀ i, A i) u ↔ ∀ i, Valid (A i) (fun j => u ⟨i, j⟩) := by
    constructor
    · rintro ⟨a, rfl⟩ i; exact ⟨a i, rfl⟩
    · intro hh
      choose a ha using hh
      exact ⟨a, funext fun ⟨i, j⟩ => congrFun (ha i) j⟩
  have hz : (∀ i, u i = false) ↔ (∀ i j, u ⟨i, j⟩ = false) :=
    ⟨fun h _ _ => h _, fun h ⟨i, j⟩ => h i j⟩
  simp [f, updated, hv, hz]

section Subtype
variable {p : α → Prop}

lemma width_subtype : width {a // p a} = width α := rfl

lemma GatesAux.val : Gates (@Subtype.val _ p) 0 :=
  CostAux.own {a // p a}

lemma CostAux.subtype {x : σ → α} (hp : ∀ s, p (x s)) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hp s⟩ : {a // p a})) k := h

end Subtype

section Option

lemma width_option [Finite (Bus.Pin α)] : width (Option α) = width α + 1 :=
  Finite.card_option

lemma GatesAux.someOpt : Gates (@some α) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inr ⟨true, rfl⟩
  · exact .inl ⟨i, rfl⟩

lemma GatesAux.isSome : Gates (fun x : Option α => x.isSome) 0 :=
  CostAux.zero_bool.mpr (.inl ⟨none, funext (by intro x; cases x <;> rfl)⟩)

lemma CostAux.get {x : σ → Option α} (hp : ∀ s, (x s).isSome) (h : Cost D x k) :
    Cost D (fun s => (x s).get (hp s)) k := by
  apply MakesAux.restrict h
  rintro _ ⟨i, rfl⟩
  refine ⟨some i, funext fun s => ?_⟩
  suffices ∀ a : Option α, ∀ h, Bus.send a (some i) = Bus.send (a.get h) i from this _ _
  rintro (_ | a)
  · simp
  intro; rfl

lemma GatesAux.getD [Finite (Bus.Pin α)] :
    Gates (fun p : Option α × α => p.1.getD p.2) (4 * width α) := by
  let S := Option α × α
  let D0 := Deck.own S
  have hp : Cost D0 (fun p : S => p.1.isSome = true) 0 :=
    CostAux.map (CostAux.map (CostAux.fst (CostAux.own S)) GatesAux.isSome) GatesAux.true_eq
  have ha : Cost (deckPull D0 Subtype.val)
      (fun t : {p : S // p.1.isSome = true} => t.1.1.get t.2) 0 :=
    CostAux.get (fun t => t.2) (CostAux.pull (CostAux.fst (CostAux.own S)) Subtype.val)
  have hb : Cost (deckPull D0 Subtype.val)
      (fun t : {p : S // ¬(p.1.isSome = true)} => t.1.2) 0 :=
    CostAux.pull (CostAux.snd (CostAux.own S)) Subtype.val
  have h := CostAux.ditePin (fun (p : S) (h : p.1.isSome = true) => p.1.get h)
    (fun (p : S) _ => p.2) hp ha hb
  exact CostAux.congr (CostAux.le h (by omega)) (by rintro ⟨_ | a, b⟩ <;> rfl)

instance readyOption [Finite (Bus.Pin α)] [Ready α] : Ready (Option α) := by
  constructor
  let S := (Bus.Pin (Option α) → Bool) × (Prop × Prop)
  let D0 := Deck.own S
  have hu : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hnone : Cost D0 (fun p : S => p.1 none) 0 := CostAux.eval hu none
  have hsome : Cost D0 (fun (p : S) (i : Bus.Pin α) => p.1 (some i)) 0 := by
    have h1 := CostAux.pi' (D := D0) (fun (p : S) (i : Bus.Pin α) => p.1 (some i)) (fun _ => 0)
      (fun i => CostAux.eval hu (some i))
    rwa [tally_zero] at h1
  let q : S → Prop × Prop := fun p => updated α (fun i => p.1 (some i)) (True, True)
  have hq : Cost D0 q (1024 * width α) :=
    CostAux.le (CostAux.map (CostAux.pair hsome (CostAux.const D0 (True, True))) (Ready.step (α := α)))
      (by omega)
  let D1 := deckAdd D0 q
  have hq1 : Cost D1 (fun p : S => (q p).1) 0 := CostAux.fst (CostAux.last D0 q)
  have hq2 : Cost D1 (fun p : S => (q p).2) 0 := CostAux.snd (CostAux.last D0 q)
  have hp1 : Cost D1 (fun p : S => p.2.1) 0 :=
    CostAux.weaken (CostAux.fst (CostAux.snd (CostAux.own S))) q
  have hp2 : Cost D1 (fun p : S => p.2.2) 0 :=
    CostAux.weaken (CostAux.snd (CostAux.snd (CostAux.own S))) q
  have hn1 : Cost D1 (fun p : S => p.1 none = true) 0 :=
    CostAux.map (CostAux.weaken hnone q) GatesAux.true_eq
  have hite : Cost D1 (fun p : S => if p.1 none = true then (q p).1 else (q p).2) (4 * width Prop) :=
    CostAux.le (CostAux.itePin hn1 hq1 hq2) (by omega)
  have hc1 : Cost D1 (fun p : S => p.2.1 ∧ (if p.1 none = true then (q p).1 else (q p).2))
      (4 * width Prop + 1) :=
    CostAux.le (CostAux.map (CostAux.pair hp1 hite) GatesAux.andProp) (by omega)
  have hnfalse : Cost D1 (fun p : S => p.1 none = false) (2 * width Bool) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.weaken hnone q) (CostAux.const D1 false))
      GatesAux.eq_pin) (by omega)
  have hc2a : Cost D1 (fun p : S => p.1 none = false ∧ (q p).2) (2 * width Bool + 1) :=
    CostAux.le (CostAux.map (CostAux.pair hnfalse hq2) GatesAux.andProp) (by omega)
  have hc2 : Cost D1 (fun p : S => p.2.2 ∧ p.1 none = false ∧ (q p).2) (2 * width Bool + 2) :=
    CostAux.le (CostAux.map (CostAux.pair hp2 hc2a) GatesAux.andProp) (by omega)
  have htot := CostAux.bind hq (CostAux.pair hc1 hc2)
  have hle : 1024 * width α + (4 * width Prop + 1 + (2 * width Bool + 2)) ≤
      1024 * width (Option α) := by
    rw [width_option, width_prop, width_bool]; omega
  apply CostAux.congr (CostAux.le htot hle)
  rintro ⟨u, p⟩
  have hz : (∀ i, u i = false) ↔ u none = false ∧ ∀ i, u (some i) = false :=
    ⟨fun h => ⟨h _, fun _ => h _⟩, fun h => fun | none => h.1 | some i => h.2 i⟩
  have hv : Valid (Option α) u ↔
      if u none then Valid α (fun i => u (some i)) else ∀ i, u (some i) = false := by
    constructor
    · rintro ⟨_ | a, rfl⟩
      · rw [ite_eq_right (by change false ≠ true; decide)]; intro; rfl
      · rw [ite_eq_left (by rfl)]; exact ⟨a, rfl⟩
    split
    · rename_i hn
      exact fun ⟨a, ha⟩ => ⟨some a, funext (fun | none => hn.symm | some i => congrFun ha i)⟩
    · rename_i hn
      simp only [Bool.not_eq_true] at hn
      exact fun h => ⟨none, funext (fun | none => hn.symm | some i => (h i).symm)⟩
  simp only [q, updated, true_and, hz, hv]

end Option

def decoded (α : Type) [Bus α] (u : Bus.Pin α → Bool) (h : Valid α u) : α :=
  h.choose

lemma send_decoded (u : Bus.Pin α → Bool) (h : Valid α u) :
    Bus.send (decoded α u h) = u := h.choose_spec

lemma CostAux.decoded_wire (x : σ → Bus.Pin α → Bool)
    (hv : ∀ s, Valid α (x s)) (h : Cost D x k) :
    Cost D (fun s => decoded α (x s) (hv s)) k := by
  rwa [← cost_send, show (fun s => Bus.send (decoded α (x s) (hv s))) = x
    from funext (fun _ => send_decoded ..)]

def decode? (α : Type) [Bus α] (u : Bus.Pin α → Bool) : Option α :=
  open scoped Classical in
  if h : Valid α u then some (decoded α u h) else none

lemma decode_eq (u : Bus.Pin α → Bool) (a : α) :
    decode? α u = some a ↔ u = Bus.send a := by
  unfold decode?
  split
  · rw [Option.some.injEq, ← Bus.inj.eq_iff, send_decoded]
  · rename_i h; exact iff_of_false (by simp) (by rintro rfl; exact h ⟨a, rfl⟩)

lemma GatesAux.decode [Ready α] [Finite (Bus.Pin α)] :
    Gates (decode? α) (2048 * (1 + width α)) := by
  classical
  unfold decode?
  let S := Bus.Pin α → Bool
  let D0 := Deck.own S
  have hv : Cost D0 (Valid α) (1024 * width α) := ReadyAux.test
  have ha : Cost (deckPull D0 Subtype.val)
      (fun t : {u : S // Valid α u} => some (decoded α t.1 t.2)) 0 :=
    CostAux.map
      (CostAux.decoded_wire (fun t : {u : S // Valid α u} => t.1) (fun t => t.2)
        (CostAux.pull (CostAux.own S) Subtype.val))
      GatesAux.someOpt
  have hb : Cost (deckPull D0 Subtype.val)
      (fun _ : {u : S // ¬Valid α u} => (none : Option α)) 0 :=
    CostAux.const _ none
  have h := CostAux.ditePin (fun (u : S) h => some (decoded α u h)) (fun _ _ => none) hv ha hb
  exact CostAux.le h (by rw [width_option]; omega)

end Conjectures.Bsd.FlatsIndstepDeployApiV1
