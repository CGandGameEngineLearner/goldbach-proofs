import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M01WireDeck

/-!
Basic circuit cost rules (`Bool`, `Prop`, pins, loops, quantifiers, equality, branches, read).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Wire/Basic.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open Conjectures.Bsd.ShaFlatsIndstepV1

variable {σ τ ι α β : Type} {D : Deck σ} {k l m : ℕ}

lemma CostAux.lam [Finite ι] {A : ι → Type} [∀ i, Bus (A i)]
    {x : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D (fun s i => x s i) (tally ks) :=
  CostAux.pi' x ks h

lemma width_unit : width Unit = 0 := by
  change Nat.card Empty = 0; simp

lemma width_bool : width Bool = 1 := by
  change Nat.card Unit = 1; simp

lemma signals_bool (b : σ → Bool) : signals b = {b} :=
  Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩

lemma signals_bits (b : σ → ι → Bool) :
    signals b = Set.range fun i s => b s i :=
  Set.ext fun _ => ⟨by rintro ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨⟨i, ()⟩, rfl⟩⟩

lemma signals_send [Bus α] (x : σ → α) :
    signals (fun s => Bus.send (x s)) = signals x :=
  signals_bits _

lemma cost_send [Bus α] (x : σ → α) :
    Cost D (fun s => Bus.send (x s)) k ↔ Cost D x k := by
  rw [Cost, signals_send]; rfl

lemma CostAux.send_wire [Bus α] {x : σ → α} (h : Cost D x k) :
    Cost D (fun s => Bus.send (x s)) k :=
  (cost_send x).mpr h

lemma CostAux.zero_bool {x : σ → Bool} :
    Cost D x 0 ↔ x ∈ D.wires.free := by
  rw [Cost, signals_bool]
  exact ⟨fun h => MakesAux.zero h rfl, fun h => .free (Set.singleton_subset_iff.mpr h)⟩

namespace GatesAux

lemma binary (f : Bool → Bool → Bool) :
    Gates (fun p : Bool × Bool => f p.1 p.2) 1 := by
  rw [Gates, Cost, signals_bool]
  exact MakesAux.of_op (.compute f (.inl ⟨Sum.inl (), rfl⟩) (.inl ⟨Sum.inr (), rfl⟩))

lemma unary (f : Bool → Bool) : Gates f 1 := by
  rw [Gates, Cost, signals_bool]
  exact MakesAux.of_op (.compute (fun x _ => f x) (.inl ⟨(), rfl⟩) (.inl ⟨(), rfl⟩))

end GatesAux

lemma CostAux.shiftBit {x : σ → Bool} {n : σ → σ} (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + 1) := by
  apply CostAux.bind h
  rw [Cost, signals_bool]
  exact MakesAux.of_op (.shift hn (.inl (.inr ⟨(), rfl⟩)))

section
open scoped Classical

lemma width_prop : width Prop = 1 := width_bool

lemma GatesAux.binProp (f : Prop → Prop → Prop) :
    Gates (fun p : Prop × Prop => f p.1 p.2) 1 := by
  change Cost _ (fun p : Prop × Prop => decide (f p.1 p.2)) _
  have h := GatesAux.binary (fun b c => decide (f b c))
  have z : Cost (.own (Prop × Prop)) (fun p => (decide p.1, decide p.2)) 0 :=
    CostAux.own (Prop × Prop)
  exact CostAux.congr (CostAux.map z h) (by simp)

lemma GatesAux.unProp (f : Prop → Prop) : Gates f 1 := by
  have z : Cost (.own Prop) (fun p => (p, p)) 0 :=
    CostAux.pair (CostAux.own Prop) (CostAux.own Prop)
  exact CostAux.map z (GatesAux.binProp (fun x _ => f x))

end

lemma CostAux.decide_wire (p : σ → Prop) [∀ s, Decidable (p s)] (h : Cost D p k) :
    Cost D (fun s => decide (p s)) k := by
  have g : Cost D (fun s => Bus.send (p s) ()) k := h
  refine CostAux.congr g ?_
  intro s; change @decide _ (Classical.propDecidable _) = _; congr

namespace GatesAux

lemma true_eq : Gates (fun b : Bool => b = true) 0 := by
  classical
  change Cost _ (fun b => @decide (b = true) (Classical.propDecidable _)) _
  exact CostAux.congr (CostAux.own Bool) (by simp)

lemma andBool : Gates (fun p : Bool × Bool => (p.1 && p.2)) 1 :=
  binary (fun x y => (x && y))

lemma orBool : Gates (fun p : Bool × Bool => (p.1 || p.2)) 1 :=
  binary (fun x y => (x || y))

lemma xorBool : Gates (fun p : Bool × Bool => xor p.1 p.2) 1 :=
  binary (fun x y => xor x y)

lemma beqBool : Gates (fun p : Bool × Bool => (p.1 == p.2)) 1 :=
  binary (fun x y => (x == y))

lemma bneBool : Gates (fun p : Bool × Bool => (p.1 != p.2)) 1 :=
  binary (fun x y => (x != y))

lemma andProp : Gates (fun p : Prop × Prop => (p.1 ∧ p.2)) 1 :=
  binProp (fun x y => (x ∧ y))

lemma orProp : Gates (fun p : Prop × Prop => (p.1 ∨ p.2)) 1 :=
  binProp (fun x y => (x ∨ y))

lemma iffProp : Gates (fun p : Prop × Prop => (p.1 ↔ p.2)) 1 :=
  binProp (fun x y => (x ↔ y))

lemma impProp : Gates (fun p : Prop × Prop => (p.1 → p.2)) 1 :=
  binProp (fun x y => (x → y))

lemma notBool : Gates (fun x : Bool => !x) 1 := unary _

lemma notProp : Gates (fun p : Prop => ¬p) 1 := unProp _

end GatesAux

section Pins
variable [Bus α]

lemma CostAux.zero_send {x : σ → α}
    (h : ∀ i, Cost D (fun s => Bus.send (x s) i) 0) :
    Cost D x 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact CostAux.zero_bool.mp (h i))

lemma CostAux.pins [Finite (Bus.Pin α)] {x : σ → α}
    (h : ∀ i, Cost D (fun s => Bus.send (x s) i) k) :
    Cost D x (width α * k) := by
  cases nonempty_fintype (Bus.Pin α)
  rw [← cost_send]
  exact CostAux.le (CostAux.pi h) (by simp [width, Nat.card_eq_fintype_card])

lemma CostAux.shift {x : σ → α} [Finite (Bus.Pin α)] {n : σ → σ}
    (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + width α) := by
  apply CostAux.bind h
  rw [← mul_one (width α)]
  apply CostAux.pins
  intro i
  exact CostAux.shiftBit (CostAux.eval (CostAux.send_wire (CostAux.last D x)) i) hn

end Pins

lemma CostAux.loop {n : ℕ} [Bus α] (x : σ → Fin (n + 1) → α) {ks : Fin n → ℕ}
    (h : Cost D (fun s => x s 0) k)
    (g : ∀ i, Cost (deckAdd D (fun s => x s i.castSucc)) (fun s => x s i.succ) (ks i)) :
    Cost D x (k + ∑ i, ks i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply MakesAux.restrict h
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨j, rfl⟩
  | succ n ih =>
    let y s (i : Fin (n + 1)) := x s i.castSucc
    have hy := ih y (ks := fun i => ks i.castSucc) h (fun i => g _)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    apply CostAux.bind hy
    have hl : Cost (deckAdd D y) (fun s => x s (Fin.last _)) (ks (Fin.last n)) := by
      apply MakesAux.weaken (g (Fin.last n))
      rintro z (hz | ⟨j, rfl⟩)
      · exact .inl hz
      · exact .inr ⟨⟨Fin.last n, j⟩, rfl⟩
    refine MakesAux.restrict (MakesAux.pass hl (U := signals y) Set.subset_union_right) ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact .inr ⟨j, rfl⟩
    | cast i => exact .inl ⟨⟨i, j⟩, rfl⟩

def run (n : ℕ) (init : α) (step : Fin n → α → α) : Fin (n + 1) → α :=
  Fin.induction init step

lemma run_zero (n) (init : α) (step : Fin n → α → α) :
    run n init step 0 = init := by simp [run]

lemma run_succ {n} (init : α) (step : Fin n → α → α) (i : Fin n) :
    run n init step i.succ = step i (run n init step i.castSucc) := by simp [run]

lemma CostAux.run_wire [Bus α] {n} (init : σ → α)
    (step : σ → Fin n → α → α) {ks : Fin n → ℕ}
    (h : Cost D init k)
    (g : ∀ i : Fin n, Cost
      (deckAdd D (fun s => run n (init s) (step s) i.castSucc))
      (fun s => step s i (run n (init s) (step s) i.castSucc)) (ks i)) :
    Cost D (fun s => run n (init s) (step s)) (k + ∑ i, ks i) :=
  CostAux.loop _ (CostAux.congr h (fun _ => (run_zero ..).symm))
    (fun i => CostAux.congr (g i) (fun _ => (run_succ ..).symm))

section Quant

lemma GatesAux.allFin [Finite ι] :
    Gates (fun x : ι → Prop => ∀ i, x i) (Nat.card ι) := by
  classical
  cases nonempty_fintype ι
  have H (s : Finset ι) : Gates (fun x : ι → Prop => ∀ i ∈ s, x i) s.card := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty]
      exact CostAux.const (.own (ι → Prop)) True
    | @insert i s hi ih =>
      simp only [Finset.forall_mem_insert, Finset.card_insert_of_notMem hi]
      have h1 : Cost (.own (ι → Prop)) (fun x => x i) 0 :=
        CostAux.eval (CostAux.own (ι → Prop)) i
      exact CostAux.le (CostAux.map (CostAux.pair h1 ih) GatesAux.andProp) (by omega)
  simpa [Nat.card_eq_fintype_card] using H Finset.univ

lemma GatesAux.existsFin [Finite ι] :
    Gates (fun x : ι → Prop => ∃ i, x i) (4 * (1 + Nat.card ι)) := by
  cases nonempty_fintype ι
  have hnot : Cost (.own (ι → Prop)) (fun x i => ¬x i) (∑ _i : ι, 1) :=
    CostAux.pi fun i => CostAux.map (CostAux.eval (CostAux.own (ι → Prop)) i) GatesAux.notProp
  have hall : Cost (.own (ι → Prop)) (fun x => ∀ i, ¬x i) ((∑ _i : ι, 1) + Nat.card ι) :=
    CostAux.map hnot GatesAux.allFin
  have hex : Cost (.own (ι → Prop)) (fun x => ¬∀ i, ¬x i) (((∑ _i : ι, 1) + Nat.card ι) + 1) :=
    CostAux.map hall GatesAux.notProp
  have hle : (∑ _i : ι, 1) + Nat.card ι + 1 ≤ 4 * (1 + Nat.card ι) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    omega
  exact CostAux.congr (CostAux.le hex hle) (by simp)

end Quant

section Eq

lemma GatesAux.eq_pin [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : α × α => p.1 = p.2) (2 * width α) := by
  have be : Gates (fun p : Bool × Bool => p.1 = p.2) 1 := by
    classical
    exact GatesAux.binary (fun x y => @decide (x = y) (Classical.propDecidable _))
  cases nonempty_fintype (Bus.Pin α)
  have hcomp : Cost (.own (α × α)) (fun p i => Bus.send p.1 i = Bus.send p.2 i)
      (∑ _i : Bus.Pin α, 1) :=
    CostAux.pi fun i =>
      CostAux.map
        (CostAux.pair
          (CostAux.eval (CostAux.send_wire (CostAux.fst (CostAux.own (α × α)))) i)
          (CostAux.eval (CostAux.send_wire (CostAux.snd (CostAux.own (α × α)))) i))
        be
  have hall : Cost (.own (α × α)) (fun p => ∀ i, Bus.send p.1 i = Bus.send p.2 i)
      ((∑ _i : Bus.Pin α, 1) + Nat.card (Bus.Pin α)) :=
    CostAux.map hcomp GatesAux.allFin
  have hle : (∑ _i : Bus.Pin α, 1) + Nat.card (Bus.Pin α) ≤ 2 * width α := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, width]
    omega
  exact CostAux.congr (CostAux.le hall hle)
    (fun _ => propext (funext_iff.symm.trans Bus.inj.eq_iff))

end Eq

section Branch
variable [Bus α] {p : σ → Prop} [∀ s, Decidable (p s)] {x y : σ → α}

lemma GatesAux.itePin [Finite (Bus.Pin α)] :
    Gates (fun u : Prop × α × α =>
      @ite _ u.1 (Classical.propDecidable _) u.2.1 u.2.2) (4 * width α) := by
  classical
  rw [mul_comm]
  apply CostAux.pins
  intro i
  have hu : Cost (.own (Prop × α × α)) id 0 := CostAux.own _
  have hd : Cost (.own (Prop × α × α)) (fun u => decide u.1) 0 :=
    CostAux.decide_wire _ (CostAux.fst hu)
  have ha : Cost (.own (Prop × α × α)) (fun u => Bus.send u.2.1 i) 0 :=
    CostAux.eval (CostAux.send_wire (CostAux.fst (CostAux.snd hu))) i
  have hb : Cost (.own (Prop × α × α)) (fun u => Bus.send u.2.2 i) 0 :=
    CostAux.eval (CostAux.send_wire (CostAux.snd (CostAux.snd hu))) i
  have h1 : Cost (.own (Prop × α × α)) (fun u => decide u.1 && Bus.send u.2.1 i) 1 :=
    CostAux.map (CostAux.pair hd ha) GatesAux.andBool
  have hnot : Cost (.own (Prop × α × α)) (fun u => !decide u.1) 1 :=
    CostAux.map hd GatesAux.notBool
  have h2 : Cost (.own (Prop × α × α)) (fun u => !decide u.1 && Bus.send u.2.2 i) 2 :=
    CostAux.map (CostAux.pair hnot hb) GatesAux.andBool
  have h3 : Cost (.own (Prop × α × α))
      (fun u => (decide u.1 && Bus.send u.2.1 i) || (!decide u.1 && Bus.send u.2.2 i)) 4 :=
    CostAux.le (CostAux.map (CostAux.pair h1 h2) GatesAux.orBool) (by omega)
  exact CostAux.congr h3 (by intro u; split <;> simp_all)

lemma CostAux.itePin [Finite (Bus.Pin α)]
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * width α) :=
  CostAux.congr (CostAux.map (CostAux.pair hp (CostAux.pair hx hy)) GatesAux.itePin)
    (by intro s; congr)

lemma CostAux.extend_send (f : τ → σ) (x : τ → α)
    (h : Cost (deckPull D f) x k) :
    ∃ u : σ → Bus.Pin α → Bool, Cost D u k ∧ ∀ t, u (f t) = Bus.send (x t) := by
  obtain ⟨S, hS, hx⟩ := CostAux.extend h
  have hbit i := hx (Set.mem_range_self i)
  choose z hz he using hbit
  refine ⟨fun s i => z i s, MakesAux.restrict hS ?_, fun t => funext fun i => congrFun (he i) t⟩
  rw [signals_bits]
  rintro _ ⟨i, rfl⟩; exact hz _

lemma CostAux.ditePin [Finite (Bus.Pin α)]
    (a : (s : σ) → p s → α) (b : (s : σ) → ¬p s → α)
    (hp : Cost D p k)
    (ha : Cost (deckPull D Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (deckPull D Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s)) (k + (l + m) + 4 * width α) := by
  obtain ⟨u, hu, he⟩ := CostAux.extend_send Subtype.val _ ha
  obtain ⟨v, hv, hf⟩ := CostAux.extend_send Subtype.val _ hb
  have h := CostAux.itePin hp hu hv
  rw [width_fun, width_bool, mul_one] at h
  rw [← cost_send]
  exact CostAux.congr h (by
    intro s
    split <;> rename_i hs
    · exact he ⟨_, hs⟩
    · exact hf ⟨_, hs⟩)

lemma CostAux.static (q : Prop) [Decidable q]
    (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if q then x s else y s) (if q then l else m) := by
  by_cases h : q <;> simp only [h, ite_true, ite_false] <;> assumption

lemma CostAux.staticD (q : Prop) [Decidable q]
    (a : σ → q → α) (b : σ → ¬q → α) (ka : q → ℕ) (kb : ¬q → ℕ)
    (ha : ∀ h, Cost D (fun s => a s h) (ka h))
    (hb : ∀ h, Cost D (fun s => b s h) (kb h)) :
    Cost D (fun s => dite q (a s) (b s)) (dite q ka kb) := by
  by_cases h : q
  · simpa [h] using ha h
  · simpa [h] using hb h

end Branch

section Read
variable [Bus α] [Bus ι] [Finite (Bus.Pin α)] [Finite ι] [Finite (Bus.Pin ι)]

lemma GatesAux.read :
    Gates (fun p : (ι → α) × ι => p.1 p.2)
      (64 * (1 + Nat.card ι) * (width α + width ι)) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype (Bus.Pin α)
  rw [Gates, ← cost_send]
  let D0 := Deck.own ((ι → α) × ι)
  let q : (ι → α) × ι → ι → Prop := fun p i => i = p.2
  have hq : Cost D0 q (∑ _i : ι, (2 * width ι)) :=
    CostAux.pi fun i => by
      have h1 := CostAux.map
        (CostAux.pair (CostAux.const D0 i) (CostAux.snd (CostAux.own ((ι → α) × ι))))
        GatesAux.eq_pin
      exact CostAux.le h1 (by omega)
  have hbody : Cost (deckAdd D0 q)
      (fun p j => decide (∃ i, q p i ∧ Bus.send (p.1 i) j = true))
      (∑ _j : Bus.Pin α, ((∑ _i : ι, 1) + 4 * (1 + Nat.card ι))) := by
    refine CostAux.pi fun j => ?_
    refine CostAux.decide_wire _ ?_
    have hconj : Cost (deckAdd D0 q)
        (fun p i => q p i ∧ Bus.send (p.1 i) j = true) (∑ _i : ι, 1) := by
      refine CostAux.pi fun i => ?_
      have hqi : Cost (deckAdd D0 q) (fun p => q p i) 0 :=
        CostAux.eval (CostAux.last D0 q) i
      have hbi : Cost (deckAdd D0 q) (fun p => Bus.send (p.1 i) j = true) 0 :=
        CostAux.map
          (CostAux.eval (CostAux.send_wire
            (CostAux.eval (CostAux.fst (CostAux.weaken (CostAux.own ((ι → α) × ι)) q)) i)) j)
          GatesAux.true_eq
      exact CostAux.map (CostAux.pair hqi hbi) GatesAux.andProp
    exact CostAux.map hconj GatesAux.existsFin
  have htot := CostAux.bind hq hbody
  have hle : (∑ _i : ι, (2 * width ι)) +
      (∑ _j : Bus.Pin α, ((∑ _i : ι, 1) + 4 * (1 + Nat.card ι))) ≤
      64 * (1 + Nat.card ι) * (width α + width ι) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, width]
    nlinarith
  exact CostAux.congr (CostAux.le htot hle) (by
    intro p; funext j; simp [q])

lemma CostAux.read {x : σ → ι → α} {i : σ → ι}
    (hx : Cost D x k) (hi : Cost D i l) :
    Cost D (fun s => x s (i s))
      (k + l + 64 * (1 + Nat.card ι) * (width α + width ι)) :=
  CostAux.map (CostAux.pair hx hi) GatesAux.read

end Read

lemma card_pin [Bus α] : Nat.card (Bus.Pin α) = width α := rfl

end Conjectures.Bsd.FlatsIndstepDiagCloseV1
