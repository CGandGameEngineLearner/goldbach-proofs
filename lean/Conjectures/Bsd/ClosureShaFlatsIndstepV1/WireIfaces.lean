import Mathlib

/-!
Pure signature-only wire, bit-vector, circuit-cost, and tag-call definitions
for the HeckeWeil Flats Euclidean induction step (carrier prime 607).

Zero theorems, zero lemmas, zero proof bodies for domain results, zero custom
tactics, and zero custom sugar. Only the minimal encoding equivalence definitions
needed for well-typed Bus/Fintype/Ready signatures.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/Oom/Arithmetic.lean (shield, Binary)
- OAI/NumberTheory/HeckeWeil/Flats/Wire/{Deck,Basic,Bus,Nat,Int}.lean
- OAI/NumberTheory/HeckeWeil/Flats/Sign.lean
- OAI/NumberTheory/HeckeWeil/Flats/CheckSpec.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1

open scoped Classical

/-- Definitionally shielded identity preventing expensive definitional unfolding
of large scale exponents (exact port of OAI Flats.shield). -/
def shield (n : ℕ) : ℕ :=
  (Classical.choice (show Nonempty { x // x = n } from ⟨⟨n, rfl⟩⟩)).val

/-- Zero or a power of two (exact port of OAI Flats.Binary). -/
def Binary (x : ℕ) : Prop := x = 0 ∨ ∃ n : ℕ, x = 2 ^ n

/-! ## Circuit Deck, Operations, Bus, Cost, Gates, and Ready -/

abbrev Signals (σ : Type) := Set (σ → Bool)
abbrev Moves (σ : Type) := Set (σ → σ)

/-- Initially available signals and allowed moves (exact port of OAI Flats.Deck). -/
structure Deck (σ : Type) where
  wires : Signals σ
  moves : Moves σ := ∅

def Signals.free {σ : Type} (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)

/-- Single circuit operation: binary Boolean gate or allowed move. -/
inductive Op {σ : Type} (M : Moves σ) (S : Signals σ) : (σ → Bool) → Prop
  | compute (f : Bool → Bool → Bool) {x y} (hx : x ∈ S.free) (hy : y ∈ S.free) :
      Op M S (fun s => f (x s) (y s))
  | shift {f x} (hf : f ∈ M) (hx : x ∈ S.free) :
      Op M S (x ∘ f)

/-- Reachability of target signals from source signals in at most k operations. -/
inductive Makes {σ : Type} (M : Moves σ) : Signals σ → Signals σ → ℕ → Prop
  | free {S T : Signals σ} {k : ℕ} (h : T ⊆ S.free) : Makes M S T k
  | step {S T : Signals σ} {k : ℕ} {z} (hz : Op M S z) (more : Makes M (insert z S) T k) :
      Makes M S T (k + 1)

/-- Circuit interface encoding (exact port of OAI Flats.Bus). -/
class Bus (α : Type) where
  Pin : Type
  send : α → Pin → Bool
  inj : Function.Injective send

/-- Bit width of a bus encoding (exact port of OAI Flats.width). -/
def width (α : Type) [Bus α] : ℕ := Nat.card (Bus.Pin α)

def signals {σ α : Type} [Bus α] (x : σ → α) : Signals σ :=
  Set.range (fun i s => Bus.send (x s) i)

def Deck.src {σ α : Type} [Bus α] (x : σ → α) : Deck σ :=
  { wires := signals x }

def Deck.own (α : Type) [Bus α] : Deck α :=
  Deck.src (@id α)

/-- Cost of deriving signals x from deck D. -/
def Cost {σ α : Type} [Bus α] (D : Deck σ) (x : σ → α) (k : ℕ) : Prop :=
  Makes D.moves D.wires (signals x) k

/-- Gate-count bound for implementing a function f between buses. -/
def Gates {α β : Type} [Bus α] [Bus β] (f : α → β) (k : ℕ) : Prop :=
  Cost (Deck.own α) f k

/-! ## Bus Combinators and Base Instances (scoped to ShaFlatsIndstepV1.Bus) -/

abbrev Bus.induce {α β : Type} [Bus β] (f : α → β) (hf : Function.Injective f) : Bus α where
  Pin := Bus.Pin β
  send a := Bus.send (f a)
  inj := Bus.inj.comp hf

abbrev Bus.equiv {α β : Type} [Bus β] (e : α ≃ β) : Bus α :=
  Bus.induce e e.injective

instance : Bus Unit where
  Pin := Empty
  send _ := Empty.elim
  inj _ _ _ := Subsingleton.elim _ _

instance : Finite (Bus.Pin Unit) :=
  inferInstanceAs (Finite Empty)

instance : Bus Bool where
  Pin := Unit
  send x _ := x
  inj _ _ h := congrFun h ()

instance : Finite (Bus.Pin Bool) :=
  inferInstanceAs (Finite Unit)

instance : Bus Prop :=
  Bus.induce (fun p => decide p) (by intro p q h; simpa using h)

instance : Finite (Bus.Pin Prop) :=
  inferInstanceAs (Finite Unit)

instance (n : ℕ) : Bus (Fin n) where
  Pin := Fin (Nat.clog 2 n)
  send x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
    · exact congrFun h ⟨i, hl⟩
    · have hpow : n ≤ 2 ^ i := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hpow),
          Nat.testBit_lt_two_pow (y.isLt.trans_le hpow)]

instance (n : ℕ) : Finite (Bus.Pin (Fin n)) :=
  inferInstanceAs (Finite (Fin (Nat.clog 2 n)))

instance {α β : Type} [Bus α] [Bus β] : Bus (α × β) where
  Pin := Bus.Pin α ⊕ Bus.Pin β
  send x := Sum.elim (Bus.send x.1) (Bus.send x.2)
  inj _ _ h :=
    Prod.ext (Bus.inj (funext fun i => congrFun h (Sum.inl i)))
      (Bus.inj (funext fun j => congrFun h (Sum.inr j)))

instance {α β : Type} [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)] :
    Finite (Bus.Pin (α × β)) :=
  inferInstanceAs (Finite (Bus.Pin α ⊕ Bus.Pin β))

instance {ι : Type} {A : ι → Type} [∀ i, Bus (A i)] : Bus (∀ i, A i) where
  Pin := Σ i, Bus.Pin (A i)
  send f p := Bus.send (f p.1) p.2
  inj _ _ h := funext fun i => Bus.inj (funext fun j => congrFun h ⟨i, j⟩)

instance {ι : Type} {A : ι → Type} [Finite ι] [∀ i, Bus (A i)]
    [∀ i, Finite (Bus.Pin (A i))] : Finite (Bus.Pin (∀ i, A i)) :=
  inferInstanceAs (Finite (Σ i, Bus.Pin (A i)))

instance {α : Type} [Bus α] : Bus (Option α) where
  Pin := Option (Bus.Pin α)
  send
    | none, _ => false
    | some _, none => true
    | some a, some i => Bus.send a i
  inj := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases congrFun h none
    · cases congrFun h none
    · exact congrArg some (Bus.inj (funext fun i => congrFun h (some i)))

instance {α : Type} [Bus α] [Finite (Bus.Pin α)] : Finite (Bus.Pin (Option α)) :=
  inferInstanceAs (Finite (Option (Bus.Pin α)))

instance {α : Type} [Bus α] {p : α → Prop} : Bus {a // p a} :=
  Bus.induce Subtype.val Subtype.val_injective

instance {α : Type} [Bus α] [Finite (Bus.Pin α)] {p : α → Prop} :
    Finite (Bus.Pin {a // p a}) :=
  inferInstanceAs (Finite (Bus.Pin α))

/-- Validation predicate for a bus encoding. -/
def Valid (α : Type) [Bus α] (u : Bus.Pin α → Bool) : Prop :=
  u ∈ Set.range (Bus.send (α := α))

def updated (α : Type) [Bus α] (u : Bus.Pin α → Bool) (p : Prop × Prop) : Prop × Prop :=
  (p.1 ∧ Valid α u, p.2 ∧ ∀ i, u i = false)

/-- Linear-gate-cost validation for guess buses (exact port of OAI Flats.Ready). -/
class Ready (α : Type) [Bus α] : Prop where
  step : Gates (fun p : (Bus.Pin α → Bool) × (Prop × Prop) => updated α p.1 p.2) (1024 * width α)

/-! ## Bit Vectors, Signed Integers, SignType -/

/-- Bit vector of length `n` (exact port of OAI Flats.Bits). -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Symmetrically bounded integer (exact port of OAI Flats.Signed). -/
structure Signed (m : ℕ) where
  val : ℤ
  bound : val.natAbs ≤ m

def Signed.equiv (m : ℕ) : Signed m ≃ Fin (2 * m + 1) where
  toFun x := ⟨(x.val + m).toNat, by have := x.bound; omega⟩
  invFun y := ⟨(y.val : ℤ) - m, by omega⟩
  left_inv x := by
    cases x with
    | mk v b =>
      dsimp
      congr 1
      omega
  right_inv y := by
    apply Fin.ext
    dsimp
    omega

instance (m : ℕ) : Fintype (Signed m) := Fintype.ofEquiv _ (Signed.equiv m).symm
instance (m : ℕ) : Inhabited (Signed m) := ⟨⟨0, by simp⟩⟩
instance (m : ℕ) : Bus (Signed m) := Bus.equiv (Signed.equiv m)
instance (m : ℕ) : Finite (Bus.Pin (Signed m)) :=
  inferInstanceAs (Finite (Bus.Pin (Fin (2 * m + 1))))

def signEquiv : SignType ≃ Option Bool where
  toFun
    | .zero => none
    | .neg => some true
    | .pos => some false
  invFun
    | none => .zero
    | some true => .neg
    | some false => .pos
  left_inv s := by cases s <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance : Bus SignType := Bus.equiv signEquiv
instance : Finite (Bus.Pin SignType) :=
  inferInstanceAs (Finite (Bus.Pin (Option Bool)))

/-! ## Checks, Tag Calls, and Tagged Workers (OAI CheckSpec.lean) -/

/-- Guess-and-check sign sum with bounds on guesses and deterministic gates. -/
def Checks {α : Type} [Bus α] (f : α → ℚ) (g k : ℕ) : Prop :=
  ∃ b ≤ g, ∃ s : α × Bits b → SignType, Gates s k ∧
    ∀ x, f x = ∑ u, (s (x, u) : ℚ)

/-- Assignment to pins of a Tag call (exact port of OAI Flats.Call). -/
structure Call (n w : ℕ) where
  dst : Fin n → Fin n
  src : Fin n → Bits w
  tgt : Fin n → Bits w

def callEquiv (n w : ℕ) :
    Call n w ≃ (Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w) where
  toFun c := (c.dst, c.src, c.tgt)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

instance (n w : ℕ) : Bus (Call n w) := Bus.equiv (callEquiv n w)
instance (n w : ℕ) : Finite (Bus.Pin (Call n w)) :=
  inferInstanceAs (Finite (Bus.Pin ((Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w))))
instance (n w : ℕ) : Fintype (Call n w) := Fintype.ofEquiv _ (callEquiv n w).symm

namespace Call

def Valid {n w : ℕ} (c : Call n w) : Prop :=
  Function.Bijective c.dst ∧ ∀ i, c.tgt (c.dst i) = c.src i

def eval {n w : ℕ} (c : Call n w) : ℚ :=
  if c.Valid then 1 else 0

def idle (n w : ℕ) : Call n w :=
  ⟨id, fun _ _ => false, fun _ _ => false⟩

instance (n w : ℕ) : Inhabited (Call n w) := ⟨idle n w⟩

end Call

/-- Cut open at most `count` Tag calls and present the rest by guess-and-check. -/
def Tagged {α : Type} [Bus α] (f : α → ℚ) (n w count g k : ℕ) : Prop :=
  ∃ t ≤ count, ∃ F : α × (Fin t → Call n w) → ℚ, Checks F g k ∧
    ∀ x, f x = ∑ cs, F (x, cs) * ∏ i, (cs i).eval

end Conjectures.Bsd.ShaFlatsIndstepV1
