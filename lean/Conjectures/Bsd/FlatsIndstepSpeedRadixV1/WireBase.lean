import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1

/-!
Core circuit-cost, bus-width, arithmetic, and Ready-bus lemmas for
FlatsIndstepSpeedRadixV1, over Conjectures.Bsd.ShaFlatsIndstepV1.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1

open scoped Classical BigOperators
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed

/-! ## 1. Shield, Binary, and Call Helpers -/

lemma shield_eq (n : ℕ) : shield n = n :=
  (Classical.choice (show Nonempty { x // x = n } from ⟨⟨n, rfl⟩⟩)).property

lemma Binary.zero : Binary 0 := Or.inl rfl

lemma Binary.two_pow (n : ℕ) : Binary (2 ^ n) := Or.inr ⟨n, rfl⟩

lemma Binary.mul {a b : ℕ} (ha : Binary a) (hb : Binary b) : Binary (a * b) := by
  rcases ha with rfl | ⟨m, rfl⟩
  · simp [Binary]
  · rcases hb with rfl | ⟨n, rfl⟩
    · simp [Binary]
    · exact Or.inr ⟨m + n, by rw [pow_add]⟩

lemma Binary.pow {a : ℕ} (ha : Binary a) (k : ℕ) : Binary (a ^ k) := by
  induction k with
  | zero => exact Or.inr ⟨0, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul ha

lemma Binary.dvd {a b : ℕ} (ha : Binary a) (hb : Binary b) (ha0 : 0 < a) (hle : a ≤ b) :
    a ∣ b := by
  rcases ha with rfl | ⟨m, rfl⟩
  · omega
  · rcases hb with rfl | ⟨n, rfl⟩
    · omega
    · have hmn : m ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      exact Nat.pow_dvd_pow 2 hmn

lemma Call.valid_idle (n w : ℕ) : (Call.idle n w).Valid :=
  ⟨Function.bijective_id, fun _ => rfl⟩

/-! ## 2. Signals, Makes, Deck, Cost, and Gates -/

variable {σ τ ι α β γ : Type} {S T U : Signals σ} {M : Moves σ} {k l m : ℕ}

def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (· ∘ f) '' S

lemma Signals.free_mono (h : S ⊆ T.free) : S.free ⊆ T.free :=
  Set.union_subset h Set.subset_union_right

lemma Signals.pull_free (f : τ → σ) : (S.pull f).free = S.free.pull f := by
  simp only [Signals.pull, Signals.free, Set.image_union, ← Set.range_comp]; rfl

namespace Makes

lemma sub (h : T ⊆ S) : Makes M S T k :=
  .free (fun _ ht => .inl (h ht))

lemma of_op {z} (hz : Op M S z) : Makes M S {z} 1 :=
  .step hz (.sub (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))

lemma le (h : Makes M S T k) (hkl : k ≤ l) : Makes M S T l := by
  induction h generalizing l with
  | free hh => exact .free hh
  | step hz _ ih =>
    cases l
    · omega
    exact .step hz (ih (by omega))

lemma input (h : Makes M S T k) (hSU : S ⊆ U.free) : Makes M U T k := by
  induction h generalizing U with
  | free hh => exact .free (hh.trans (Signals.free_mono hSU))
  | @step S T k z hz more ih =>
    apply Makes.step (z := z)
    · have hh := Signals.free_mono hSU
      cases hz with
      | compute f hx hy => exact .compute f (hh hx) (hh hy)
      | shift hf hx => exact .shift hf (hh hx)
    apply ih
    refine Set.insert_subset (.inl (Set.mem_insert ..)) ?_
    exact hSU.trans (Signals.free_mono fun _ hu => .inl (Set.mem_insert_of_mem _ hu))

lemma weaken (h : Makes M S T k) (hSU : S ⊆ U) : Makes M U T k :=
  h.input (fun _ hs => .inl (hSU hs))

lemma output (h : Makes M S T k) (hUT : U ⊆ T.free) : Makes M S U k := by
  induction h with
  | free hh => exact .free (hUT.trans (Signals.free_mono hh))
  | step hz _ ih => exact .step hz (ih hUT)

lemma restrict (h : Makes M S T k) (hUT : U ⊆ T) : Makes M S U k :=
  h.output (fun _ hu => .inl (hUT hu))

lemma bind (h : Makes M S T k) (g : Makes M (S ∪ T) U l) :
    Makes M S U (k + l) := by
  induction h with
  | free hh =>
    exact (g.input (Set.union_subset Set.subset_union_left hh)).le (by omega)
  | step hz _ ih =>
    rw [Nat.add_right_comm]
    exact .step hz (ih (g.weaken (Set.union_subset_union_left _ (Set.subset_insert ..))))

lemma pass (h : Makes M S T k) (hUS : U ⊆ S) :
    Makes M S (U ∪ T) k := by
  induction h with
  | free hh => exact .free (Set.union_subset (hUS.trans Set.subset_union_left) hh)
  | step hz _ ih => exact .step hz (ih (hUS.trans (Set.subset_insert ..)))

lemma trans (h : Makes M S T k) (g : Makes M T U l) : Makes M S U (k + l) :=
  h.bind (g.weaken Set.subset_union_right)

lemma union (h : Makes M S T k) (g : Makes M S U l) :
    Makes M S (T ∪ U) (k + l) :=
  h.bind ((g.weaken Set.subset_union_left).pass Set.subset_union_right)

lemma iUnion {ι : Type} [Fintype ι] {A : ι → Signals σ} {c : ι → ℕ}
    (h : ∀ i, Makes M S (A i) (c i)) :
    Makes M S (⋃ i, A i) (∑ i, c i) := by
  suffices ∀ s : Finset ι, Makes M S (⋃ i ∈ s, A i) (∑ i ∈ s, c i) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Makes.sub (M := M) (k := 0) (Set.empty_subset S)
  | @insert i s his ih => simpa [his] using (h i).union ih

lemma pull (h : Makes M S T k) (f : τ → σ) {N : Moves τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, m ∘ f = f ∘ n) :
    Makes N (S.pull f) (T.pull f) k := by
  induction h with
  | free hh => exact .free (by rw [Signals.pull_free]; exact Set.image_mono hh)
  | @step S T k z hz more ih =>
    apply Makes.step (z := z ∘ f)
    · have hp {x} (hx : x ∈ S.free) : x ∘ f ∈ (S.pull f).free := by
        rw [Signals.pull_free]; exact ⟨x, hx, rfl⟩
      cases hz with
      | compute g hx hy => exact .compute g (hp hx) (hp hy)
      | shift hm hx =>
        obtain ⟨n, hn, hc⟩ := hf _ hm
        rw [Function.comp_assoc, hc]; exact .shift hn (hp hx)
    simpa [Signals.pull, Set.image_insert_eq] using ih

lemma zero (h : Makes M S T 0) : T ⊆ S.free := by
  cases h; assumption

end Makes

def Deck.add (D : Deck σ) [Bus α] (x : σ → α) : Deck σ :=
  { D with wires := D.wires ∪ signals x }

lemma signals_pull [Bus α] (x : σ → α) (f : τ → σ) :
    (signals x).pull f = signals (x ∘ f) := by
  unfold signals Signals.pull; rw [← Set.range_comp]; rfl

lemma Bus.card (α : Type) [Bus α] [Finite (Bus.Pin α)] : Nat.card α ≤ 2 ^ width α := by
  refine (Nat.card_le_card_of_injective _ (Bus.inj (α := α))).trans ?_
  rw [Nat.card_fun]
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hb]; rfl

lemma Bus.finite (α : Type) [Bus α] [Finite (Bus.Pin α)] : Finite α :=
  Finite.of_injective _ (Bus.inj (α := α))

section WidthLemmas

lemma width_unit : width Unit = 0 := by
  change Nat.card Empty = 0; simp

lemma width_bool : width Bool = 1 := by
  change Nat.card Unit = 1; simp

lemma width_prop : width Prop = 1 := width_bool

lemma width_fin (n : ℕ) : width (Fin n) = Nat.clog 2 n :=
  Nat.card_fin _

lemma width_prod (α β : Type) [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)] :
    width (α × β) = width α + width β := by
  change Nat.card (Bus.Pin α ⊕ Bus.Pin β) = Nat.card (Bus.Pin α) + Nat.card (Bus.Pin β)
  exact Nat.card_sum

lemma width_pi {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, Bus (A i)]
    [∀ i, Finite (Bus.Pin (A i))] :
    width (∀ i, A i) = ∑ i, width (A i) := by
  change Nat.card (Σ i, Bus.Pin (A i)) = ∑ i, Nat.card (Bus.Pin (A i))
  letI : ∀ i, Fintype (Bus.Pin (A i)) := fun i => Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

lemma width_fun (ι α : Type) [Finite ι] [Bus α] [Finite (Bus.Pin α)] :
    width (ι → α) = Nat.card ι * width α := by
  letI := Fintype.ofFinite ι
  rw [width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

lemma width_bits (w : ℕ) : width (Bits w) = w := by
  rw [width_fun, Nat.card_fin, width_bool, mul_one]

lemma width_subtype (α : Type) [Bus α] (p : α → Prop) : width {a // p a} = width α := rfl

lemma width_call (n w : ℕ) : width (Call n w) = n * Nat.clog 2 n + 2 * (n * w) := by
  change width ((Fin n → Fin n) × (Fin n → Bits w) × (Fin n → Bits w)) = _
  rw [width_prod, width_prod, width_fun, width_fun, width_fin, width_bits, Nat.card_fin]
  ring

end WidthLemmas

namespace Cost
variable [Bus α] [Bus β] [Bus γ] {D : Deck σ} {x : σ → α} {y : σ → β}

lemma makes (h : Cost D x k) : Makes D.moves D.wires (signals x) k := h

lemma le (h : Cost D x k) (hkl : k ≤ l) : Cost D x l := h.makes.le hkl

lemma const (D : Deck σ) (a : α) : Cost D (fun _ => a) 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact .inr ⟨_, rfl⟩)

lemma bind (h : Cost D x k) (g : Cost (D.add x) y l) : Cost D y (k + l) :=
  h.makes.bind g

lemma bind₂ {z : σ → γ} (hx : Cost D x k) (hy : Cost D y l)
    (hg : Cost ((D.add x).add y) z m) : Cost D z (k + l + m) := by
  rw [add_assoc]
  exact hx.bind ((hy.makes.weaken Set.subset_union_left).bind hg)

lemma map {f : α → β} (h : Cost D x k) (g : Gates f l) :
    Cost D (fun s => f (x s)) (k + l) := by
  apply h.makes.trans
  have hp := g.makes.pull x (N := D.moves) (by intro _ hm; cases hm)
  simpa only [Deck.own, Deck.src, signals_pull, Function.id_comp, Function.comp_def, id_eq] using hp

lemma src (x : σ → α) : Cost (.src x) x 0 := Makes.sub (Set.Subset.refl _)

lemma own (α : Type) [Bus α] : Cost (.own α) id 0 := Cost.src _

lemma last (D : Deck σ) (x : σ → α) : Cost (D.add x) x 0 :=
  Makes.sub Set.subset_union_right

lemma weaken (h : Cost D x k) (y : σ → β) : Cost (D.add y) x k :=
  h.makes.weaken Set.subset_union_left

lemma congr (h : Cost D x k) {x' : σ → α} (he : ∀ s, x s = x' s) : Cost D x' k :=
  funext he ▸ h

lemma pair (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => (x s, y s)) (k + l) := by
  refine (hx.makes.union hy.makes).restrict ?_
  rintro _ ⟨i | j, rfl⟩
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨j, rfl⟩

lemma fst {z : σ → α × β} (h : Cost D z k) : Cost D (fun s => (z s).1) k :=
  h.makes.restrict (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)

lemma snd {z : σ → α × β} (h : Cost D z k) : Cost D (fun s => (z s).2) k :=
  h.makes.restrict (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩)

lemma eval {A : ι → Type} [∀ i, Bus (A i)] {z : σ → ∀ i, A i}
    (h : Cost D z k) (i : ι) : Cost D (fun s => z s i) k :=
  h.makes.restrict (by rintro _ ⟨j, rfl⟩; exact ⟨⟨i, j⟩, rfl⟩)

lemma pi [Fintype ι] {A : ι → Type} [∀ i, Bus (A i)]
    {z : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => z s i) (ks i)) :
    Cost D z (∑ i, ks i) := by
  refine (Makes.iUnion h).restrict ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, j, rfl⟩

lemma piConst [Finite ι] {A : ι → Type} [∀ i, Bus (A i)]
    {z : σ → ∀ i, A i} (h : ∀ i, Cost D (fun s => z s i) k) :
    Cost D z (Nat.card ι * k) := by
  letI := Fintype.ofFinite ι
  simpa [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card] using Cost.pi h

lemma piZero {A : ι → Type} [∀ i, Bus (A i)]
    {z : σ → ∀ i, A i} (h : ∀ i, Cost D (fun s => z s i) 0) :
    Cost D z 0 :=
  Makes.free (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (h i).makes.zero ⟨j, rfl⟩)

end Cost

namespace Gates
variable [Bus α] [Bus β] [Bus γ]

lemma le {f : α → β} (h : Gates f k) (hkl : k ≤ l) : Gates f l := Cost.le h hkl

lemma congr {f f' : α → β} (h : Gates f k) (he : ∀ a, f a = f' a) : Gates f' k :=
  Cost.congr h he

lemma comp {f : α → β} {g : β → γ} (hf : Gates f k) (hg : Gates g l) :
    Gates (fun a => g (f a)) (k + l) :=
  Cost.map hf hg

end Gates

lemma signals_bool (b : σ → Bool) : signals b = {b} :=
  Set.ext fun _ => ⟨by rintro ⟨_, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩

lemma signals_bits (b : σ → ι → Bool) :
    signals b = Set.range fun i s => b s i :=
  Set.ext fun _ => ⟨by rintro ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨⟨i, ()⟩, rfl⟩⟩

lemma signals_send [Bus α] (x : σ → α) : signals (fun s => Bus.send (x s)) = signals x :=
  signals_bits _

lemma cost_send [Bus α] {D : Deck σ} (x : σ → α) :
    Cost D (fun s => Bus.send (x s)) k ↔ Cost D x k := by
  rw [Cost, signals_send]; rfl

namespace Cost
variable [Bus α] {D : Deck σ} {x : σ → α}

lemma send_wire (h : Cost D x k) : Cost D (fun s => Bus.send (x s)) k :=
  (cost_send x).mpr h

lemma zero_bool {b : σ → Bool} : Cost D b 0 ↔ b ∈ D.wires.free := by
  rw [Cost, signals_bool]
  exact ⟨fun h => h.zero rfl, fun h => .free (Set.singleton_subset_iff.mpr h)⟩

lemma zero_send (h : ∀ i, Cost D (fun s => Bus.send (x s) i) 0) : Cost D x 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact Cost.zero_bool.mp (h i))

lemma pins [Finite (Bus.Pin α)] (h : ∀ i, Cost D (fun s => Bus.send (x s) i) k) :
    Cost D x (width α * k) := by
  rw [← cost_send]
  exact Cost.piConst h

lemma decide_wire (p : σ → Prop) [∀ s, Decidable (p s)] (h : Cost D p k) :
    Cost D (fun s => decide (p s)) k := by
  have g : Cost D (fun s => Bus.send (p s) ()) k := h
  exact g.congr (fun s => by change @decide _ (Classical.propDecidable _) = _; congr)

lemma iteStatic (q : Prop) [Decidable q] {y : σ → α} (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if q then x s else y s) (if q then l else m) := by
  by_cases h : q <;> simp [h, hx, hy]

lemma diteStatic (q : Prop) [Decidable q] (a : σ → q → α) (b : σ → ¬ q → α)
    (ka : q → ℕ) (kb : ¬ q → ℕ)
    (ha : ∀ h, Cost D (fun s => a s h) (ka h))
    (hb : ∀ h, Cost D (fun s => b s h) (kb h)) :
    Cost D (fun s => dite q (a s) (b s)) (dite q ka kb) := by
  by_cases h : q
  · simpa [h] using ha h
  · simpa [h] using hb h

end Cost

/-! ## 3. Boolean / Prop Gates, Loops, Quantifiers, Equality, Mux -/

section BoolProp
variable {D : Deck σ}

lemma Gates.binary (f : Bool → Bool → Bool) :
    Gates (fun p : Bool × Bool => f p.1 p.2) 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute f (.inl ⟨Sum.inl (), rfl⟩) (.inl ⟨Sum.inr (), rfl⟩))

lemma Gates.unary (f : Bool → Bool) : Gates f 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute (fun x _ => f x) (.inl ⟨(), rfl⟩) (.inl ⟨(), rfl⟩))

lemma Gates.binProp (f : Prop → Prop → Prop) :
    Gates (fun p : Prop × Prop => f p.1 p.2) 1 := by
  change Cost _ (fun p : Prop × Prop => decide (f p.1 p.2)) _
  have h := Gates.binary (fun b c => decide (f b c))
  have z : Cost (.own (Prop × Prop)) (fun p => (decide p.1, decide p.2)) 0 :=
    Cost.own (Prop × Prop)
  exact (z.map h).congr (by simp)

lemma Gates.unProp (f : Prop → Prop) : Gates f 1 := by
  have z : Cost (.own Prop) (fun p => (p, p)) 0 := (Cost.own Prop).pair (Cost.own Prop)
  exact z.map (Gates.binProp (fun x _ => f x))

lemma Gates.true_eq : Gates (fun b : Bool => b = true) 0 := by
  change Cost _ (fun b => @decide (b = true) (Classical.propDecidable _)) _
  exact (Cost.own Bool).congr (by simp)

lemma Gates.andBool : Gates (fun p : Bool × Bool => p.1 && p.2) 1 := Gates.binary _
lemma Gates.orBool : Gates (fun p : Bool × Bool => p.1 || p.2) 1 := Gates.binary _
lemma Gates.xorBool : Gates (fun p : Bool × Bool => xor p.1 p.2) 1 := Gates.binary _
lemma Gates.notBool : Gates (fun b : Bool => !b) 1 := Gates.unary _
lemma Gates.andProp : Gates (fun p : Prop × Prop => p.1 ∧ p.2) 1 := Gates.binProp _
lemma Gates.orProp : Gates (fun p : Prop × Prop => p.1 ∨ p.2) 1 := Gates.binProp _
lemma Gates.iffProp : Gates (fun p : Prop × Prop => p.1 ↔ p.2) 1 := Gates.binProp _
lemma Gates.notProp : Gates (fun p : Prop => ¬ p) 1 := Gates.unProp _

lemma Cost.andProp {p q : σ → Prop} (hp : Cost D p k) (hq : Cost D q l) :
    Cost D (fun s => p s ∧ q s) (k + l + 1) :=
  (hp.pair hq).map Gates.andProp

lemma Cost.orProp {p q : σ → Prop} (hp : Cost D p k) (hq : Cost D q l) :
    Cost D (fun s => p s ∨ q s) (k + l + 1) :=
  (hp.pair hq).map Gates.orProp

lemma Cost.notProp {p : σ → Prop} (hp : Cost D p k) :
    Cost D (fun s => ¬ p s) (k + 1) :=
  hp.map Gates.notProp

lemma Cost.andBool {p q : σ → Bool} (hp : Cost D p k) (hq : Cost D q l) :
    Cost D (fun s => p s && q s) (k + l + 1) :=
  (hp.pair hq).map Gates.andBool

lemma Cost.orBool {p q : σ → Bool} (hp : Cost D p k) (hq : Cost D q l) :
    Cost D (fun s => p s || q s) (k + l + 1) :=
  (hp.pair hq).map Gates.orBool

lemma Cost.xorBool {p q : σ → Bool} (hp : Cost D p k) (hq : Cost D q l) :
    Cost D (fun s => xor (p s) (q s)) (k + l + 1) :=
  (hp.pair hq).map Gates.xorBool

lemma Cost.notBool {p : σ → Bool} (hp : Cost D p k) :
    Cost D (fun s => !p s) (k + 1) :=
  hp.map Gates.notBool

lemma Cost.loop {n : ℕ} [Bus α] (x : σ → Fin (n + 1) → α) {ks : Fin n → ℕ}
    (h : Cost D (fun s => x s 0) k)
    (g : ∀ i, Cost (D.add (fun s => x s i.castSucc)) (fun s => x s i.succ) (ks i)) :
    Cost D x (k + ∑ i, ks i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply h.makes.restrict
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨j, rfl⟩
  | succ n ih =>
    let y s (i : Fin (n + 1)) := x s i.castSucc
    have hy := ih y (ks := fun i => ks i.castSucc) h (fun i => g _)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    apply hy.bind
    have hl : Cost (D.add y) (fun s => x s (Fin.last _)) (ks (Fin.last n)) := by
      apply (g (Fin.last n)).makes.weaken
      rintro z (hz | ⟨j, rfl⟩)
      · exact .inl hz
      · exact .inr ⟨⟨Fin.last n, j⟩, rfl⟩
    refine (hl.makes.pass (U := signals y) Set.subset_union_right).restrict ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact .inr ⟨j, rfl⟩
    | cast i => exact .inl ⟨⟨i, j⟩, rfl⟩

def run (n : ℕ) (init : α) (step : Fin n → α → α) : Fin (n + 1) → α :=
  Fin.induction init step

lemma run_zero (n : ℕ) (init : α) (step : Fin n → α → α) :
    run n init step 0 = init := by simp [run]

lemma run_succ {n : ℕ} (init : α) (step : Fin n → α → α) (i : Fin n) :
    run n init step i.succ = step i (run n init step i.castSucc) := by simp [run]

lemma Cost.run_wire [Bus α] {n : ℕ} (init : σ → α)
    (step : σ → Fin n → α → α) {ks : Fin n → ℕ}
    (h : Cost D init k)
    (g : ∀ i : Fin n, Cost
      (D.add (fun s => run n (init s) (step s) i.castSucc))
      (fun s => step s i (run n (init s) (step s) i.castSucc)) (ks i)) :
    Cost D (fun s => run n (init s) (step s)) (k + ∑ i, ks i) :=
  Cost.loop _ (h.congr (fun _ => (run_zero ..).symm))
    (fun i => (g i).congr (fun _ => (run_succ ..).symm))

lemma Gates.allFin [Finite ι] :
    Gates (fun x : ι → Prop => ∀ i, x i) (Nat.card ι) := by
  letI := Fintype.ofFinite ι
  have H : ∀ s : Finset ι, Gates (fun x : ι → Prop => ∀ i ∈ s, x i) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty]
      exact Cost.const _ True
    | @insert i s hi ih =>
      simp only [Finset.forall_mem_insert, Finset.card_insert_of_notMem hi]
      have h1 : Cost (.own (ι → Prop)) (fun x => x i) 0 := (Cost.own (ι → Prop)).eval i
      exact (h1.andProp ih).le (by omega)
  simpa [Nat.card_eq_fintype_card] using H Finset.univ

lemma Gates.existsFin [Finite ι] :
    Gates (fun x : ι → Prop => ∃ i, x i) (4 * (1 + Nat.card ι)) := by
  have h1 : Gates (fun x : ι → Prop => fun i => ¬ x i) (Nat.card ι) :=
    (Cost.piConst (fun i => ((Cost.own (ι → Prop)).eval i).notProp)).le (by omega)
  have h2 : Gates (fun x : ι → Prop => ¬ ∀ i, ¬ x i) (Nat.card ι + Nat.card ι + 1) :=
    (h1.map Gates.allFin).notProp
  exact (h2.congr (by simp)).le (by omega)

lemma Gates.eq_pin [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : α × α => p.1 = p.2) (2 * width α) := by
  have be : Gates (fun p : Bool × Bool => p.1 = p.2) 1 :=
    Gates.binary (fun x y => @decide (x = y) (Classical.propDecidable _))
  have h1 : Gates (fun p : α × α => fun i : Bus.Pin α => Bus.send p.1 i = Bus.send p.2 i)
      (width α * 1) := by
    apply Cost.piConst
    intro i
    exact (((Cost.own (α × α)).fst.send_wire.eval i).pair
      ((Cost.own (α × α)).snd.send_wire.eval i)).map be
  have h2 : Gates (fun p : α × α => ∀ i : Bus.Pin α, Bus.send p.1 i = Bus.send p.2 i)
      (width α * 1 + width α) :=
    h1.map Gates.allFin
  exact (h2.congr (fun _ => propext (funext_iff.symm.trans Bus.inj.eq_iff))).le (by omega)

lemma Gates.itePin [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun u : Prop × α × α =>
      @ite _ u.1 (Classical.propDecidable _) u.2.1 u.2.2) (4 * width α) := by
  rw [mul_comm]
  apply Cost.pins
  intro i
  have h1 : Cost (.own (Prop × α × α)) (fun u => decide u.1) 0 :=
    (Cost.own _).fst.decide_wire _
  have h2 : Cost (.own (Prop × α × α)) (fun u => Bus.send u.2.1 i) 0 :=
    (Cost.own _).snd.fst.send_wire.eval i
  have h3 : Cost (.own (Prop × α × α)) (fun u => Bus.send u.2.2 i) 0 :=
    (Cost.own _).snd.snd.send_wire.eval i
  have h4 : Cost (.own (Prop × α × α))
      (fun u => (decide u.1 && Bus.send u.2.1 i) || (!decide u.1 && Bus.send u.2.2 i)) 4 :=
    ((h1.andBool h2).orBool (h1.notBool.andBool h3)).le (by omega)
  exact h4.congr (by intro u; split <;> simp_all)

lemma Cost.itePin [Bus α] [Finite (Bus.Pin α)]
    {p : σ → Prop} [∀ s, Decidable (p s)] {x y : σ → α}
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * width α) :=
  ((hp.pair (hx.pair hy)).map Gates.itePin).congr (by intro s; congr)

lemma Gates.iteSign :
    Gates (fun v : Prop => if v then (1 : SignType) else 0) 0 := by
  apply Cost.zero_send
  rintro (_ | ⟨⟩)
  · exact ((Cost.own Prop).decide_wire _).congr (by
      intro v; by_cases hv : v <;> simp [hv, Bus.send, Bus.equiv, Bus.induce, signEquiv])
  · exact (Cost.const _ false).congr (by
      intro v; by_cases hv : v <;> simp [hv, Bus.send, Bus.equiv, Bus.induce, signEquiv])

end BoolProp

/-! ## 4. Scoped Nat Bus, Arithmetic, Popcount, and Ready Instances -/

namespace RadixWire

scoped instance instBusNat : Bus ℕ where
  Pin := ℕ
  send := Nat.testBit
  inj _ _ h := Nat.eq_of_testBit_eq (congrFun h)

variable {D : Deck σ}

lemma high_fin {n : ℕ} (x : Fin n) (i : ℕ) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false := by
  have hp : n ≤ 2 ^ i := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  exact Nat.testBit_lt_two_pow (x.isLt.trans_le hp)

lemma ext_low_fin {n : ℕ} (x y : Fin n) (b : ℕ) (hb : Nat.clog 2 n ≤ b)
    (h : ∀ i : Fin b, x.val.testBit i = y.val.testBit i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i b with hl | hg
  · exact h ⟨i, hl⟩
  · rw [high_fin x i (hb.trans hg), high_fin y i (hb.trans hg)]

lemma Cost.fin {n : ℕ} {x : σ → ℕ} (hf : ∀ s, x s < n) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hf s⟩ : Fin n)) k :=
  h.makes.restrict (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.val i, rfl⟩)

lemma Gates.fin_val (n : ℕ) : Gates (@Fin.val n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
  · exact .inl ⟨⟨i, hl⟩, rfl⟩
  · exact .inr ⟨false, funext (fun x => (high_fin x i hg).symm)⟩

lemma Gates.testBit (i : ℕ) : Gates (fun x : ℕ => x.testBit i) 0 :=
  Cost.zero_bool.mpr (.inl ⟨i, rfl⟩)

lemma Gates.bit : Gates (fun p : Bool × ℕ => Nat.bit p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inl ⟨Sum.inl (), funext (fun _ => (Nat.testBit_bit_zero ..).symm)⟩
  · exact .inl ⟨Sum.inr i, funext (fun _ => (Nat.testBit_bit_succ ..).symm)⟩

lemma Gates.modTwo (n : ℕ) : Gates (fun x : ℕ => x % 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (x % 2 ^ n).testBit i) ∈ _
  by_cases h : i < n
  · simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
    exact .inl ⟨i, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_mod_two_pow, h])⟩

lemma Gates.divTwo (n : ℕ) : Gates (fun x : ℕ => x / 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  exact .inl ⟨i + n, funext (fun _ => (Nat.testBit_div_two_pow ..).symm)⟩

lemma Gates.half : Gates (fun x : ℕ => x / 2) 0 := Gates.divTwo 1

lemma Gates.boolNat : Gates Bool.toNat 0 := by
  have h : Gates (fun b : Bool => Nat.bit b 0) 0 :=
    ((Cost.own Bool).pair (Cost.const _ (0 : ℕ))).map Gates.bit
  exact h.congr (by decide)

private def lowBit (x : ℕ) : Bool := x.testBit 0

private def maj3 (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

private lemma Cost.maj3 {a b c : σ → Bool}
    (ha : Cost D a 0) (hb : Cost D b 0) (hc : Cost D c 0) :
    Cost D (fun s => maj3 (a s) (b s) (c s)) 4 :=
  ((ha.andBool hb).orBool ((ha.orBool hb).andBool hc)).le (by omega)

private lemma recLow (x : ℕ) : x = Nat.bit (lowBit x) (x / 2) := by
  simp only [lowBit, Nat.testBit_zero, Nat.bit]
  have h := Nat.div_add_mod x 2
  rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm] <;> omega

private def addCarry (x y : ℕ) (b : Bool) : ℕ := x + y + b.toNat

private lemma addCarry_rec (x y : ℕ) (b : Bool) :
    Nat.bit (xor b (xor (lowBit x) (lowBit y)))
      (addCarry (x / 2) (y / 2) (maj3 (lowBit x) (lowBit y) b)) = addCarry x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases lowBit x <;> cases lowBit y <;> cases b <;>
    simp [Nat.bit, addCarry, maj3] <;> omega

private lemma addCarry_cost (n : ℕ) {D : Deck σ} {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => addCarry (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s).toNat) 0 := hb.map Gates.boolNat
    exact h.congr (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hlx : Cost D (fun s => lowBit (x s)) 0 := hx.map (Gates.testBit 0)
    have hly : Cost D (fun s => lowBit (y s)) 0 := hy.map (Gates.testBit 0)
    have hc : Cost D (fun s => maj3 (lowBit (x s)) (lowBit (y s)) (b s)) 4 :=
      Cost.maj3 hlx hly hb
    rw [show 16 * (n + 1) = 4 + (16 * n + 12) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj3 (lowBit (x s)) (lowBit (y s)) (b s)))
    have hsumBit : Cost (D.add (fun s => maj3 (lowBit (x s)) (lowBit (y s)) (b s)))
        (fun s => xor (b s) (xor (lowBit (x s)) (lowBit (y s)))) 2 :=
      ((hb.weaken _).xorBool ((hlx.weaken _).xorBool (hly.weaken _))).le (by omega)
    have hstep := (hsumBit.pair hr).map Gates.bit
    exact (hstep.congr (fun s => addCarry_rec ..)).le (by omega)

lemma Cost.addN (n : ℕ) {x y : σ → ℕ}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * n) := by
  apply hx.bind₂ hy
  have h := addCarry_cost n fx fy
    ((Cost.last D x).weaken y) (Cost.last (D.add x) y) (Cost.const _ false)
  exact h.congr (fun s => by simp [addCarry])

private def ltBorrow (x y : ℕ) (b : Bool) : Bool := decide (x < y + b.toNat)

private lemma ltBorrow_rec (x y : ℕ) (b : Bool) :
    ltBorrow (x / 2) (y / 2) (maj3 (!lowBit x) (lowBit y) b) = ltBorrow x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases lowBit x <;> cases lowBit y <;> cases b <;>
    simp [Nat.bit, ltBorrow, maj3] <;> omega

private lemma ltBorrow_cost (n : ℕ) {D : Deck σ} {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => ltBorrow (x s) (y s) (b s)) (8 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    exact hb.congr (by intro s; rw [fx, fy]; cases b s <;> decide)
  | succ n ih =>
    have hlx : Cost D (fun s => !lowBit (x s)) 1 := (hx.map (Gates.testBit 0)).notBool
    have hly : Cost D (fun s => lowBit (y s)) 0 := hy.map (Gates.testBit 0)
    have hc : Cost D (fun s => maj3 (!lowBit (x s)) (lowBit (y s)) (b s)) 8 := by
      rw [show (8 : ℕ) = 1 + 7 by omega]
      apply hlx.bind
      exact (Cost.maj3 (Cost.last _ _) (hly.weaken _) (hb.weaken _)).le (by omega)
    rw [show 8 * (n + 1) = 8 + 8 * n by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj3 (!lowBit (x s)) (lowBit (y s)) (b s)))
    exact hr.congr (fun s => ltBorrow_rec ..)

lemma Cost.ltN (n : ℕ) {x y : σ → ℕ}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 8 * n) := by
  apply hx.bind₂ hy
  have h := ltBorrow_cost n fx fy
    ((Cost.last D x).weaken y) (Cost.last (D.add x) y) (Cost.const _ false)
  have h2 := h.map Gates.true_eq
  exact (h2.congr (fun s => by simp [ltBorrow])).le (by omega)

lemma Gates.fin_lt (n : ℕ) :
    Gates (fun p : Fin n × Fin n => p.1 < p.2) (8 * Nat.clog 2 n) := by
  have hp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have h := Cost.ltN (Nat.clog 2 n)
    (x := fun p : Fin n × Fin n => p.1.val) (y := fun p : Fin n × Fin n => p.2.val)
    (fun p => p.1.isLt.trans_le hp) (fun p => p.2.isLt.trans_le hp)
    ((Cost.own _).fst.map (Gates.fin_val n))
    ((Cost.own _).snd.map (Gates.fin_val n))
  exact (h.congr (fun _ => rfl)).le (by omega)

lemma Gates.fin_le (n : ℕ) :
    Gates (fun p : Fin n × Fin n => p.1 ≤ p.2) (8 * Nat.clog 2 n + 1) := by
  have h1 : Gates (fun p : Fin n × Fin n => (p.2, p.1)) 0 :=
    (Cost.own _).snd.pair (Cost.own _).fst
  have h2 := (h1.map (Gates.fin_lt n)).notProp
  exact (h2.congr (fun p => propext not_lt)).le (by omega)

lemma Cost.sumBound {ι : Type} (s : Finset ι) (n : ℕ) {f : σ → ι → ℕ} {ks : ι → ℕ}
    (h : ∀ i ∈ s, Cost D (fun x => f x i) (ks i))
    (hlt : ∀ x, s.sum (f x) < 2 ^ n) :
    Cost D (fun x => s.sum (f x)) (s.sum ks + s.card * (16 * n)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, add_zero]
    exact Cost.const _ 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at hlt ⊢
    have h1 : ∀ x, f x i < 2 ^ n := fun x => by have := hlt x; omega
    have h2 : ∀ x, s.sum (f x) < 2 ^ n := fun x => (Nat.le_add_left ..).trans_lt (hlt x)
    have hi_c := h i (Finset.mem_insert_self i s)
    have hs_c := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) h2
    exact (Cost.addN n h1 h2 hi_c hs_c).le (by
      rw [Finset.card_insert_of_notMem hi]
      ring_nf
      omega)

lemma pop_eq {I : Type} [Fintype I] (p : I → Prop) :
    pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma pop_le {I : Type} [Finite I] (p : I → Prop) : pop p ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

lemma pop_gates {I : Type} [Finite I] :
    Gates (@pop I) (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  let _ := Fintype.ofFinite I
  let n := Nat.clog 2 (Nat.card I) + 1
  have hlt : ∀ p : I → Prop, (∑ i : I, if p i then 1 else 0) < 2 ^ n := by
    intro p
    rw [← pop_eq]
    have hle : pop p ≤ Nat.card I := pop_le p
    have hp : Nat.card I ≤ 2 ^ Nat.clog 2 (Nat.card I) :=
      Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hpow : 2 ^ Nat.clog 2 (Nat.card I) < 2 ^ n :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    omega
  have hi : ∀ i : I, Cost (.own (I → Prop)) (fun p => if p i then (1 : ℕ) else 0) 0 := by
    intro i
    have h0 : Cost (.own (I → Prop)) (fun p => (decide (p i)).toNat) 0 :=
      (((Cost.own (I → Prop)).eval i).decide_wire _).map Gates.boolNat
    exact h0.congr (fun p => by by_cases hp : p i <;> simp [hp])
  have hsum := Cost.sumBound (D := .own (I → Prop)) Finset.univ n (fun i _ => hi i) hlt
  rw [Finset.sum_const_zero, zero_add, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
  have hbd : Nat.card I * (16 * n) ≤ 4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) := by
    dsimp [n]; nlinarith
  exact (hsum.congr (fun p => (pop_eq p).symm)).le hbd

lemma Gates.lt_pop_const {I : Type} [Finite I] (j : ℕ) (hj : j ≤ Nat.card I) :
    Cost (.own (I → Prop)) (fun p => j < pop p)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) + 8 * (Nat.clog 2 (Nat.card I) + 1)) := by
  let n := Nat.clog 2 (Nat.card I) + 1
  have hpow : Nat.card I < 2 ^ n := by
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 (Nat.card I)))
    dsimp [n]; omega
  exact (Cost.ltN n (x := fun _ => j) (y := @pop I)
    (fun _ => lt_of_le_of_lt hj hpow) (fun p => lt_of_le_of_lt (pop_le p) hpow)
    (Cost.const _ j) pop_gates).le (by omega)

lemma Gates.fin_split_pow (t k : ℕ) :
    Gates (fun i : Fin (t * 2 ^ k) =>
      ((⟨i.val / 2 ^ k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩ : Fin t),
       (⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)))) 0 := by
  have h1 : Cost (.own (Fin (t * 2 ^ k))) (fun i : Fin (t * 2 ^ k) => i.val / 2 ^ k) 0 :=
    ((Cost.own _).map (Gates.fin_val _)).map (Gates.divTwo k)
  have h2 : Cost (.own (Fin (t * 2 ^ k))) (fun i : Fin (t * 2 ^ k) => i.val % 2 ^ k) 0 :=
    ((Cost.own _).map (Gates.fin_val _)).map (Gates.modTwo k)
  exact (Cost.fin _ h1).pair (Cost.fin _ h2)

private def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Equiv.ofBijective (fun x i => x.val.testBit i) (by
    have hc : Nat.card (Fin (2 ^ n)) = Nat.card (Bits n) := by
      rw [Nat.card_fin, Nat.card_fun, Nat.card_fin]
      have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
      rw [hb]
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hc⟩
    intro x y h
    exact ext_low_fin x y n (by rw [Nat.clog_pow _ _ (by decide : 1 < 2)]) (congrFun h))

private def ofBits {n : ℕ} (b : Bits n) : ℕ := ((bitsEquiv n).symm b).val

private lemma ofBits_lt {n : ℕ} (b : Bits n) : ofBits b < 2 ^ n :=
  ((bitsEquiv n).symm b).isLt

private lemma testBit_ofBits {n : ℕ} (b : Bits n) (i : Fin n) :
    (ofBits b).testBit i = b i :=
  congrFun ((bitsEquiv n).apply_symm_apply b) i

private lemma ofBits_testBit {n : ℕ} (x : ℕ) (hx : x < 2 ^ n) :
    ofBits (fun i : Fin n => x.testBit i) = x :=
  congrArg Fin.val ((bitsEquiv n).symm_apply_apply ⟨x, hx⟩)

private lemma Gates.fromBits (n : ℕ) : Gates (@ofBits n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i n with hl | hg
  · exact .inl ⟨⟨⟨i, hl⟩, ()⟩, funext (fun b => (testBit_ofBits b ⟨i, hl⟩).symm)⟩
  · exact .inr ⟨false, funext (fun b =>
      (Nat.testBit_lt_two_pow ((ofBits_lt b).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hg))).symm)⟩

/-! ## 5. Scoped Ready Bus Instances -/

lemma Ready.empty [Bus α] [IsEmpty (Bus.Pin α)] : Ready α := by
  constructor
  by_cases h : Nonempty α
  · have hv : ∀ u, Valid α u := fun u => ⟨h.some, Subsingleton.elim ..⟩
    have heq : ∀ p : (Bus.Pin α → Bool) × (Prop × Prop), updated α p.1 p.2 = p.2 := by
      rintro ⟨u, p⟩; simp [updated, hv]
    exact ((Cost.own _).snd.congr (fun p => (heq p).symm)).le (by omega)
  · have hv : ∀ u, ¬ Valid α u := fun u ⟨a, _⟩ => h ⟨a⟩
    have heq : ∀ p : (Bus.Pin α → Bool) × (Prop × Prop),
        updated α p.1 p.2 = (False, p.2.2) := by
      rintro ⟨u, p⟩; simp [updated, hv]
    exact (((Cost.const _ False).pair (Cost.own _).snd.snd).congr
      (fun p => (heq p).symm)).le (by omega)

lemma Ready.of_test [Bus α] [Finite (Bus.Pin α)]
    (h : Gates (Valid α) (64 * width α)) : Ready α := by
  cases isEmpty_or_nonempty (Bus.Pin α)
  · exact Ready.empty
  have hp : 1 ≤ width α := Nat.card_pos
  constructor
  have h1 : Cost (.own ((Bus.Pin α → Bool) × (Prop × Prop)))
      (fun p => p.2.1 ∧ Valid α p.1) (64 * width α + 1) :=
    ((Cost.own _).snd.fst.andProp ((Cost.own _).fst.map h)).le (by omega)
  have h2a : Cost (.own ((Bus.Pin α → Bool) × (Prop × Prop)))
      (fun p => fun i : Bus.Pin α => p.1 i = false) (width α) := by
    have b0 : Gates (fun b : Bool => b = false) 1 := by
      have hn : Gates (fun b : Bool => (!b) = true) 1 := Gates.notBool.map Gates.true_eq
      exact hn.congr (by intro b; cases b <;> decide)
    exact (Cost.piConst (fun i => ((Cost.own _).fst.eval i).map b0)).le (by unfold width; omega)
  have h2b : Cost (.own ((Bus.Pin α → Bool) × (Prop × Prop)))
      (fun p => ∀ i : Bus.Pin α, p.1 i = false) (width α + width α) :=
    h2a.map Gates.allFin
  have h2 : Cost (.own ((Bus.Pin α → Bool) × (Prop × Prop)))
      (fun p => p.2.2 ∧ ∀ i : Bus.Pin α, p.1 i = false) (width α + width α + 1) :=
    ((Cost.own _).snd.snd.andProp h2b).le (by omega)
  exact (h1.pair h2).le (by omega)

lemma Ready.full [Bus α] [Finite (Bus.Pin α)] (h : ∀ u, Valid α u) : Ready α :=
  Ready.of_test (((Cost.const _ True).congr (fun u => propext (by simp [h u]))).le (by omega))

scoped instance instReadyUnit : Ready Unit :=
  letI : IsEmpty (Bus.Pin Unit) := inferInstanceAs (IsEmpty Empty)
  Ready.empty

scoped instance instReadyBool : Ready Bool :=
  Ready.full (fun u => ⟨u (), funext (fun | () => rfl)⟩)

scoped instance instReadyProp : Ready Prop := by
  apply Ready.full
  intro u
  refine ⟨u (), ?_⟩
  funext i; cases i
  change @decide (u () = true) (Classical.propDecidable _) = _
  simp

scoped instance instReadyFin (n : ℕ) : Ready (Fin n) := by
  by_cases he : Nat.clog 2 n = 0
  · have : IsEmpty (Bus.Pin (Fin n)) := by
      change IsEmpty (Fin (Nat.clog 2 n)); rw [he]; infer_instance
    exact Ready.empty
  have hn : n ≠ 0 := by rintro rfl; exact he (by simp)
  apply Ready.of_test
  rw [width_fin]
  have hp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hv (u : Bits (Nat.clog 2 n)) : (¬ n - 1 < ofBits u) ↔ Valid (Fin n) u := by
    constructor
    · intro h
      refine ⟨⟨ofBits u, by omega⟩, funext fun i => testBit_ofBits u i⟩
    · rintro ⟨i, rfl⟩
      have h1 : ofBits (fun j : Fin (Nat.clog 2 n) => i.val.testBit j) = i.val :=
        ofBits_testBit i.val (i.isLt.trans_le hp)
      change ¬ n - 1 < ofBits (fun j : Fin (Nat.clog 2 n) => i.val.testBit j)
      rw [h1]; omega
  have c : Cost (.own (Bits (Nat.clog 2 n))) (fun u => n - 1 < ofBits u) (8 * Nat.clog 2 n) :=
    (Cost.ltN (Nat.clog 2 n) (x := fun _ => n - 1) (y := @ofBits (Nat.clog 2 n))
      (fun _ => by omega) ofBits_lt (Cost.const _ _) (Gates.fromBits _)).le (by omega)
  exact ((c.notProp).congr (fun u => propext (hv u))).le (by omega)

scoped instance instReadyProd [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)]
    [Ready α] [Ready β] : Ready (α × β) := by
  let f (p : (Bus.Pin (α × β) → Bool) × (Prop × Prop)) :=
    updated α (fun i => p.1 (Sum.inl i)) (updated β (fun j => p.1 (Sum.inr j)) p.2)
  constructor
  have h1 : Cost (.own ((Bus.Pin (α × β) → Bool) × (Prop × Prop)))
      (fun p => updated β (fun j => p.1 (Sum.inr j)) p.2) (1024 * width β) := by
    have hi : Cost (.own ((Bus.Pin (α × β) → Bool) × (Prop × Prop)))
        (fun p => (fun j : Bus.Pin β => p.1 (Sum.inr j), p.2)) 0 :=
      (Cost.piZero (fun j => (Cost.own _).fst.eval (Sum.inr j))).pair (Cost.own _).snd
    exact (hi.map (Ready.step (α := β))).le (by omega)
  have h2 : Gates f (1024 * width (α × β)) := by
    have hi : Cost (.own ((Bus.Pin (α × β) → Bool) × (Prop × Prop)))
        (fun p => (fun i : Bus.Pin α => p.1 (Sum.inl i),
          updated β (fun j => p.1 (Sum.inr j)) p.2)) (1024 * width β) :=
      ((Cost.piZero (fun i => (Cost.own _).fst.eval (Sum.inl i))).pair h1).le (by omega)
    rw [width_prod, mul_add]
    exact (hi.map (Ready.step (α := α))).le (by omega)
  apply h2.congr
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

scoped instance instReadyPi {A : ι → Type} [∀ i, Bus (A i)] [∀ i, Ready (A i)] [Finite ι]
    [∀ i, Finite (Bus.Pin (A i))] : Ready (∀ i, A i) := by
  let _ := Fintype.ofFinite ι
  let f (s : Finset ι) (u : Bus.Pin (∀ i, A i) → Bool) (p : Prop × Prop) :=
    (p.1 ∧ ∀ i ∈ s, Valid (A i) (fun j => u ⟨i, j⟩),
     p.2 ∧ ∀ i ∈ s, ∀ j, u ⟨i, j⟩ = false)
  have h : ∀ s : Finset ι,
      Gates (fun p : (Bus.Pin (∀ i, A i) → Bool) × (Prop × Prop) => f s p.1 p.2)
        (1024 * ∑ i ∈ s, width (A i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have heq : ∀ p : (Bus.Pin (∀ i, A i) → Bool) × (Prop × Prop), f ∅ p.1 p.2 = p.2 := by
        rintro ⟨u, p⟩; simp [f]
      exact ((Cost.own _).snd.congr (fun p => (heq p).symm)).le (by simp)
    | @insert i s hi ih =>
      have hp : Cost (.own ((Bus.Pin (∀ i, A i) → Bool) × (Prop × Prop)))
          (fun p => (fun j : Bus.Pin (A i) => p.1 ⟨i, j⟩, f s p.1 p.2))
          (1024 * ∑ j ∈ s, width (A j)) :=
        ((Cost.piZero (fun j => (Cost.own _).fst.eval (⟨i, j⟩ : Bus.Pin (∀ i, A i)))).pair ih).le (by omega)
      have q := hp.map (Ready.step (α := A i))
      rw [Finset.sum_insert hi, mul_add]
      exact (q.congr (by intro p; simp [f, updated, and_assoc, and_comm, and_left_comm])).le
        (by omega)
  constructor
  rw [width_pi]
  apply (h Finset.univ).congr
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

end RadixWire

end Conjectures.Bsd.ShaFlatsIndstepV1
