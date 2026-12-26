import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1

/-!
Core `Deck` / `Makes` / `Cost` / `Gates` lemmas for `FlatsIndstepDiagCloseV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Wire/Deck.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open Conjectures.Bsd.ShaFlatsIndstepV1

variable {σ τ : Type} {S T U : Signals σ} {M : Moves σ} {k l : ℕ}

def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (· ∘ f) '' S

lemma Signals.free_mono (h : S ⊆ T.free) : S.free ⊆ T.free :=
  Set.union_subset h Set.subset_union_right

lemma Signals.pull_free (f : τ → σ) : (Signals.pull S f).free = Signals.pull S.free f := by
  simp only [Signals.pull, Signals.free, Set.image_union, ← Set.range_comp]; rfl

namespace MakesAux

lemma sub (h : T ⊆ S) : Makes M S T k := .free (fun _ ht => .inl (h ht))

lemma of_op {z} (hz : Op M S z) : Makes M S {z} 1 :=
  .step hz (sub (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))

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
  input h (fun _ hs => .inl (hSU hs))

lemma output (h : Makes M S T k) (hUT : U ⊆ T.free) : Makes M S U k := by
  induction h with
  | free hh => exact .free (hUT.trans (Signals.free_mono hh))
  | step hz _ ih => exact .step hz (ih hUT)

lemma restrict (h : Makes M S T k) (hUT : U ⊆ T) : Makes M S U k :=
  output h (fun _ hu => .inl (hUT hu))

lemma bind (h : Makes M S T k) (g : Makes M (S ∪ T) U l) :
    Makes M S U (k + l) := by
  induction h with
  | free hh =>
    exact le (input g (Set.union_subset Set.subset_union_left hh)) (by omega)
  | step hz _ ih =>
    rw [Nat.add_right_comm]
    exact .step hz (ih (weaken g (Set.union_subset_union_left _ (Set.subset_insert ..))))

lemma pass (h : Makes M S T k) (hUS : U ⊆ S) :
    Makes M S (U ∪ T) k := by
  induction h with
  | free hh => exact .free (Set.union_subset (hUS.trans Set.subset_union_left) hh)
  | step hz _ ih => exact .step hz (ih (hUS.trans (Set.subset_insert ..)))

lemma trans (h : Makes M S T k) (g : Makes M T U l) : Makes M S U (k + l) :=
  bind h (weaken g Set.subset_union_right)

lemma union (h : Makes M S T k) (g : Makes M S U l) :
    Makes M S (T ∪ U) (k + l) :=
  bind h (pass (weaken g Set.subset_union_left) Set.subset_union_right)

lemma iUnion {ι : Type} [Fintype ι] {A : ι → Signals σ} {c : ι → ℕ}
    (h : ∀ i, Makes M S (A i) (c i)) :
    Makes M S (⋃ i, A i) (∑ i, c i) := by
  classical
  suffices ∀ s : Finset ι, Makes M S (⋃ i ∈ s, A i) (∑ i ∈ s, c i) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using sub (M := M) (k := 0) (Set.empty_subset S)
  | @insert i s his ih => simpa [his] using union (h i) ih

lemma pull (h : Makes M S T k) (f : τ → σ) {N : Moves τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, m ∘ f = f ∘ n) :
    Makes N (Signals.pull S f) (Signals.pull T f) k := by
  induction h with
  | free hh => exact .free (by rw [Signals.pull_free]; exact Set.image_mono hh)
  | @step S T k z hz more ih =>
    apply Makes.step (z := z ∘ f)
    · have hp {x} (hx : x ∈ S.free) : x ∘ f ∈ (Signals.pull S f).free := by
        rw [Signals.pull_free]; exact ⟨x, hx, rfl⟩
      cases hz with
      | compute g hx hy => exact .compute g (hp hx) (hp hy)
      | shift hm hx =>
        obtain ⟨n, hn, hc⟩ := hf _ hm
        rw [Function.comp_assoc, hc]; exact .shift hn (hp hx)
    simpa [Signals.pull, Set.image_insert_eq] using ih

lemma extend (h : Makes M S T k) (f : σ → τ) {U : Signals τ} {N : Moves τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, n ∘ f = f ∘ m) (hS : S ⊆ Signals.pull U f) :
    ∃ V, Makes N U V k ∧ T ⊆ Signals.pull V f := by
  induction h generalizing U with
  | free hh =>
    refine ⟨_, .free (Set.Subset.refl _), hh.trans ?_⟩
    rw [← Signals.pull_free]; exact Set.union_subset_union_left _ hS
  | @step S T k z hz more ih =>
    have he : ∃ w, Op N U w ∧ w ∘ f = z := by
      have ha : S.free ⊆ Signals.pull U.free f := by
        rw [← Signals.pull_free]; exact Set.union_subset_union_left _ hS
      cases hz with
      | compute g hx hy =>
        obtain ⟨_, hu, rfl⟩ := ha hx
        obtain ⟨_, hv, rfl⟩ := ha hy
        exact ⟨_, .compute g hu hv, rfl⟩
      | shift hm hx =>
        obtain ⟨_, hu, rfl⟩ := ha hx
        obtain ⟨_, hn, hc⟩ := hf _ hm
        exact ⟨_, .shift hn hu, by rw [Function.comp_assoc, hc]; rfl⟩
    obtain ⟨w, hw, rfl⟩ := he
    obtain ⟨V, hV, hT⟩ := ih (U := insert w U) (by
      unfold Signals.pull; rw [Set.image_insert_eq]; exact Set.insert_subset_insert hS)
    exact ⟨V, .step hw hV, hT⟩

lemma zero (h : Makes M S T 0) : T ⊆ S.free := by
  cases h; assumption

end MakesAux

variable {α β : Type} [Bus α] [Bus β] {D : Deck σ}
  {x : σ → α} {y : σ → β}

lemma bus_card (α : Type) [Bus α] [Finite (Bus.Pin α)] : Nat.card α ≤ 2 ^ width α :=
  (Nat.card_le_card_of_injective _ (Bus.inj (α := α))).trans
    (by rw [Nat.card_fun]; simp [width])

lemma bus_finite (α : Type) [Bus α] [Finite (Bus.Pin α)] : Finite α :=
  Finite.of_injective _ (Bus.inj (α := α))

lemma signals_pull (x : σ → α) (f : τ → σ) :
    Signals.pull (signals x) f = signals (x ∘ f) := by
  unfold signals Signals.pull; rw [← Set.range_comp]; rfl

def deckAdd (D : Deck σ) (x : σ → α) : Deck σ :=
  { D with wires := D.wires ∪ signals x }

def deckPull (D : Deck σ) (f : τ → σ) : Deck τ :=
  { wires := Signals.pull D.wires f }

namespace CostAux

lemma makes (h : Cost D x k) : Makes D.moves D.wires (signals x) k := h

lemma le (h : Cost D x k) (hkl : k ≤ l) : Cost D x l :=
  MakesAux.le h hkl

lemma const (D : Deck σ) (a : α) : Cost D (fun _ => a) 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact .inr ⟨_, rfl⟩)

lemma bind (h : Cost D x k) (g : Cost (deckAdd D x) y l) : Cost D y (k + l) :=
  MakesAux.bind h g

lemma map {f : α → β} (h : Cost D x k) (g : Gates f l) :
    Cost D (fun s => f (x s)) (k + l) := by
  apply MakesAux.trans h
  have := MakesAux.pull g x (N := D.moves) (fun _ hm => hm.elim)
  change Makes _ (Signals.pull (signals id) x) _ _ at this
  rwa [signals_pull, signals_pull] at this

lemma src (x : σ → α) : Cost (.src x) x 0 :=
  MakesAux.sub (Set.Subset.refl _)

lemma own (α : Type) [Bus α] : Cost (.own α) id 0 := src _

lemma last (D : Deck σ) (x : σ → α) : Cost (deckAdd D x) x 0 :=
  MakesAux.sub Set.subset_union_right

lemma weaken (h : Cost D x k) (y : σ → β) : Cost (deckAdd D y) x k :=
  MakesAux.weaken h Set.subset_union_left

lemma pull_zero (h : Cost D x 0) (f : τ → σ) :
    Cost (deckPull D f) (fun t => x (f t)) 0 := by
  apply Makes.free
  change signals (x ∘ f) ⊆ (Signals.pull D.wires f).free
  rw [← signals_pull, Signals.pull_free]
  exact Set.image_mono (MakesAux.zero h)

lemma pull (h : Cost D x k) (f : τ → σ) (hm : D.moves = ∅ := by rfl) :
    Cost (deckPull D f) (fun t => x (f t)) k := by
  have := MakesAux.pull h f (N := ∅) (by simp [hm])
  rwa [signals_pull] at this

lemma extend {f : τ → σ} {z : τ → α} (h : Cost (deckPull D f) z k) :
    ∃ S, Makes D.moves D.wires S k ∧ signals z ⊆ Signals.pull S f :=
  MakesAux.extend h f (fun _ hm => hm.elim) (Set.Subset.refl _)

lemma congr (h : Cost D x k) {x' : σ → α} (he : ∀ s, x s = x' s) :
    Cost D x' k := funext he ▸ h

end CostAux

lemma gates_le {f : α → β} (h : Gates f k) (hkl : k ≤ l) : Gates f l :=
  CostAux.le h hkl

lemma gates_congr {f f' : α → β} (h : Gates f k) (he : ∀ a, f a = f' a) :
    Gates f' k := funext he ▸ h

section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Bus (A i)]

lemma CostAux.eval {x : σ → ∀ i, A i} (h : Cost D x k) (i : ι) :
    Cost D (fun s => x s i) k :=
  MakesAux.restrict h (by rintro _ ⟨j, rfl⟩; exact ⟨⟨i, j⟩, rfl⟩)

def tally [Finite ι] (f : ι → ℕ) : ℕ :=
  letI := Fintype.ofFinite ι
  ∑ i, f i

lemma tally_eq [Fintype ι] (f : ι → ℕ) : tally f = ∑ i, f i := by
  unfold tally; rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

lemma CostAux.pi [Fintype ι] {x : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D x (∑ i, ks i) :=
  MakesAux.restrict (MakesAux.iUnion (fun i => h i)) (by
    rintro _ ⟨⟨i, j⟩, rfl⟩; exact Set.mem_iUnion.mpr ⟨i, j, rfl⟩)

lemma CostAux.pi' [Finite ι] (x : σ → ∀ i, A i) (ks : ι → ℕ)
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D x (tally ks) :=
  letI := Fintype.ofFinite ι
  CostAux.pi h

lemma width_pi [Finite ι] [∀ i, Finite (Bus.Pin (A i))] :
    width (∀ i, A i) = tally fun i => width (A i) := by
  cases nonempty_fintype ι
  letI := fun i => Fintype.ofFinite (Bus.Pin (A i))
  change Nat.card (Σ i, Bus.Pin (A i)) = _
  simp [tally_eq, width, Nat.card_eq_fintype_card]

lemma width_fun [Finite ι] [Finite (Bus.Pin α)] :
    width (ι → α) = Nat.card ι * width α := by
  cases nonempty_fintype ι
  simp [width_pi, tally_eq, Nat.card_eq_fintype_card]

end Pi

lemma width_prod [Finite (Bus.Pin α)] [Finite (Bus.Pin β)] :
    width (α × β) = width α + width β :=
  Nat.card_sum

lemma CostAux.pair (h : Cost D x k) (g : Cost D y l) :
    Cost D (fun s => (x s, y s)) (k + l) :=
  MakesAux.restrict (MakesAux.union h g) (by
    rintro _ ⟨i | j, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨j, rfl⟩)

lemma CostAux.fst {z : σ → α × β} (h : Cost D z k) :
    Cost D (fun s => (z s).1) k :=
  MakesAux.restrict h (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)

lemma CostAux.snd {z : σ → α × β} (h : Cost D z k) :
    Cost D (fun s => (z s).2) k :=
  MakesAux.restrict h (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩)

end Conjectures.Bsd.FlatsIndstepDiagCloseV1
