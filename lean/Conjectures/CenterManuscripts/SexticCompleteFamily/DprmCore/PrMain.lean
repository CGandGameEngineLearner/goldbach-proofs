import Mathlib.Computability.Partrec
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaStatement
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.PrBasic

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Functions in `Nat.Partrec` have Diophantine graphs, assuming that Diophantine
sets are closed under bounded universal quantification
(`DprmCore.BoundedForallDioph`).

The proof is by induction on `Nat.Partrec`, with a strengthened statement
`GraphDioph f`: for all Diophantine functions `x y`, the set where
`y v ∈ f (x v)` is Diophantine.  Primitive recursion uses the Goedel beta
function to code the computation history, and minimisation uses the bounded
universal quantifier.
-/

namespace DprmCore

open Dioph

/-- The strengthened graph property used in the induction. -/
def GraphDioph (f : ℕ →. ℕ) : Prop :=
  ∀ {α : Type} {x y : (α → ℕ) → ℕ}, DiophFn x → DiophFn y → Dioph {v | y v ∈ f (x v)}

theorem bfa_apply (hB : BoundedForallDioph) {α : Type} {S : Set (Option α → ℕ)}
    (hS : Dioph S) {f : (α → ℕ) → ℕ} (hf : DiophFn f) :
    Dioph {v : α → ℕ | ∀ i < f v, Option.elim' i v ∈ S} :=
  hB hS hf

/-! ### Membership lemmas for the constructors of `Nat.Partrec` -/

theorem mem_seq_pair_iff (p q : Part ℕ) (y : ℕ) :
    y ∈ (Nat.pair <$> p <*> q) ↔ ∃ a b, a ∈ p ∧ b ∈ q ∧ y = Nat.pair a b := by
  simp only [Seq.seq, Part.mem_bind_iff, Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨h, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩

theorem mem_rfind_iff (f : ℕ →. ℕ) (a y : ℕ) :
    y ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) ↔
      0 ∈ f (Nat.pair a y) ∧ ∀ m < y, ∃ k, k ∈ f (Nat.pair a m) ∧ k ≠ 0 := by
  refine Nat.mem_rfind.trans ?_
  simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h2⟩
    exact ⟨hk, fun m hm => h2 hm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨0, h1, rfl⟩, fun hm => h2 _ hm⟩

/-- The value computed by primitive recursion, at a fixed parameter. -/
def precSeq (f g : ℕ →. ℕ) (a : ℕ) (n : ℕ) : Part ℕ :=
  n.rec (f a) fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))

theorem precSeq_zero (f g : ℕ →. ℕ) (a : ℕ) : precSeq f g a 0 = f a := rfl

theorem precSeq_succ (f g : ℕ →. ℕ) (a m : ℕ) :
    precSeq f g a (m + 1) = (precSeq f g a m).bind fun i => g (Nat.pair a (Nat.pair m i)) :=
  rfl

theorem mem_precSeq_iff_seq (f g : ℕ →. ℕ) (a n y : ℕ) :
    y ∈ precSeq f g a n ↔ ∃ s : ℕ → ℕ, s 0 ∈ f a ∧
      (∀ i < n, s (i + 1) ∈ g (Nat.pair a (Nat.pair i (s i)))) ∧ s n = y := by
  constructor
  · induction n generalizing y with
    | zero =>
      intro h
      exact ⟨fun _ => y, h, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
    | succ m ih =>
      intro h
      rw [precSeq_succ, Part.mem_bind_iff] at h
      obtain ⟨i, hi, hy⟩ := h
      obtain ⟨s, h0, hs, hsm⟩ := ih i hi
      refine ⟨fun k => if k = m + 1 then y else s k, ?_, ?_, ?_⟩
      · simp only [Nat.zero_ne_add_one, ite_false]
        exact h0
      · intro j hj
        by_cases hjm : j = m
        · subst hjm
          simp only [ite_true, Nat.ne_of_lt (Nat.lt_succ_self j), ite_false]
          rw [hsm]
          exact hy
        · have hj' : j < m := by omega
          have h1 : j + 1 ≠ m + 1 := by omega
          have h2 : j ≠ m + 1 := by omega
          simp only [h1, h2, ite_false]
          exact hs j hj'
      · simp
  · rintro ⟨s, h0, hs, rfl⟩
    have key : ∀ k ≤ n, s k ∈ precSeq f g a k := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        rw [precSeq_succ, Part.mem_bind_iff]
        exact ⟨s k, ih (by omega), hs k (by omega)⟩
    exact key n le_rfl

theorem mem_precSeq_iff_beta (f g : ℕ →. ℕ) (a n y : ℕ) :
    y ∈ precSeq f g a n ↔ ∃ c, Nat.beta c 0 ∈ f a ∧
      (∀ i < n, Nat.beta c (i + 1) ∈ g (Nat.pair a (Nat.pair i (Nat.beta c i)))) ∧
        Nat.beta c n = y := by
  rw [mem_precSeq_iff_seq]
  constructor
  · rintro ⟨s, h0, hs, hn⟩
    obtain ⟨c, hc⟩ := exists_beta_code s n
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [hc 0 (Nat.zero_le n)]
      exact h0
    · intro i hi
      rw [hc (i + 1) hi, hc i (Nat.le_of_lt hi)]
      exact hs i hi
    · rw [hc n le_rfl]
      exact hn
  · rintro ⟨c, h0, hs, hn⟩
    exact ⟨Nat.beta c, h0, hs, hn⟩

/-! ### The induction steps -/

theorem graph_zero : GraphDioph (pure 0) := by
  intro α x y _ hy
  refine Dioph.ext (dioph_eq hy (diophFn_const 0)) fun v => ?_
  show y v = 0 ↔ y v ∈ Part.some 0
  exact Part.mem_some_iff.symm

theorem graph_succ : GraphDioph (Nat.succ : ℕ → ℕ) := by
  intro α x y hx hy
  refine Dioph.ext (dioph_eq hy (diophFn_add hx (diophFn_const 1))) fun v => ?_
  show y v = x v + 1 ↔ y v ∈ Part.some (Nat.succ (x v))
  exact Part.mem_some_iff.symm

theorem graph_left : GraphDioph (fun n : ℕ => n.unpair.1 : ℕ → ℕ) := by
  intro α x y hx hy
  refine Dioph.ext (dioph_eq hy (diophFn_unpair1 hx)) fun v => ?_
  show y v = (x v).unpair.1 ↔ y v ∈ Part.some (x v).unpair.1
  exact Part.mem_some_iff.symm

theorem graph_right : GraphDioph (fun n : ℕ => n.unpair.2 : ℕ → ℕ) := by
  intro α x y hx hy
  refine Dioph.ext (dioph_eq hy (diophFn_unpair2 hx)) fun v => ?_
  show y v = (x v).unpair.2 ↔ y v ∈ Part.some (x v).unpair.2
  exact Part.mem_some_iff.symm

theorem graph_pair {f g : ℕ →. ℕ} (hf : GraphDioph f) (hg : GraphDioph g) :
    GraphDioph fun n => Nat.pair <$> f n <*> g n := by
  intro α x y hx hy
  have hx2 : DiophFn fun w : Option (Option α) → ℕ => x (w ∘ some ∘ some) :=
    diophFn_lift (diophFn_lift hx)
  have hy2 : DiophFn fun w : Option (Option α) → ℕ => y (w ∘ some ∘ some) :=
    diophFn_lift (diophFn_lift hy)
  have ha : DiophFn fun w : Option (Option α) → ℕ => w (some none) :=
    diophFn_lift diophFn_none
  have hb : DiophFn fun w : Option (Option α) → ℕ => w none := diophFn_none
  have T : Dioph {w : Option (Option α) → ℕ | w (some none) ∈ f (x (w ∘ some ∘ some)) ∧
      (w none ∈ g (x (w ∘ some ∘ some)) ∧
        y (w ∘ some ∘ some) = Nat.pair (w (some none)) (w none))} :=
    dioph_and (hf hx2 ha) (dioph_and (hg hx2 hb) (dioph_pair_eq ha hb hy2))
  refine Dioph.ext (Dioph.ex1_dioph (Dioph.ex1_dioph T)) fun v => ?_
  show (∃ a b, a ∈ f (x v) ∧ b ∈ g (x v) ∧ y v = Nat.pair a b) ↔ _
  rw [Set.mem_ofPred_eq, mem_seq_pair_iff]

theorem graph_comp {f g : ℕ →. ℕ} (hf : GraphDioph f) (hg : GraphDioph g) :
    GraphDioph fun n => g n >>= f := by
  intro α x y hx hy
  have hx1 : DiophFn fun w : Option α → ℕ => x (w ∘ some) := diophFn_lift hx
  have hy1 : DiophFn fun w : Option α → ℕ => y (w ∘ some) := diophFn_lift hy
  have T : Dioph {w : Option α → ℕ | w none ∈ g (x (w ∘ some)) ∧ y (w ∘ some) ∈ f (w none)} :=
    dioph_and (hg hx1 diophFn_none) (hf diophFn_none hy1)
  refine Dioph.ext (Dioph.ex1_dioph T) fun v => ?_
  show (∃ z, z ∈ g (x v) ∧ y v ∈ f z) ↔ y v ∈ (g (x v)).bind f
  exact Part.mem_bind_iff.symm

theorem graph_rfind (hB : BoundedForallDioph) {f : ℕ →. ℕ} (hf : GraphDioph f) :
    GraphDioph fun a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n) := by
  intro α x y hx hy
  have hx2 : DiophFn fun w : Option (Option α) → ℕ => x (w ∘ some ∘ some) :=
    diophFn_lift (diophFn_lift hx)
  have hi : DiophFn fun w : Option (Option α) → ℕ => w (some none) :=
    diophFn_lift diophFn_none
  have T : Dioph {w : Option (Option α) → ℕ |
      w none ∈ f (Nat.pair (x (w ∘ some ∘ some)) (w (some none))) ∧ w none ≠ 0} :=
    dioph_and (hf (diophFn_pair hx2 hi) diophFn_none) (dioph_ne diophFn_none (diophFn_const 0))
  have BF := bfa_apply hB (Dioph.ex1_dioph T) hy
  have H0 : Dioph {v : α → ℕ | 0 ∈ f (Nat.pair (x v) (y v))} :=
    hf (diophFn_pair hx hy) (diophFn_const 0)
  refine Dioph.ext (dioph_and H0 BF) fun v => ?_
  show (0 ∈ f (Nat.pair (x v) (y v)) ∧ ∀ m < y v, ∃ k, k ∈ f (Nat.pair (x v) m) ∧ k ≠ 0) ↔ _
  rw [Set.mem_ofPred_eq, mem_rfind_iff]

theorem graph_prec (hB : BoundedForallDioph) {f g : ℕ →. ℕ} (hf : GraphDioph f)
    (hg : GraphDioph g) :
    GraphDioph (Nat.unpaired fun a n =>
      n.rec (f a) fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) := by
  intro α x y hx hy
  -- level one: variables `u : Option α → ℕ`, the code is `u none`
  have hc1 : DiophFn fun u : Option α → ℕ => u none := diophFn_none
  have hA1 : DiophFn fun u : Option α → ℕ => (x (u ∘ some)).unpair.1 :=
    diophFn_unpair1 (diophFn_lift hx)
  have hN1 : DiophFn fun u : Option α → ℕ => (x (u ∘ some)).unpair.2 :=
    diophFn_unpair2 (diophFn_lift hx)
  have hy1 : DiophFn fun u : Option α → ℕ => y (u ∘ some) := diophFn_lift hy
  -- level two: `w none` is the index, `w (some none)` is the code
  have hi2 : DiophFn fun w : Option (Option α) → ℕ => w none := diophFn_none
  have hc2 : DiophFn fun w : Option (Option α) → ℕ => w (some none) :=
    diophFn_lift diophFn_none
  have hA2 : DiophFn fun w : Option (Option α) → ℕ => (x (w ∘ some ∘ some)).unpair.1 :=
    diophFn_unpair1 (diophFn_lift (diophFn_lift hx))
  have S : Dioph {w : Option (Option α) → ℕ |
      Nat.beta (w (some none)) (w none + 1) ∈
        g (Nat.pair (x (w ∘ some ∘ some)).unpair.1
          (Nat.pair (w none) (Nat.beta (w (some none)) (w none))))} :=
    hg (diophFn_pair hA2 (diophFn_pair hi2 (diophFn_beta hc2 hi2)))
      (diophFn_beta hc2 (diophFn_add hi2 (diophFn_const 1)))
  have BF := bfa_apply hB S hN1
  have T : Dioph {u : Option α → ℕ |
      Nat.beta (u none) 0 ∈ f (x (u ∘ some)).unpair.1 ∧
        ((∀ i < (x (u ∘ some)).unpair.2, Option.elim' i u ∈ {w : Option (Option α) → ℕ |
          Nat.beta (w (some none)) (w none + 1) ∈
            g (Nat.pair (x (w ∘ some ∘ some)).unpair.1
              (Nat.pair (w none) (Nat.beta (w (some none)) (w none))))}) ∧
          Nat.beta (u none) (x (u ∘ some)).unpair.2 = y (u ∘ some))} :=
    dioph_and (hf hA1 (diophFn_beta hc1 (diophFn_const 0)))
      (dioph_and BF (dioph_eq (diophFn_beta hc1 hN1) hy1))
  refine Dioph.ext (Dioph.ex1_dioph T) fun v => ?_
  show (∃ c, Nat.beta c 0 ∈ f (x v).unpair.1 ∧
      (∀ i < (x v).unpair.2, Nat.beta c (i + 1) ∈
        g (Nat.pair (x v).unpair.1 (Nat.pair i (Nat.beta c i)))) ∧
        Nat.beta c (x v).unpair.2 = y v) ↔ y v ∈ precSeq f g (x v).unpair.1 (x v).unpair.2
  rw [mem_precSeq_iff_beta]

/-- Every `Nat.Partrec` function has a Diophantine graph, in the
strengthened form `GraphDioph`. -/
theorem graphDioph_of_partrec (hB : BoundedForallDioph) {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    GraphDioph f := by
  induction hf with
  | zero => exact graph_zero
  | succ => exact graph_succ
  | left => exact graph_left
  | right => exact graph_right
  | pair _ _ hf hg => exact graph_pair hf hg
  | comp _ _ hf hg => exact graph_comp hf hg
  | prec _ _ hf hg => exact graph_prec hB hf hg
  | rfind _ hf => exact graph_rfind hB hf

/-- **Computable functions are Diophantine** (assuming bounded universal
quantifier elimination). -/
theorem dioph_of_partrec (hB : BoundedForallDioph) {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} :=
  graphDioph_of_partrec hB hf (Dioph.proj_dioph 0) (Dioph.proj_dioph 1)

end DprmCore
