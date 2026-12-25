import Mathlib
import Conjectures.Bsd.UpperSsFlatsStampV3.Walk
import Conjectures.Bsd.ClosureExportHwCoreMega.M09FlatsComplexity

/-!
The routed chain-equality stamp form: every request bit travels along a walk,
each edge carries one slot per traversing step, and the sign at a site is the
indicator that all chain equalities located at that site hold.
-/

namespace Conjectures.Bsd.UpperSsFlatsStampV3

open scoped Classical

noncomputable section

open Conjectures.Bsd.HwCoreMega.Flats


theorem chain_iff {α : Type} (f : ℕ → α) (L : ℕ) :
    (∀ t ≤ L, f t = f (t + 1)) ↔ ∀ n ≤ L + 1, f n = f 0 := by
  constructor
  · intro h n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; rw [← h n (by omega)]; exact ih (by omega)
  · intro h t ht
    rw [h t (by omega), h (t + 1) (by omega)]

theorem wsrc_get {S A : Type} (E : A → Bool → S) (u : S) (l : List (A × Bool))
    (hl : WOk E u l) (t : ℕ) (ht : t < l.length) :
    wsrc E l[t] = wend E u (l.take t) := by
  have h1 : WOk E u (l.take t ++ l.drop t) := by rw [List.take_append_drop]; exact hl
  rw [wok_append, List.drop_eq_getElem_cons ht, wok_cons] at h1
  exact h1.2.1

theorem wtgt_get {S A : Type} (E : A → Bool → S) (u : S) (l : List (A × Bool))
    (t : ℕ) (ht : t < l.length) :
    wtgt E l[t] = wend E u (l.take (t + 1)) := by
  rw [List.take_succ, List.getElem?_eq_getElem ht, Option.toList_some, wend_append,
    wend_single]

section Form

variable {S A D : Type} [Fintype S] [Fintype A] [Fintype D]
  (E : A → Bool → S) (re : D → Bool → S) (wd : D → ℕ)

abbrev Bit (wd : D → ℕ) := Σ i : D, Fin (wd i)

variable (σ : Bit wd → List (A × Bool))

abbrev Step := Σ β : Bit wd, Fin (σ β).length

def stepEdge (st : Step wd σ) : A := ((σ st.1)[st.2.1]'st.2.2).1

def load (a : A) : ℕ := Fintype.card {st : Step wd σ // stepEdge wd σ st = a}

variable {w b : ℕ} (hw : ∀ a, load wd σ a ≤ w)

def key0 : Stamp.Key A w b where
  width a := ⟨load wd σ a, Nat.lt_succ_of_le (hw a)⟩
  exponent := 0
  exp_bound := by simp
  lo := 0
  hi := 0

def sidx (st : Step wd σ) : Fin (load wd σ (stepEdge wd σ st)) :=
  Fintype.equivFin {st' : Step wd σ // stepEdge wd σ st' = stepEdge wd σ st} ⟨st, rfl⟩

def yv (z : A → Bits w) (st : Step wd σ) : Bool :=
  z (stepEdge wd σ st) (Fin.castLE (hw _) (sidx wd σ st))

def xf (x : Stamp.Pins wd) (β : Bit wd) : Bool := x β.1 false β.2

def xt (x : Stamp.Pins wd) (β : Bit wd) : Bool := x β.1 true β.2

/-- Chain values of bit `β`. -/
def cv (x : Stamp.Pins wd) (z : A → Bits w) (β : Bit wd) (n : ℕ) : Bool :=
  if h0 : n = 0 then xf wd x β else
    if h : n ≤ (σ β).length then yv wd σ hw z ⟨β, ⟨n - 1, by omega⟩⟩ else xt wd x β

/-- All chain equalities located at site `s`. -/
def Qs (s : S) (x : Stamp.Pins wd) (z : A → Bits w) : Prop :=
  ∀ β : Bit wd, ∀ t ≤ (σ β).length, wend E (re β.1 false) ((σ β).take t) = s →
    cv wd σ hw x z β t = cv wd σ hw x z β (t + 1)

def sgn (s : S) (k : Stamp.Key A w b) (x : Stamp.Pins wd) (z : A → Bits w) : SignType :=
  if k = key0 (b := b) wd σ hw ∧ Qs E re wd σ hw s x z then 1 else 0

def y0 (x : Stamp.Pins wd) : ∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val :=
  fun a idx => xf wd x
    ((Fintype.equivFin {st : Step wd σ // stepEdge wd σ st = a}).symm idx).1.1

theorem yv_pad (y : ∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val)
    (a : A) (sl : {st : Step wd σ // stepEdge wd σ st = a}) :
    yv wd σ hw (Stamp.pad y) sl.1 =
      y a (Fintype.equivFin {st : Step wd σ // stepEdge wd σ st = a} sl) := by
  obtain ⟨st, rfl⟩ := sl
  unfold yv Stamp.pad
  split_ifs with h
  · rfl
  · exact absurd (sidx wd σ st).isLt h

theorem yv_iff (x : Stamp.Pins wd)
    (y : ∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val) :
    (∀ st : Step wd σ, yv wd σ hw (Stamp.pad y) st = xf wd x st.1) ↔ y = y0 wd σ hw x := by
  constructor
  · intro h
    funext a idx
    have := yv_pad wd σ hw y a
      ((Fintype.equivFin {st : Step wd σ // stepEdge wd σ st = a}).symm idx)
    calc y a idx = y a ((Fintype.equivFin {st : Step wd σ // stepEdge wd σ st = a})
          ((Fintype.equivFin {st : Step wd σ // stepEdge wd σ st = a}).symm idx)) :=
          congrArg (y a) (Equiv.apply_symm_apply _ idx).symm
      _ = _ := this.symm
      _ = _ := h _
  · rintro rfl st
    rw [yv_pad wd σ hw _ (stepEdge wd σ st) ⟨st, rfl⟩]
    unfold y0
    rw [Equiv.symm_apply_apply]

theorem cv_zero (x : Stamp.Pins wd) (z : A → Bits w) (β : Bit wd) :
    cv wd σ hw x z β 0 = xf wd x β := by
  simp [cv]

theorem cv_last (x : Stamp.Pins wd) (z : A → Bits w) (β : Bit wd) :
    cv wd σ hw x z β ((σ β).length + 1) = xt wd x β := by
  simp [cv]

theorem cv_mid (x : Stamp.Pins wd) (z : A → Bits w) (β : Bit wd) (t : ℕ)
    (ht : t < (σ β).length) :
    cv wd σ hw x z β (t + 1) = yv wd σ hw z ⟨β, ⟨t, ht⟩⟩ := by
  unfold cv
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem allQ_iff (x : Stamp.Pins wd) (z : A → Bits w) :
    (∀ s, Qs E re wd σ hw s x z) ↔
      (∀ β : Bit wd, xt wd x β = xf wd x β) ∧
      (∀ st : Step wd σ, yv wd σ hw z st = xf wd x st.1) := by
  have h1 : (∀ s, Qs E re wd σ hw s x z) ↔
      ∀ β : Bit wd, ∀ n ≤ (σ β).length + 1, cv wd σ hw x z β n = cv wd σ hw x z β 0 := by
    constructor
    · intro h β
      rw [← chain_iff]
      intro t ht
      exact h _ β t ht rfl
    · intro h s β t ht _
      exact (chain_iff (cv wd σ hw x z β) _).2 (h β) t ht
  rw [h1]
  constructor
  · intro h
    refine ⟨fun β => ?_, fun st => ?_⟩
    · have := h β _ le_rfl
      rwa [cv_last, cv_zero] at this
    · obtain ⟨β, t⟩ := st
      have := h β (t.1 + 1) (by omega)
      rwa [cv_mid wd σ hw x z β t.1 t.2, cv_zero] at this
  · rintro ⟨h1, h2⟩ β n hn
    rw [cv_zero]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, cv_zero]
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      by_cases htl : t < (σ β).length
      · rw [cv_mid wd σ hw x z β t htl]; exact h2 _
      · have : t = (σ β).length := by omega
        rw [this, cv_last]; exact h1 β

theorem prod_sgn (x : Stamp.Pins wd) (z : A → Bits w) :
    (∏ s : S, ((sgn E re wd σ hw s (key0 (b := b) wd σ hw) x z : SignType) : ℚ)) =
      if ∀ s, Qs E re wd σ hw s x z then 1 else 0 := by
  have : ∀ s, ((sgn E re wd σ hw s (key0 (b := b) wd σ hw) x z : SignType) : ℚ) =
      if Qs E re wd σ hw s x z then 1 else 0 := by
    intro s
    unfold sgn
    by_cases h : Qs E re wd σ hw s x z <;> simp [h]
  simp only [this]
  exact Fintype.prod_boole

theorem ask_iff (x : Stamp.Pins wd) :
    (∀ β : Bit wd, xt wd x β = xf wd x β) ↔ ∀ i : D, x i false = x i true := by
  constructor
  · intro h i
    funext j
    exact (h ⟨i, j⟩).symm
  · intro h β
    simp [xt, xf, h β.1]

theorem count_key0 (x : Stamp.Pins wd) :
    (∑ y : (∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val),
      ∏ s : S, ((sgn E re wd σ hw s (key0 (b := b) wd σ hw) x (Stamp.pad y) : SignType) : ℚ)) =
      Stamp.ask x := by
  have hpt : ∀ y : (∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val),
      (∏ s : S, ((sgn E re wd σ hw s (key0 (b := b) wd σ hw) x (Stamp.pad y) : SignType) : ℚ)) =
        if (∀ β : Bit wd, xt wd x β = xf wd x β) ∧ y = y0 wd σ hw x then 1 else 0 := by
    intro y
    rw [prod_sgn]
    exact if_congr ((allQ_iff E re wd σ hw x _).trans (and_congr_right' (yv_iff wd σ hw x y)))
      rfl rfl
  rw [Finset.sum_congr rfl fun y _ => hpt y]
  unfold Stamp.ask
  by_cases hC : ∀ β : Bit wd, xt wd x β = xf wd x β
  · have hC' := (ask_iff wd x).1 hC
    simp [hC, hC']
  · have hC' : ¬ ∀ i : D, x i false = x i true := fun h => hC ((ask_iff wd x).2 h)
    simp [hC, hC']

theorem pad_congr (y y' : ∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val)
    (a : A) (h : y a = y' a) : Stamp.pad y a = Stamp.pad y' a := by
  funext i
  simp only [Stamp.pad, h]

variable (hσ : ∀ β : Bit wd, WOk E (re β.1 false) (σ β) ∧
  wend E (re β.1 false) (σ β) = re β.1 true)
include hσ

theorem locality_key0 (s : S) (x x' : Stamp.Pins wd)
    (y y' : ∀ a : A, Bits ((key0 (b := b) wd σ hw).width a).val)
    (hx : ∀ i t, re i t = s → x i t = x' i t)
    (hy : ∀ a t, E a t = s → y a = y' a) :
    sgn E re wd σ hw s (key0 (b := b) wd σ hw) x (Stamp.pad y) =
      sgn E re wd σ hw s (key0 (b := b) wd σ hw) x' (Stamp.pad y') := by
  have hyv : ∀ st : Step wd σ, (∃ t, E (stepEdge wd σ st) t = s) →
      yv wd σ hw (Stamp.pad y) st = yv wd σ hw (Stamp.pad y') st := by
    rintro st ⟨t, ht⟩
    unfold yv
    rw [pad_congr wd σ hw y y' _ (hy _ t ht)]
  have hloc : ∀ β : Bit wd, ∀ t ≤ (σ β).length, wend E (re β.1 false) ((σ β).take t) = s →
      cv wd σ hw x (Stamp.pad y) β t = cv wd σ hw x' (Stamp.pad y') β t ∧
      cv wd σ hw x (Stamp.pad y) β (t + 1) = cv wd σ hw x' (Stamp.pad y') β (t + 1) := by
    intro β t ht hs
    constructor
    · rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        rw [cv_zero, cv_zero]
        unfold xf
        rw [hx β.1 false (by simpa [wend_nil] using hs)]
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [cv_mid wd σ hw x _ β t' (by omega), cv_mid wd σ hw x' _ β t' (by omega)]
        apply hyv
        refine ⟨!((σ β)[t'] ).2, ?_⟩
        rw [← hs, ← wtgt_get E (re β.1 false) (σ β) t' (by omega)]
        rfl
    · by_cases htl : t < (σ β).length
      · rw [cv_mid wd σ hw x _ β t htl, cv_mid wd σ hw x' _ β t htl]
        apply hyv
        refine ⟨((σ β)[t]).2, ?_⟩
        rw [← hs, ← wsrc_get E (re β.1 false) (σ β) (hσ β).1 t htl]
        rfl
      · have htl' : t = (σ β).length := by omega
        subst htl'
        rw [cv_last, cv_last]
        unfold xt
        rw [List.take_length, (hσ β).2] at hs
        rw [hx β.1 true hs]
  have hQ : Qs E re wd σ hw s x (Stamp.pad y) ↔ Qs E re wd σ hw s x' (Stamp.pad y') := by
    unfold Qs
    constructor
    · intro h β t ht hs
      rw [← (hloc β t ht hs).1, ← (hloc β t ht hs).2]
      exact h β t ht hs
    · intro h β t ht hs
      rw [(hloc β t ht hs).1, (hloc β t ht hs).2]
      exact h β t ht hs
  unfold sgn
  simp only [hQ]

omit hσ

theorem sum_load_smul {R : Type} [AddCommMonoid R] (g : A → R) :
    ∑ a : A, load wd σ a • g a = ∑ β : Bit wd, wsum g (σ β) := by
  have h1 : ∀ a : A, load wd σ a • g a =
      ∑ sl : {st : Step wd σ // stepEdge wd σ st = a}, g (stepEdge wd σ sl.1) := by
    intro a
    rw [Finset.sum_congr rfl fun (sl : {st : Step wd σ // stepEdge wd σ st = a}) _ => by
      rw [sl.2]]
    rw [Finset.sum_const, Finset.card_univ]
    rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  rw [Fintype.sum_fiberwise (stepEdge wd σ) (fun st => g (stepEdge wd σ st))]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro β _
  unfold wsum stepEdge
  exact Fin.sum_univ_fun_getElem (σ β) (fun e => g e.1)

end Form

end

end Conjectures.Bsd.UpperSsFlatsStampV3
