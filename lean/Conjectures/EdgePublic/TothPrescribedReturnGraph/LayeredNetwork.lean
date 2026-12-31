import Mathlib
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance

/-!
# Layered Matching Switch Network on the Periodic Torus

Defines the discrete-time `N`-round `2d`-matching Bernoulli switch network on `Tor d L = Fin d → ZMod L`
with soft-pin probability `q`, proves port injectivity, round-rotation invariance, continuity in `q`,
the Section 1 simultaneous avoidance bound `(5)` via `TothSwitchPathEntropyAndAvoidance`, the singleton
cycle-length soft-pin identity, and the discrete Bernoulli bit-flip exposed-jump bound for Section 7.2.
-/

namespace TothPRG

open Finset BigOperators
open scoped Classical

noncomputable section

lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {a b c d : α} (hpq : P ↔ Q) (ht : P → a = c) (hf : ¬P → b = d) :
    (@ite α P dP a b) = (@ite α Q dQ c d) := by
  by_cases h : P
  · simp [h, hpq.mp h, ht h]
  · simp [h, mt hpq.mpr h, hf h]

/-- Periodic torus `ℤ^d / L ℤ^d`. -/
abbrev Tor (d L : ℕ) := Fin d → ZMod L

/-- Coordinate direction of matching `m ∈ Fin (2*d)`. -/
def mdir {d : ℕ} (m : Fin (2 * d)) : Fin d :=
  ⟨m.val / 2, by omega⟩

/-- Coordinate parity (`0` or `1`) of matching `m ∈ Fin (2*d)`. -/
def mpar {d : ℕ} (m : Fin (2 * d)) : ℕ :=
  m.val % 2

/-- Forward step along coordinate `dir` on `Tor d L`. -/
def stepT {d L : ℕ} (x : Tor d L) (dir : Fin d) : Tor d L :=
  Function.update x dir (x dir + 1)

/-- Backward step along coordinate `dir` on `Tor d L`. -/
def prevT {d L : ℕ} (x : Tor d L) (dir : Fin d) : Tor d L :=
  Function.update x dir (x dir - 1)

lemma prevT_stepT {d L : ℕ} (x : Tor d L) (dir : Fin d) :
    prevT (stepT x dir) dir = x := by
  ext j
  by_cases hj : j = dir
  · subst hj; simp [prevT, stepT]
  · simp [prevT, stepT, hj]

lemma stepT_prevT {d L : ℕ} (x : Tor d L) (dir : Fin d) :
    stepT (prevT x dir) dir = x := by
  ext j
  by_cases hj : j = dir
  · subst hj; simp [prevT, stepT]
  · simp [prevT, stepT, hj]

lemma stepT_injective {d L : ℕ} (dir : Fin d) : Function.Injective (fun x : Tor d L => stepT x dir) :=
  Function.LeftInverse.injective (g := fun x => prevT x dir) (fun x => prevT_stepT x dir)

lemma zmod_add_one_val_mod_two {L : ℕ} [NeZero L] (hL : Even L) (a : ZMod L) :
    (a + 1).val % 2 = 1 - a.val % 2 := by
  obtain ⟨k, hk⟩ := hL
  have hLpos : 0 < L := NeZero.pos L
  have hL2 : 1 < L := by omega
  have ha : a.val < L := ZMod.val_lt a
  have hval : (a + 1).val = (a.val + 1) % L := by
    rw [ZMod.val_add]
    have : Fact (1 < L) := ⟨hL2⟩
    rw [ZMod.val_one]
  rw [hval]
  by_cases hlt : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : a.val + 1 = L := by omega
    rw [heq, Nat.mod_self]; omega

lemma zmod_sub_one_val_mod_two {L : ℕ} [NeZero L] (hL : Even L) (a : ZMod L) :
    (a - 1).val % 2 = 1 - a.val % 2 := by
  have h := zmod_add_one_val_mod_two hL (a - 1)
  rw [sub_add_cancel] at h
  omega

/-- Anchor predicate selecting one endpoint per edge in matching `m`. -/
def isAnchor {d L : ℕ} (m : Fin (2 * d)) (x : Tor d L) : Bool :=
  decide ((x (mdir m)).val % 2 = mpar m)

/-- Partner vertex across the unique edge of matching `m` incident to `x`. -/
def mate {d L : ℕ} (m : Fin (2 * d)) (x : Tor d L) : Tor d L :=
  if isAnchor m x then stepT x (mdir m) else prevT x (mdir m)

lemma isAnchor_stepT {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d)) (x : Tor d L) :
    isAnchor m (stepT x (mdir m)) = !isAnchor m x := by
  unfold isAnchor
  have h1 : (stepT x (mdir m) (mdir m)).val % 2 = 1 - (x (mdir m)).val % 2 := by
    simp only [stepT, Function.update_self]
    exact zmod_add_one_val_mod_two hL (x (mdir m))
  have hm : mpar m = 0 ∨ mpar m = 1 := by unfold mpar; omega
  have hx : (x (mdir m)).val % 2 = 0 ∨ (x (mdir m)).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rw [h1]
  rcases hm with hm | hm <;> rcases hx with hx | hx <;> simp [hm, hx]

lemma isAnchor_prevT {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d)) (x : Tor d L) :
    isAnchor m (prevT x (mdir m)) = !isAnchor m x := by
  have h := isAnchor_stepT hL m (prevT x (mdir m))
  rw [stepT_prevT] at h
  cases h1 : isAnchor m (prevT x (mdir m)) <;> simp_all

lemma mate_invol {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d)) (x : Tor d L) :
    mate m (mate m x) = x := by
  unfold mate
  cases h : isAnchor m x
  · simp [h, isAnchor_prevT hL, stepT_prevT]
  · simp [h, isAnchor_stepT hL, prevT_stepT]

lemma mate_ne {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d)) (x : Tor d L) :
    mate m x ≠ x := by
  intro heq
  have h1 := congrArg (isAnchor m) heq
  unfold mate at h1
  cases h : isAnchor m x
  · rw [h] at h1; simp [isAnchor_prevT hL, h] at h1
  · rw [h] at h1; simp [isAnchor_stepT hL, h] at h1

lemma stepT_ne {d L : ℕ} [NeZero L] (hL : Even L) (x : Tor d L) (dir : Fin d) :
    stepT x dir ≠ x := by
  intro heq
  have h1 := congrFun heq dir
  simp only [stepT, Function.update_self] at h1
  have h2 := congrArg (fun a : ZMod L => a.val % 2) h1
  rw [zmod_add_one_val_mod_two hL] at h2
  omega

/-- Number of matching layers in one period of `N` rounds. -/
abbrev numLayers (d N : ℕ) : ℕ := 2 * d * N

lemma numLayers_pos {d N : ℕ} (hd : 0 < d) (hN : 0 < N) : 0 < numLayers d N := by
  unfold numLayers; positivity

/-- Matching index of layer `s : Fin (2 * d * N)`. -/
def layerM {d N : ℕ} (hd : 0 < d) (s : Fin (numLayers d N)) : Fin (2 * d) :=
  ⟨s.val % (2 * d), Nat.mod_lt _ (by omega)⟩

/-- Edge-switch index: a layer `s` and an anchor vertex `x` of matching `layerM s`. -/
abbrev EdgeSw (d L N : ℕ) (hd : 0 < d) :=
  {p : Fin (numLayers d N) × Tor d L // isAnchor (layerM hd p.1) p.2 = true}

/-- All switch indices: edge switches plus seam soft-pin switches. -/
abbrev SwIdx (d L N : ℕ) (hd : 0 < d) := EdgeSw d L N hd ⊕ Tor d L

/-- Vertices of the layered switch network: `2*d*N` matching layers plus seam real/aux ports. -/
abbrev VNet (d L N : ℕ) := (Fin (numLayers d N) × Tor d L) ⊕ (Tor d L × Bool)

/-- Switch configurations. -/
abbrev SwCfg (d L N : ℕ) (hd : 0 < d) := SwIdx d L N hd → Bool

/-- First port of switch `j`. -/
def portA {d L N : ℕ} {hd : 0 < d} : SwIdx d L N hd → VNet d L N
  | Sum.inl ⟨(s, x), _⟩ => Sum.inl (s, x)
  | Sum.inr x => Sum.inr (x, false)

/-- Second port of switch `j`. -/
def portB {d L N : ℕ} {hd : 0 < d} : SwIdx d L N hd → VNet d L N
  | Sum.inl ⟨(s, x), _⟩ => Sum.inl (s, stepT x (mdir (layerM hd s)))
  | Sum.inr x => Sum.inr (x, true)

/-- Every switch port `(j, b)` is unique across the entire network. -/
lemma ports_injective {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) :
    Function.Injective (fun z : SwIdx d L N hd × Bool =>
      if z.2 then portB z.1 else portA z.1) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  cases j₁ with
  | inl e₁ =>
    rcases e₁ with ⟨⟨s₁, x₁⟩, hx₁⟩
    cases j₂ with
    | inl e₂ =>
      rcases e₂ with ⟨⟨s₂, x₂⟩, hx₂⟩
      cases b₁ <;> cases b₂ <;> simp only [portA, portB] at h
      · cases h; rfl
      · injection h with h'; injection h' with hs hx
        subst hs
        have hbad := congrArg (isAnchor (layerM hd s₁)) hx
        rw [hx₁, isAnchor_stepT hL, hx₂] at hbad
        simp at hbad
      · injection h with h'; injection h' with hs hx
        subst hs
        have hbad := congrArg (isAnchor (layerM hd s₁)) hx
        rw [hx₂, isAnchor_stepT hL, hx₁] at hbad
        simp at hbad
      · injection h with h'; injection h' with hs hx
        subst hs
        have hxeq : x₁ = x₂ := stepT_injective (mdir (layerM hd s₁)) hx
        subst hxeq; rfl
    | inr x₂ =>
      cases b₁ <;> cases b₂ <;> simp [portA, portB] at h
  | inr x₁ =>
    cases j₂ with
    | inl e₂ =>
      rcases e₂ with ⟨⟨s₂, x₂⟩, hx₂⟩
      cases b₁ <;> cases b₂ <;> simp [portA, portB] at h
    | inr x₂ =>
      cases b₁ <;> cases b₂ <;> simp only [portA, portB] at h
      · injection h with h'; injection h' with hx; subst hx; rfl
      · injection h with h'; injection h' with _ hb; exact Bool.noConfusion hb
      · injection h with h'; injection h' with _ hb; exact Bool.noConfusion hb
      · injection h with h'; injection h' with hx; subst hx; rfl

lemma portA_ne_portB {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (j : SwIdx d L N hd) :
    portA j ≠ portB j := by
  intro h
  have hinj := ports_injective (L := L) (N := N) hL hd (a₁ := (j, false)) (a₂ := (j, true))
  have hfalse : (j, false) = (j, true) := hinj h
  exact Bool.noConfusion (congrArg Prod.snd hfalse)

/-- Unique edge-switch covering `(s, x)`. -/
def edgeSwOf {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) (x : Tor d L) : EdgeSw d L N hd :=
  if h : isAnchor (layerM hd s) x = true then
    ⟨(s, x), h⟩
  else
    ⟨(s, prevT x (mdir (layerM hd s))), by
      rw [isAnchor_prevT hL]
      cases hx : isAnchor (layerM hd s) x <;> simp_all⟩

lemma edgeSwOf_mate {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) (x : Tor d L) :
    edgeSwOf hL hd s (mate (layerM hd s) x) = edgeSwOf hL hd s x := by
  apply Subtype.ext
  unfold edgeSwOf mate
  by_cases h : isAnchor (layerM hd s) x = true
  · have h1 : isAnchor (layerM hd s) (stepT x (mdir (layerM hd s))) = false := by
      rw [isAnchor_stepT hL, h]; rfl
    simp [h, h1, prevT_stepT]
  · have hf : isAnchor (layerM hd s) x = false := Bool.eq_false_iff.mpr h
    have h1 : isAnchor (layerM hd s) (prevT x (mdir (layerM hd s))) = true := by
      rw [isAnchor_prevT hL, hf]; rfl
    simp [h, h1]

lemma edgeSwOf_portA {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (e : EdgeSw d L N hd) :
    edgeSwOf hL hd e.1.1 e.1.2 = e := by
  rcases e with ⟨⟨s, x⟩, hx⟩
  simp [edgeSwOf, hx]

lemma edgeSwOf_portB {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (e : EdgeSw d L N hd) :
    edgeSwOf hL hd e.1.1 (stepT e.1.2 (mdir (layerM hd e.1.1))) = e := by
  rcases e with ⟨⟨s, x⟩, hx⟩
  have h1 : isAnchor (layerM hd s) (stepT x (mdir (layerM hd s))) = false := by
    rw [isAnchor_stepT hL, hx]; rfl
  apply Subtype.ext
  simp [edgeSwOf, h1, prevT_stepT]

/-- Base wiring permutation advancing layers `0 → 1 → ... → S-1 → seam_real → 0` and fixing `seam_aux`. -/
def basePerm {d L N : ℕ} (hd : 0 < d) (hN : 0 < N) : Equiv.Perm (VNet d L N) where
  toFun
    | Sum.inl (s, x) =>
      if h : s.val + 1 < numLayers d N then Sum.inl (⟨s.val + 1, h⟩, x)
      else Sum.inr (x, false)
    | Sum.inr (x, false) => Sum.inl (⟨0, numLayers_pos hd hN⟩, x)
    | Sum.inr (x, true) => Sum.inr (x, true)
  invFun
    | Sum.inl (s, x) =>
      if h : 0 < s.val then Sum.inl (⟨s.val - 1, by omega⟩, x)
      else Sum.inr (x, false)
    | Sum.inr (x, false) => Sum.inl (⟨numLayers d N - 1, by have := numLayers_pos hd hN; omega⟩, x)
    | Sum.inr (x, true) => Sum.inr (x, true)
  left_inv v := by
    have hpos := numLayers_pos hd hN
    rcases v with ⟨s, x⟩ | ⟨x, b⟩
    · by_cases h : s.val + 1 < numLayers d N
      · simp [h]
      · have hs : s.val = numLayers d N - 1 := by omega
        simp only [h, dite_false, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext hs.symm
    · cases b
      · simp
      · simp
  right_inv v := by
    have hpos := numLayers_pos hd hN
    rcases v with ⟨s, x⟩ | ⟨x, b⟩
    · by_cases h : 0 < s.val
      · have hlt : s.val - 1 + 1 < numLayers d N := by omega
        simp only [h, dite_true, hlt, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext (Nat.sub_add_cancel h)
      · have hs : s.val = 0 := by omega
        simp only [h, dite_false, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext hs.symm
    · cases b
      · have hnot : ¬ (numLayers d N - 1 + 1 < numLayers d N) := by omega
        simp [hnot]
      · simp

/-- Single-layer switch involution on `Tor d L`. -/
def layerPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) : Equiv.Perm (Tor d L) where
  toFun x := if ω (Sum.inl (edgeSwOf hL hd s x)) then mate (layerM hd s) x else x
  invFun x := if ω (Sum.inl (edgeSwOf hL hd s x)) then mate (layerM hd s) x else x
  left_inv x := by
    by_cases h : ω (Sum.inl (edgeSwOf hL hd s x)) = true
    · simp [h, edgeSwOf_mate, mate_invol hL]
    · simp [h]
  right_inv x := by
    by_cases h : ω (Sum.inl (edgeSwOf hL hd s x)) = true
    · simp [h, edgeSwOf_mate, mate_invol hL]
    · simp [h]

/-- Combined switch involution on `VNet d L N`. -/
def swPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) : Equiv.Perm (VNet d L N) where
  toFun
    | Sum.inl (s, x) => Sum.inl (s, layerPerm hL hd ω s x)
    | Sum.inr (x, b) => Sum.inr (x, if ω (Sum.inr x) then !b else b)
  invFun
    | Sum.inl (s, x) => Sum.inl (s, layerPerm hL hd ω s x)
    | Sum.inr (x, b) => Sum.inr (x, if ω (Sum.inr x) then !b else b)
  left_inv v := by
    rcases v with ⟨s, x⟩ | ⟨x, b⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact (layerPerm hL hd ω s).left_inv x
    · cases h : ω (Sum.inr x) <;> simp [h]
  right_inv v := by
    rcases v with ⟨s, x⟩ | ⟨x, b⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact (layerPerm hL hd ω s).right_inv x
    · cases h : ω (Sum.inr x) <;> simp [h]

/-- Full layered network permutation `net ω = basePerm * swPerm ω`. -/
def netPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) : Equiv.Perm (VNet d L N) :=
  basePerm hd hN * swPerm hL hd ω

/-- Applying a single switch `j` as a swap on `VNet d L N`. -/
def swAtom {d L N : ℕ} {hd : 0 < d} (ω : SwCfg d L N hd) (j : SwIdx d L N hd) :
    Equiv.Perm (VNet d L N) :=
  if ω j then Equiv.swap (portA j) (portB j) else 1

lemma swAtom_apply_portA {d L N : ℕ} {hd : 0 < d} (ω : SwCfg d L N hd) (j : SwIdx d L N hd) :
    swAtom ω j (portA j) = if ω j then portB j else portA j := by
  unfold swAtom; cases ω j <;> simp

lemma swAtom_apply_portB {d L N : ℕ} {hd : 0 < d} (ω : SwCfg d L N hd) (j : SwIdx d L N hd) :
    swAtom ω j (portB j) = if ω j then portA j else portB j := by
  unfold swAtom; cases ω j <;> simp

lemma swAtom_apply_other {d L N : ℕ} {hd : 0 < d} (ω : SwCfg d L N hd) (j : SwIdx d L N hd)
    {v : VNet d L N} (hA : v ≠ portA j) (hB : v ≠ portB j) :
    swAtom ω j v = v := by
  unfold swAtom; cases ω j <;> simp [Equiv.swap_apply_of_ne_of_ne hA hB]

/-- Every vertex of `VNet` is a port of a unique switch `j`. -/
def swOfVertex {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) :
    VNet d L N → SwIdx d L N hd
  | Sum.inl (s, x) => Sum.inl (edgeSwOf hL hd s x)
  | Sum.inr (x, _) => Sum.inr x

lemma vertex_is_port {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (v : VNet d L N) :
    v = portA (swOfVertex hL hd v) ∨ v = portB (swOfVertex hL hd v) := by
  rcases v with ⟨s, x⟩ | ⟨x, b⟩
  · unfold swOfVertex edgeSwOf
    by_cases h : isAnchor (layerM hd s) x = true
    · left; simp [h, portA]
    · right; simp [h, portB, stepT_prevT]
  · cases b
    · left; rfl
    · right; rfl

lemma swAtom_self_eq_swPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (v : VNet d L N) :
    swAtom ω (swOfVertex hL hd v) v = swPerm hL hd ω v := by
  rcases v with ⟨s, x⟩ | ⟨x, b⟩
  · unfold swOfVertex swPerm layerPerm
    change swAtom ω (Sum.inl (edgeSwOf hL hd s x)) (Sum.inl (s, x)) = _
    by_cases ha : isAnchor (layerM hd s) x = true
    · have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by
        simp [edgeSwOf, ha, portA]
      have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mate (layerM hd s) x) := by
        simp [edgeSwOf, ha, portB, mate]
      rw [← hA, swAtom_apply_portA, hA, hB]
      cases hω : ω (Sum.inl (edgeSwOf hL hd s x)) <;> simp [hω]
    · have hfa : isAnchor (layerM hd s) x = false := Bool.eq_false_iff.mpr ha
      have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by
        simp [edgeSwOf, ha, portB, stepT_prevT]
      have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mate (layerM hd s) x) := by
        simp [edgeSwOf, ha, portA, mate]
      rw [← hB, swAtom_apply_portB, hA, hB]
      cases hω : ω (Sum.inl (edgeSwOf hL hd s x)) <;> simp [hω]
  · cases b
    · change swAtom ω (Sum.inr x) (portA (hd := hd) (Sum.inr x)) = _
      rw [swAtom_apply_portA]
      cases h : ω (Sum.inr x) <;> simp [swPerm, h, portA, portB]
    · change swAtom ω (Sum.inr x) (portB (hd := hd) (Sum.inr x)) = _
      rw [swAtom_apply_portB]
      cases h : ω (Sum.inr x) <;> simp [swPerm, h, portA, portB]

/-- Product of `swAtom ω` over any duplicate-free list containing all switches equals `swPerm ω`. -/
lemma prod_swAtom_eq_swPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (l : List (SwIdx d L N hd))
    (hnd : l.Nodup) (hall : ∀ j, j ∈ l) :
    (l.map (swAtom ω)).prod = swPerm hL hd ω := by
  have hinj := ports_injective (L := L) (N := N) hL hd
  have hfix : ∀ (j₁ j₂ : SwIdx d L N hd), j₁ ≠ j₂ →
      ∀ v, (v = portA j₂ ∨ v = portB j₂) → swAtom ω j₁ v = v := by
    intro j₁ j₂ hne v hv
    apply swAtom_apply_other
    · intro h
      rcases hv with rfl | rfl
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, false)) (a₂ := (j₁, false)) h)).symm
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, true)) (a₂ := (j₁, false)) h)).symm
    · intro h
      rcases hv with rfl | rfl
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, false)) (a₂ := (j₁, true)) h)).symm
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, true)) (a₂ := (j₁, true)) h)).symm
  have haux : ∀ (ls : List (SwIdx d L N hd)), ls.Nodup → ∀ v,
      (ls.map (swAtom ω)).prod v =
        if swOfVertex hL hd v ∈ ls then swPerm hL hd ω v else v := by
    intro ls hls
    induction ls with
    | nil => intro v; simp
    | cons j tl ih =>
      obtain ⟨hj, htl⟩ := List.nodup_cons.mp hls
      intro v
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl v]
      set jv := swOfVertex hL hd v
      have hv := vertex_is_port hL hd v
      have hvp : swPerm hL hd ω v = portA jv ∨ swPerm hL hd ω v = portB jv := by
        rw [← swAtom_self_eq_swPerm]
        change swAtom ω jv v = portA jv ∨ swAtom ω jv v = portB jv
        rcases hv with hA | hB
        · rw [hA, swAtom_apply_portA]; split_ifs <;> simp
        · rw [hB, swAtom_apply_portB]; split_ifs <;> simp
      by_cases he : j = jv
      · have hnot : jv ∉ tl := he ▸ hj
        have hmem_cons : jv ∈ j :: tl := List.mem_cons.mpr (Or.inl he.symm)
        simp only [hnot, hmem_cons, ite_true, ite_false]
        rw [he]
        exact swAtom_self_eq_swPerm hL hd ω v
      · simp only [List.mem_cons, Ne.symm he, false_or]
        by_cases hmem : jv ∈ tl
        · simp only [hmem, ite_true]
          exact hfix j jv he _ hvp
        · simp only [hmem, ite_false]
          exact hfix j jv he _ hv
  ext v
  simp [haux l hnd v, hall]

/-- Edge switch probability `p_N = 1 - exp(-β / N)`. -/
def pEdge (β : ℝ) (N : ℕ) : ℝ := 1 - Real.exp (-β / (N : ℝ))

lemma pEdge_pos {β : ℝ} {N : ℕ} (hβ : 0 < β) (hN : 0 < N) : 0 < pEdge β N := by
  unfold pEdge
  have h : -β / (N : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (Nat.cast_pos.mpr hN)
  linarith [Real.exp_lt_one_iff.mpr h]

lemma pEdge_lt_one {β : ℝ} {N : ℕ} : pEdge β N < 1 := by
  unfold pEdge
  linarith [Real.exp_pos (-β / (N : ℝ))]

lemma pEdge_le_div {β : ℝ} {N : ℕ} : pEdge β N ≤ β / (N : ℝ) := by
  unfold pEdge
  have h := Real.add_one_le_exp (-β / (N : ℝ))
  have hneg : -β / (N : ℝ) = -(β / (N : ℝ)) := by ring
  linarith

lemma pEdge_ge_half_div {β : ℝ} {N : ℕ} (hβ : 0 ≤ β) (_hN : 0 < N) (hle : β / (N : ℝ) ≤ 1) :
    β / (2 * (N : ℝ)) ≤ pEdge β N := by
  unfold pEdge
  set x := β / (N : ℝ)
  have hx0 : 0 ≤ x := div_nonneg hβ (Nat.cast_nonneg N)
  have h1 : Real.exp x ≥ 1 + x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hne : -β / (N : ℝ) = -x := by unfold x; ring
  rw [hne, hinv]
  have hle2 : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ :=
    inv_anti₀ (by linarith) h1
  have halg : 1 - (1 + x)⁻¹ ≥ x / 2 := by
    have hpos : (0 : ℝ) < 1 + x := by linarith
    rw [ge_iff_le, le_sub_iff_add_le, ← sub_nonneg]
    have hident : 1 - (x / 2 + (1 + x)⁻¹) = x * (1 - x) / (2 * (1 + x)) := by
      field_simp; ring
    rw [hident]
    exact div_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
  have hx2 : β / (2 * (N : ℝ)) = x / 2 := by unfold x; ring
  rw [hx2]
  linarith

/-- Switch probability vector `p : SwIdx → ℝ`. -/
def swProb {d L N : ℕ} {hd : 0 < d} (β q : ℝ) : SwIdx d L N hd → ℝ
  | Sum.inl _ => pEdge β N
  | Sum.inr _ => q

lemma swProb_mem_Icc {d L N : ℕ} {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : SwIdx d L N hd) :
    0 ≤ swProb β q j ∧ swProb β q j ≤ 1 := by
  cases j with
  | inl _ => exact ⟨(pEdge_pos hβ hN).le, pEdge_lt_one.le⟩
  | inr _ => exact ⟨hq0, hq1⟩

/-- Product Bernoulli weight of switch configuration `ω`. -/
def cfgMass {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) (ω : SwCfg d L N hd) : ℝ :=
  ∏ j : SwIdx d L N hd, if ω j then swProb β q j else 1 - swProb β q j

lemma cfgMass_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : SwCfg d L N hd) :
    0 ≤ cfgMass β q ω := by
  apply Finset.prod_nonneg
  intro j _
  have h := swProb_mem_Icc (L := L) (N := N) (hd := hd) hβ hN hq0 hq1 j
  cases ω j <;> simp <;> linarith

lemma cfgMass_pos {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 < q) (hq1 : q < 1) (ω : SwCfg d L N hd) :
    0 < cfgMass β q ω := by
  apply Finset.prod_pos
  intro j _
  cases j with
  | inl _ =>
    cases ω _ <;> simp [swProb]
    · linarith [pEdge_lt_one (β := β) (N := N)]
    · exact pEdge_pos hβ hN
  | inr _ =>
    cases ω _ <;> simp [swProb] <;> linarith

lemma sum_cfgMass {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) :
    ∑ ω : SwCfg d L N hd, cfgMass β q ω = 1 := by
  unfold cfgMass
  have hps := (Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
    if b then swProb β q j else 1 - swProb β q j)).symm
  rw [hps]
  apply Finset.prod_eq_one
  intro j _
  simp

/-- Discrete probability of a predicate `P` on `SwCfg`. -/
def cfgProb {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) (P : SwCfg d L N hd → Prop) : ℝ :=
  ∑ ω : SwCfg d L N hd, if P ω then cfgMass β q ω else 0

/-- Discrete expectation of `f : SwCfg → ℝ`. -/
def cfgExp {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) (f : SwCfg d L N hd → ℝ) : ℝ :=
  ∑ ω : SwCfg d L N hd, cfgMass β q ω * f ω

lemma cfgProb_le_one {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : SwCfg d L N hd → Prop) :
    cfgProb β q P ≤ 1 := by
  rw [← sum_cfgMass (d := d) (L := L) (N := N) (hd := hd) β q]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs
  · exact le_rfl
  · exact cfgMass_nonneg hβ hN hq0 hq1 ω

lemma cfgProb_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : SwCfg d L N hd → Prop) :
    0 ≤ cfgProb β q P := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact cfgMass_nonneg hβ hN hq0 hq1 ω
  · exact le_rfl

lemma cfgProb_mono {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {P Q : SwCfg d L N hd → Prop} (h : ∀ ω, P ω → Q ω) :
    cfgProb β q P ≤ cfgProb β q Q := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · simp [hp, h ω hp]
  · simp only [hp, ite_false]
    split_ifs
    · exact cfgMass_nonneg hβ hN hq0 hq1 ω
    · exact le_rfl

lemma cfgProb_continuous {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (P : SwCfg d L N hd → Prop) :
    Continuous (fun q : ℝ => cfgProb β q P) := by
  unfold cfgProb cfgMass
  have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun q => ∑ i ∈ s, f i q) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hprod_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun q => ∏ i ∈ s, f i q) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  apply hsum_cont
  intro ω _
  by_cases h : P ω
  · simp only [h, ite_true]
    apply hprod_cont
    intro j _
    cases j with
    | inl _ => cases ω (Sum.inl _) <;> simp [swProb] <;> exact continuous_const
    | inr _ =>
      cases ω (Sum.inr _) <;> simp [swProb]
      · exact continuous_const.sub continuous_id
      · exact continuous_id
  · simp only [h, ite_false]
    exact continuous_const

/-- Soft-pin set `E = {inr (x, true) | x ∈ Tor d L}`. -/
def softPins (d L N : ℕ) [NeZero L] : Finset (VNet d L N) :=
  Finset.univ.image (fun x : Tor d L => (Sum.inr (x, true) : VNet d L N))

/-- Test-pin set `T` placed at layer `s₀`. -/
def testPins {d L N : ℕ} (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) : Finset (VNet d L N) :=
  T₀.image (fun x => (Sum.inl (s₀, x) : VNet d L N))

lemma disjoint_softPins_testPins {d L N : ℕ} [NeZero L] (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) :
    Disjoint (softPins d L N) (testPins s₀ T₀) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [softPins, testPins, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
  rcases hv1 with ⟨x, rfl⟩
  rcases hv2 with ⟨y, _, h⟩
  cases h

/-- Vertices of `VNet` whose cycle under `netPerm ω` never hits pin set `P`. -/
def blockedSet {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) : Finset (VNet d L N) :=
  Finset.univ.filter (fun v => ∀ k : ℕ, ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) v ∉ P)

/-- Torus sites at layer `s` that lie in `blockedSet P ω`. -/
def blockedAtLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (s : Fin (numLayers d N)) (ω : SwCfg d L N hd) : Finset (Tor d L) :=
  Finset.univ.filter (fun x => (Sum.inl (s, x) : VNet d L N) ∈ blockedSet hL hd hN P ω)

/-- Blocked torus sites at layer `s` for soft pins `E` alone. -/
def blockedEAt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s : Fin (numLayers d N)) (ω : SwCfg d L N hd) : Finset (Tor d L) :=
  blockedAtLayer hL hd hN (softPins d L N) s ω

lemma blockedSet_anti {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {P₁ P₂ : Finset (VNet d L N)} (hsub : P₁ ⊆ P₂) (ω : SwCfg d L N hd) :
    blockedSet hL hd hN P₂ ω ⊆ blockedSet hL hd hN P₁ ω := by
  intro v hv
  simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact fun k hmem => hv k (hsub hmem)

lemma blockedAtLayer_subset_blockedEAt_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s : Fin (numLayers d N)) (ω : SwCfg d L N hd) :
    blockedAtLayer hL hd hN P s ω ⊆ blockedEAt hL hd hN s ω := by
  intro x hx
  simp only [blockedEAt, blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact blockedSet_anti hL hd hN hSoft ω hx

lemma blockedAtLayer_subset_blockedEAt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (s₀ s : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω ⊆ blockedEAt hL hd hN s ω :=
  blockedAtLayer_subset_blockedEAt_of hL hd hN Finset.subset_union_left s ω

/-- Composition of `k` consecutive layers starting from `a` (with `a + k ≤ numLayers d N`). -/
def segPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (a : ℕ) : (k : ℕ) → a + k ≤ numLayers d N → Equiv.Perm (Tor d L)
  | 0, _ => 1
  | k + 1, hk =>
    layerPerm hL hd ω ⟨a + k, by omega⟩ * segPerm hL hd ω a k (by omega)

/-- Single-period torus permutation `π_{L, N}(ω)` composed across all `2*d*N` layers. -/
def torusPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) : Equiv.Perm (Tor d L) :=
  segPerm hL hd ω 0 (numLayers d N) (by simp)

lemma netPerm_iterate_inl {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (a k : ℕ) (hk : a + k < numLayers d N) (x : Tor d L) :
    ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) (Sum.inl (⟨a, by omega⟩, x)) =
      Sum.inl (⟨a + k, hk⟩, segPerm hL hd ω a k (by omega) x) := by
  induction k with
  | zero => simp [segPerm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp only [netPerm, Equiv.Perm.mul_apply, swPerm, basePerm, Equiv.coe_fn_mk,
      show a + k + 1 < numLayers d N by omega, dite_true, segPerm]
    rfl

lemma netPerm_iterate_to_seam {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (a : ℕ) (ha : a < numLayers d N) (x : Tor d L) :
    ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[numLayers d N - a])
      (Sum.inl (⟨a, ha⟩, x)) =
      Sum.inr (segPerm hL hd ω a (numLayers d N - a) (by omega) x, false) := by
  set k := numLayers d N - 1 - a
  have hlen : numLayers d N - a = k + 1 := by omega
  have hseg : segPerm hL hd ω a (numLayers d N - a) (by omega) =
      segPerm hL hd ω a (k + 1) (by omega) := by
    generalize_proofs hp1 hp2
    revert hp1; rw [hlen]; intro hp1; rfl
  rw [hseg]
  have hiter : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[numLayers d N - a])
      (Sum.inl (⟨a, ha⟩, x)) =
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k + 1])
      (Sum.inl (⟨a, ha⟩, x)) := by rw [hlen]
  rw [hiter, Function.iterate_succ_apply', netPerm_iterate_inl hL hd hN ω a k (by omega) x]
  simp only [netPerm, Equiv.Perm.mul_apply, swPerm, basePerm, Equiv.coe_fn_mk]
  have hnot : ¬ (a + k + 1 < numLayers d N) := by omega
  simp only [hnot, dite_false, Sum.inr.injEq, Prod.mk.injEq, and_true]
  rfl

lemma netPerm_period_from_zero {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (x : Tor d L) :
    ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[numLayers d N])
      (Sum.inl (⟨0, numLayers_pos hd hN⟩, x)) =
      Sum.inr (torusPerm hL hd ω x, false) := by
  have h := netPerm_iterate_to_seam hL hd hN ω 0 (numLayers_pos hd hN) x
  simpa [torusPerm] using h

lemma netPerm_from_seam_false {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (x : Tor d L) :
    netPerm hL hd hN ω (Sum.inr (x, false)) =
      if ω (Sum.inr x) then Sum.inr (x, true)
      else Sum.inl (⟨0, numLayers_pos hd hN⟩, x) := by
  cases h : ω (Sum.inr x) <;> simp [netPerm, swPerm, basePerm, h]

lemma netPerm_from_seam_true {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (x : Tor d L) :
    netPerm hL hd hN ω (Sum.inr (x, true)) =
      if ω (Sum.inr x) then Sum.inl (⟨0, numLayers_pos hd hN⟩, x)
      else Sum.inr (x, true) := by
  cases h : ω (Sum.inr x) <;> simp [netPerm, swPerm, basePerm, h]

/-- At `q = 1`, every nonempty set `B` has zero probability of lying in `blockedEAt 0`. -/
lemma cfgProb_blockedEAt_at_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (B : Finset (Tor d L)) (hB : B.Nonempty) :
    cfgProb (L := L) (N := N) (hd := hd) β 1
      (fun ω => B ⊆ blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω) = 0 := by
  unfold cfgProb
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hsub : B ⊆ blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω
  · simp only [hsub, ite_true]
    obtain ⟨x, hx⟩ := hB
    have hblk := hsub hx
    simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hblk
    set y := torusPerm hL hd ω x
    have hstep := hblk (numLayers d N + 1)
    rw [Function.iterate_succ_apply', netPerm_period_from_zero, netPerm_from_seam_false] at hstep
    have hfalse : ω (Sum.inr y) = false := by
      cases hy : ω (Sum.inr y)
      · rfl
      · exfalso
        apply hstep
        have hy' : ω (Sum.inr (torusPerm hL hd ω x)) = true := hy
        simp [hy', softPins]
    unfold cfgMass
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr y))
    simp [hfalse, swProb]
  · simp [hsub]

/-- Characterization of `x ∈ blockedEAt 0 ω`: every point on the `torusPerm`-orbit of `x` has
soft-pin switch `false`. -/
lemma mem_blockedEAt_zero_iff {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (x : Tor d L) :
    x ∈ blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω ↔
      ∀ k : ℕ, ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[k + 1]) x)) = false := by
  set S := numLayers d N
  have hS : 0 < S := by unfold S numLayers; positivity
  have hstep : ∀ k : ℕ,
      (∀ j < k, ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[j + 1]) x)) = false) →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (⟨0, hS⟩, x)) =
        Sum.inl (⟨0, hS⟩, ((torusPerm hL hd ω : Tor d L → Tor d L)^[k]) x) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hall
      have hprev := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      rw [Nat.succ_mul, add_comm (k * (S + 1)) (S + 1), Function.iterate_add_apply, hprev,
        Function.iterate_succ_apply', netPerm_period_from_zero, netPerm_from_seam_false]
      have hk := hall k (Nat.lt_succ_self k)
      rw [Function.iterate_succ_apply'] at hk
      rw [hk]; simp [Function.iterate_succ_apply']
  constructor
  · intro hblk k
    simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hblk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hat := hstep k ih
      have hhit := hblk (k * (S + 1) + S + 1)
      rw [show k * (S + 1) + S + 1 = (S + 1) + k * (S + 1) by omega,
        Function.iterate_add_apply, hat, Function.iterate_succ_apply',
        netPerm_period_from_zero, netPerm_from_seam_false] at hhit
      cases hy : ω (Sum.inr (torusPerm hL hd ω (((torusPerm hL hd ω : Tor d L → Tor d L)^[k]) x)))
      · simpa [Function.iterate_succ_apply'] using hy
      · exfalso; apply hhit
        simp only [hy, ite_true]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro hall
    simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro m
    set qm := m / (S + 1)
    set rm := m % (S + 1)
    have hdiv : m = rm + qm * (S + 1) := by
      dsimp only [qm, rm]; linarith [Nat.div_add_mod m (S + 1)]
    have hrm : rm < S + 1 := Nat.mod_lt m (by omega)
    rw [hdiv, Function.iterate_add_apply, hstep qm (fun j _ => hall j)]
    set y := ((torusPerm hL hd ω : Tor d L → Tor d L)^[qm]) x
    by_cases hlt : rm < S
    · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega) y]
      simp [softPins]
    · have hreq : rm = S := by omega
      rw [hreq, netPerm_period_from_zero]
      simp [softPins]

/-- Shifting a vertex from layer `0` to layer `s` along `segPerm ω 0 s` preserves membership in
`blockedEAt`. -/
lemma mem_blockedEAt_iff_zero {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    x ∈ blockedEAt hL hd hN s ω ↔
      (segPerm hL hd ω 0 s.val (by omega)).symm x ∈
        blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω := by
  set y := (segPerm hL hd ω 0 s.val (by omega)).symm x
  have hreach : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[s.val])
      (Sum.inl (⟨0, by unfold numLayers; positivity⟩, y)) = Sum.inl (s, x) := by
    have h := netPerm_iterate_inl hL hd hN ω 0 s.val (by omega) y
    simpa [y, Fin.ext_iff] using h
  simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx k
    by_cases hk : k < s.val
    · rw [netPerm_iterate_inl hL hd hN ω 0 k (by omega) y]
      simp [softPins]
    · have hsub : k = (k - s.val) + s.val := by omega
      rw [hsub, Function.iterate_add_apply, hreach]
      exact hx (k - s.val)
  · intro hy k
    rw [← hreach, ← Function.iterate_add_apply]
    exact hy (k + s.val)

/-- Cyclic shift of layers by `r` rounds (`2*d*r` layers). -/
def shiftLayer {d N : ℕ} (r : Fin N) (s : Fin (numLayers d N)) : Fin (numLayers d N) :=
  ⟨(s.val + 2 * d * r.val) % numLayers d N,
    Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

lemma layerM_shiftLayer {d N : ℕ} (hd : 0 < d) (r : Fin N) (s : Fin (numLayers d N)) :
    layerM hd (shiftLayer r s) = layerM hd s := by
  apply Fin.ext
  change ((s.val + 2 * d * r.val) % (2 * d * N)) % (2 * d) = s.val % (2 * d)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N)]
  rw [Nat.add_mul_mod_self_left]

lemma shiftLayer_bijective {d N : ℕ} (hd : 0 < d) (r : Fin N) :
    Function.Bijective (shiftLayer (d := d) r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro s₁ s₂ h
  have h1 : (s₁.val + 2 * d * r.val) % (2 * d * N) = (s₂.val + 2 * d * r.val) % (2 * d * N) :=
    congrArg Fin.val h
  have hS : 2 * d * r.val < 2 * d * N := Nat.mul_lt_mul_of_pos_left r.isLt (by omega)
  have hs1 := s₁.isLt
  have hs2 := s₂.isLt
  unfold numLayers at hs1 hs2
  apply Fin.ext
  by_cases c1 : s₁.val + 2 * d * r.val < 2 * d * N <;>
    by_cases c2 : s₂.val + 2 * d * r.val < 2 * d * N
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- Shift edge-switch index by `r` rounds. -/
def shiftEdgeSw {d L N : ℕ} (hd : 0 < d) (r : Fin N) (e : EdgeSw d L N hd) : EdgeSw d L N hd :=
  ⟨(shiftLayer r e.1.1, e.1.2), by rw [layerM_shiftLayer]; exact e.2⟩

lemma shiftEdgeSw_bijective {d L N : ℕ} [NeZero L] (hd : 0 < d) (r : Fin N) :
    Function.Bijective (shiftEdgeSw (L := L) hd r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro e₁ e₂ h
  have h1 := congrArg (fun e : EdgeSw d L N hd => e.1.1) h
  have h2 := congrArg (fun e : EdgeSw d L N hd => e.1.2) h
  have hs := (shiftLayer_bijective hd r).1 h1
  apply Subtype.ext
  exact Prod.ext hs h2

lemma segPerm_congr {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) {a k₁ k₂ : ℕ} (hk₁ : a + k₁ ≤ numLayers d N)
    (hk₂ : a + k₂ ≤ numLayers d N) (h : k₁ = k₂) :
    segPerm hL hd ω a k₁ hk₁ = segPerm hL hd ω a k₂ hk₂ := by
  subst h; rfl

lemma segPerm_append {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (a k₁ k₂ : ℕ) (hk : a + (k₁ + k₂) ≤ numLayers d N) :
    segPerm hL hd ω a (k₁ + k₂) hk =
      segPerm hL hd ω (a + k₁) k₂ (by omega) * segPerm hL hd ω a k₁ (by omega) := by
  induction k₂ with
  | zero => simp [segPerm]
  | succ k₂ ih =>
    change layerPerm hL hd ω ⟨a + (k₁ + k₂), _⟩ * segPerm hL hd ω a (k₁ + k₂) _ =
      (layerPerm hL hd ω ⟨a + k₁ + k₂, _⟩ * segPerm hL hd ω (a + k₁) k₂ _) *
        segPerm hL hd ω a k₁ _
    rw [ih (by omega), mul_assoc]
    congr 2; apply Fin.ext; simp [add_assoc]

/-- Round-rotation invariance: for every round `r : Fin N`, the marginal law of `blockedEAt (2*d*r)`
equals the marginal law of `blockedEAt 0`. -/
theorem cfgProb_blockedEAt_round_shift {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β q : ℝ) (r : Fin N) (B : Finset (Tor d L)) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => B ⊆ blockedEAt hL hd hN ⟨2 * d * r.val, by
        unfold numLayers; exact Nat.mul_lt_mul_of_pos_left r.isLt (by omega)⟩ ω) =
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => B ⊆ blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω) := by
  have hSpos := numLayers_pos hd hN
  set s₀ : Fin (numLayers d N) := ⟨2 * d * r.val, by
    unfold numLayers; exact Nat.mul_lt_mul_of_pos_left r.isLt (by omega)⟩
  have hs0val : s₀.val = 2 * d * r.val := rfl
  have hs0lt : s₀.val < numLayers d N := s₀.isLt
  set fEdge : EdgeSw d L N hd ≃ EdgeSw d L N hd :=
    Equiv.ofBijective (shiftEdgeSw hd r) (shiftEdgeSw_bijective hd r)
  let rotEdge (ω : SwCfg d L N hd) (e : EdgeSw d L N hd) : Bool := ω (Sum.inl (fEdge e))
  let rotCfg (ω : SwCfg d L N hd) : SwCfg d L N hd := fun j =>
    match j with
    | Sum.inl e => rotEdge ω e
    | Sum.inr x => ω (Sum.inr ((segPerm hL hd ω 0 s₀.val (by omega)).symm x))
  have hrot_seg : ∀ ω : SwCfg d L N hd,
      ∀ a k (hk : a + k + s₀.val ≤ numLayers d N),
      segPerm hL hd (rotCfg ω) a k (by omega) =
        segPerm hL hd ω (a + s₀.val) k (by omega) := by
    intro ω a k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      set s1 : Fin (numLayers d N) := ⟨a + k, by omega⟩
      set s2 : Fin (numLayers d N) := ⟨a + s₀.val + k, by omega⟩
      have hlayer : layerPerm hL hd (rotCfg ω) s1 = layerPerm hL hd ω s2 := by
        ext x
        have hsh_eq : shiftLayer (d := d) (N := N) r s1 = s2 := by
          apply Fin.ext
          change (a + k + 2 * d * r.val) % numLayers d N = a + s₀.val + k
          rw [← hs0val, Nat.mod_eq_of_lt (by omega)]
          omega
        have hm1 : layerM hd s1 = layerM hd s2 := by
          rw [← layerM_shiftLayer hd r s1, hsh_eq]
        have heq_sw : fEdge (edgeSwOf hL hd s1 x) = edgeSwOf hL hd s2 x := by
          apply Subtype.ext
          change (shiftLayer (d := d) (N := N) r (edgeSwOf hL hd s1 x).1.1,
            (edgeSwOf hL hd s1 x).1.2) = (edgeSwOf hL hd s2 x).1
          by_cases ha : isAnchor (layerM hd s1) x = true
          · have ha' : isAnchor (layerM hd s2) x = true := by rw [← hm1]; exact ha
            have h1 : (edgeSwOf hL hd s1 x).1 = (s1, x) := by simp [edgeSwOf, ha]
            have h2 : (edgeSwOf hL hd s2 x).1 = (s2, x) := by simp [edgeSwOf, ha']
            rw [h1, h2]; exact Prod.ext hsh_eq rfl
          · have ha' : ¬ isAnchor (layerM hd s2) x = true := by rw [← hm1]; exact ha
            have h1 : (edgeSwOf hL hd s1 x).1 = (s1, prevT x (mdir (layerM hd s1))) := by
              simp [edgeSwOf, ha]
            have h2 : (edgeSwOf hL hd s2 x).1 = (s2, prevT x (mdir (layerM hd s2))) := by
              simp [edgeSwOf, ha']
            rw [h1, h2]; exact Prod.ext hsh_eq (by rw [hm1])
        simp only [layerPerm, Equiv.coe_fn_mk, rotCfg, rotEdge, heq_sw, hm1]
      change layerPerm hL hd (rotCfg ω) s1 * segPerm hL hd (rotCfg ω) a k _ =
        layerPerm hL hd ω s2 * segPerm hL hd ω (a + s₀.val) k _
      rw [hlayer, ih (by omega)]
  have hrot_seg2 : ∀ ω : SwCfg d L N hd,
      segPerm hL hd (rotCfg ω) (numLayers d N - s₀.val) s₀.val (by omega) =
        segPerm hL hd ω 0 s₀.val (by omega) := by
    intro ω
    have haux : ∀ k (hk : k ≤ s₀.val),
        segPerm hL hd (rotCfg ω) (numLayers d N - s₀.val) k (by omega) =
          segPerm hL hd ω 0 k (by omega) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        set s1 : Fin (numLayers d N) := ⟨numLayers d N - s₀.val + k, by omega⟩
        set s2 : Fin (numLayers d N) := ⟨k, by omega⟩
        have hsh_eq : shiftLayer (d := d) (N := N) r s1 = s2 := by
          apply Fin.ext
          change (numLayers d N - s₀.val + k + 2 * d * r.val) % numLayers d N = k
          have hsub : numLayers d N - s₀.val + k + 2 * d * r.val =
              k + numLayers d N := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm1 : layerM hd s1 = layerM hd s2 := by
          rw [← layerM_shiftLayer hd r s1, hsh_eq]
        have hlayer : layerPerm hL hd (rotCfg ω) s1 = layerPerm hL hd ω s2 := by
          ext x
          have heq_sw : fEdge (edgeSwOf hL hd s1 x) = edgeSwOf hL hd s2 x := by
            apply Subtype.ext
            change (shiftLayer (d := d) (N := N) r (edgeSwOf hL hd s1 x).1.1,
              (edgeSwOf hL hd s1 x).1.2) = (edgeSwOf hL hd s2 x).1
            by_cases ha : isAnchor (layerM hd s1) x = true
            · have ha' : isAnchor (layerM hd s2) x = true := by rw [← hm1]; exact ha
              have h1 : (edgeSwOf hL hd s1 x).1 = (s1, x) := by simp [edgeSwOf, ha]
              have h2 : (edgeSwOf hL hd s2 x).1 = (s2, x) := by simp [edgeSwOf, ha']
              rw [h1, h2]; exact Prod.ext hsh_eq rfl
            · have ha' : ¬ isAnchor (layerM hd s2) x = true := by rw [← hm1]; exact ha
              have h1 : (edgeSwOf hL hd s1 x).1 = (s1, prevT x (mdir (layerM hd s1))) := by
                simp [edgeSwOf, ha]
              have h2 : (edgeSwOf hL hd s2 x).1 = (s2, prevT x (mdir (layerM hd s2))) := by
                simp [edgeSwOf, ha']
              rw [h1, h2]; exact Prod.ext hsh_eq (by rw [hm1])
          simp only [layerPerm, Equiv.coe_fn_mk, rotCfg, rotEdge, heq_sw, hm1]
        change layerPerm hL hd (rotCfg ω) s1 *
            segPerm hL hd (rotCfg ω) (numLayers d N - s₀.val) k _ =
          layerPerm hL hd ω ⟨0 + k, _⟩ * segPerm hL hd ω 0 k _
        have h0k : (⟨0 + k, by omega⟩ : Fin (numLayers d N)) = s2 := by
          apply Fin.ext; simp [s2]
        rw [h0k, hlayer, ih (by omega)]
    exact haux s₀.val le_rfl
  -- Conjugate identity for `torusPerm (rotCfg ω)`:
  have htor : ∀ ω : SwCfg d L N hd,
      torusPerm hL hd (rotCfg ω) =
        segPerm hL hd ω 0 s₀.val (by omega) * torusPerm hL hd ω *
          (segPerm hL hd ω 0 s₀.val (by omega))⁻¹ := by
    intro ω
    have hsplit1 : torusPerm hL hd (rotCfg ω) =
        segPerm hL hd (rotCfg ω) (numLayers d N - s₀.val) s₀.val (by omega) *
          segPerm hL hd (rotCfg ω) 0 (numLayers d N - s₀.val) (by omega) := by
      unfold torusPerm
      have h := segPerm_append hL hd (rotCfg ω) 0 (numLayers d N - s₀.val) s₀.val (by omega)
      simp only [zero_add] at h
      rw [segPerm_congr hL hd (rotCfg ω) (by simp) (by omega) (by omega : numLayers d N = numLayers d N - s₀.val + s₀.val)]
      exact h
    have hsplit2 : torusPerm hL hd ω =
        segPerm hL hd ω s₀.val (numLayers d N - s₀.val) (by omega) *
          segPerm hL hd ω 0 s₀.val (by omega) := by
      unfold torusPerm
      have h := segPerm_append hL hd ω 0 s₀.val (numLayers d N - s₀.val) (by omega)
      simp only [zero_add] at h
      rw [segPerm_congr hL hd ω (by simp) (by omega) (by omega : numLayers d N = s₀.val + (numLayers d N - s₀.val))]
      exact h
    have hmid := hrot_seg ω 0 (numLayers d N - s₀.val) (by omega)
    simp only [zero_add] at hmid
    rw [hsplit1, hrot_seg2 ω, hmid, hsplit2]
    group
  -- Check `rotCfg` is bijective!
  have hrot_bij : Function.Bijective rotCfg := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro ω₁ ω₂ heq
    have hedge : ∀ e, ω₁ (Sum.inl e) = ω₂ (Sum.inl e) := by
      intro e
      have h := congrFun heq (Sum.inl (fEdge.symm e))
      simpa [rotCfg, rotEdge] using h
    have hseg_eq : segPerm hL hd ω₁ 0 s₀.val (by omega) = segPerm hL hd ω₂ 0 s₀.val (by omega) := by
      have aux : ∀ k (hk : k ≤ s₀.val),
          segPerm hL hd ω₁ 0 k (by omega) = segPerm hL hd ω₂ 0 k (by omega) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          change layerPerm hL hd ω₁ ⟨0 + k, _⟩ * segPerm hL hd ω₁ 0 k _ =
            layerPerm hL hd ω₂ ⟨0 + k, _⟩ * segPerm hL hd ω₂ 0 k _
          rw [ih (by omega)]
          congr 1; ext x; simp [layerPerm, hedge]
      exact aux s₀.val le_rfl
    funext j
    cases j with
    | inl e => exact hedge e
    | inr x =>
      have h := congrFun heq (Sum.inr (segPerm hL hd ω₁ 0 s₀.val (by omega) x))
      simp only [rotCfg, Equiv.symm_apply_apply] at h
      rw [hseg_eq, Equiv.symm_apply_apply] at h
      exact h
  -- Check `cfgMass β q (rotCfg ω) = cfgMass β q ω`!
  have hmass : ∀ ω, cfgMass β q (rotCfg ω) = cfgMass β q ω := by
    intro ω
    unfold cfgMass
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 1
    · exact Fintype.prod_equiv fEdge _ _ (fun e => by simp [rotCfg, rotEdge, swProb])
    · exact Fintype.prod_equiv (segPerm hL hd ω 0 s₀.val (by omega)).symm _ _
        (fun x => by simp [rotCfg, swProb])
  -- Check `B ⊆ blockedEAt s₀ ω ↔ B ⊆ blockedEAt 0 (rotCfg ω)`!
  have hiff : ∀ ω, B ⊆ blockedEAt hL hd hN s₀ ω ↔
      B ⊆ blockedEAt hL hd hN ⟨0, hSpos⟩ (rotCfg ω) := by
    intro ω
    have hpt : ∀ x, x ∈ blockedEAt hL hd hN s₀ ω ↔
        x ∈ blockedEAt hL hd hN ⟨0, hSpos⟩ (rotCfg ω) := by
      intro x
      rw [mem_blockedEAt_iff_zero, mem_blockedEAt_zero_iff, mem_blockedEAt_zero_iff]
      apply forall_congr'
      intro k
      set g := segPerm hL hd ω 0 s₀.val (by omega)
      have hiter : ∀ m : ℕ,
          ((torusPerm hL hd (rotCfg ω) : Tor d L → Tor d L)^[m]) x =
            g (((torusPerm hL hd ω : Tor d L → Tor d L)^[m]) (g.symm x)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, htor]
          simp [g]
      rw [hiter (k + 1)]
      change ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[k + 1]) (g.symm x))) = false ↔
        ω (Sum.inr (g.symm (g (((torusPerm hL hd ω : Tor d L → Tor d L)^[k + 1]) (g.symm x))))) = false
      simp [Equiv.symm_apply_apply]
    exact ⟨fun h x hx => (hpt x).mp (h hx), fun h x hx => (hpt x).mpr (h hx)⟩
  -- Conclude by reindexing the RHS sum via `rotCfg`!
  change cfgProb β q (fun ω => B ⊆ blockedEAt hL hd hN s₀ ω) =
    cfgProb β q (fun ω => B ⊆ blockedEAt hL hd hN ⟨0, hSpos⟩ ω)
  unfold cfgProb
  conv_rhs => rw [← Equiv.sum_comp (Equiv.ofBijective rotCfg hrot_bij)]
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only [Equiv.ofBijective_apply]
  rw [hmass]
  by_cases hB : B ⊆ blockedEAt hL hd hN s₀ ω
  · simp [hB, (hiff ω).mp hB]
  · have hB' : ¬ B ⊆ blockedEAt hL hd hN ⟨0, hSpos⟩ (rotCfg ω) := fun h => hB ((hiff ω).mpr h)
    simp [hB, hB']

/-- First positive return time of `v` into `P` under `netPerm ω` (bounded by `|VNet|`). -/
def hitStep {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) : ℕ :=
  let nV := Fintype.card (VNet d L N)
  ((List.range (nV + 1)).filter (fun k =>
    decide (0 < k ∧ ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) v ∈ P))).headD nV

/-- Next pin hit starting from `v` under `netPerm ω`. -/
def nextPinV {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) : VNet d L N :=
  ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[hitStep hL hd hN P ω v]) v

/-- Average probability `r_T` that a test pin in `T₀` at layer `s₀` hits `T₀` before `E`. -/
def returnRate {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) : ℝ :=
  (∑ x ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
    nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀)) /
    (T₀.card : ℝ)

lemma returnRate_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) :
    0 ≤ returnRate hL hd hN β q s₀ T₀ := by
  unfold returnRate
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro x _
    exact cfgProb_nonneg hβ hN hq0 hq1 _
  · exact Nat.cast_nonneg _

/-- Helper: conjugating a permutation iterate by an equivalence `e`. -/
lemma perm_conj_iterate {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α) (k : ℕ) (x : α) :
    ((e.permCongr f : β → β)^[k]) (e x) = e (((f : α → α)^[k]) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp

/-- Section 1 Simultaneous Avoidance Bound `(5)`:
For nonempty `B ⊆ Tor d L`, `P(B ⊆ blockedEAt 0) ≤ (returnRate 0 B)^|B|`. -/
theorem cfgProb_blockedEAt_le_returnRate_pow {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (B : Finset (Tor d L)) (hB : B.Nonempty) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => B ⊆ blockedEAt hL hd hN ⟨0, by unfold numLayers; positivity⟩ ω) ≤
      (returnRate hL hd hN β q ⟨0, by unfold numLayers; positivity⟩ B) ^ B.card := by
  set nV := Fintype.card (VNet d L N)
  set nSw := Fintype.card (SwIdx d L N hd)
  set eV : VNet d L N ≃ Fin nV := Fintype.equivFin (VNet d L N)
  set eSw : SwIdx d L N hd ≃ Fin nSw := Fintype.equivFin (SwIdx d L N hd)
  set s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
  set baseF : Equiv.Perm (Fin nV) := eV.permCongr (basePerm hd hN)
  set aF : Fin nSw → Fin nV := fun j => eV (portA (eSw.symm j))
  set bF : Fin nSw → Fin nV := fun j => eV (portB (eSw.symm j))
  set pF : Fin nSw → ℝ := fun j => swProb β q (eSw.symm j)
  set PF : Finset (Fin nV) := (softPins d L N ∪ testPins s₀ B).map eV.toEmbedding
  set TF : Finset (Fin nV) := (testPins s₀ B).map eV.toEmbedding
  have hinj : Function.Injective (fun z : Fin nSw × Bool => if z.2 then bF z.1 else aF z.1) := by
    rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
    have h' : (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        (eSw.symm j₁, c₁) =
        (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        (eSw.symm j₂, c₂) := by
      apply eV.injective
      cases c₁ <;> cases c₂ <;> simpa [aF, bF] using h
    have hpair := ports_injective (L := L) (N := N) hL hd h'
    have hj : j₁ = j₂ := eSw.symm.injective (congrArg Prod.fst hpair)
    have hc : c₁ = c₂ := congrArg Prod.snd hpair
    exact Prod.ext hj hc
  have hpF : ∀ j, 0 ≤ pF j ∧ pF j ≤ 1 := fun j => swProb_mem_Icc hβ hN hq0 hq1 (eSw.symm j)
  have hsub : TF ⊆ PF := Finset.map_subset_map.mpr Finset.subset_union_right
  have hTFne : TF.Nonempty := by
    obtain ⟨x, hx⟩ := hB
    exact ⟨eV (Sum.inl (s₀, x)), Finset.mem_map.mpr
      ⟨Sum.inl (s₀, x), Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩⟩
  have hmain := Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    nV nSw baseF aF bF pF PF TF hinj hpF hsub
  obtain ⟨_, _, _, _, hAvoid, hBound⟩ := hmain
  let cfgOf (u : Fin nSw → Bool) : SwCfg d L N hd := fun j => u (eSw j)
  let eCfg : (Fin nSw → Bool) ≃ SwCfg d L N hd :=
    Equiv.arrowCongr eSw.symm (Equiv.refl Bool)
  have hperm_swap : ∀ (x y : VNet d L N),
      eV.permCongr (Equiv.swap x y) = Equiv.swap (eV x) (eV y) := by
    intro x y
    ext z
    obtain ⟨w, rfl⟩ := eV.surjective z
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def]
    by_cases h1 : w = x
    · subst h1; simp
    · by_cases h2 : w = y
      · subst h2; simp [h1, eV.injective.ne h1]
      · simp [h1, h2, eV.injective.ne h1, eV.injective.ne h2]
  have hperm_one : eV.permCongr 1 = 1 := by
    ext z; simp
  have hperm_prod : ∀ (ls : List (Equiv.Perm (VNet d L N))),
      eV.permCongr ls.prod = (ls.map eV.permCongr).prod := by
    intro ls
    induction ls with
    | nil => simp [hperm_one]
    | cons f tl ih => simp [Equiv.permCongr_mul, ih]
  have hnet : ∀ u : Fin nSw → Bool,
      baseF * ((List.finRange nSw).map (fun j =>
        if u j then Equiv.swap (aF j) (bF j) else 1)).prod =
      eV.permCongr (netPerm hL hd hN (cfgOf u)) := by
    intro u
    rw [netPerm, Equiv.permCongr_mul]
    congr 1
    have hsw := prod_swAtom_eq_swPerm hL hd (cfgOf u)
      ((List.finRange nSw).map eSw.symm)
      ((List.nodup_finRange nSw).map eSw.symm.injective)
      (fun j => List.mem_map.mpr ⟨eSw j, List.mem_finRange _, eSw.symm_apply_apply j⟩)
    rw [← hsw, hperm_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    change (if u j then Equiv.swap (eV (portA (eSw.symm j))) (eV (portB (eSw.symm j))) else 1) =
      eV.permCongr (swAtom (cfgOf u) (eSw.symm j))
    unfold swAtom cfgOf
    simp only [Equiv.apply_symm_apply]
    cases hu : u j
    · simp [hperm_one]
    · simp [hperm_swap]
  have hmass : ∀ u : Fin nSw → Bool,
      (∏ j : Fin nSw, if u j then pF j else 1 - pF j) = cfgMass β q (cfgOf u) := by
    intro u
    unfold cfgMass
    exact Fintype.prod_equiv eSw.symm _ _ (fun j => by simp [cfgOf, pF])
  have hhit : ∀ (u : Fin nSw → Bool) (v : VNet d L N),
      ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧
        ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
          if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[k]) (eV v) ∈ PF))).headD nV =
      hitStep hL hd hN (softPins d L N ∪ testPins s₀ B) (cfgOf u) v := by
    intro u v
    unfold hitStep
    congr 1
    apply List.filter_congr
    intro k _
    rw [hnet u, perm_conj_iterate]
    simp [PF]
  have hnext : ∀ (u : Fin nSw → Bool) (v : VNet d L N),
      ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
        if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[
        ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧
          ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
            if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[k]) (eV v) ∈ PF))).headD nV]) (eV v) =
      eV (nextPinV hL hd hN (softPins d L N ∪ testPins s₀ B) (cfgOf u) v) := by
    intro u v
    rw [hhit u v, hnet u, perm_conj_iterate]
    rfl
  have hcardB : TF.card = B.card := by
    rw [Finset.card_map, testPins, Finset.card_image_of_injective]
    intro x y h; injection h with h'; exact (Prod.mk.inj h').2
  -- Show LHS ≤ `∑ u, if image u = TF then mass u else 0`:
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => B ⊆ blockedEAt hL hd hN s₀ ω) ≤
      ∑ u : Fin nSw → Bool,
        if TF.image (fun x => ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
          if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[
          ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧
            ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
              if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[k]) x ∈ PF))).headD nV]) x) = TF
        then (∏ j : Fin nSw, if u j then pF j else 1 - pF j) else 0 := by
    unfold cfgProb
    rw [← Equiv.sum_comp eCfg]
    apply Finset.sum_le_sum
    intro u _
    have hce : eCfg u = cfgOf u := rfl
    rw [hce, ← hmass u]
    by_cases hsubB : B ⊆ blockedEAt hL hd hN s₀ (cfgOf u)
    · have himg : TF.image (fun x => ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
          if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[
          ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧
            ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
              if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[k]) x ∈ PF))).headD nV]) x) = TF := by
        rw [← hAvoid u]
        intro i hi k
        rcases Finset.mem_map.mp hi with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hblk := hsubB hx
        simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ,
          true_and] at hblk
        dsimp only [Equiv.toEmbedding_apply]
        rw [hnet u, perm_conj_iterate]
        intro hmem
        have h1 := (Finset.mem_sdiff.mp hmem).1
        have h2 := (Finset.mem_sdiff.mp hmem).2
        simp only [PF, TF, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_union] at h1 h2
        rcases h1 with ⟨w, hw | hw, heqw⟩
        · have heq := eV.injective heqw
          exact hblk k (heq ▸ hw)
        · exact h2 ⟨w, hw, heqw⟩
      simp only [hsubB, himg, ite_true, le_rfl]
    · simp only [hsubB, ite_false]
      split_ifs
      · rw [hmass u]; exact cfgMass_nonneg hβ hN hq0 hq1 _
      · exact le_rfl
  -- Show RHS of `hBound` equals `(returnRate 0 B) ^ B.card`:
  have hRHS :
      ((∑ i ∈ TF, ∑ u : Fin nSw → Bool,
        if ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
          if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[
          ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧
            ((fun w => (baseF * ((List.finRange nSw).map (fun j =>
              if u j then Equiv.swap (aF j) (bF j) else 1)).prod) w)^[k]) i ∈ PF))).headD nV]) i ∈ TF
        then (∏ j : Fin nSw, if u j then pF j else 1 - pF j) else 0) / (TF.card : ℝ)) ^ TF.card =
      (returnRate hL hd hN β q s₀ B) ^ B.card := by
    rw [hcardB]
    congr 1
    unfold returnRate
    congr 1
    rw [Finset.sum_map]
    conv_lhs => unfold testPins
    rw [Finset.sum_image (by intro x _ y _ h; injection h with h'; exact (Prod.mk.inj h').2)]
    apply Finset.sum_congr rfl
    intro x _
    unfold cfgProb
    rw [← Equiv.sum_comp eCfg]
    apply Finset.sum_congr rfl
    intro u _
    have hce : eCfg u = cfgOf u := rfl
    rw [hce, ← hmass u]
    simp only [Equiv.toEmbedding_apply, hnext u (Sum.inl (s₀, x))]
    have hmem : eV (nextPinV hL hd hN (softPins d L N ∪ testPins s₀ B) (cfgOf u) (Sum.inl (s₀, x))) ∈ TF ↔
        nextPinV hL hd hN (softPins d L N ∪ testPins s₀ B) (cfgOf u) (Sum.inl (s₀, x)) ∈ testPins s₀ B := by
      simp [TF]
    exact ite_eq_ite_of_iff hmem (fun _ => rfl) (fun _ => rfl)
  exact hLHS.trans ((hBound hTFne).trans hRHS.le)

/-- Orbit length of `x` under a permutation `π` of a finite type `α`. -/
def cycleLen {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) : ℕ :=
  ((List.range (Fintype.card α + 1)).filter (fun k =>
    decide (0 < k ∧ ((π : α → α)^[k]) x = x))).headD (Fintype.card α)

lemma cycleLen_spec {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) :
    0 < cycleLen π x ∧ cycleLen π x ≤ Fintype.card α ∧
    ((π : α → α)^[cycleLen π x]) x = x ∧
    ∀ k, 0 < k → ((π : α → α)^[k]) x = x → cycleLen π x ≤ k := by
  set n := Fintype.card α
  have hret : ∃ k, k ≤ n ∧ 0 < k ∧ ((π : α → α)^[k]) x = x := by
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (n + 1) => ((π : α → α)^[j.val]) x) (by simp [n])
    have aux : ∀ a b : ℕ, a < b → b ≤ n → ((π : α → α)^[a]) x = ((π : α → α)^[b]) x →
        ∃ k, k ≤ n ∧ 0 < k ∧ ((π : α → α)^[k]) x = x := by
      intro a b hab hb he'
      refine ⟨b - a, by omega, by omega, π.injective.iterate a ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le, he']
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux a b h (by omega) he
    · exact aux b a h (by omega) he.symm
  set p := fun k => decide (0 < k ∧ ((π : α → α)^[k]) x = x)
  set l := (List.range (n + 1)).filter p
  have hm : ∀ k, k ∈ l ↔ k ≤ n ∧ 0 < k ∧ ((π : α → α)^[k]) x = x := by
    intro k; simp [l, p]
  obtain ⟨k₀, hk0, hk0pos, hk0eq⟩ := hret
  have hmem0 : k₀ ∈ l := (hm k₀).mpr ⟨hk0, hk0pos, hk0eq⟩
  have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hh : cycleLen π x ∈ l ∧ ∀ k ∈ l, cycleLen π x ≤ k := by
    change l.headD n ∈ l ∧ ∀ t ∈ l, l.headD n ≤ t
    generalize l = L at hmem0 hpw ⊢
    cases L with
    | nil => simp at hmem0
    | cons a as =>
      simp only [List.headD_cons, List.mem_cons, true_or, true_and]
      rintro b (rfl | hb)
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 b hb).le
  obtain ⟨h1, h2, h3⟩ := (hm _).mp hh.1
  refine ⟨h2, h1, h3, fun k hk heq => ?_⟩
  by_cases hkn : k ≤ n
  · exact hh.2 k ((hm k).mpr ⟨hkn, hk, heq⟩)
  · omega

lemma hitStep_spec {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) {v : VNet d L N} (hv : v ∈ P) :
    0 < hitStep hL hd hN P ω v ∧ hitStep hL hd hN P ω v ≤ Fintype.card (VNet d L N) ∧
    nextPinV hL hd hN P ω v ∈ P ∧
    ∀ k, 0 < k → ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) v ∈ P →
      hitStep hL hd hN P ω v ≤ k := by
  set nV := Fintype.card (VNet d L N)
  set f := netPerm hL hd hN ω
  obtain ⟨hc1, hc2, hc3, _⟩ := cycleLen_spec f v
  set p := fun k => decide (0 < k ∧ ((f : VNet d L N → VNet d L N)^[k]) v ∈ P)
  set l := (List.range (nV + 1)).filter p
  have hm : ∀ k, k ∈ l ↔ k ≤ nV ∧ 0 < k ∧ ((f : VNet d L N → VNet d L N)^[k]) v ∈ P := by
    intro k; simp [l, p]
  have hmem0 : cycleLen f v ∈ l := (hm _).mpr ⟨hc2, hc1, hc3.symm ▸ hv⟩
  have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hh : hitStep hL hd hN P ω v ∈ l ∧ ∀ k ∈ l, hitStep hL hd hN P ω v ≤ k := by
    change l.headD nV ∈ l ∧ ∀ t ∈ l, l.headD nV ≤ t
    generalize l = L at hmem0 hpw ⊢
    cases L with
    | nil => simp at hmem0
    | cons a as =>
      simp only [List.headD_cons, List.mem_cons, true_or, true_and]
      rintro b (rfl | hb)
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 b hb).le
  obtain ⟨h1, h2, h3⟩ := (hm _).mp hh.1
  refine ⟨h2, h1, h3, fun k hk heq => ?_⟩
  by_cases hkn : k ≤ nV
  · exact hh.2 k ((hm k).mpr ⟨hkn, hk, heq⟩)
  · omega

/-- Edge-only switch configuration and its product weight. -/
abbrev EdgeCfg (d L N : ℕ) (hd : 0 < d) := EdgeSw d L N hd → Bool

def edgeMass {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (ωe : EdgeCfg d L N hd) : ℝ :=
  ∏ e : EdgeSw d L N hd, if ωe e then pEdge β N else 1 - pEdge β N

/-- Combine edge configuration and soft-pin configuration into `SwCfg`. -/
def mkSwCfg {d L N : ℕ} {hd : 0 < d} (ωe : EdgeCfg d L N hd) (ωp : Tor d L → Bool) :
    SwCfg d L N hd :=
  Sum.elim ωe ωp

lemma torusPerm_mkSwCfg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (ωp₁ ωp₂ : Tor d L → Bool) :
    torusPerm hL hd (mkSwCfg ωe ωp₁) = torusPerm hL hd (mkSwCfg ωe ωp₂) := by
  have haux : ∀ k (hk : 0 + k ≤ numLayers d N),
      segPerm hL hd (mkSwCfg ωe ωp₁) 0 k hk = segPerm hL hd (mkSwCfg ωe ωp₂) 0 k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      change layerPerm hL hd (mkSwCfg ωe ωp₁) ⟨0 + k, _⟩ * segPerm hL hd (mkSwCfg ωe ωp₁) 0 k _ =
        layerPerm hL hd (mkSwCfg ωe ωp₂) ⟨0 + k, _⟩ * segPerm hL hd (mkSwCfg ωe ωp₂) 0 k _
      rw [ih (by omega)]
      congr 1
  exact haux (numLayers d N) (by simp)

/-- Torus permutation depending only on the edge switches. -/
def edgeTorusPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) : Equiv.Perm (Tor d L) :=
  torusPerm hL hd (mkSwCfg ωe (fun _ => false))

/-- Singleton return rate equals the exact soft-pin survival expectation `E[(1-q)^{ℓ(0)}]`. -/
theorem returnRate_singleton_eq_cycle_exp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β q : ℝ) (x₀ : Tor d L) :
    returnRate hL hd hN β q ⟨0, by unfold numLayers; positivity⟩ {x₀} =
      ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * (1 - q) ^ cycleLen (edgeTorusPerm hL hd ωe) x₀ := by
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
  change returnRate hL hd hN β q s₀ {x₀} = _
  let P := softPins d L N ∪ testPins s₀ {x₀}
  let S := numLayers d N
  have hS : 0 < S := numLayers_pos hd hN
  -- Characterize `nextPinV P ω (inl (s₀, x₀)) ∈ testPins s₀ {x₀}`:
  have hiff : ∀ ω : SwCfg d L N hd,
      nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) ∈ testPins s₀ {x₀} ↔
        ∀ j < cycleLen (torusPerm hL hd ω) x₀,
          ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[j + 1]) x₀)) = false := by
    intro ω
    set π := torusPerm hL hd ω
    set ℓ := cycleLen π x₀
    obtain ⟨hℓpos, _, hℓeq, hℓmin⟩ := cycleLen_spec π x₀
    have hvP : (Sum.inl (s₀, x₀) : VNet d L N) ∈ P := by
      exact Finset.mem_union_right (softPins d L N)
        (Finset.mem_image.mpr ⟨x₀, Finset.mem_singleton_self x₀, rfl⟩)
    obtain ⟨hhpos, _, hhmem, hhmin⟩ := hitStep_spec hL hd hN P ω hvP
    have hstep : ∀ k : ℕ,
        (∀ j < k, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false) →
        ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, x₀)) =
          Sum.inl (s₀, ((π : Tor d L → Tor d L)^[k]) x₀) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hall
        have hprev := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        rw [Nat.succ_mul, add_comm (k * (S + 1)) (S + 1), Function.iterate_add_apply, hprev,
          Function.iterate_succ_apply', netPerm_period_from_zero, netPerm_from_seam_false]
        have hk := hall k (Nat.lt_succ_self k)
        rw [Function.iterate_succ_apply'] at hk
        simp [hk, Function.iterate_succ_apply', s₀, π]
    constructor
    · intro hhit
      by_contra hnot
      push Not at hnot
      have hex : ∃ j < ℓ, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = true := by
        obtain ⟨j, hj, hne⟩ := hnot
        exact ⟨j, hj, Bool.eq_true_of_not_eq_false hne⟩
      let j₀ := Nat.find hex
      have hj₀ : j₀ < ℓ ∧ ω (Sum.inr (((π : Tor d L → Tor d L)^[j₀ + 1]) x₀)) = true :=
        Nat.find_spec hex
      have hbefore : ∀ j < j₀, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false := by
        intro j hj
        by_contra hne
        exact Nat.find_min hex hj ⟨hj.trans hj₀.1, Bool.eq_true_of_not_eq_false hne⟩
      have hhitE : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[j₀ * (S + 1) + S + 1])
          (Sum.inl (s₀, x₀)) ∈ softPins d L N := by
        rw [show j₀ * (S + 1) + S + 1 = (S + 1) + j₀ * (S + 1) by omega,
          Function.iterate_add_apply, hstep j₀ hbefore, Function.iterate_succ_apply',
          netPerm_period_from_zero, netPerm_from_seam_false]
        have ht := hj₀.2
        rw [Function.iterate_succ_apply'] at ht
        simp [ht, softPins, π]
      have hnoT : ∀ m, 0 < m → m < j₀ * (S + 1) + S + 1 →
          ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, x₀)) ∉ P := by
        intro m hm1 hm2
        set qm := m / (S + 1)
        set rm := m % (S + 1)
        have hdiv : m = rm + qm * (S + 1) := by
          dsimp only [qm, rm]; linarith [Nat.div_add_mod m (S + 1)]
        have hrm : rm < S + 1 := Nat.mod_lt m (by omega)
        have hqm : qm ≤ j₀ := by nlinarith
        rw [hdiv, Function.iterate_add_apply, hstep qm (fun j hj => hbefore j (hj.trans_le hqm))]
        by_cases hr0 : rm = 0
        · rw [hr0, Function.iterate_zero_apply]
          have hqmpos : 0 < qm := by nlinarith
          have hne : ((π : Tor d L → Tor d L)^[qm]) x₀ ≠ x₀ := by
            intro heq
            have hle := hℓmin qm hqmpos heq
            omega
          simp [P, softPins, testPins, hne]
        · by_cases hlt : rm < S
          · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega)]
            simp [P, softPins, testPins, s₀, Fin.ext_iff, hr0]
          · have hreq : rm = S := by omega
            rw [hreq, netPerm_period_from_zero]
            simp [P, softPins, testPins]
      have hhit_eq : hitStep hL hd hN P ω (Sum.inl (s₀, x₀)) = j₀ * (S + 1) + S + 1 := by
        apply le_antisymm
        · exact hhmin _ (by omega) (Finset.mem_union_left _ hhitE)
        · by_contra hlt
          push Not at hlt
          exact hnoT _ hhpos hlt hhmem
      have hbad : nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) ∈ softPins d L N := by
        unfold nextPinV; rw [hhit_eq]; exact hhitE
      exact Finset.disjoint_left.mp (disjoint_softPins_testPins s₀ {x₀}) hbad hhit
    · intro hall
      have hhitT : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[ℓ * (S + 1)])
          (Sum.inl (s₀, x₀)) ∈ testPins s₀ {x₀} := by
        rw [hstep ℓ hall, hℓeq]
        exact Finset.mem_image.mpr ⟨x₀, Finset.mem_singleton_self _, rfl⟩
      have hno : ∀ m, 0 < m → m < ℓ * (S + 1) →
          ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, x₀)) ∉ P := by
        intro m hm1 hm2
        set qm := m / (S + 1)
        set rm := m % (S + 1)
        have hdiv : m = rm + qm * (S + 1) := by
          dsimp only [qm, rm]; linarith [Nat.div_add_mod m (S + 1)]
        have hrm : rm < S + 1 := Nat.mod_lt m (by omega)
        have hqm : qm < ℓ := by nlinarith
        rw [hdiv, Function.iterate_add_apply, hstep qm (fun j hj => hall j (hj.trans hqm))]
        by_cases hr0 : rm = 0
        · rw [hr0, Function.iterate_zero_apply]
          have hqmpos : 0 < qm := by nlinarith
          have hne : ((π : Tor d L → Tor d L)^[qm]) x₀ ≠ x₀ := by
            intro heq; have := hℓmin qm hqmpos heq; omega
          simp [P, softPins, testPins, hne]
        · by_cases hlt : rm < S
          · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega)]
            simp [P, softPins, testPins, s₀, Fin.ext_iff, hr0]
          · have hreq : rm = S := by omega
            rw [hreq, netPerm_period_from_zero]
            simp [P, softPins, testPins]
      have hhit_eq : hitStep hL hd hN P ω (Sum.inl (s₀, x₀)) = ℓ * (S + 1) := by
        apply le_antisymm
        · exact hhmin _ (Nat.mul_pos hℓpos (by omega))
            (Finset.mem_union_right (softPins d L N) hhitT)
        · by_contra hlt
          push Not at hlt
          exact hno _ hhpos hlt hhmem
      unfold nextPinV
      rw [hhit_eq]
      exact hhitT
  -- Split the sum over `SwCfg ≃ EdgeCfg × (Tor d L → Bool)`:
  unfold returnRate cfgProb
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  let eSplit : EdgeCfg d L N hd × (Tor d L → Bool) ≃ SwCfg d L N hd :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ωe _
  set π := edgeTorusPerm hL hd ωe
  set ℓ := cycleLen π x₀
  obtain ⟨_, _, hℓeq, hℓmin⟩ := cycleLen_spec π x₀
  -- Orbit finset `C = {π^(j+1) x₀ | j < ℓ}` has cardinality `ℓ`:
  let orbF : Fin ℓ → Tor d L := fun j => ((π : Tor d L → Tor d L)^[j.val + 1]) x₀
  have horb_inj : Function.Injective orbF := by
    intro a b hab
    by_contra hne
    have aux : ∀ i j : Fin ℓ, i.val < j.val → orbF i = orbF j → False := by
      intro i j hij heq
      have hdiff : ((π : Tor d L → Tor d L)^[j.val - i.val]) x₀ = x₀ := by
        apply π.injective.iterate (i.val + 1)
        rw [← Function.iterate_add_apply,
          show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
        exact heq.symm
      have := hℓmin (j.val - i.val) (by omega) hdiff
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact aux a b h hab
    · exact aux b a h hab.symm
  let C : Finset (Tor d L) := Finset.univ.image orbF
  have hCcard : C.card = ℓ := by
    rw [Finset.card_image_of_injective _ horb_inj, Finset.card_fin]
  have hCcond : ∀ ωp : Tor d L → Bool,
      (∀ j < ℓ, ωp (((π : Tor d L → Tor d L)^[j + 1]) x₀) = false) ↔
        ∀ y ∈ C, ωp y = false := by
    intro ωp
    constructor
    · intro h y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact h j.val j.isLt
    · intro h j hj
      exact h _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
  -- Factor `cfgMass` into `edgeMass * pinMass` and sum over `ωp`:
  have hsum_pin : (∑ ωp : Tor d L → Bool,
      if ∀ y ∈ C, ωp y = false then (∏ y : Tor d L, if ωp y then q else 1 - q) else 0) =
      (1 - q) ^ C.card := by
    let g : Tor d L → Bool → ℝ := fun y b =>
      if y ∈ C then (if b = false then 1 - q else 0) else (if b then q else 1 - q)
    trans ∑ ωp : Tor d L → Bool, ∏ y : Tor d L, g y (ωp y)
    · apply Finset.sum_congr rfl
      intro ωp _
      split_ifs with h
      · apply Finset.prod_congr rfl
        intro y _
        by_cases hy : y ∈ C
        · simp [g, hy, h y hy]
        · simp [g, hy]
      · push Not at h
        obtain ⟨y, hy, hne⟩ := h
        have hyt : ωp y = true := Bool.eq_true_of_not_eq_false hne
        have hgy : g y (ωp y) = 0 := by
          dsimp only [g]
          split_ifs
          all_goals simp_all
        exact (Finset.prod_eq_zero (Finset.mem_univ y) hgy).symm
    · rw [← Fintype.prod_sum g]
      have hterm : ∀ y : Tor d L, (∑ b : Bool, g y b) = if y ∈ C then 1 - q else 1 := by
        intro y
        by_cases hy : y ∈ C <;> simp [g, hy]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      congr 1
      ext y; simp
  rw [← hCcard, ← hsum_pin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ωp _
  have hsp : eSplit (ωe, ωp) = mkSwCfg ωe ωp := rfl
  rw [hsp]
  have htor_eq : torusPerm hL hd (mkSwCfg ωe ωp) = π := torusPerm_mkSwCfg hL hd ωe ωp _
  have hcond : (nextPinV hL hd hN P (mkSwCfg ωe ωp) (Sum.inl (s₀, x₀)) ∈ testPins s₀ {x₀}) ↔
      (∀ y ∈ C, ωp y = false) := by
    rw [hiff (mkSwCfg ωe ωp), htor_eq]
    exact hCcond ωp
  have hmass_split : cfgMass β q (mkSwCfg ωe ωp) =
      edgeMass β ωe * (∏ y : Tor d L, if ωp y then q else 1 - q) := by
    unfold cfgMass edgeMass
    rw [Fintype.prod_sum_type]
    rfl
  rw [mul_ite, mul_zero]
  exact ite_eq_ite_of_iff hcond (fun _ => hmass_split) (fun _ => rfl)

/-- Discrete Bernoulli bit-flip lemma (Section 7.2 exposed jump intensity):
For any test set `T₀` at layer `s₀` and any edge switch `e = ⟨(s, x), hx⟩`, the probability that
switch `e` fires (`ω (inl e) = true`) AND touches a cycle avoiding `E ∪ T₀` is at most
`(pEdge β N / (1 - pEdge β N)) * (2 * returnRate s {x, stepT x (mdir (layerM s))})`. -/
theorem cfgProb_exposed_jump_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (e : EdgeSw d L N hd) :
    let P₀ := softPins d L N ∪ testPins s₀ T₀
    let x := e.1.2
    let y := stepT x (mdir (layerM hd e.1.1))
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P₀ ω ∨
         portB (Sum.inl e) ∈ blockedSet hL hd hN P₀ ω)) ≤
      (pEdge β N / (1 - pEdge β N)) *
        (2 * returnRate hL hd hN β q e.1.1 ({x, y} : Finset (Tor d L))) := by
  intro P₀ x y
  set j : SwIdx d L N hd := Sum.inl e
  set s := e.1.1
  set Tj : Finset (Tor d L) := {x, y}
  set Pj := softPins d L N ∪ testPins s Tj
  have hxy : x ≠ y := (stepT_ne hL x (mdir (layerM hd s))).symm
  have hcardTj : Tj.card = 2 := Finset.card_pair hxy
  have hp1 : 0 < 1 - pEdge β N := sub_pos.mpr pEdge_lt_one
  have hp0 : 0 < pEdge β N := pEdge_pos hβ hN
  -- Core deterministic path lemma: if `ω j = true` and `v ∈ {portA j, portB j}` avoids `E`,
  -- then flipping bit `j` to `false` sends the OTHER port back into `{portA j, portB j}` before `E`!
  have hflip : ∀ (ω : SwCfg d L N hd),
      ω j = true →
      (portA j ∈ blockedSet hL hd hN P₀ ω ∨ portB j ∈ blockedSet hL hd hN P₀ ω) →
      let ω' := Function.update ω j false
      nextPinV hL hd hN Pj ω' (Sum.inl (s, x)) ∈ testPins s Tj ∨
      nextPinV hL hd hN Pj ω' (Sum.inl (s, y)) ∈ testPins s Tj := by
    intro ω hjt hblk ω'
    have hA : portA j = Sum.inl (s, x) := rfl
    have hB : portB j = Sum.inl (s, y) := rfl
    -- Compare `netPerm ω` and `netPerm ω'`:
    have hnet_eq : ∀ v : VNet d L N, v ≠ portA j → v ≠ portB j →
        netPerm hL hd hN ω' v = netPerm hL hd hN ω v := by
      intro v hvA hvB
      simp only [netPerm, Equiv.Perm.mul_apply]
      congr 1
      rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]
      have hne : swOfVertex hL hd v ≠ j := by
        intro heq
        rcases vertex_is_port hL hd v with h1 | h1
        · rw [heq] at h1; exact hvA h1
        · rw [heq] at h1; exact hvB h1
      simp [swAtom, ω', Function.update_of_ne hne]
    have hnet_A : netPerm hL hd hN ω' (portB j) = netPerm hL hd hN ω (portA j) := by
      simp only [netPerm, Equiv.Perm.mul_apply]
      congr 1
      have h1 : swOfVertex hL hd (portA j) = j := by
        change Sum.inl (edgeSwOf hL hd s x) = Sum.inl e
        congr 1; exact edgeSwOf_portA hL hd e
      have h2 : swOfVertex hL hd (portB j) = j := by
        change Sum.inl (edgeSwOf hL hd s y) = Sum.inl e
        congr 1; exact edgeSwOf_portB hL hd e
      rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm, h1, h2]
      rw [swAtom_apply_portA, swAtom_apply_portB]
      simp [ω', hjt]
    have hnet_B : netPerm hL hd hN ω' (portA j) = netPerm hL hd hN ω (portB j) := by
      simp only [netPerm, Equiv.Perm.mul_apply]
      congr 1
      have h1 : swOfVertex hL hd (portA j) = j := by
        change Sum.inl (edgeSwOf hL hd s x) = Sum.inl e
        congr 1; exact edgeSwOf_portA hL hd e
      have h2 : swOfVertex hL hd (portB j) = j := by
        change Sum.inl (edgeSwOf hL hd s y) = Sum.inl e
        congr 1; exact edgeSwOf_portB hL hd e
      rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm, h1, h2]
      rw [swAtom_apply_portA, swAtom_apply_portB]
      simp [ω', hjt]
    have hT_eq : testPins s Tj = {portA j, portB j} := by
      ext v; simp [testPins, Tj, hA, hB]
    -- Helper: given `u, u' ∈ {portA j, portB j}` with `netPerm ω' u' = netPerm ω u` and `u ∈ blockedSet P₀ ω`,
    -- prove `nextPinV Pj ω' u' ∈ testPins s Tj`:
    have htrace : ∀ u u' : VNet d L N,
        u' ∈ testPins s Tj →
        netPerm hL hd hN ω' u' = netPerm hL hd hN ω u →
        u ∈ blockedSet hL hd hN P₀ ω →
        nextPinV hL hd hN Pj ω' u' ∈ testPins s Tj := by
      intro u u' hu' hstep1 hublk
      simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hublk
      have hu'P : u' ∈ Pj := Finset.mem_union_right _ hu'
      obtain ⟨hhpos, _, hhmem, hhmin⟩ := hitStep_spec hL hd hN Pj ω' hu'P
      set k := hitStep hL hd hN Pj ω' u'
      -- By induction, for all `1 ≤ m ≤ k`, `(netPerm ω')^[m] u' = (netPerm ω)^[m] u`:
      have hagree : ∀ m, 1 ≤ m → m ≤ k →
          ((netPerm hL hd hN ω' : VNet d L N → VNet d L N)^[m]) u' =
            ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) u := by
        intro m hm1 hmk
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simpa using hstep1
          | succ m =>
            rw [Function.iterate_succ_apply' _ (m + 1), Function.iterate_succ_apply' _ (m + 1),
              ih (by omega) (by omega)]
            have hnotP : ((netPerm hL hd hN ω' : VNet d L N → VNet d L N)^[m + 1]) u' ∉ Pj := by
              intro hmem
              have hle := hhmin (m + 1) (by omega) hmem
              omega
            rw [ih (by omega) (by omega)] at hnotP
            have hnotT : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m + 1]) u ∉
                testPins s Tj := fun h => hnotP (Finset.mem_union_right _ h)
            rw [hT_eq] at hnotT
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
            exact hnet_eq _ hnotT.1 hnotT.2
      have hres := hagree k hhpos le_rfl
      have hnotE : nextPinV hL hd hN Pj ω' u' ∉ softPins d L N := by
        change ((netPerm hL hd hN ω' : VNet d L N → VNet d L N)^[k]) u' ∉ softPins d L N
        rw [hres]
        exact fun hE => hublk k (Finset.mem_union_left _ hE)
      rcases Finset.mem_union.mp hhmem with hE | hT
      · exact False.elim (hnotE hE)
      · exact hT
    rcases hblk with hAblk | hBblk
    · right
      exact htrace (portA j) (portB j)
        (by rw [hT_eq]; simp) hnet_A hAblk
    · left
      exact htrace (portB j) (portA j)
        (by rw [hT_eq]; simp) hnet_B hBblk
  -- Now relate the `ω j = true` sum to the `ω' j = false` sum via bit-flip!
  have hRHS_eq : 2 * returnRate hL hd hN β q s Tj =
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN Pj ω (Sum.inl (s, x)) ∈ testPins s Tj) +
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN Pj ω (Sum.inl (s, y)) ∈ testPins s Tj) := by
    unfold returnRate
    rw [hcardTj, Finset.sum_pair hxy]
    push_cast
    ring
  rw [hRHS_eq]
  -- Partition `SwCfg` by flipping bit `j`:
  let flipJ : SwCfg d L N hd ≃ SwCfg d L N hd :=
    { toFun := fun ω => Function.update ω j (!ω j)
      invFun := fun ω => Function.update ω j (!ω j)
      left_inv := fun ω => by ext i; by_cases hi : i = j <;> simp [hi]
      right_inv := fun ω => by ext i; by_cases hi : i = j <;> simp [hi] }
  have hmass_flip : ∀ ω : SwCfg d L N hd, ω j = true →
      cfgMass β q ω = (pEdge β N / (1 - pEdge β N)) * cfgMass β q (flipJ ω) := by
    intro ω hjt
    unfold cfgMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hprod : (∏ i ∈ Finset.univ.erase j, if ω i then swProb β q i else 1 - swProb β q i) =
        ∏ i ∈ Finset.univ.erase j, if flipJ ω i then swProb β q i else 1 - swProb β q i := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [flipJ, (Finset.mem_erase.mp hi).1]
    rw [hprod]
    have hfj : flipJ ω j = false := by simp [flipJ, hjt]
    simp only [hjt, hfj, ite_true, Bool.false_eq_true, ite_false, swProb, j]
    field_simp
  -- Reindex RHS sum via `flipJ` (so `ω` with `ω j = true` maps to `flipJ ω` with bit `j` false):
  have hLHS_le : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      ω j = true ∧ (portA j ∈ blockedSet hL hd hN P₀ ω ∨ portB j ∈ blockedSet hL hd hN P₀ ω)) ≤
      (pEdge β N / (1 - pEdge β N)) *
        cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
          nextPinV hL hd hN Pj ω' (Sum.inl (s, x)) ∈ testPins s Tj ∨
          nextPinV hL hd hN Pj ω' (Sum.inl (s, y)) ∈ testPins s Tj) := by
    unfold cfgProb
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp flipJ]
    apply Finset.sum_le_sum
    intro ω _
    dsimp only
    split_ifs with h1 h2
    · exact (hmass_flip ω h1.1).le
    · exfalso
      have hfl := hflip ω h1.1 h1.2
      have hupd : Function.update ω j false = flipJ ω := by
        ext i; by_cases hi : i = j <;> simp [flipJ, hi, h1.1]
      rw [hupd] at hfl
      exact h2 hfl
    · exact mul_nonneg (div_nonneg hp0.le hp1.le) (cfgMass_nonneg hβ hN hq0 hq1 _)
    · exact mul_nonneg (div_nonneg hp0.le hp1.le) le_rfl
  -- Union bound for the `∨`:
  have hunion : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
      nextPinV hL hd hN Pj ω' (Sum.inl (s, x)) ∈ testPins s Tj ∨
      nextPinV hL hd hN Pj ω' (Sum.inl (s, y)) ∈ testPins s Tj) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω' => nextPinV hL hd hN Pj ω' (Sum.inl (s, x)) ∈ testPins s Tj) +
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω' => nextPinV hL hd hN Pj ω' (Sum.inl (s, y)) ∈ testPins s Tj) := by
    unfold cfgProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω' _
    have hm := cfgMass_nonneg (L := L) (N := N) (hd := hd) hβ hN hq0 hq1 ω'
    by_cases hx : nextPinV hL hd hN Pj ω' (Sum.inl (s, x)) ∈ testPins s Tj <;>
      by_cases hy : nextPinV hL hd hN Pj ω' (Sum.inl (s, y)) ∈ testPins s Tj <;>
      simp [hx, hy]
    linarith
  exact hLHS_le.trans (mul_le_mul_of_nonneg_left hunion (div_nonneg hp0.le hp1.le))

end
end TothPRG
