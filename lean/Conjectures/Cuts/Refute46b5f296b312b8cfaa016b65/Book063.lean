import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book023
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book027
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
open Coloring

inductive RAM (w : ℕ) : {A D : Type} → (A → D) → ℕ → Prop
  | id {A} : RAM w ((fun x => x) : A → A) 1
  | fst {A D} : RAM w (Prod.fst : A × D → A) 1
  | snd {A D} : RAM w (Prod.snd : A × D → D) 1
  | comp {A D E} {f : A → D} {g : D → E} {m n} :
      RAM w f m → RAM w g n → RAM w (g ∘ f) (m + n)
  | pair {A D E} {f : A → D} {g : A → E} {m n} :
      RAM w f m → RAM w g n → RAM w (fun x => (f x, g x)) (m + n + 1)
  | select {A} : RAM w (fun x : Bool × A × A => if x.1 then x.2.1 else x.2.2) 1
  | tab {A D} {h m : ℕ} (hh : h ≤ w) (f : B h → A → D) (hf : ∀ i, RAM w (f i) m) :
      RAM w (fun x i => f i x) (2 ^ h * (m + 1))
  | atPosition {A} {h : ℕ} (hh : h ≤ w) (i : B h) : RAM w (fun x : B h → A => x i) 1
  | read {A} {h : ℕ} (hh : h ≤ w) : RAM w (fun x : (B h → A) × B h => x.1 x.2) 1
  | bit {A} (b : Bool) : RAM w (fun _ : A => b) 1
  | lit {A} {h : ℕ} (hh : h ≤ w) (i : B h) : RAM w (fun _ : A => i) 1
  | gate (f : Bool × Bool → Bool) : RAM w f 1
  | lt {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => decide (x.1 < x.2)) 1
  | eq {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => decide (x.1 = x.2)) 1
  | add {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => x.1 + x.2) 1
  | resize {h k : ℕ} (hh : h ≤ w) (hk : k ≤ w) : RAM w (fun x : B h => Fin.ofNat (2 ^ k) x.val) 1
  | odd {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h => decide (x.val % 2 = 1)) 1
  | halve {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h =>
      (⟨x.val / 2, (Nat.div_le_self ..).trans_lt x.isLt⟩ : B h)) 1
  | mono {A D} {f : A → D} {m n} : RAM w f m → m ≤ n → RAM w f n

namespace RAM
variable {w h k m n : ℕ} {A D E : Type}

theorem widen {f : A → D} (h : RAM w f n) {v : ℕ} (hw : w ≤ v) : RAM v f n := by
  induction h with
  | id => exact .id
  | fst => exact .fst
  | snd => exact .snd
  | comp _ _ h j => exact h.comp j
  | pair _ _ h j => exact h.pair j
  | select => exact .select
  | tab hh f _ ih => exact .tab (hh.trans hw) f ih
  | atPosition h i => exact .atPosition (h.trans hw) i
  | read h => exact .read (h.trans hw)
  | bit b => exact .bit b
  | lit h i => exact .lit (h.trans hw) i
  | gate g => exact .gate g
  | lt h => exact .lt (h.trans hw)
  | eq h => exact .eq (h.trans hw)
  | add h => exact .add (h.trans hw)
  | resize h k => exact .resize (h.trans hw) (k.trans hw)
  | odd h => exact .odd (h.trans hw)
  | halve h => exact .halve (h.trans hw)
  | mono _ hn ih => exact ih.mono hn

theorem keep {f : A → D} (h : RAM w f n) : RAM w (fun x => (x, f x)) (1 + n + 1) := RAM.id.pair h

theorem gather (hh : h ≤ w) (hk : k ≤ w) :
    RAM w (fun x : (B h → A) × (B k → B h) => x.1 ∘ x.2) (2 ^ k * 6) :=
  .tab hk _ (fun i => (RAM.fst.pair (RAM.snd.comp (.atPosition hk i))).comp (.read hh))

end RAM

def Computable (h : ℕ) (f : (B h → B h) → (B h → B h)) (c : ℕ) :=
  RAM (3 * h + 10) f (2 ^ h * (100 + h) ^ c)

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm

theorem budget_mono (h w : ℕ) {c d : ℕ} (hc : c ≤ d) :
    2 ^ h * (100 + w) ^ c ≤ 2 ^ h * (100 + w) ^ d :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hc)

theorem budget_step (h w c : ℕ) :
    100 * (2 ^ h * (100 + w) ^ c) ≤ 2 ^ h * (100 + w) ^ (c + 1) := by
  rw [pow_succ, ← mul_assoc (2 ^ h), mul_comm 100]
  exact Nat.mul_le_mul_left _ (by omega)

theorem budget_base (h w c : ℕ) : 2 ^ h ≤ 2 ^ h * (100 + w) ^ c := by
  simpa using budget_mono h w (Nat.zero_le c)

theorem budget_width (h c : ℕ) :
    2 ^ h * (100 + (3 * h + 10)) ^ c ≤ 2 ^ h * (100 + h) ^ (2 * c) := by
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by ring_nf; omega) _)

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
open Coloring

namespace Code
variable {w h : ℕ} {A D : Type}

theorem tabulate_eq (hh : h ≤ w) (f : B h → Code w A D) : tabulate hh f = tab hh f := by
  unfold tabulate
  apply congrArg (tab hh)
  funext i
  exact Vector.getElem_ofFn i.isLt

theorem advice_scratch (c : Code w A D) : c.advice + c.scratch ≤ c.time := by
  change charge 8 1 c + charge 8 1 c ≤ charge 16 4 c
  rw [← two_mul]
  induction c <;> try {simp only [charge]; omega}
  case tab hh f ih =>
    simp only [charge, mul_add, Finset.mul_sum]
    apply Nat.add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    have := ih i
    omega

end Code

variable {A D : Type} {w m : ℕ} {f : A → D}

private theorem code_size (hf : RAM w f m) :
    ∃ c : Code w A D, c.eval = f ∧
      ∀ a ≤ 16, ∀ b ≤ 4, Code.charge a b c + 16 ≤ 32 * m := by
  have leaf : ∀ a ≤ 16, ∀ _b : ℕ, _b ≤ 4 → a + 16 ≤ 32 * 1 := by omega
  induction hf with
  | id => exact ⟨.id, rfl, leaf⟩
  | fst => exact ⟨.fst, rfl, leaf⟩
  | snd => exact ⟨.snd, rfl, leaf⟩
  | comp _ _ ih ih' =>
    obtain ⟨x, rfl, hx⟩ := ih
    obtain ⟨y, rfl, hy⟩ := ih'
    refine ⟨.comp x y, rfl, fun a ha b hb => ?_⟩
    change a + Code.charge a b x + Code.charge a b y + 16 ≤ _
    have := hx a ha b hb
    have := hy a ha b hb
    omega
  | pair _ _ ih ih' =>
    obtain ⟨x, rfl, hx⟩ := ih
    obtain ⟨y, rfl, hy⟩ := ih'
    refine ⟨.pair x y, rfl, fun a ha b hb => ?_⟩
    change a + Code.charge a b x + Code.charge a b y + 16 ≤ _
    have := hx a ha b hb
    have := hy a ha b hb
    omega
  | select => exact ⟨.select, rfl, leaf⟩
  | @tab A D h m hh f _ ih =>
    choose c hc he using ih
    refine ⟨Code.tabulate hh c, ?_⟩
    rw [Code.tabulate_eq]
    constructor
    · funext x i
      change (Vector.ofFn (fun j => (c j).eval x))[i.val] = _
      rw [Vector.getElem_ofFn, hc]
    · intro a ha b hb
      have e (i) : b + Code.charge a b (c i) ≤ 32 * m := by
        have := he i a ha b hb
        omega
      change a + (∑ i, (b + Code.charge a b (c i))) + 16 ≤ _
      have es : (∑ i, (b + Code.charge a b (c i))) ≤ 2 ^ h * (32 * m) := calc
        _ ≤ ∑ _i : B h, 32 * m := Finset.sum_le_sum (fun i _ => e i)
        _ = _ := by simp
      nlinarith only [es, ha, Nat.two_pow_pos h]
  | atPosition hh i => exact ⟨.atPosition hh i, rfl, leaf⟩
  | read hh => exact ⟨.read hh, rfl, leaf⟩
  | bit b => exact ⟨.bit b, rfl, leaf⟩
  | lit hh i => exact ⟨.lit hh i, rfl, leaf⟩
  | gate g =>
    refine ⟨.gate (g (false, false)) (g (false, true)) (g (true, false)) (g (true, true)), ?_, leaf⟩
    funext x
    rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  | lt hh => exact ⟨.lt hh, rfl, leaf⟩
  | eq hh => exact ⟨.eq hh, rfl, leaf⟩
  | add hh => exact ⟨.add hh, rfl, leaf⟩
  | resize hh hk => exact ⟨.resize hh hk, rfl, leaf⟩
  | odd hh => exact ⟨.odd hh, rfl, leaf⟩
  | halve hh => exact ⟨.halve hh, rfl, leaf⟩
  | mono _ hn ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc, fun a ha b hb => (he a ha b hb).trans (Nat.mul_le_mul_left _ hn)⟩

theorem RAM.code (hf : RAM w f m) :
    ∃ c : Code w A D, c.eval = f ∧ c.time ≤ 32 * m ∧ c.advice ≤ 32 * m := by
  obtain ⟨c, hc, he⟩ := code_size hf
  exact ⟨c, hc, (Nat.le_add_right _ _).trans (he 16 le_rfl 4 le_rfl),
    (Nat.le_add_right _ _).trans (he 8 (by decide) 1 (by decide))⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
open Coloring

variable {h w : ℕ}

private abbrev Masks (h : ℕ) := (B h → Bool) × (B h → Bool)

private def countBits (δ : B h → Bool) (b : Bool) (s : Finset (B h)) (x : Masks h) : B (h + 1) :=
  Fin.ofNat _ (s.filter (fun i => δ i = true ∧ x.1 i = true ∧ x.2 i = b)).card

private theorem countBits_val (δ : B h → Bool) (b : Bool) (s : Finset (B h)) (x : Masks h) :
    (countBits δ b s x).val = (s.filter (fun i => δ i = true ∧ x.1 i = true ∧ x.2 i = b)).card := by
  apply Nat.mod_eq_of_lt
  refine (Finset.card_le_univ _).trans_lt ?_
  simp only [Fintype.card_fin, pow_succ]
  have := Nat.two_pow_pos h
  omega

private theorem counters (hh : h + 1 ≤ w) (δ : B h → Bool) (b : Bool) (s : Finset (B h)) :
    RAM w (countBits δ b s) (1 + 16 * s.card) := by
  have hr : h ≤ w := by omega
  induction s using Finset.induction_on with
  | empty =>
    have e : countBits δ b ∅ = fun _ => (0 : B (h + 1)) := by
      funext x
      simp [countBits]
    rw [e, Finset.card_empty]
    exact .lit hh _
  | @insert i s hi ih =>
    have g : RAM w (fun x : Masks h => decide (δ i = true ∧ x.1 i = true ∧ x.2 i = b)) 6 :=
      ((RAM.fst.comp (.atPosition hr i)).pair (RAM.snd.comp (.atPosition hr i))).comp
        (.gate (fun y => decide (δ i = true ∧ y.1 = true ∧ y.2 = b)))
    have inc := (g.pair ((RAM.lit hh 1).pair (RAM.lit hh 0))).comp RAM.select
    have H := (ih.pair inc).comp (.add hh)
    have e : countBits δ b (insert i s) = fun x => countBits δ b s x +
        if decide (δ i = true ∧ x.1 i = true ∧ x.2 i = b) then 1 else 0 := by
      funext x
      by_cases hv : δ i = true ∧ x.1 i = true ∧ x.2 i = b
      · simp only [countBits, Finset.filter_insert, decide_eq_true_eq, ite_eq_left hv]
        rw [Finset.card_insert_of_notMem (fun he => hi (Finset.mem_filter.mp he).1)]
        apply Fin.ext
        exact Nat.add_mod _ _ _
      · simp only [countBits, Finset.filter_insert, decide_eq_true_eq, ite_eq_right hv, add_zero]
    rw [e, Finset.card_insert_of_notMem hi]
    exact H.mono (by omega)

theorem minority (hh : h + 1 ≤ w) (δ : B h → Bool) :
    RAM w (fun x : (B h → Bool) × (B h → Bool) => Coloring.minority δ x.1 x.2)
      (2 ^ h * (100 + w) ^ 10) := by
  have C := ((counters hh δ false Finset.univ).pair (counters hh δ true Finset.univ)).comp (.lt hh)
  have neg : RAM w (fun b : Bool => !b) 4 := (RAM.id.pair RAM.id).comp (.gate (fun x => !x.1))
  have he : (fun x : Masks h => Coloring.minority δ x.1 x.2) =
      fun x => !(decide (countBits δ false Finset.univ x < countBits δ true Finset.univ x)) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp [Coloring.minority, Fin.lt_def, countBits_val]
  rw [he]
  apply (C.comp neg).mono
  simp only [Finset.card_univ, Fintype.card_fin]
  have M := budget_step h w 0
  have N := budget_mono h w (by decide : 1 ≤ 10)
  simp only [pow_zero, mul_one, Nat.zero_add] at M
  have := Nat.two_pow_pos h
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm

open Coloring

abbrev Endo (h : ℕ) := (B h → B h) → (B h → B h)

structure Computability (P : ∀ h, Endo h → ℕ → Prop) : Prop where
  ident : ∃ c, ∀ h, P h id c
  const : ∃ c, ∀ h (x : B h → B h), P h (fun _ => x) c
  comp : ∀ c d, ∃ a, ∀ h (f g : Endo h), P h f c → P h g d → P h (g ∘ f) a
  point : ∀ c d, ∃ a, ∀ h (f g : Endo h), P h f c → P h g d →
    P h (fun x => f x ∘ g x) a
  mask : ∃ c, ∀ h (m : B h → Bool), P h (fun x i => if m i then x i else i) c
  charts : ∃ c d, ∀ h, ∃ inv : Endo h, P h inv c ∧
    (∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) ∧ ∀ p : Coloring.Chart h,
      P h (fun x => (p.run inv x).1) d ∧
      P h (fun x => (p.run inv x).2.1) d ∧
      P h (fun x => (p.run inv x).2.2) d

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Root
open Coloring

private theorem Local.table {G : Type} [Group G] {q : ℕ} {f : Root G → B q} (hf : Local f) :
    ∃ (t : ℕ) (g : B t → G) (b : (B t → B t → Bool) → B q),
      ∀ r, b (fun i j => r.see (g i) (g j)) = f r := by
  classical
  obtain ⟨E, hE⟩ := hf
  let e := encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x :=
    e.injective.extend_apply _ _ _
  let obs (r : Root G) i j := r.see (g i) (g j)
  have same (r s : Root G) (he : obs r = obs s) : f r = f s := by
    apply hE
    intro i hi j hj
    simpa only [obs, hg] using congrFun (congrFun he (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
  let b z := if h : ∃ r, obs r = z then f h.choose else 0
  refine ⟨_, g, b, fun r => ?_⟩
  have ex : ∃ s, obs s = obs r := ⟨r, rfl⟩
  change b (obs r) = _
  simp only [b, dite_eq_left ex]
  exact same _ _ ex.choose_spec

theorem Local.compile {F : Type} [Field F] {m q : ℕ} {T : Routes F m}
    {V : Type*} {f : Root (controllers F T.embed) → V} (hf : Local f) (e : V ↪ B q) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (Perm h) (.vec (h + 1) (.addr q)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ i, v π i = e (f (@Root.mk _ _ (B (h + 1)) (T.action h π) i)) := by
  obtain ⟨t, g, b, hb⟩ := (hf.map e).table
  obtain ⟨c, hc⟩ := T.controllers_net t g
  obtain ⟨k, hk⟩ := Cheap.equalityTable F t q
  refine ⟨max c 30 + 1, max (2 ^ t) k, fun h hh => ?_⟩
  obtain ⟨v, hv, he⟩ := hc h (by omega)
  have net := hv.comp (hk (h + 1) (h + 1) le_rfl (by omega) b)
  refine ⟨_, net, fun π i => ?_⟩
  let r := @Root.mk _ _ (B (h + 1)) (T.action h π) i
  refine Eq.trans ?_ (hb r)
  apply congrArg b
  funext j l
  rw [Bool.eq_iff_iff]
  simp only [see, decide_eq_true_eq, he]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing.Root
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open Coloring

private abbrev pattern (t : ℕ) := B t → B t → Bool

private abbrev frame (t q : ℕ) :=
  Format.pair (.addr (Fintype.card (pattern t))) (.vec t (.addr q))

private def observe {G : Type} [Group G] {t q : ℕ} (g : B t → G) (r : Decor G q) :
    (frame t q).obj :=
  (encode (pattern t) (fun i j => r.toRoot.see (g i) (g j)), fun i => r.mark (r.toRoot.label (g i)))

private theorem Local.table {G : Type} [Group G] {q l : ℕ} {V : Type*} {f : Decor G q → V}
    (hf : Local f) (enc : V ↪ B l) :
    ∃ (t : ℕ) (g : B t → G) (b : (frame t q).obj → B l),
      ∀ r, b (observe g r) = enc (f r) := by
  classical
  obtain ⟨E, hE⟩ := hf
  let e := encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x :=
    e.injective.extend_apply _ _ _
  have same (r s : Decor G q) (he : observe g r = observe g s) : f r = f s := by
    apply hE
    · intro i hi j hj
      have hp := (encode _).injective (congrArg Prod.fst he)
      simpa only [hg] using congrFun (congrFun hp (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
    · intro i hi
      simpa only [observe, hg] using congrFun (congrArg Prod.snd he) (e ⟨i, hi⟩)
  let b z := if h : ∃ r, observe g r = z then enc (f h.choose) else 0
  refine ⟨_, g, b, fun r => ?_⟩
  have ex : ∃ s, observe g s = observe g r := ⟨r, rfl⟩
  simp only [b, dite_eq_left ex]
  exact congrArg enc (same _ _ ex.choose_spec)

theorem Local.compile {F : Type} [Field F] {m l q : ℕ} {T : Routes F m}
    {V : Type*} {f : Decor (controllers F T.embed) q → V} (hf : Local f) (e : V ↪ B l) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (.pair (Perm h) (.vec (h + 1) (.addr q))) (.vec (h + 1) (.addr l)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ z i,
        v (π, z) i = e (f ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩) := by
  obtain ⟨t, g, b, hb⟩ := hf.table e
  obtain ⟨c, hc⟩ := T.controllers_net t g
  obtain ⟨k, hk⟩ := Cheap.equalityTable F t (Fintype.card (pattern t))
  let Y := frame t q
  let cost := 2 * Y.width + (Format.addr l).width + Install.localCost Y.width * (Format.addr l).width
  refine ⟨c + 50, 2 ^ t + k + q + cost, fun h hh => ?_⟩
  have ht := Nat.two_pow_pos t
  let X := Format.pair (Perm h) (.vec (h + 1) (.addr q))
  have hw : X.width ≤ 2 ^ (h + 1) * (100 + (h + 1)) ^ 2 := by
    simp only [X, Format.width_pair, Format.width_vec, Format.width_addr]
    have hu := Nat.mul_le_mul_left (2 ^ (h + 1)) (show q ≤ h by omega)
    ring_nf at hu ⊢
    omega
  have input := Cheap.id F hw
  obtain ⟨v, hv, he⟩ := hc h (by omega)
  have addr := input.fst.comp hv
  have eqs := addr.comp (hk (h + 1) (h + 1) le_rfl (by omega) (encode (pattern t)))
  have marks := (input.snd.pair addr).comp (Cheap.neighbors F (.addr q) (h + 1) (h + 1) t
    le_rfl (by rw [Format.width_addr]; omega) (by omega))
  have tab : Cheap F 0 (h + 1) Y (.addr l) b 1 :=
    Cheap.fixed F b (show cost ≤ h + 1 by omega)
  have net := (eqs.pair marks).zip.comp (Cheap.map _ (fun _ => tab))
  refine ⟨_, net.mono (by omega), fun π z i => ?_⟩
  let r : Decor (controllers F T.embed) q := ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩
  refine Eq.trans ?_ (hb r)
  apply congrArg b
  apply Prod.ext
  · apply congrArg (encode (pattern t))
    funext j l
    rw [Bool.eq_iff_iff]
    simp only [Root.see, decide_eq_true_eq, Function.comp_apply, he]
    rfl
  · funext j
    exact congrArg z (he π j i)

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open Coloring

abbrev Plan (l p k : ℕ) := B l × (B p → Bool × Bool × B k × B p)

def resolve {l p k h : ℕ} (x : Plan l p k) (a : B k → B (h + 1)) :
    B l × (B p → (Transport.Command h p).obj) :=
  (x.1, fun j => let t := x.2 j; (t.1, t.2.1, a t.2.2.1, t.2.2.2))

private abbrev Row (h p l : ℕ) := Format.pair (.addr l) (.vec p (Transport.Command h p))
private abbrev Source (h k s : ℕ) := Format.pair (.vec (h + 1) (.addr s)) (.vec k (Perm (h + 1)))

variable {l p k h s : ℕ}

private theorem resolve_bit (z : (Row h p l).pins) :
    ∃ d : slots (word (h + 1)), ∀ (x : Plan l p k) (a b : B k → B (h + 1)),
      (∀ i, (Format.addr (h + 1)).code (a i) d = (Format.addr (h + 1)).code (b i) d) →
      (Row h p l).code (resolve x a) z = (Row h p l).code (resolve x b) z := by
  rcases z with z | ⟨j, z | z | z | z⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨z, fun x a b he => he ((x.2 j).2.2.1)⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩

private def select (g : B s → Plan l p k) (x : (Source h k s).obj) :
    (Transport.Controls h p (.addr l)).obj :=
  fun i => resolve (g (x.1 i)) (fun j => x.2 j i)

private theorem select_depends (g : B s → Plan l p k) :
    Install.Depends ((Transport.Controls h p (.addr l)).code ∘ select g ∘
      (Source h k s).code.symm) (s + 2 ^ k) := by
  classical
  rintro ⟨i, z⟩
  obtain ⟨d, hd⟩ := resolve_bit (k := k) z
  let key (u : slots (word s)) : (Source h k s).pins := .inl (i, u)
  let val (u : B k) : (Source h k s).pins := .inr (u, i, d)
  refine ⟨Finset.univ.image key ∪ Finset.univ.image val, ?_, fun x y he => ?_⟩
  · apply (Finset.card_union_le _ _).trans
    have hl := Finset.card_image_le (s := Finset.univ) (f := key)
    have hr := Finset.card_image_le (s := Finset.univ) (f := val)
    simpa only [Finset.card_univ, card_slots, wd_word, Fintype.card_fin] using Nat.add_le_add hl hr
  · let a := (Source h k s).code.symm x
    let b := (Source h k s).code.symm y
    have hl : a.1 i = b.1 i := by
      apply congrArg (Control.decode s)
      funext u
      exact he (key u) (by simp)
    have hr (j : B k) : (Format.addr (h + 1)).code (a.2 j i) d =
        (Format.addr (h + 1)).code (b.2 j i) d := by
      change (Source h k s).code a (val j) = (Source h k s).code b (val j)
      simp only [a, b, Equiv.apply_symm_apply]
      exact he (val j) (by simp)
    change (Row h p l).code (resolve (g (a.1 i)) (fun j => a.2 j i)) z =
      (Row h p l).code (resolve (g (b.1 i)) (fun j => b.2 j i)) z
    rw [hl]
    exact hd _ _ _ hr

private theorem cheap_select (F : Type) [Field F] (g : B s → Plan l p k) :
    ∃ k₀ : ℕ, ∀ h ≥ k₀, Cheap F (h + 1) (h + 1) (Source h k s)
      (Transport.Controls h p (.addr l)) (select g) 5 := by
  let C := Install.localCost (s + 2 ^ k)
  refine ⟨max s (max l (max p (max (2 ^ k) (max (2 ^ p) C)))), fun h hb => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨hs, hl, hp, hk, hr, hc⟩ := hb
  refine ⟨_, (select_depends (h := h) g).bnet F, ?_⟩
  change (Source h k s).width + (Transport.Controls h p (.addr l)).width +
    ((Source h k s).width + C * (Transport.Controls h p (.addr l)).width) ≤ _
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (h + 1)]
  calc
    _ = 2 ^ (h + 1) * (2 * (s + 2 ^ k * (h + 1)) + (C + 1) * (l + 2 ^ p * (2 + (h + 1) + p))) := by ring
    _ ≤ 2 ^ (h + 1) * (2 * (h + h * (h + 1)) + (h + 1) * (h + h * (2 + (h + 1) + h))) := by gcongr
    _ ≤ _ := by gcongr; ring_nf; omega

theorem Local.dispatch {F : Type} [Field F] {m q : ℕ} {T : Routes F m}
    {f : Decor (controllers F T.embed) q → Plan l p k} (hf : Local f)
    (w : B k → controllers F T.embed) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (.pair (Perm h) (.vec (h + 1) (.addr q))) (Transport.Controls h p (.addr l)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ z i,
        v (π, z) i = resolve (f ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩)
          (fun j => (T.action h π).smul (w j) i) := by
  let e := encode (Plan l p k)
  let g := Function.invFun e
  obtain ⟨c, h₀, hl⟩ := hf.compile e
  obtain ⟨c', hr⟩ := T.controllers_net k w
  obtain ⟨h₁, hs⟩ := cheap_select F g
  refine ⟨c + c' + 10, max h₀ (max h₁ (2 ^ k)), fun h hh => ?_⟩
  obtain ⟨u, hu, eu⟩ := hl h (by omega)
  obtain ⟨v, hv, ev⟩ := hr h (by omega)
  let X := Format.pair (Perm h) (.vec (h + 1) (.addr q))
  have hx : X.width ≤ 2 ^ (h + 1) * (100 + (h + 1)) ^ c := by
    obtain ⟨_, _, hw⟩ := hu
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hw)
  have addresses := (Cheap.id F hx).fst.comp hv
  have net := (hu.pair addresses).comp (hs h (by omega))
  refine ⟨_, net.mono (by omega), fun π z i => ?_⟩
  change resolve (g (u (π, z) i)) (fun j => v π j i) = _
  rw [eu, show ∀ x, g (e x) = x from Function.leftInverse_invFun e.injective]
  exact congrArg _ (funext fun j => ev π j i)

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
open Coloring
open scoped Classical

variable {w t p q l : ℕ} {A D : Type}

private def Tested (w : ℕ) (A : Type) [DecidableEq A] : Prop :=
  ∀ a : A, ∃ c, RAM w (fun x : A => decide (x = a)) c

private theorem tested_bool : Tested w Bool := by
  intro a
  exact ⟨_, (RAM.id.pair RAM.id).comp (.gate (fun x => decide (x.1 = a)))⟩

private theorem tested_word (hq : q ≤ w) : Tested w (B q) := by
  intro a
  exact ⟨_, (RAM.id.pair (.lit hq a)).comp (.eq hq)⟩

private theorem Tested.prod [DecidableEq A] [DecidableEq D] (ha : Tested w A) (hd : Tested w D) :
    Tested w (A × D) := by
  rintro ⟨a, d⟩
  obtain ⟨c, hf⟩ := ha a
  obtain ⟨d', hg⟩ := hd d
  have H := ((RAM.fst.comp hf).pair (RAM.snd.comp hg)).comp (.gate (fun x => x.1 && x.2))
  refine ⟨1 + c + (1 + d') + 1 + 1, ?_⟩
  convert H using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem Tested.arr [DecidableEq A] (ha : Tested w A) (ht : t ≤ w) :
    Tested w (B t → A) := by
  intro a
  have scan (s : Finset (B t)) :
      ∃ c, RAM w (fun x : B t → A => decide (∀ i ∈ s, x i = a i)) c := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      simpa using (RAM.bit (w := w) (A := B t → A) true)
    | insert i s hi ih =>
      obtain ⟨c, hf⟩ := ha (a i)
      obtain ⟨d, hg⟩ := ih
      have H := (((RAM.atPosition ht i).comp hf).pair hg).comp (.gate (fun x => x.1 && x.2))
      refine ⟨1 + c + d + 1 + 1, ?_⟩
      convert H using 1
      funext x
      rw [Bool.eq_iff_iff]
      simp
  obtain ⟨c, hc⟩ := scan Finset.univ
  refine ⟨c, ?_⟩
  convert hc using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [funext_iff]

private theorem fixed_lookup [Fintype A] [Nonempty A] [DecidableEq A] (ha : Tested w A)
    (hd : ∀ d : D, ∃ c, RAM w (fun _ : A => d) c) (f : A → D) : ∃ c, RAM w f c := by
  have scan (s : Finset A) : ∃ c g, RAM w g c ∧ ∀ a ∈ s, g a = f a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨c, hc⟩ := hd (f (Classical.arbitrary A))
      exact ⟨c, _, hc, by simp⟩
    | insert i s hi ih =>
      obtain ⟨c, g, hg, he⟩ := ih
      obtain ⟨_, ht⟩ := ha i
      obtain ⟨_, hv⟩ := hd (f i)
      refine ⟨_, _, (ht.pair (hv.pair hg)).comp RAM.select, fun a h => ?_⟩
      by_cases ha' : a = i
      · simp [ha']
      · simpa [ha'] using he a ((Finset.mem_insert.mp h).resolve_left ha')
  obtain ⟨c, g, hg, he⟩ := scan Finset.univ
  rw [funext fun i => he i (Finset.mem_univ i)] at hg
  exact ⟨c, hg⟩

private theorem literal_plan (hl : l ≤ w) (hp : p ≤ w) (v : Decor.Plan l p p) :
    ∃ c, RAM w (fun _ : A => v) c := by
  have H : RAM w (fun _ : A => v.2) (2 ^ p * 8) :=
    .tab hp _ (fun i => (RAM.bit (v.2 i).1).pair ((RAM.bit (v.2 i).2.1).pair
      ((RAM.lit hp (v.2 i).2.2.1).pair (RAM.lit hp (v.2 i).2.2.2))))
  exact ⟨_, (RAM.lit hl v.1).pair H⟩

abbrev Observation (t q : ℕ) := (B t → B t → Bool) × (B t → B q)

variable {G : Type} [Group G]

def observe (g : B t → G) (r : Decor G q) : Observation t q :=
  (fun i j => r.see (g i) (g j), fun i => r.mark (r.label (g i)))

theorem menu {f : Decor G q → Decor.Plan l p p} (hf : Decor.Local f) :
    ∃ (t : ℕ) (g : B t → G) (b : Observation t q → Decor.Plan l p p) (w c : ℕ),
      RAM w b c ∧ ∀ r, b (observe g r) = f r := by
  obtain ⟨E, hE⟩ := hf
  let e := Coloring.encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x := e.injective.extend_apply _ _ _
  have same (r s : Decor G q) (he : observe g r = observe g s) : f r = f s := by
    apply hE
    · intro i hi j hj
      simpa only [observe, hg] using congrFun (congrFun (congrArg Prod.fst he) (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
    · intro i hi
      simpa only [observe, hg] using congrFun (congrArg Prod.snd he) (e ⟨i, hi⟩)
  let b z := if h : ∃ r, observe g r = z then f h.choose else Classical.arbitrary (Decor.Plan l p p)
  let t := Fintype.card ↥E
  let w := t + q + l + p
  have ht : t ≤ w := by unfold w; omega
  have hq : q ≤ w := by unfold w; omega
  have H : Tested w (Observation t q) :=
    ((tested_bool.arr ht).arr ht).prod ((tested_word hq).arr ht)
  obtain ⟨c, hc⟩ := fixed_lookup H (literal_plan (l := l) (p := p) (by unfold w; omega)
    (by unfold w; omega)) b
  refine ⟨t, g, b, w, c, hc, fun r => ?_⟩
  have ex : ∃ s, observe g s = observe g r := ⟨r, rfl⟩
  simp only [b, dite_eq_left ex]
  exact same _ _ ex.choose_spec

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {k V J : Type} [Field k] [AddCommGroup V] [Module k V]

abbrev Labels (V : Type) (I A : J → Type) (j : J) := (I j → V) × A j

def motion (I A : J → Type) (S : Submodule k V) :
    Subgroup (∀ j, Equiv.Perm (Labels V I A j)) where
  carrier := {g | ∀ j x i, (g j x).1 i - x.1 i ∈ S}
  one_mem' := by simp
  mul_mem' {g h} hg hh j x i := by
    simpa using S.add_mem (hg j (h j x) i) (hh j x i)
  inv_mem' {g} hg j x i := by
    simpa using S.neg_mem (hg j ((g j).symm x) i)

theorem motion_mono (I A : J → Type) {S T : Submodule k V} (h : S ≤ T) :
    motion I A S ≤ motion I A T :=
  fun _ hg j x i => h (hg j x i)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

abbrev Flat (d : ℕ) := { S : Submodule K V // Module.finrank K S = d }
abbrev VPoint := Flat K V 1
abbrev VPlane := Flat K V 2
abbrev VFlag := VPlane K V × Option K

instance [Finite V] (d : ℕ) : Fintype (Flat K V d) := by
  haveI : Finite (Submodule K V) :=
    Finite.of_injective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

variable {K V}

theorem flat_nonempty {d : ℕ} (h : d ≤ Module.finrank K V) : Nonempty (Flat K V d) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨⟨_, (finrank_span_eq_card hf).trans (Fintype.card_fin _)⟩⟩

variable [Finite V]

def planeChart (P : VPlane K V) : (Fin 2 → K) ≃ₗ[K] P.1 :=
  LinearEquiv.ofFinrankEq _ _ (by simp [P.2])

private def ray : Option K → Fin 2 → K
  | none => ![0, 1]
  | some t => ![1, t]

private theorem ray_ne_zero (d : Option K) : ray d ≠ 0 := by
  intro h
  cases d with
  | none => simpa [ray] using congrFun h 1
  | some t => simpa [ray] using congrFun h 0

def dir (P : VPlane K V) (d : Option K) : VPoint K V :=
  ⟨Submodule.span K {((planeChart P (ray d) : P.1) : V)}, finrank_span_singleton (by
    simpa using (planeChart P).map_ne_zero_iff.mpr (ray_ne_zero d))⟩

def flagPoint (i : VFlag K V) : VPoint K V := dir i.1 i.2

theorem dir_le (P : VPlane K V) (d : Option K) : (dir P d).1 ≤ P.1 :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (planeChart P (ray d)).2

theorem mem_dir (P : VPlane K V) (d : Option K) (w : Fin 2 → K) :
    (planeChart P w : V) ∈ (dir P d).1 ↔ projection w d = 0 := by
  change (planeChart P w : V) ∈ Submodule.span K {(planeChart P (ray d) : V)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have eq : c • ray d = w := (planeChart P).injective (by
      rw [map_smul]
      exact Subtype.ext hc)
    rw [← eq]
    cases d <;> simp [projection, ray, mul_comm]
  · intro h
    suffices ∃ c : K, c • ray d = w by
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, by simp⟩
    cases d with
    | none =>
      refine ⟨w 1, ?_⟩
      funext i
      fin_cases i <;> simp [ray, show w 0 = 0 from h]
    | some s =>
      refine ⟨w 0, ?_⟩
      funext i
      have hh : w 1 = s * w 0 := sub_eq_zero.mp h
      fin_cases i <;> simp [ray, hh, mul_comm]

theorem dir_injective (P : VPlane K V) : Function.Injective (dir P) := by
  intro d e he
  have h := (mem_dir P e (ray d)).mp (he ▸ Submodule.mem_span_singleton_self _)
  cases d <;> cases e <;> simp [projection, ray, sub_eq_zero] at *
  assumption

theorem exists_dir (P : VPlane K V) (p : VPoint K V) (h : p.1 ≤ P.1) :
    ∃ d, dir P d = p := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K p.1 by rw [p.2]; decide)
  let w := (planeChart P).symm ⟨v, h v.2⟩
  have hw : (planeChart P w : V) = v := by simp [w]
  have zero_proj : ∃ d : Option K, projection w d = 0 := by
    by_cases h0 : w 0 = 0
    · exact ⟨none, h0⟩
    · exact ⟨some (w 1 / w 0), by simp [projection, h0]⟩
  obtain ⟨d, hd⟩ := zero_proj
  have hdir : (v : V) ∈ (dir P d).1 := hw ▸ (mem_dir P d w).mpr hd
  have hv' : (v : V) ≠ 0 := fun he => hv (Subtype.ext he)
  have unique (q : VPoint K V) (hq : (v : V) ∈ q.1) : Submodule.span K {(v : V)} = q.1 :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)
      ((finrank_span_singleton hv').trans q.2.symm)
  exact ⟨d, Subtype.ext ((unique _ hdir).symm.trans (unique p v.2))⟩

private def planesAt (p : VPoint K V) :
    {i : VFlag K V // flagPoint i = p} ≃
      {S : Submodule K V // Module.finrank K S = 2 ∧ p.1 ≤ S} := by
  let f (i : {i : VFlag K V // flagPoint i = p}) :
      {S : Submodule K V // Module.finrank K S = 2 ∧ p.1 ≤ S} :=
    ⟨i.1.1.1, i.1.1.2, (congrArg Subtype.val i.2).symm.le.trans (dir_le i.1.1 i.1.2)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨P, d⟩, hd⟩ ⟨⟨Q, e⟩, he⟩ h
    have hpq := congrArg Subtype.val h
    have hPQ : P = Q := Subtype.ext hpq
    subst Q
    have hde : d = e := dir_injective P (hd.trans he.symm)
    subst e
    rfl
  · rintro ⟨S, hs, h⟩
    obtain ⟨d, hd⟩ := exists_dir ⟨S, hs⟩ p h
    exact ⟨⟨(⟨S, hs⟩, d), hd⟩, rfl⟩

private theorem same_degree (p q : VPoint K V) :
    Nonempty ({i : VFlag K V // flagPoint i = p} ≃ {i : VFlag K V // flagPoint i = q}) := by
  let f := LinearEquiv.ofFinrankEq p.1 q.1 (p.2.trans q.2.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  let e := Submodule.orderIsoMapComap g
  have he (S : Submodule K V) : Module.finrank K (e S) = Module.finrank K S :=
    g.finrank_map_eq S
  have hm : e p.1 = q.1 := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((he _).trans (p.2.trans q.2.symm))
    rintro _ ⟨x, hx, rfl⟩
    change g x ∈ q.1
    rw [← hg ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).2
  refine ⟨(planesAt p).trans ((e.toEquiv.subtypeEquiv ?_).trans (planesAt q).symm)⟩
  intro S
  change (_ ∧ _) ↔ Module.finrank K (e S) = 2 ∧ q.1 ≤ e S
  rw [he, ← hm, e.le_iff_le]

theorem surjective_flagPoint (h : 2 ≤ Module.finrank K V) :
    Function.Surjective (flagPoint (K := K) (V := V)) := by
  intro p
  obtain ⟨P⟩ := flat_nonempty h
  let i : VFlag K V := (P, none)
  obtain ⟨e⟩ := same_degree (flagPoint i) p
  exact ⟨_, (e ⟨i, rfl⟩).2⟩

variable (K V)

def projectiveDegree := Nat.card (VFlag K V) / Nat.card (VPoint K V)

variable {K V} [Fintype K]

theorem projective_point_degree [DecidableEq (VPoint K V)] (p : VPoint K V) :
    #{i : VFlag K V | flagPoint i = p} = projectiveDegree K V := by
  have eqn (q : VPoint K V) : #{i : VFlag K V | flagPoint i = q} =
      #{i : VFlag K V | flagPoint i = p} := by
    obtain ⟨e⟩ := same_degree q p
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have h := sum_fiberwise univ (flagPoint (K := K) (V := V)) (fun _ => 1 : VFlag K V → ℕ)
  simp only [card_univ, eqn, sum_const, smul_eq_mul, mul_one] at h
  have : Nonempty (VPoint K V) := ⟨p⟩
  rw [projectiveDegree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h,
    Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem projective_plane_degree [DecidableEq (VPlane K V)] (P : VPlane K V) :
    #{i : VFlag K V | i.1 = P} = Fintype.card K + 1 := by
  rw [← Fintype.card_subtype, ← Fintype.card_option]
  apply Fintype.card_congr
  exact { toFun := fun i => i.1.2
          invFun := fun d => ⟨(P, d), rfl⟩
          left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
          right_inv := fun _ => rfl }

theorem projective_incidence [DecidableEq (VPlane K V)] {Y : Type*} [MetricSpace Y]
    (C : Comparison Y) (x : VPoint K V → Y) (y : VPlane K V → Y) (o : Y)
    (hq : 100 ≤ Fintype.card K)
    (h : SecantBound flagPoint Prod.fst x o (projectiveDegree K V - 1)) :
    9 * (∑ i, (dist o (x (flagPoint i)) ^ 2 + dist o (y i.1) ^ 2)) ≤
      10 * ∑ i, dist (x (flagPoint i)) (y i.1) ^ 2 := by
  classical
  refine incidence_bound C flagPoint Prod.fst x y o (Nat.succ_pos _)
    projective_point_degree projective_plane_degree ?_ h
  rw [Nat.mul_comm 100]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (le_trans hq (Nat.le_succ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical

variable {J : Type} (k V : Type) (X C U R : J → Type)
  [Field k] [AddCommGroup V] [Module k V]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

private abbrev Point (V : Type) := Fin 2 → V

private abbrev AddressFromPartitionsAffine (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] := Point W × (V →ₗ[k] W)

abbrev PlaneChart := ∀ i, X i ≃ C i × (AddressFromPartitionsAffine k V (U i) × R i)

namespace PlaneChart

variable {k V X C U R} (s : PlaneChart k V X C U R)

def base (i : J) (x : X i) := (s i x).1

def origin (i : J) (x : X i) : C i × (Fin 2 → U i) := (s.base i x, (s i x).2.1.1)

def shear (p : Fin 2 → V) (i : J) : Equiv.Perm (X i) :=
  (s i).symm.permCongr ((Equiv.refl _).prodCongr
    ((Equiv.prodCongrLeft (fun u : V →ₗ[k] U i => Equiv.subRight (fun j => u (p j)))).prodCongr
      (Equiv.refl _)))

theorem shear_mem (p : Fin 2 → V) : s.shear p ∈ preserving s.base := by
  intro i x
  simp [shear, base]

private theorem origin_shear (p : Point V) (i : J) (x : X i) :
    s.origin i ((s.shear p i).symm x) =
      (s.base i x, fun j => (s i x).2.1.1 j + (s i x).2.1.2 (p j)) := by
  let y := s i x
  change s.origin i ((s i).symm
    (y.1, ((fun j => y.2.1.1 j + y.2.1.2 (p j)), y.2.1.2), y.2.2)) = _
  simp only [origin, base, Equiv.apply_symm_apply, y]

def projected (t : Option k) (i : J) (x : X i) :=
  (s.base i x, projection (s i x).2.1.1 t)

theorem shear_line (p q : Fin 2 → V) (t : Option k) (h : projection p t = projection q t) :
    (s.shear p)⁻¹ * s.shear q ∈ preserving (s.projected t) := by
  intro i x
  have aux (r : Point V) (y : X i) :
      s.projected t i ((s.shear r i).symm y) =
        (s.base i y, projection (s i y).2.1.1 t + (s i y).2.1.2 (projection r t)) := by
    change ((s.origin i _).1, projection (s.origin i _).2 t) = _
    rw [origin_shear]
    cases t with
    | none => rfl
    | some t =>
      simp only [projection, smul_add, map_sub, map_smul]
      congr 1
      abel
  change s.projected t i ((s.shear p i).symm (s.shear q i x)) = _
  rw [aux, h, ← aux, Equiv.symm_apply_apply]

private abbrev Draw (d : ℕ) (W : Type) := Fin d → Point W
private abbrev Sample (d : ℕ) := (Fin d ⊕ Fin d) × Fin 2

variable {d : ℕ}

private def coordinates : Draw d V × Draw d V ≃ (Sample d → V) :=
  (Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => Point V)).symm.trans
    (Equiv.curry _ _ _).symm

variable {W : Type} [AddCommGroup W] [Module k W]

private def names (p : Draw d V) : AddressFromPartitionsAffine k V W →+ Draw d W where
  toFun x i j := x.1 j + x.2 (p i j)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_add_add_comm]

private def joint (p : Draw d V × Draw d V) : AddressFromPartitionsAffine k V W →+ Draw d W × Draw d W :=
  (names p.1).prod (names p.2)

private theorem joint_surj (p : Draw d V × Draw d V)
    (h : LinearIndependent k (coordinates p)) :
    Function.Surjective (joint (k := k) (W := W) p) := by
  intro y
  let b := Module.Basis.span h
  obtain ⟨f, hf⟩ := (b.constr k (coordinates y)).exists_extend
  have he (i : Sample d) : f (coordinates p i) = coordinates y i := by
    have hi := DFunLike.congr_fun hf (b i)
    rw [b.constr_basis] at hi
    simpa [b] using hi
  refine ⟨(0, f), Prod.ext ?_ ?_⟩
  · funext i j
    change 0 + f (p.1 i j) = y.1 i j
    rw [zero_add]
    exact he (.inl i, j)
  · funext i j
    change 0 + f (p.2 i j) = y.2 i j
    rw [zero_add]
    exact he (.inr i, j)

private noncomputable def split {A B : Type} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : A ≃ B × f.ker :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (AddMonoidHom.fiberEquivKerOfSurjective hf))

variable [Fintype V] [∀ i, Fintype (U i)] [∀ i, Fintype (R i)]

variable {G : Type} [Group G] (M : PermSystem X G)

private theorem independent_bridges (p : Draw d V × Draw d V)
    (h : LinearIndependent k (coordinates p)) :
    Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base)) (M.fixed ∘ s.shear ∘ p.1) (M.fixed ∘ s.shear ∘ p.2) := by
  let A i := Draw d (U i)
  let B i := A i × ((joint (k := k) (W := U i) p).ker × R i)
  have (i : J) : Finite (V →ₗ[k] U i) :=
    Finite.of_injective (fun f : V →ₗ[k] U i => (f : V → U i)) DFunLike.coe_injective
  let (i : J) : Fintype (B i) := Fintype.ofFinite _
  let e (i : J) : X i ≃ C i × (A i × B i) := (s i).trans ((Equiv.refl _).prodCongr
    ((((split _ (joint_surj (W := U i) p h)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)).trans (Equiv.prodAssoc _ _ _)))
  apply M.bridges_of_product s.base s.origin _ _ e (fun _ _ => rfl)
  · intro j i x y hb ha
    simp only [Function.comp_apply, origin_shear]
    exact Prod.ext hb (congrFun ha j)
  · intro j i x y hb ha
    simp only [Function.comp_apply, origin_shear]
    exact Prod.ext hb (congrFun (congrArg Prod.fst ha) j)

theorem half_bridges [Fintype k] (hd : 4 * d < Module.finrank k V) :
    Fintype.card ((Fin d → Fin 2 → V) × (Fin d → Fin 2 → V)) ≤
      2 * (Finset.univ.filter fun p : (Fin d → Fin 2 → V) × (Fin d → Fin 2 → V) =>
        Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base)) (M.fixed ∘ s.shear ∘ p.1) (M.fixed ∘ s.shear ∘ p.2)).card := by
  have hdim : Fintype.card (Sample d) < Module.finrank k V := by
    simp only [Sample, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [Fintype.card_congr (coordinates (d := d) (V := V))]
  refine (half_independent k V _ hdim).trans (Nat.mul_le_mul_left 2 ?_)
  apply Finset.card_le_card_of_injOn (coordinates (d := d) (V := V)).symm
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact independent_bridges s M _ (by simpa using hv)
  · exact (coordinates (d := d) (V := V)).symm.injective.injOn

theorem half_bridges_one [Fintype k] (hd : 4 < Module.finrank k V) :
    Fintype.card ((Fin 2 → V) × (Fin 2 → V)) ≤
      2 * (Finset.univ.filter fun p : (Fin 2 → V) × (Fin 2 → V) =>
        Bridges (M.pull (preserving s.origin)) (M.pull (preserving s.base))
          (fun _ : Fin 1 => M.fixed (s.shear p.1)) (fun _ => M.fixed (s.shear p.2))).card := by
  let u := Equiv.funUnique (Fin 1) (Fin 2 → V)
  rw [← Fintype.card_congr (u.prodCongr u)]
  refine (s.half_bridges M (d := 1) hd).trans (Nat.mul_le_mul_left 2 ?_)
  apply Finset.card_le_card_of_injOn (u.prodCongr u)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have he (x : Fin 1 → Fin 2 → V) : M.fixed ∘ s.shear ∘ x = fun _ => M.fixed (s.shear (u x)) := by
      funext i
      rw [Subsingleton.elim i default]
      rfl
    rw [he, he] at hp
    exact hp
  · exact (u.prodCongr u).injective.injOn

end PlaneChart
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

private theorem point_le_point {p q : VPoint K V} (h : p.1 ≤ q.1) : p = q :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (p.2.trans q.2.symm))

private theorem sup_rank (p q : VPoint K V) (h : p ≠ q) :
    Module.finrank K ↥(p.1 ⊔ q.1) = 2 := by
  have hlt : p.1 ⊓ q.1 < p.1 :=
    lt_of_le_of_ne inf_le_left (fun e => h (point_le_point (e.symm.le.trans inf_le_right)))
  have hint := Submodule.finrank_lt_finrank_of_lt hlt
  have he := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
  rw [p.2] at hint he
  rw [q.2] at he
  omega

theorem joining_plane (p q : VPoint K V) (h : p ≠ q) :
    ∃! P : VPlane K V, p.1 ≤ P.1 ∧ q.1 ≤ P.1 := by
  have hr := sup_rank p q h
  refine ⟨⟨_, hr⟩, ⟨le_sup_left, le_sup_right⟩, fun P hP => ?_⟩
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hP.1 hP.2) (hr.trans P.2.symm)).symm

private theorem exists_rep (p : VPoint K V) :
    ∃ v : V, v ≠ 0 ∧ Submodule.span K {v} = p.1 := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank K p.1 by rw [p.2]; decide)
  have hv' : (v : V) ≠ 0 := fun e => hv (Subtype.ext e)
  exact ⟨v, hv', Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr v.2) ((finrank_span_singleton hv').trans p.2.symm)⟩

private def rep (p : VPoint K V) : V := (exists_rep p).choose

private theorem rep_mem (p : VPoint K V) (S : Submodule K V) :
    rep p ∈ S ↔ p.1 ≤ S := by
  rw [← (exists_rep p).choose_spec.2, Submodule.span_singleton_le_iff_mem]
  rfl

variable (F : Type*) [Field F] [Algebra K F]

private def evalRep (p : VPoint K V) : Module.Dual F (V →ₗ[K] F) where
  toFun f := f (rep p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem separate (p : VPoint K V) (S : Submodule K V) (h : ¬ p.1 ≤ S) :
    ∃ f : V →ₗ[K] F, evalRep F p f ≠ 0 ∧ S ≤ f.ker := by
  have hn := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S (rep p)).mp
    (mt (rep_mem p S).mp h)
  push Not at hn
  obtain ⟨f, hf, hne⟩ := hn
  refine ⟨(Algebra.linearMap K F).comp f, ?_, ?_⟩
  · exact (map_ne_zero (algebraMap K F)).mpr hne
  · intro v hv
    change algebraMap K F (f v) = 0
    rw [(Submodule.mem_dualAnnihilator f).mp hf v hv, map_zero]

variable [Infinite F]

private theorem chart_abscissa :
    ∃ f g : V →ₗ[K] F, (∀ p : VPoint K V, f (rep p) ≠ 0) ∧
      Function.Injective (fun p : VPoint K V => g (rep p) / f (rep p)) := by
  have hn (p : VPoint K V) : ∃ f, evalRep F p f ≠ 0 := by
    obtain ⟨f, hf, _⟩ := separate F p ⊥ (fun h =>
      (exists_rep p).choose_spec.1 ((rep_mem p ⊥).mpr h))
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (evalRep F) hn
  let u (p : VPoint K V) := (f (rep p))⁻¹ • evalRep F p
  have hu (p : VPoint K V) (a : V →ₗ[K] F) : u p a = a (rep p) / f (rep p) := by
    simp [u, evalRep, div_eq_inv_mul]
  let D := {pq : VPoint K V × VPoint K V // pq.1 ≠ pq.2}
  let m (i : D) := u i.1.1 - u i.1.2
  have hm (i : D) : ∃ a, m i a ≠ 0 := by
    obtain ⟨⟨p, q⟩, hpq⟩ := i
    obtain ⟨a, ha, hz⟩ := separate F p q.1 (fun h => hpq (point_le_point h))
    have hz' : a (rep q) = 0 := hz ((rep_mem q _).mpr le_rfl)
    refine ⟨a, ?_⟩
    change u p a - u q a ≠ 0
    rw [hu, hu, hz', zero_div, sub_zero]
    exact div_ne_zero ha (hf p)
  obtain ⟨g, hg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists m hm
  refine ⟨f, g, hf, fun p q h => ?_⟩
  by_contra hn
  apply hg ⟨(p, q), hn⟩
  exact sub_eq_zero.mpr ((hu p g).trans (h.trans (hu q g).symm))

theorem projective_chart :
    ∃ (a : VPoint K V → Fin 2 → F) (l : VPlane K V → Option F × F),
      Function.Injective a ∧ Function.Injective l ∧
      ∀ p P, projection (a p) (l P).1 = (l P).2 ↔ p.1 ≤ P.1 := by
  obtain ⟨f, g, hf, hg⟩ := chart_abscissa (K := K) (V := V) F
  let u (p : VPoint K V) := g (rep p) / f (rep p)
  let v (p : VPoint K V) := (f (rep p))⁻¹ • evalRep F p
  have hv (p : VPoint K V) (h : V →ₗ[K] F) : v p h = h (rep p) / f (rep p) := by
    simp [v, evalRep, div_eq_inv_mul]
  let p₀ (P : VPlane K V) := dir P none
  let p₁ (P : VPlane K V) := dir P (some 0)
  have ne (P : VPlane K V) : p₀ P ≠ p₁ P := (dir_injective P).ne (by simp)
  let s (P : VPlane K V) := (u (p₀ P) - u (p₁ P))⁻¹ • (v (p₀ P) - v (p₁ P))
  let b (P : VPlane K V) := v (p₀ P) - u (p₀ P) • s P
  let test (p : VPoint K V) (P : VPlane K V) := v p - u p • s P - b P
  let D := {i : VPoint K V × VPlane K V // ¬ i.1.1 ≤ i.2.1}
  have ht (i : D) : ∃ h, test i.1.1 i.1.2 h ≠ 0 := by
    obtain ⟨⟨p, P⟩, hn⟩ := i
    obtain ⟨h, hp, hP⟩ := separate F p P.1 hn
    have h₀ : h (rep (p₀ P)) = 0 := hP ((rep_mem _ _).mpr (dir_le P none))
    have h₁ : h (rep (p₁ P)) = 0 := hP ((rep_mem _ _).mpr (dir_le P (some 0)))
    refine ⟨h, ?_⟩
    simpa [test, b, s, hv, h₀, h₁] using div_ne_zero (show h (rep p) ≠ 0 from hp) (hf p)
  obtain ⟨h, hh⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : D => test i.1.1 i.1.2) ht
  have eqn (p : VPoint K V) (P : VPlane K V) :
      v p h - s P h * u p = b P h ↔ p.1 ≤ P.1 := by
    constructor
    · intro he
      by_contra hn
      apply hh ⟨(p, P), hn⟩
      change v p h - u p * s P h - b P h = 0
      rw [mul_comm (u p), he, sub_self]
    · intro hp
      let k := h - s P h • g - b P h • f
      have iff_ker (q : VPoint K V) :
          v q h - s P h * u q = b P h ↔ q.1 ≤ k.ker := by
        rw [← rep_mem, hv]
        change h (rep q) / f (rep q) - s P h * (g (rep q) / f (rep q)) = b P h ↔
          h (rep q) - s P h * g (rep q) - b P h * f (rep q) = 0
        rw [← mul_div_assoc, ← sub_div, div_eq_iff (hf q), sub_eq_zero]
      have h₀ : (p₀ P).1 ≤ k.ker := (iff_ker _).mp (by simp [b, mul_comm])
      have h₁ : (p₁ P).1 ≤ k.ker := by
        apply (iff_ker _).mp
        have he : (u (p₀ P) - u (p₁ P)) * s P h = v (p₀ P) h - v (p₁ P) h := by
          have hn : u (p₀ P) - u (p₁ P) ≠ 0 := sub_ne_zero.mpr (hg.ne (ne P))
          simp [s, hn]
        change v (p₁ P) h - s P h * u (p₁ P) = v (p₀ P) h - u (p₀ P) * s P h
        linear_combination he
      apply (iff_ker _).mpr
      have hs : (p₀ P).1 ⊔ (p₁ P).1 = P.1 :=
        Submodule.eq_of_le_of_finrank_eq (sup_le (dir_le P none) (dir_le P (some 0)))
          ((sup_rank _ _ (ne P)).trans P.2.symm)
      rw [← hs] at hp
      exact hp.trans (sup_le h₀ h₁)
  let a (p : VPoint K V) := ![u p, v p h]
  let l (P : VPlane K V) := (some (s P h), b P h)
  have iff_mem (p : VPoint K V) (P : VPlane K V) :
      projection (a p) (l P).1 = (l P).2 ↔ p.1 ≤ P.1 := eqn p P
  refine ⟨a, l, fun _ _ he => hg (congrFun he 0), ?_, iff_mem⟩
  intro P Q he
  have hm (d : Option K) : (dir P d).1 ≤ Q.1 := by
    rw [← iff_mem, ← he, iff_mem]
    exact dir_le P d
  exact (joining_plane _ _ (ne P)).unique ⟨dir_le P none, dir_le P (some 0)⟩
    ⟨hm none, hm (some 0)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {J : Type} (k W : Type) [Field k] [AddCommGroup W] [Module k W]
  (I R : J → Type)

abbrev Aux (j : J) := (W →ₗ[k] I j → k) × R j

instance auxFintype [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] (j : J) : Fintype (Aux k W I R j) := by
  haveI : Finite (W →ₗ[k] I j → k) :=
    Finite.of_injective (fun f : W →ₗ[k] I j → k => (f : W → I j → k)) DFunLike.coe_injective
  exact Fintype.ofFinite _

variable {k W} {V : Type} [AddCommGroup V] [Module k V] [Fintype V]

private def planeCoords (P : VPlane k V) (T : Submodule k V) (hT : IsCompl T P.1) :
    V ≃ₗ[k] T × (Fin 2 → k) :=
  (T.prodEquivOfIsCompl P.1 hT).symm.trans
    ((LinearEquiv.refl k T).prodCongr (planeChart P).symm)

private theorem plane_mem (P : VPlane k V) (T : Submodule k V) (hT : IsCompl T P.1)
    (x y : V) : (planeCoords P T hT x).1 = (planeCoords P T hT y).1 ↔ x - y ∈ P.1 := by
  rw [← sub_eq_zero, ← Prod.fst_sub, ← map_sub]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero T P.1 hT

private def chartLabels {T : Type} (c : V ≃ T × (Fin 2 → k)) :
    PlaneChart k W (Labels V I (Aux k W I R)) (fun j => I j → T) (fun j => I j → k) R :=
  fun j =>
    { toFun := fun x => (fun i => (c (x.1 i)).1, ((fun t i => (c (x.1 i)).2 t), x.2.1), x.2.2)
      invFun := fun y => (fun i => c.symm (y.1 i, fun t => y.2.1.1 t i), y.2.1.2, y.2.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }

theorem PermSystem.motion_plane_action [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] {G : Type} [Group G]
    (M : PermSystem (Labels V I (Aux k W I R)) G) (P : VPlane k V) (hW : 4 < Module.finrank k W) :
    ∃ σ, PlaneAction (M.pull (motion I (Aux k W I R) (⊥ : Submodule k V)))
      (M.pull (motion I (Aux k W I R) P.1)) (fun t => M.pull (motion I (Aux k W I R) (dir P t).1))
      (affineGraph (K := k) (V := W)) σ := by
  classical
  obtain ⟨T, hT⟩ := P.1.exists_isCompl
  let c := planeCoords P T hT.symm
  let s := chartLabels (W := W) I R c.toEquiv
  have hP : preserving s.base = motion I (Aux k W I R) P.1 := by
    ext g
    constructor
    · intro hg j x i
      exact (plane_mem P T hT.symm _ _).mp (congrFun (hg j x) i)
    · intro hg j x
      funext i
      exact (plane_mem P T hT.symm _ _).mpr (hg j x i)
  have h0 : preserving s.origin = motion I (Aux k W I R) (⊥ : Submodule k V) := by
    ext g
    constructor
    · intro hg j x i
      rw [Submodule.mem_bot, sub_eq_zero]
      apply c.injective
      exact Prod.ext (congrFun (congrArg Prod.fst (hg j x)) i)
        (funext fun t => congrFun (congrFun (congrArg Prod.snd (hg j x)) t) i)
    · intro hg j x
      have hx : (g j x).1 = x.1 := funext fun i => sub_eq_zero.mp (hg j x i)
      exact congrArg (fun y => (fun i => (c (y i)).1, fun t i => (c (y i)).2 t)) hx
  have hL (t : Option k) : preserving (s.projected t) ≤ motion I (Aux k W I R) (dir P t).1 := by
    intro g hg j x i
    let u := (g j x).1 i
    let v := x.1 i
    have hm := (plane_mem P T hT.symm u v).mp (congrFun (congrArg Prod.fst (hg j x)) i)
    let z : P.1 := ⟨u - v, hm⟩
    have hz : (c (u - v)).2 = (planeChart P).symm z := by
      change (planeChart P).symm ((T.prodEquivOfIsCompl P.1 hT.symm).symm (z : V)).2 = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
    have hp : projection (c u).2 t = projection (c v).2 t := by
      have hp := congrFun (congrArg Prod.snd (hg j x)) i
      cases t <;> exact hp
    have h : projection ((planeChart P).symm z) t = 0 := by
      rw [← hz, map_sub, Prod.snd_sub]
      cases t <;> simp only [projection, Pi.sub_apply, smul_sub] at hp ⊢
      · exact sub_eq_zero.mpr hp
      · linear_combination hp
    simpa only [LinearEquiv.apply_symm_apply] using (mem_dir P t _).mpr h
  refine ⟨M.fixed ∘ s.shear, ?_, ?_, ?_⟩
  · intro a t
    rw [Function.comp_apply, M.read_fixed, ← hP]
    exact s.shear_mem a
  · intro a a' d d' h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    refine ⟨rfl, fun t => ?_⟩
    simp only [map_mul, map_inv, Function.comp_apply, M.read_fixed]
    exact hL d (s.shear_line a a' d hp)
  · rw [← h0, ← hP]
    exact s.half_bridges_one M hW

theorem motion_plane_action [Fintype k] [Fintype W] [∀ j, Fintype (I j)]
    [∀ j, Fintype (R j)] (P : VPlane k V) (hW : 4 < Module.finrank k W) :
    ∃ σ, PlaneAction (motion I (Aux k W I R) (⊥ : Submodule k V))
      (motion I (Aux k W I R) P.1) (fun t => motion I (Aux k W I R) (dir P t).1)
      (affineGraph (K := k) (V := W)) σ := by
  simpa only [PermSystem.full_pull] using
    PermSystem.motion_plane_action I R (PermSystem.full (Labels V I (Aux k W I R))) P hW

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def affineParam (k : Option K × V) (v : V) : Fin 2 → V :=
  match k.1 with
  | none => ![k.2, v]
  | some s => ![v, k.2 + s • v]

private def affineCoord (a : Fin 2 → V) : Option K → V
  | none => a 1
  | some _ => a 0

private def affineFiber (k : Option K × V) :
    V ≃ {i : (Fin 2 → V) × Option K // affineGraph i = k} where
  toFun v := ⟨(affineParam k v, k.1), by
    rcases k with ⟨_ | s, b⟩ <;> simp [affineGraph, projection, affineParam]⟩
  invFun i := affineCoord i.1.1 i.1.2
  left_inv v := by rcases k with ⟨_ | s, b⟩ <;> rfl
  right_inv i := by
    rcases i with ⟨⟨a, d⟩, rfl⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    funext j
    cases d <;> fin_cases j <;> simp [affineParam, affineGraph, projection, affineCoord]

variable [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

theorem affine_line_degree (k : Option K × V) :
    #{i | affineGraph i = k} = Fintype.card V := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (affineFiber k).symm

omit [Field K] [AddCommGroup V] [Module K V] [DecidableEq K] in
theorem affine_point_degree (a : Fin 2 → V) :
    #{i : (Fin 2 → V) × Option K | i.1 = a} = Fintype.card K + 1 := by
  rw [← Fintype.card_subtype, ← Fintype.card_option]
  apply Fintype.card_congr
  exact { toFun := fun i => i.1.2
          invFun := fun d => ⟨(a, d), rfl⟩
          left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
          right_inv := fun _ => rfl }

theorem affine_incidence {Y : Type*} [MetricSpace Y] (C : Comparison Y)
    (x : (Fin 2 → V) → Y) (y : Option K × V → Y) (o : Y)
    (hq : 100 ≤ Fintype.card K)
    (h : SecantBound Prod.fst (affineGraph (K := K)) x o (Fintype.card V)) :
    9 * (∑ i, (dist o (x i.1) ^ 2 + dist o (y (affineGraph i)) ^ 2)) ≤
      10 * ∑ i, dist (x i.1) (y (affineGraph i)) ^ 2 := by
  refine incidence_bound C Prod.fst affineGraph x y o Fintype.card_pos
    affine_point_degree affine_line_degree ?_ h
  exact Nat.mul_le_mul_right _ (le_trans hq (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]
variable {F Y : Type*} [Field F] [MetricSpace Y]

theorem Secants.projective_widths {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    [Infinite F] [Algebra K F] (S : Secants F Y) (x : VPoint K V → Y) (o : Y)
    (ho : Bary x o) : SecantBound flagPoint Prod.fst x o (projectiveDegree K V - 1) := by
  obtain ⟨a, k, ha, hk, hc⟩ := projective_chart (K := K) (V := V) F
  have hmem (P : VPlane K V) : k P ∈ secantLines a := by
    apply (mem_secantLines ha _).mpr
    exact ⟨dir P none, dir P (some 0), (dir_injective P).ne (by simp),
      (hc _ _).mpr (dir_le _ _), (hc _ _).mpr (dir_le _ _)⟩
  have hfull (b : Option F × F) (hb : b ∈ secantLines a) : ∃ P, k P = b := by
    obtain ⟨i, j, hij, hi, hj⟩ := (mem_secantLines ha b).mp hb
    obtain ⟨P, ⟨hiP, hjP⟩, _⟩ := joining_plane i j hij
    refine ⟨P, ?_⟩
    rw [eq_through (ha.ne hij) hi hj]
    exact eq_through (ha.ne hij) ((hc _ _).mpr hiP) ((hc _ _).mpr hjP)
  have hi (p : VPoint K V) (P : VPlane K V) :
      projection (a p) (k P).1 = (k P).2 ↔ ∃ i, flagPoint i = p ∧ i.1 = P := by
    rw [hc]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := exists_dir P p h
      exact ⟨(P, d), hd, rfl⟩
    · rintro ⟨⟨P, d⟩, rfl, rfl⟩
      exact dir_le _ _
  have hn (p : VPoint K V) : (pointSecants a p).card ≤ projectiveDegree K V - 1 + 1 := by
    let T := ({i : VFlag K V | flagPoint i = p} : Finset _)
    have hT : pointSecants a p ⊆ T.image (fun i => k i.1) := by
      intro b hb
      obtain ⟨hb, hp⟩ := mem_filter.mp hb
      obtain ⟨P, rfl⟩ := hfull b hb
      obtain ⟨i, hip, rfl⟩ := (hi p P).mp hp
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hip⟩, rfl⟩
    have ht := (card_le_card hT).trans card_image_le
    rw [show T.card = _ from projective_point_degree p] at ht
    omega
  have he : Function.Injective (fun i : VFlag K V => (flagPoint i, i.1)) := by
    rintro ⟨P, d⟩ ⟨Q, e⟩ h
    have hPQ : P = Q := congrArg Prod.snd h
    subst Q
    have hde : d = e := dir_injective P (congrArg Prod.fst h)
    exact Prod.ext rfl hde
  exact S.widths a k ha hk hn hmem flagPoint Prod.fst he hi x o ho

theorem Secants.projective {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    [Infinite F] [Algebra K F] (S : Secants F Y) (C : Comparison Y)
    (hq : 100 ≤ Fintype.card K) : Incidence Y (flagPoint (K := K) (V := V)) Prod.fst := by
  exact fun x y o ho => projective_incidence C x y o hq (S.projective_widths x o ho)

theorem Secants.affine_widths {W : Type} [Field W] [Fintype W] [Algebra K W] [Algebra W F]
    (S : Secants F Y) (x : (Fin 2 → W) → Y) (o : Y) (ho : Bary x o) :
    SecantBound Prod.fst (affineGraph (K := K)) x o (Fintype.card W) := by
  let f := algebraMap W F
  let g := algebraMap K W
  let a (w : Fin 2 → W) (i : Fin 2) := f (w i)
  let k (l : Option K × W) := (l.1.map (f ∘ g), f l.2)
  have ha : Function.Injective a := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have hk : Function.Injective k := by
    intro i j h
    have hd : i.1.map (f ∘ g) = j.1.map (f ∘ g) := congrArg Prod.fst h
    have hi : f i.2 = f j.2 := congrArg Prod.snd h
    exact Prod.ext (Option.map_injective (f.injective.comp g.injective) hd) (f.injective hi)
  have hc (w : Fin 2 → W) (d : Option K) :
      projection (a w) (d.map (f ∘ g)) = f (projection w d) := by
    cases d <;> simp [a, g, projection, Algebra.smul_def]
  have hi (p : Fin 2 → W) (l : Option K × W) :
      projection (a p) (k l).1 = (k l).2 ↔
        ∃ i, i.1 = p ∧ affineGraph i = l := by
    change projection (a p) (l.1.map (f ∘ g)) = f l.2 ↔ _
    rw [hc, f.injective.eq_iff]
    constructor
    · exact fun h => ⟨(p, l.1), rfl, Prod.ext rfl h⟩
    · rintro ⟨⟨p, d⟩, rfl, rfl⟩
      rfl
  have he : Function.Injective (fun i : (Fin 2 → W) × Option K => (i.1, affineGraph i)) := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun v => v.2.1) h
    exact Prod.ext h₁ h₂
  have hmem (l : Option K × W) : k l ∈ secantLines a := by
    have hm : 1 < #{i | affineGraph i = l} := by
      rw [affine_line_degree]
      exact Fintype.one_lt_card
    obtain ⟨i, hi', j, hj, hij⟩ := one_lt_card.mp hm
    replace hi' := (mem_filter.mp hi').2
    replace hj := (mem_filter.mp hj).2
    exact (mem_secantLines ha _).mpr ⟨i.1, j.1,
      fun h => hij (he (Prod.ext h (hi'.trans hj.symm))),
      (hi _ _).mpr ⟨i, rfl, hi'⟩, (hi _ _).mpr ⟨j, rfl, hj⟩⟩
  have hd (u v : Fin 2 → W) : (through (a u) (a v)).1 = (through u v).1.map f := by
    by_cases h : u 0 = v 0
    · simp [through, a, h]
    · simp [through, a, h, f.injective.ne h]
  have hn (p : Fin 2 → W) : (pointSecants a p).card ≤ Fintype.card W + 1 := by
    let line (d : Option W) := (d.map f, projection (a p) (d.map f))
    have hs : pointSecants a p ⊆ univ.image line := by
      intro l hl
      obtain ⟨hl, hp⟩ := mem_filter.mp hl
      obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hl
      refine mem_image.mpr ⟨(through i j).1, mem_univ _, ?_⟩
      dsimp only [line]
      rw [← hd, hp]
    simpa using (card_le_card hs).trans card_image_le
  exact S.widths a k ha hk hn hmem Prod.fst affineGraph he hi x o ho

theorem Secants.affine {W : Type} [Field W] [Fintype W] [Algebra K W] [Algebra W F]
    (S : Secants F Y) (C : Comparison Y) (hq : 100 ≤ Fintype.card K) :
    Incidence Y Prod.fst (affineGraph (K := K) (V := W)) := by
  exact fun x y o ho => affine_incidence C x y o hq (S.affine_widths x o ho)

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end
