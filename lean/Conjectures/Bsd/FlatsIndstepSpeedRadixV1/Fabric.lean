import Mathlib
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.WireBase

/-!
Counting, programmable fabrics, fibre folds, and random expanders
(Coin, Fabric, Fold, Expand) for FlatsIndstepSpeedRadixV1.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

open scoped Classical BigOperators Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire

variable {E I J K Ω α : Type}

/-! ## 1. Counting and Elementary Probability (Coin) -/

lemma pop_univ [Finite I] : pop (fun _ : I => True) = Nat.card I := by
  let _ := Fintype.ofFinite I
  simp [pop_eq, Nat.card_eq_fintype_card]

lemma pop_mono [Finite I] {a b : I → Prop} (h : a ≤ b) : pop a ≤ pop b :=
  Nat.card_le_card_of_injective (fun i : {i // a i} => (⟨i.1, h i.1 i.2⟩ : {i // b i}))
    (by intro i j eq; exact Subtype.ext (congrArg (fun x : {x // b x} => x.val) eq))

lemma pop_prod [Finite I] [Finite J] (a : I → Prop) (b : J → Prop) :
    pop (fun ij : I × J => a ij.1 ∧ b ij.2) = pop a * pop b := by
  unfold pop
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun ij => (⟨ij.1.1, ij.2.1⟩, ⟨ij.1.2, ij.2.2⟩),
      fun ij => ⟨(ij.1.1, ij.2.1), ij.1.2, ij.2.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma pop_lift [Finite I] [Finite J] (a : I → Prop) :
    pop (fun ij : I × J => a ij.1) = pop a * Nat.card J := by
  simpa [pop_univ] using pop_prod a (fun _ : J => True)

lemma pop_sdiff_add [Finite I] {p q : I → Prop} (h : q ≤ p) :
    pop (fun i => p i ∧ ¬ q i) + pop q = pop p := by
  let _ := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : q i
  · simp [e, h _ e]
  · simp [e]

lemma pop_zero [Finite I] {p : I → Prop} : pop p = 0 ↔ ∀ i, ¬ p i := by
  let _ := Fintype.ofFinite I
  rw [pop_eq, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp

lemma pop_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    pop (fun ω => ∃ i, p i ω) ≤ ∑ i, pop (p i) := by
  let _ := Fintype.ofFinite Ω
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i, p i ω
  · simp only [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    exact le_trans (by simp [hi]) (Finset.single_le_sum (by intros; omega) (Finset.mem_univ i))
  · simp [h]

lemma pop_lt [Finite Ω] {p : Ω → Prop} (h : pop p < Nat.card Ω) : ∃ ω, ¬ p ω := by
  by_contra! all
  refine (not_le_of_gt h) ?_
  rw [← pop_univ]
  exact pop_mono fun i _ => all i

def prob (p : Ω → Prop) : ℝ := pop p / (Nat.card Ω : ℝ)

lemma prob_mono [Finite Ω] {p q : Ω → Prop} (h : p ≤ q) : prob p ≤ prob q := by
  unfold prob; gcongr; exact pop_mono h

lemma prob_lt [Finite Ω] [Nonempty Ω] {p : Ω → Prop} (h : prob p < 1) : ∃ ω, ¬ p ω := by
  unfold prob at h
  rw [div_lt_one (by exact_mod_cast Nat.card_pos)] at h
  apply pop_lt; exact_mod_cast h

lemma prob_ex [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    prob (fun ω => ∃ i, p i ω) ≤ ∑ i, prob (p i) := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  gcongr
  exact pop_ex p

lemma prob_ex_le [Finite Ω] [Finite I] (p : I → Ω → Prop) {b : ℝ}
    (h : ∀ i, prob (p i) ≤ b) :
    prob (fun ω => ∃ i, p i ω) ≤ (Nat.card I : ℝ) * b := by
  let _ := Fintype.ofFinite I
  refine (prob_ex p).trans ?_
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma prob_univ [Finite I] [Nonempty I] : prob (fun _ : I => True) = 1 := by
  unfold prob
  have h : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  rw [pop_univ, div_self h.ne']

lemma prob_not [Finite I] [Nonempty I] (p : I → Prop) :
    prob (fun i => ¬ p i) = 1 - prob p := by
  rw [eq_sub_iff_add_eq, ← prob_univ (I := I)]
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  congr 2
  simpa only [true_and] using pop_sdiff_add (q := p) (p := fun _ => True) (fun _ _ => trivial)

lemma prob_pi [Fintype I] (q : I → J → Prop) :
    prob (fun f : I → J => ∀ i, q i (f i)) = ∏ i, prob (q i) := by
  let e : {f : I → J // ∀ i, q i (f i)} ≃ (∀ i, Subtype (q i)) :=
    ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  unfold prob pop
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib]

lemma prob_const [Finite I] (b : J → Prop) :
    prob (fun f : I → J => ∀ i, b (f i)) = (prob b) ^ Nat.card I := by
  let _ := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using prob_pi (fun _ : I => b)

lemma prob_cut [Finite I] [Finite J] [Nonempty J] (a : I → Prop) (b : J → Prop) :
    prob (fun f : I → J => ∀ i, a i → b (f i)) = (prob b) ^ pop a := by
  let _ := Fintype.ofFinite I
  rw [prob_pi (fun i j => a i → b j), pop_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : a i <;> simp [h, prob_univ]

lemma mask_enumerate [Fintype I] (x : ℝ) :
    ∑ p : I → Prop, x ^ pop p = (1 + x) ^ Nat.card I := by
  simp only [pop_eq, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : I) (b : Prop) => x ^ if b then 1 else 0)]
  have h : (Finset.univ : Finset Prop) = {False, True} := by ext; simp; tauto
  simp [h, Nat.card_eq_fintype_card]

lemma card_masks [Finite I] (s : (I → Prop) → Prop) (k : ℕ)
    (hs : ∀ p, s p → pop p ≤ k) (hk : 0 < k) (hle : k ≤ Nat.card I) :
    (Nat.card (Subtype s) : ℝ) ≤ (4 * (Nat.card I : ℝ) / k) ^ k := by
  let _ := Fintype.ofFinite I
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < Nat.card I := by exact_mod_cast (lt_of_lt_of_le hk hle)
  let x : ℝ := (k : ℝ) / (Nat.card I : ℝ)
  have hx : 0 < x := div_pos hk_pos hn_pos
  have h1 : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hle)
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  calc
    (Nat.card (Subtype s) : ℝ) * x ^ k = ∑ p : I → Prop, if s p then x ^ k else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
      simp
    _ ≤ ∑ p : I → Prop, x ^ pop p := by
      refine Finset.sum_le_sum fun p _ => ?_
      split
      · exact pow_le_pow_of_le_one hx.le h1 (hs _ ‹_›)
      · positivity
    _ = (1 + x) ^ Nat.card I := mask_enumerate x
    _ ≤ Real.exp x ^ Nat.card I := by
      gcongr; linarith [Real.add_one_le_exp x]
    _ ≤ (4 * (Nat.card I : ℝ) / k) ^ k * x ^ k := by
      rw [← Real.exp_nat_mul, ← mul_pow]
      have hmul : (Nat.card I : ℝ) * x = (k : ℝ) := by
        dsimp [x]; field_simp [hn_pos.ne']
      have hfour : 4 * (Nat.card I : ℝ) / (k : ℝ) * x = 4 := by
        dsimp [x]; field_simp [hn_pos.ne', hk_pos.ne']
      rw [hmul, hfour, ← Real.exp_one_rpow]
      have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he4 k

/-! ## 2. Programmable Relations (Fabric) -/

structure Link (I J : Type) where
  pairs : I → J → Prop

namespace Link

def flip (r : Link I J) : Link J I := ⟨fun j i => r.pairs i j⟩

def post (r : Link I J) (x : I → Prop) : J → Prop :=
  fun j => ∃ i, r.pairs i j ∧ x i

def pre (r : Link I J) (y : J → Prop) : I → Prop :=
  fun i => ∃ j, r.pairs i j ∧ y j

def dom (r : Link I J) (i : I) : Prop := ∃ j, r.pairs i j

def ran (r : Link I J) (j : J) : Prop := ∃ i, r.pairs i j

def seq (r : Link I J) (s : Link J K) : Link I K :=
  ⟨fun i k => ∃ j, r.pairs i j ∧ s.pairs j k⟩

def join (r s : Link I J) : Link I J :=
  ⟨fun i j => r.pairs i j ∨ s.pairs i j⟩

lemma post_seq (r : Link I J) (s : Link J K) (x) :
    (r.seq s).post x = s.post (r.post x) := by
  funext k
  apply propext
  exact ⟨fun ⟨i, ⟨j, h, g⟩, e⟩ => ⟨j, g, i, h, e⟩, fun ⟨j, g, i, h, e⟩ => ⟨i, ⟨j, h, g⟩, e⟩⟩

lemma pre_seq (r : Link I J) (s : Link J K) (z) :
    (r.seq s).pre z = r.pre (s.pre z) := by
  funext i
  apply propext
  exact ⟨fun ⟨k, ⟨j, h, g⟩, e⟩ => ⟨j, h, k, g, e⟩, fun ⟨j, h, k, g, e⟩ => ⟨k, ⟨j, h, g⟩, e⟩⟩

lemma post_join (r s : Link I J) (x) :
    (r.join s).post x = fun j => r.post x j ∨ s.post x j := by
  funext; simp [post, join, or_and_right, exists_or]

lemma pre_join (r s : Link I J) (y) :
    (r.join s).pre y = fun i => r.pre y i ∨ s.pre y i :=
  post_join r.flip s.flip y

structure Matching (r : Link I J) : Prop where
  right_unique : ∀ {i j j'}, r.pairs i j → r.pairs i j' → j = j'
  left_unique : ∀ {i i' j}, r.pairs i j → r.pairs i' j → i = i'

structure Matches (r : Link I J) (a : I → Prop) (b : J → Prop) : Prop where
  matching : r.Matching
  dom : r.dom = a
  ran : r.ran = b

variable {r : Link I J} {a : I → Prop} {b : J → Prop}

lemma Matching.flip (hr : r.Matching) : r.flip.Matching :=
  ⟨fun h g => hr.left_unique h g, fun h g => hr.right_unique h g⟩

lemma Matches.flip (hr : r.Matches a b) : r.flip.Matches b a :=
  ⟨hr.matching.flip, hr.ran, hr.dom⟩

lemma Matching.pop (hr : r.Matching) : pop r.dom = pop r.ran := by
  let f (i : Subtype r.dom) : Subtype r.ran :=
    ⟨i.2.choose, i.1, i.2.choose_spec⟩
  let g (j : Subtype r.ran) : Subtype r.dom :=
    ⟨j.2.choose, j.1, j.2.choose_spec⟩
  apply Nat.card_congr
  exact ⟨f, g,
    fun i => Subtype.ext (hr.left_unique (f i).2.choose_spec i.2.choose_spec),
    fun j => Subtype.ext (hr.right_unique (g j).2.choose_spec j.2.choose_spec)⟩

lemma Matching.seq (hr : r.Matching) {s : Link J K} (hs : s.Matching) :
    (r.seq s).Matching where
  right_unique := by
    rintro i k k' ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hr.right_unique a a'
    exact hs.right_unique b b'
  left_unique := by
    rintro i i' k ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hs.left_unique b b'
    exact hr.left_unique a a'

lemma Matches.seq (hr : r.Matches a b) {s : Link J K} {c} (hs : s.Matches b c) :
    (r.seq s).Matches a c where
  matching := hr.matching.seq hs.matching
  dom := by
    rw [← hr.dom]
    ext i
    refine ⟨fun ⟨k, j, p, _⟩ => ⟨j, p⟩, ?_⟩
    rintro ⟨j, p⟩
    have : s.dom j := by rw [hs.dom, ← hr.ran]; exact ⟨i, p⟩
    obtain ⟨k, q⟩ := this
    exact ⟨k, j, p, q⟩
  ran := by
    rw [← hs.ran]
    ext k
    refine ⟨fun ⟨i, j, _, q⟩ => ⟨j, q⟩, ?_⟩
    rintro ⟨j, q⟩
    have : r.ran j := by rw [hr.ran, ← hs.dom]; exact ⟨k, q⟩
    obtain ⟨i, p⟩ := this
    exact ⟨i, j, p, q⟩

private lemma Matching.right_join (hr : r.Matching) {s : Link I J} (hs : s.Matching)
    (disj : ∀ i, s.dom i → ¬ r.dom i) {i j j'}
    (h : (r.join s).pairs i j) (g : (r.join s).pairs i j') : j = j' := by
  rcases h with h | h <;> rcases g with g | g
  · exact hr.right_unique h g
  · exact (disj _ ⟨_, g⟩ ⟨_, h⟩).elim
  · exact (disj _ ⟨_, h⟩ ⟨_, g⟩).elim
  · exact hs.right_unique h g

private lemma dom_fill {s : Link I J} (hr : r.dom ≤ a)
    (hs : s.dom = fun i => a i ∧ ¬ r.dom i) :
    (r.join s).dom = a := by
  ext i
  simp only [dom, join, exists_or]
  change r.dom i ∨ s.dom i ↔ _
  rw [hs]
  by_cases h : r.dom i
  · simp [h, hr i h]
  · simp [h]

lemma Matching.fill (hr : r.Matching) (ha : r.dom ≤ a) (hb : r.ran ≤ b)
    {s : Link I J}
    (hs : s.Matches (fun i => a i ∧ ¬ r.dom i) (fun j => b j ∧ ¬ r.ran j)) :
    (r.join s).Matches a b where
  matching :=
    { right_unique := fun h g =>
        hr.right_join hs.matching (by rw [hs.dom]; exact fun _ => And.right) h g
      left_unique := fun h g =>
        hr.flip.right_join hs.flip.matching (by rw [hs.flip.dom]; exact fun _ => And.right) h g }
  dom := dom_fill ha hs.dom
  ran := dom_fill (r := r.flip) hb hs.flip.dom

end Link

structure Fabric (I J : Type) where
  Knob : Type
  [bus : Bus Knob]
  get : Knob → Link I J
  toll : ℕ
  post : Gates (fun p : Knob × (I → Prop) => (get p.1).post p.2) toll
  pre : Gates (fun p : Knob × (J → Prop) => (get p.1).pre p.2) toll

instance {I J : Type} (f : Fabric I J) : Bus f.Knob := f.bus

namespace Fabric

lemma dom (f : Fabric I J) : Gates (fun k => (f.get k).dom) f.toll := by
  have e : ∀ k, (f.get k).dom = (f.get k).pre (fun _ => True) := by
    intro; funext; simp [Link.dom, Link.pre]
  have h := ((Cost.own f.Knob).pair (Cost.const _ (fun _ : J => True))).map f.pre
  exact (h.congr (fun k => (e k).symm)).le (by omega)

lemma ran (f : Fabric I J) : Gates (fun k => (f.get k).ran) f.toll := by
  have e : ∀ k, (f.get k).ran = (f.get k).post (fun _ => True) := by
    intro; funext; simp [Link.ran, Link.post]
  have h := ((Cost.own f.Knob).pair (Cost.const _ (fun _ : I => True))).map f.post
  exact (h.congr (fun k => (e k).symm)).le (by omega)

def flip (f : Fabric I J) : Fabric J I where
  Knob := f.Knob
  get k := (f.get k).flip
  toll := f.toll
  post := f.pre
  pre := f.post

def seq (f : Fabric I J) (g : Fabric J K) : Fabric I K where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).seq (g.get k.2)
  toll := f.toll + g.toll
  post := by
    have h1 : Cost (.own ((f.Knob × g.Knob) × (I → Prop)))
        (fun p => (f.get p.1.1).post p.2) f.toll :=
      (((Cost.own _).fst.fst.pair (Cost.own _).snd).map f.post).le (by omega)
    have h2 : Cost (.own ((f.Knob × g.Knob) × (I → Prop)))
        (fun p => (g.get p.1.2).post ((f.get p.1.1).post p.2)) (f.toll + g.toll) :=
      (((Cost.own _).fst.snd.pair h1).map g.post).le (by omega)
    exact h2.congr (fun p => (Link.post_seq ..).symm)
  pre := by
    have h1 : Cost (.own ((f.Knob × g.Knob) × (K → Prop)))
        (fun p => (g.get p.1.2).pre p.2) g.toll :=
      (((Cost.own _).fst.snd.pair (Cost.own _).snd).map g.pre).le (by omega)
    have h2 : Cost (.own ((f.Knob × g.Knob) × (K → Prop)))
        (fun p => (f.get p.1.1).pre ((g.get p.1.2).pre p.2)) (f.toll + g.toll) :=
      (((Cost.own _).fst.fst.pair h1).map f.pre).le (by omega)
    exact h2.congr (fun p => (Link.pre_seq ..).symm)

def join [Finite I] [Finite J] (f g : Fabric I J) : Fabric I J where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).join (g.get k.2)
  toll := 256 * (f.toll + g.toll + Nat.card I + Nat.card J)
  post := by
    have ha : Cost (.own ((f.Knob × g.Knob) × (I → Prop)))
        (fun p => (f.get p.1.1).post p.2) f.toll :=
      (((Cost.own _).fst.fst.pair (Cost.own _).snd).map f.post).le (by omega)
    have hb : Cost (.own ((f.Knob × g.Knob) × (I → Prop)))
        (fun p => (g.get p.1.2).post p.2) g.toll :=
      (((Cost.own _).fst.snd.pair (Cost.own _).snd).map g.post).le (by omega)
    have hc : Cost (.own ((f.Knob × g.Knob) × (I → Prop)))
        (fun p => fun j => (f.get p.1.1).post p.2 j ∨ (g.get p.1.2).post p.2 j)
        (f.toll + g.toll + Nat.card J) := by
      apply ha.bind₂ hb
      refine (Cost.piConst (fun j =>
        ((Cost.last _ _).weaken _).eval j |>.orProp ((Cost.last _ _).eval j))).le (by omega)
    exact (hc.congr (fun p => (Link.post_join ..).symm)).le (by omega)
  pre := by
    have ha : Cost (.own ((f.Knob × g.Knob) × (J → Prop)))
        (fun p => (f.get p.1.1).pre p.2) f.toll :=
      (((Cost.own _).fst.fst.pair (Cost.own _).snd).map f.pre).le (by omega)
    have hb : Cost (.own ((f.Knob × g.Knob) × (J → Prop)))
        (fun p => (g.get p.1.2).pre p.2) g.toll :=
      (((Cost.own _).fst.snd.pair (Cost.own _).snd).map g.pre).le (by omega)
    have hc : Cost (.own ((f.Knob × g.Knob) × (J → Prop)))
        (fun p => fun i => (f.get p.1.1).pre p.2 i ∨ (g.get p.1.2).pre p.2 i)
        (f.toll + g.toll + Nat.card I) := by
      apply ha.bind₂ hb
      refine (Cost.piConst (fun i =>
        ((Cost.last _ _).weaken _).eval i |>.orProp ((Cost.last _ _).eval i))).le (by omega)
    exact (hc.congr (fun p => (Link.pre_join ..).symm)).le (by omega)

end Fabric

/-! ## 3. Fibre Stats and Edge Fabric (Fold) -/

def writeAt (j : J) (y : J → α) (a : α) : J → α :=
  fun k => if k = j then a else y k

lemma writeAt_cost [Bus α] {σ : Type} {D : Deck σ} (j : J)
    {y : σ → J → α} {a : σ → α} {k l : ℕ} (hy : Cost D y k) (ha : Cost D a l) :
    Cost D (fun s => writeAt j (y s) (a s)) (k + l) := by
  rw [← add_zero (k + l)]
  apply hy.bind₂ ha
  apply Cost.piZero
  intro m
  by_cases hm : m = j
  · subst hm
    exact (Cost.last _ _).congr (fun s => by simp [writeAt])
  · exact ((Cost.last _ _).weaken _).eval m |>.congr (fun s => by simp [writeAt, hm])

def hits (t : E → J) (x : E → Prop) (j : J) : Prop := ∃ e, t e = j ∧ x e

def solo (t : E → J) (x : E → Prop) (j : J) : Prop :=
  ∀ e e', t e = j → x e → t e' = j → x e' → e = e'

def stats (t : E → J) (x : E → Prop) : J → Prop × Prop :=
  fun j => (hits t x j, solo t x j)

private def accum (y : Prop × Prop) (b : Prop) : Prop × Prop :=
  (y.1 ∨ b, y.2 ∧ ¬ (y.1 ∧ b))

private lemma accum_gates : Gates (fun p : (Prop × Prop) × Prop => accum p.1 p.2) 4 := by
  have h1 := (Cost.own ((Prop × Prop) × Prop)).fst.fst.orProp (Cost.own _).snd
  have h2 := (Cost.own ((Prop × Prop) × Prop)).fst.snd.andProp
    (((Cost.own _).fst.fst.andProp (Cost.own _).snd).notProp)
  exact (h1.pair h2).le (by omega)

private def small (t : E → J) (S : Finset E) (x : E → Prop) : J → Prop × Prop :=
  stats t (fun e => e ∈ S ∧ x e)

private lemma small_insert (t : E → J) {e : E} {S : Finset E} (he : e ∉ S) (x : E → Prop) :
    small t (insert e S) x =
      let y := small t S x
      writeAt (t e) y (accum (y (t e)) (x e)) := by
  funext j
  dsimp [writeAt]
  split
  · subst j
    simp only [small, stats, accum, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor
    · constructor
      · rintro ⟨e', hte, (rfl | hmem), hxe⟩
        · exact Or.inr hxe
        · exact Or.inl ⟨e', hte, hmem, hxe⟩
      · rintro (⟨e', hte, hmem, hxe⟩ | hxe)
        · exact ⟨e', hte, Or.inr hmem, hxe⟩
        · exact ⟨e, rfl, Or.inl rfl, hxe⟩
    · constructor
      · intro h
        refine ⟨fun e1 e2 h1 ⟨m1, x1⟩ h2 ⟨m2, x2⟩ => h e1 e2 h1 ⟨Or.inr m1, x1⟩ h2 ⟨Or.inr m2, x2⟩, ?_⟩
        rintro ⟨⟨e1, h1, m1, x1⟩, xe⟩
        exact he (h e1 e h1 ⟨Or.inr m1, x1⟩ rfl ⟨Or.inl rfl, xe⟩ ▸ m1)
      · rintro ⟨hs, hn⟩ e1 e2 h1 ⟨(rfl | m1), x1⟩ h2 ⟨(rfl | m2), x2⟩
        · rfl
        · exact (hn ⟨⟨e2, h2, m2, x2⟩, x1⟩).elim
        · exact (hn ⟨⟨e1, h1, m1, x1⟩, x2⟩).elim
        · exact hs e1 e2 h1 ⟨m1, x1⟩ h2 ⟨m2, x2⟩
  · rename_i hne
    simp only [small, stats, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor
    · constructor
      · rintro ⟨e', hte, (rfl | hmem), hxe⟩
        · exact (hne hte.symm).elim
        · exact ⟨e', hte, hmem, hxe⟩
      · rintro ⟨e', hte, hmem, hxe⟩
        exact ⟨e', hte, Or.inr hmem, hxe⟩
    · constructor
      · intro h e1 e2 h1 ⟨m1, x1⟩ h2 ⟨m2, x2⟩
        exact h e1 e2 h1 ⟨Or.inr m1, x1⟩ h2 ⟨Or.inr m2, x2⟩
      · rintro h e1 e2 h1 ⟨(rfl | m1), x1⟩ h2 ⟨(rfl | m2), x2⟩
        · rfl
        · exact (hne h1.symm).elim
        · exact (hne h2.symm).elim
        · exact h e1 e2 h1 ⟨m1, x1⟩ h2 ⟨m2, x2⟩

lemma stats_gates [Finite E] [Finite J] (t : E → J) :
    Gates (stats t) (4 * Nat.card E) := by
  suffices h : ∀ S : Finset E, Gates (small t S) (4 * S.card) by
    let _ := Fintype.ofFinite E
    rw [← show small t Finset.univ = stats t by funext x; simp [small]]
    simpa [Nat.card_eq_fintype_card] using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show small t ∅ = fun _ _ => (False, True) by funext; simp [small, stats, hits, solo]]
    exact (Cost.const _ _).le (by simp)
  | @insert e S he ih =>
    rw [funext (small_insert t he), Finset.card_insert_of_notMem he]
    have hstep : Cost (.own (E → Prop))
        (fun x => writeAt (t e) (small t S x) (accum (small t S x (t e)) (x e)))
        (4 * S.card + 4) := by
      apply ih.bind
      have hy : Cost ((Deck.own (E → Prop)).add (small t S))
          (fun x => small t S x) 0 := Cost.last _ _
      have ha : Cost ((Deck.own (E → Prop)).add (small t S))
          (fun x => accum (small t S x (t e)) (x e)) 4 :=
        (((hy.eval (t e)).pair (((Cost.own (E → Prop)).weaken _).eval e)).map accum_gates).le (by omega)
      exact (writeAt_cost (t e) hy ha).le (by omega)
    exact hstep.le (by omega)

lemma hits_gates [Finite E] [Finite J] (t : E → J) :
    Gates (hits t) (4 * Nat.card E) := by
  have h : Cost (.own (E → Prop)) (fun x => fun j => (stats t x j).1) (4 * Nat.card E + 0) := by
    apply (stats_gates t).bind
    exact Cost.piZero (fun j => ((Cost.last _ _).eval j).fst)
  exact h.le (by omega)

lemma solo_gates [Finite E] [Finite J] (t : E → J) :
    Gates (solo t) (4 * Nat.card E) := by
  have h : Cost (.own (E → Prop)) (fun x => fun j => (stats t x j).2) (4 * Nat.card E + 0) := by
    apply (stats_gates t).bind
    exact Cost.piZero (fun j => ((Cost.last _ _).eval j).snd)
  exact h.le (by omega)

def edge (s : E → I) (t : E → J) (x : E → Prop) : Link I J :=
  ⟨fun i j => ∃ e, x e ∧ s e = i ∧ t e = j⟩

lemma post_edge (s : E → I) (t : E → J) (x : E → Prop) (a) :
    (edge s t x).post a = hits t (fun e => x e ∧ a (s e)) := by
  ext j
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, rfl, h⟩, q⟩⟩

lemma pre_edge (s : E → I) (t : E → J) (x : E → Prop) (b) :
    (edge s t x).pre b = hits s (fun e => x e ∧ b (t e)) := by
  ext i
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, h, rfl⟩, q⟩⟩

def Fabric.edges [Finite E] [Finite I] [Finite J] (s : E → I) (t : E → J) : Fabric I J where
  Knob := E → Prop
  get := edge s t
  toll := 128 * Nat.card E
  post := by
    have h1 : Cost (.own ((E → Prop) × (I → Prop)))
        (fun p => fun e => p.1 e ∧ p.2 (s e)) (Nat.card E) := by
      simpa [mul_one] using Cost.piConst (fun e =>
        ((Cost.own ((E → Prop) × (I → Prop))).fst.eval e).andProp
          ((Cost.own ((E → Prop) × (I → Prop))).snd.eval (s e)))
    have h2 := h1.map (hits_gates t)
    exact (h2.congr (fun p => (post_edge s t p.1 p.2).symm)).le (by omega)
  pre := by
    have h1 : Cost (.own ((E → Prop) × (J → Prop)))
        (fun p => fun e => p.1 e ∧ p.2 (t e)) (Nat.card E) := by
      simpa [mul_one] using Cost.piConst (fun e =>
        ((Cost.own ((E → Prop) × (J → Prop))).fst.eval e).andProp
          ((Cost.own ((E → Prop) × (J → Prop))).snd.eval (t e)))
    have h2 := h1.map (hits_gates s)
    exact (h2.congr (fun p => (pre_edge s t p.1 p.2).symm)).le (by omega)

/-! ## 4. Rich and Fan Expanders (Expand) -/

def sparse (I : Type) : ℕ := Nat.card I / 2 ^ 256

def richSize (I : Type) : ℕ := 2 ^ shield 520 * Nat.card I

def Rich (edges : Fin (richSize I) → I × I) : Prop :=
  ∀ a b, sparse I < pop a → sparse I < pop b →
    ∃ e, a (edges e).1 ∧ b (edges e).2

private lemma prob_bad [Finite I] [Nonempty I] (a b : I → Prop) :
    prob (fun edges : Fin (richSize I) → I × I =>
      sparse I < pop a ∧ sparse I < pop b ∧
      ∀ e, ¬ (a (edges e).1 ∧ b (edges e).2)) ≤ Real.exp (-8 * (Nat.card I : ℝ)) := by
  by_cases he : sparse I < pop a ∧ sparse I < pop b
  case neg =>
    rcases not_and_or.mp he with h | h <;>
      (simp only [h, false_and, and_false]
       simpa [prob, pop] using (Real.exp_pos (-8 * (Nat.card I : ℝ))).le)
  simp only [he.1, he.2, true_and]
  rw [prob_const (b := fun p : I × I => ¬ (a p.1 ∧ b p.2)), Nat.card_fin]
  let x := prob (fun p : I × I => a p.1 ∧ b p.2)
  calc
    (prob fun p : I × I => ¬ (a p.1 ∧ b p.2)) ^ richSize I ≤ Real.exp (-x) ^ richSize I := by
      apply pow_le_pow_left₀ (by unfold prob; positivity)
      rw [prob_not]
      change 1 - x ≤ _
      linarith [Real.add_one_le_exp (-x)]
    _ ≤ Real.exp (-8 * (Nat.card I : ℝ)) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      dsimp [x, prob, richSize]
      rw [pop_prod, Nat.card_prod, shield_eq]
      have hn : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
      have haN : Nat.card I < 2 ^ 256 * pop a := by
        have h1 : Nat.card I < 2 ^ 256 * (Nat.card I / 2 ^ 256 + 1) :=
          Nat.lt_mul_div_succ (Nat.card I) (by positivity)
        have h2 : Nat.card I / 2 ^ 256 + 1 ≤ pop a := he.1
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
      have hbN : Nat.card I < 2 ^ 256 * pop b := by
        have h1 : Nat.card I < 2 ^ 256 * (Nat.card I / 2 ^ 256 + 1) :=
          Nat.lt_mul_div_succ (Nat.card I) (by positivity)
        have h2 : Nat.card I / 2 ^ 256 + 1 ≤ pop b := he.2
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
      have haR : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ 256 * (pop a : ℝ) := by
        exact_mod_cast haN.le
      have hbR : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ 256 * (pop b : ℝ) := by
        exact_mod_cast hbN.le
      have hprod : (Nat.card I : ℝ) * (Nat.card I : ℝ) ≤
          (2 : ℝ) ^ 512 * ((pop a : ℝ) * (pop b : ℝ)) := by
        have hmul := mul_le_mul haR hbR hn.le (by positivity)
        have h512 : (2 : ℝ) ^ 256 * (2 : ℝ) ^ 256 = (2 : ℝ) ^ 512 := by rw [← pow_add]
        calc
          (Nat.card I : ℝ) * (Nat.card I : ℝ) ≤
              ((2 : ℝ) ^ 256 * (pop a : ℝ)) * ((2 : ℝ) ^ 256 * (pop b : ℝ)) := hmul
          _ = ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 256) * ((pop a : ℝ) * (pop b : ℝ)) := by ring
          _ = (2 : ℝ) ^ 512 * ((pop a : ℝ) * (pop b : ℝ)) := by rw [h512]
      have hdiv : (1 : ℝ) / (2 : ℝ) ^ 512 ≤
          ((pop a * pop b : ℕ) : ℝ) / ((Nat.card I * Nat.card I : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
        push_cast
        linarith
      have hcast : ((2 ^ 520 * Nat.card I : ℕ) : ℝ) = (2 : ℝ) ^ 520 * (Nat.card I : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have hstep : (2 : ℝ) ^ 520 * (Nat.card I : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 512) ≤
          (2 : ℝ) ^ 520 * (Nat.card I : ℝ) *
            (((pop a * pop b : ℕ) : ℝ) / ((Nat.card I * Nat.card I : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      have hsimp : (2 : ℝ) ^ 520 * (Nat.card I : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 512) =
          256 * (Nat.card I : ℝ) := by
        have h520 : (2 : ℝ) ^ 520 = 256 * (2 : ℝ) ^ 512 := by
          rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_add]
        rw [h520]
        field_simp
      linarith

lemma rich_exists [Finite I] : ∃ edges, @Rich I edges := by
  cases isEmpty_or_nonempty I
  · have z : Nat.card I = 0 := Nat.card_of_isEmpty
    have : richSize I = 0 := by simp [richSize, z]
    refine ⟨fun i => False.elim (by have := i.isLt; omega), ?_⟩
    intro a b ha
    have := pop_le a
    omega
  let bad (p : (I → Prop) × (I → Prop)) (edges : Fin (richSize I) → I × I) :=
    sparse I < pop p.1 ∧ sparse I < pop p.2 ∧
      ∀ e, ¬ (p.1 (edges e).1 ∧ p.2 (edges e).2)
  have hlt : prob (fun f => ∃ p, bad p f) < 1 := by
    refine lt_of_le_of_lt (prob_ex_le bad (fun p => prob_bad p.1 p.2)) ?_
    rw [Nat.card_prod, Nat.card_fun,
        show Nat.card Prop = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_prop]]
    push_cast
    have hpos : 0 < Nat.card I := Nat.card_pos
    have h4 : (4 : ℝ) * Real.exp (-8) < 1 := by
      have he : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 8)]
      linarith
    have hrew : (2 : ℝ) ^ Nat.card I * (2 : ℝ) ^ Nat.card I * Real.exp (-8 * (Nat.card I : ℝ)) =
        (4 * Real.exp (-8)) ^ Nat.card I := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h2 : (4 : ℝ) ^ Nat.card I = (2 : ℝ) ^ Nat.card I * (2 : ℝ) ^ Nat.card I := by
        rw [← mul_pow]; norm_num
      rw [h2]
      ring_nf
    rw [hrew]
    exact pow_lt_one₀ (by positivity) h4 hpos.ne'
  obtain ⟨f, hf⟩ := prob_lt hlt
  refine ⟨f, fun a b ha hb => ?_⟩
  by_contra h
  exact hf ⟨(a, b), ha, hb, not_exists.mp h⟩

def children (I : Type) : ℕ := Nat.card I / 2 ^ 100

def Fan (f : (I × Fin 16) → J) : Prop :=
  ∀ a : I → Prop, pop a ≤ sparse I →
    13 * pop a ≤ pop (hits f (fun e => a e.1))

private def dimBad (s : Fin (sparse I)) (f : (I × Fin 16) → J) : Prop :=
  ∃ p : {a : I → Prop // pop a = s.val + 1} × {b : J → Prop // pop b ≤ 13 * (s.val + 1)},
    ∀ e, p.1.val e.1 → p.2.val (f e)

private lemma sparse_rate (n m k : ℕ) (hm : m = n / 2 ^ 100)
    (hk : 0 < k) (hle : k ≤ n / 2 ^ 256) :
    ((4 * (n : ℝ) / k) ^ k * ((4 * (m : ℝ)) / (13 * k)) ^ (13 * k)) *
      ((13 * (k : ℝ)) / m) ^ (k * 16) ≤ (1 / 2) ^ k := by
  have hn_big : 2 ^ 256 ≤ n := by
    have : 1 ≤ n / 2 ^ 256 := le_trans hk hle
    exact (Nat.le_div_iff_mul_le (by positivity)).mp this |>.trans_eq' (by simp)
  have hm_big : 2 ^ 156 ≤ m := by
    rw [hm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hpow : 2 ^ 156 * 2 ^ 100 = 2 ^ 256 := by norm_num
      omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by positivity) hm_big
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ 101 * m := by
    have h1 : n < 2 ^ 100 * (m + 1) := by
      rw [hm]; exact Nat.lt_mul_div_succ n (by positivity)
    have h2 : m + 1 ≤ 2 * m := by omega
    have h3 : n ≤ 2 ^ 101 * m := by
      have : 2 ^ 100 * (2 * m) = 2 ^ 101 * m := by ring
      have : n < 2 ^ 100 * (2 * m) := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
      omega
    exact_mod_cast h3
  have hk_le : (k : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ 155 := by
    have h1 : 2 ^ 256 * k ≤ n := by
      have := (Nat.le_div_iff_mul_le (by positivity)).mp hle
      linarith
    have h2 : (2 : ℝ) ^ 256 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [le_div_iff₀ (by positivity)]
    have h3 : (2 : ℝ) ^ 256 * (k : ℝ) ≤ (2 : ℝ) ^ 101 * (m : ℝ) := h2.trans hn_le
    linarith
  rw [mul_comm k 16, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hbase : (4 * (n : ℝ) / k) * ((4 * (m : ℝ)) / (13 * k)) ^ 13 * ((13 * (k : ℝ)) / m) ^ 16 =
      (4 : ℝ) ^ 14 * (13 : ℝ) ^ 3 * ((n : ℝ) * (k : ℝ) ^ 2) / (m : ℝ) ^ 3 := by
    field_simp [hk_pos.ne', hm_pos.ne']
  rw [hbase, div_le_iff₀ (pow_pos hm_pos 3)]
  have hk2 : (k : ℝ) ^ 2 ≤ ((m : ℝ) / (2 : ℝ) ^ 155) ^ 2 :=
    pow_le_pow_left₀ hk_pos.le hk_le 2
  have hnk : (n : ℝ) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ 101 * (m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ 155) ^ 2 :=
    mul_le_mul hn_le hk2 (sq_nonneg _) (by positivity)
  have hcalc : (4 : ℝ) ^ 14 * (13 : ℝ) ^ 3 * ((2 : ℝ) ^ 101 * (m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ 155) ^ 2)
      ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 3 := by
    have hconst : (4 : ℝ) ^ 14 * (13 : ℝ) ^ 3 * (2 : ℝ) ^ 101 / ((2 : ℝ) ^ 155) ^ 2 ≤ 1 / 2 := by
      norm_num
    have hrew : (4 : ℝ) ^ 14 * (13 : ℝ) ^ 3 * ((2 : ℝ) ^ 101 * (m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ 155) ^ 2) =
        ((4 : ℝ) ^ 14 * (13 : ℝ) ^ 3 * (2 : ℝ) ^ 101 / ((2 : ℝ) ^ 155) ^ 2) * (m : ℝ) ^ 3 := by
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hconst (pow_nonneg hm_pos.le 3)
  exact (mul_le_mul_of_nonneg_left hnk (by positivity)).trans hcalc

private lemma dimBad_prob [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I)
    (s : Fin (sparse I)) :
    prob (dimBad (J := J) s) ≤ (1 / 2) ^ (s.val + 1) := by
  let k := s.val + 1
  have hle : k ≤ sparse I := s.isLt
  have hkn : k ≤ Nat.card I := hle.trans (Nat.div_le_self _ _)
  have hkJ : 13 * k ≤ Nat.card J := by
    rw [hm, children]
    have h1 : 2 ^ 256 * k ≤ Nat.card I := by
      have := (Nat.le_div_iff_mul_le (by positivity)).mp hle
      linarith
    have h2 : 13 * k * 2 ^ 100 ≤ 2 ^ 256 * k := by
      have : 13 * 2 ^ 100 ≤ 2 ^ 256 := by norm_num
      nlinarith
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (h2.trans h1)
  apply le_trans _ (sparse_rate (Nat.card I) (Nat.card J) k hm (by omega) hle)
  unfold dimBad
  apply le_trans (prob_ex_le _ (b := ((13 * (k : ℝ)) / (Nat.card J)) ^ (k * 16)) ?_)
  · rw [Nat.card_prod, Nat.cast_mul]
    gcongr
    · exact card_masks _ k (fun _ h => le_of_eq h) (by omega) hkn
    · have := card_masks (fun b : J → Prop => pop b ≤ 13 * k) (13 * k) (fun _ h => h)
        (by omega) hkJ
      push_cast at this
      exact this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp
    rw [prob_cut (fun e : I × Fin 16 => a e.1) b, pop_lift, ha, Nat.card_fin]
    unfold prob
    gcongr
    exact_mod_cast hb

lemma fan_exists [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I) :
    ∃ f, @Fan I J f := by
  have h : prob (fun f => ∃ s, @dimBad I J s f) < 1 := by
    refine lt_of_le_of_lt ((prob_ex _).trans (Finset.sum_le_sum (fun s _ => dimBad_prob hm s))) ?_
    rw [Fin.sum_univ_eq_sum_range (f := fun k => (1 / 2 : ℝ) ^ (k + 1))]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ sparse I := by positivity
    have hcalc : ((1 / 2 : ℝ) ^ sparse I - 1) / (1 / 2 - 1) * (1 / 2) =
        1 - (1 / 2 : ℝ) ^ sparse I := by ring
    linarith
  obtain ⟨f, hf⟩ := prob_lt h
  refine ⟨f, fun a ha => ?_⟩
  by_contra! bad
  let s : Fin (sparse I) := ⟨pop a - 1, by omega⟩
  have hs : pop a = s.val + 1 := by dsimp [s]; omega
  apply hf
  exact ⟨s, (⟨a, hs⟩, ⟨hits f (fun e => a e.1), by rw [← hs]; exact bad.le⟩),
    fun e h => ⟨e, rfl, h⟩⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
