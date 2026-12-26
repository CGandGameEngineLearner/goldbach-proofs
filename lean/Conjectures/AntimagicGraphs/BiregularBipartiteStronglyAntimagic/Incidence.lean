import Mathlib

/-!
A bipartite incidence structure for formalizing Yunfei Li,
Strongly antimagic biregular bipartite graphs, Hexagon 2612.07538v1.
https://hexagonmath.org/2612.07538v1
-/
namespace BAM

open Finset
structure Board (X Y E : Type) [Fintype E] [DecidableEq X] [DecidableEq Y] (s t : ℕ) where
  L : E → X
  R : E → Y
  inj : ∀ ⦃i j : E⦄, L i = L j → R i = R j → i = j
  left_deg : ∀ x : X, (univ.filter (fun i : E => L i = x)).card = s
  right_deg : ∀ y : Y, (univ.filter (fun i : E => R i = y)).card = t

namespace Board

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t : ℕ}
    (B : Board X Y E s t)

def Good (f : E → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card E)) ∧
  Function.Injective (fun x => ∑ i with B.L i = x, f i) ∧
  Function.Injective (fun y => ∑ i with B.R i = y, f i) ∧
  ∀ x y, (∑ i with B.L i = x, f i) < (∑ i with B.R i = y, f i)

def Solved := ∃ f, B.Good f

include B
theorem card_left : Fintype.card E = Fintype.card X * s := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := B.L) (fun _ _ => mem_univ _)
  simpa only [B.left_deg,sum_const,smul_eq_mul,card_univ] using h

theorem card_right : Fintype.card E = Fintype.card Y * t := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := B.R) (fun _ _ => mem_univ _)
  simpa only [B.right_deg,sum_const,smul_eq_mul,card_univ] using h

end Board
end BAM

/-!
A balanced system of representatives by Hall's theorem. The statements count
incidences explicitly and allow both loops and parallel edges in applications.
-/

namespace BAM.Far
open Finset
variable {H A V : Type} [Fintype H] [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]

omit [Fintype A] in
lemma fiber_count (f : H → A) (d : ℕ)
    (hf : ∀ x, (univ.filter (fun i => f i = x)).card = d) (S : Finset A) :
    (univ.filter (fun i => f i ∈ S)).card = S.card * d := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat (fun x _ => hf x)

lemma fiber_total (f : H → A) (d : ℕ)
    (hf : ∀ x, (univ.filter (fun i => f i = x)).card = d) :
    Fintype.card H = Fintype.card A * d := by
  simpa using fiber_count f d hf univ

omit [Fintype A] in
lemma fiber_of_pair {I : Type} [Fintype I] (f : H → A) (g : H → I)
    (hb : Function.Bijective (fun e => (f e, g e))) (x : A) :
    (univ.filter (fun i => f i = x)).card = Fintype.card I := by
  rw [← card_univ]
  refine card_bij (fun i _ => g i) (fun i _ => mem_univ _) ?_ ?_
  · intro i hi j hj h
    exact hb.1 (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h)
  · intro k _
    obtain ⟨i, hi⟩ := hb.2 (x,k)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hi⟩, congrArg Prod.snd hi⟩

lemma balanced_section (a : H → A) (u : H → V) (d k : ℕ) (hd : 0 < d)
    (ha : ∀ x, (univ.filter (fun e => a e = x)).card = d)
    (hu : ∀ v, (univ.filter (fun e => u e = v)).card = d*k) :
    ∃ m : A → H, (∀ x, a (m x) = x) ∧
      ∀ v, (univ.filter (fun x => u (m x) = v)).card = k := by
  classical
  let N := fun x => (univ.filter (fun e => a e = x)).image u
  let M := fun x => N x ×ˢ (univ : Finset (Fin k))
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion M).card := by
    intro S
    let U := S.biUnion N
    have hs : univ.filter (fun e => a e ∈ S) ⊆ univ.filter (fun e => u e ∈ U) := by
      intro e he
      refine mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨a e, (mem_filter.mp he).2, ?_⟩⟩
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hm : U ×ˢ (univ : Finset (Fin k)) ⊆ S.biUnion M := by
      intro z hz
      obtain ⟨hu', hi⟩ := mem_product.mp hz
      obtain ⟨x, hx, hx'⟩ := mem_biUnion.mp hu'
      exact mem_biUnion.mpr ⟨x, hx, mem_product.mpr ⟨hx', hi⟩⟩
    refine le_trans ?_ (card_le_card hm)
    rw [card_product, card_univ, Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ hd
    have he := card_le_card hs
    rw [fiber_count a d ha, fiber_count u (d*k) hu] at he
    simpa only [Nat.mul_assoc, Nat.mul_comm d k] using he
  obtain ⟨g, hg, hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  have hg' : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hg, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [← fiber_total a d ha, fiber_total u _ hu, Nat.mul_assoc, Nat.mul_comm d k]
  have hmem (x) : ∃ e, a e = x ∧ u e = (g x).1 := by
    obtain ⟨e, he, he'⟩ := mem_image.mp (mem_product.mp (hn x)).1
    exact ⟨e, (mem_filter.mp he).2, he'⟩
  choose m hm hu' using hmem
  refine ⟨m, hm, fun v => ?_⟩
  have hpair : Function.Bijective (fun x => (u (m x), (g x).2)) := by
    simp_rw [hu']
    exact hg'
  simpa only [Fintype.card_fin] using
    fiber_of_pair (fun x => u (m x)) (fun x => (g x).2) hpair v

omit [Fintype A] [Fintype V] [DecidableEq A] in
lemma subtype_fiber (s : Finset A) (g : A → V) (v : V) :
    (univ.filter (fun x : s => g x = v)).card =
    (s.filter (fun x => g x = v)).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hs, h⟩ := mem_filter.mp hx
    exact ⟨⟨x, hs⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

lemma residual_count (g : H → V) [DecidableEq H] (m : A → H) (hm : Function.Injective m)
    (d k : ℕ) (hg : ∀ v, (univ.filter (fun e => g e = v)).card = d+k)
    (h : ∀ v, (univ.filter (fun x => g (m x) = v)).card = k) (v : V) :
    (univ.filter (fun e : ↥(univ.image m)ᶜ => g e = v)).card = d := by
  let S := univ.image m
  have hsm : (S.filter (fun e => g e = v)).card = k := by
    rw [← h v]
    symm
    exact card_bij (fun x _ => m x)
      (fun x hx => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ e => hm e) (by
        intro e he
        obtain ⟨hes, hev⟩ := mem_filter.mp he
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hes
        exact ⟨x, mem_filter.mpr ⟨hx, hev⟩, rfl⟩)
  have hpart : (Sᶜ.filter (fun e => g e = v)).card +
      (S.filter (fun e => g e = v)).card = d+k := by
    rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (show Disjoint Sᶜ S from disjoint_left.mpr (fun _ he => mem_compl.mp he))),
      ← filter_union, show Sᶜ ∪ S = univ by simp, hg]
  rw [subtype_fiber]
  change (Sᶜ.filter _).card = _
  omega

end BAM.Far

namespace BAM
open Finset

namespace Far
variable {A H V : Type} [Fintype A] [Fintype H] [Fintype V]
    [DecidableEq V] [DecidableEq H]

def extend_color {d : ℕ} (m : A → H)
    (j : ↥(univ.image m)ᶜ → Fin d) (e : H) : Fin (d + 1) :=
  if h : e ∈ (univ.image m)ᶜ then (j ⟨e, h⟩).succ else 0

lemma extend_factor (g : H → V) (m : A → H) (d : ℕ)
    (hg : ∀ v, (univ.filter (fun e => g e = v)).card = d + 1)
    (hm : ∀ v, (univ.filter (fun x => g (m x) = v)).card = 1)
    (j : ↥(univ.image m)ᶜ → Fin d)
    (hj : Function.Bijective (fun e : ↥(univ.image m)ᶜ => (g e, j e))) :
    Function.Bijective (fun e => (g e, extend_color m j e)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_fin, fiber_total g _ hg]⟩
  rintro ⟨v, k⟩
  cases k using Fin.cases with
  | zero =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (univ.filter (fun x => g (m x) = v)).card by
      rw [hm]; decide)
    have he : m x ∉ (univ.image m)ᶜ :=
      fun h => (mem_compl.mp h) (mem_image_of_mem m (mem_univ _))
    exact ⟨m x, Prod.ext (mem_filter.mp hx).2 (by simp [extend_color, he])⟩
  | succ k =>
    obtain ⟨e, he⟩ := hj.2 (v,k)
    have h1 : g e = v := congrArg Prod.fst he
    have h2 : j e = k := congrArg Prod.snd he
    exact ⟨e, Prod.ext h1 (by simp [extend_color, e.property, h2])⟩

end Far

open Far

/-- Decompose a regular bipartite multigraph into perfect matchings. -/
theorem regular_factors {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : A → X) (g : A → Y) (d : ℕ)
    (hf : ∀ x, (univ.filter (fun e => f e = x)).card = d)
    (hg : ∀ y, (univ.filter (fun e => g e = y)).card = d) :
    ∃ j : A → Fin d, Function.Bijective (fun e => (f e, j e)) ∧
      Function.Bijective (fun e => (g e, j e)) := by
  classical
  induction d generalizing A with
  | zero =>
    have h0 : IsEmpty A := Fintype.card_eq_zero_iff.mp (by rw [fiber_total f _ hf, Nat.mul_zero])
    let j : A → Fin 0 := isEmptyElim
    exact ⟨j, ⟨fun e => isEmptyElim e, fun e => Fin.elim0 e.2⟩, ⟨fun e => isEmptyElim e, fun e => Fin.elim0 e.2⟩⟩
  | succ d ih =>
    obtain ⟨m, hm, hm'⟩ := balanced_section f g (d+1) 1 (by omega) hf
      (fun y => by rw [hg, Nat.mul_one])
    have hi : Function.Injective m := Function.LeftInverse.injective hm
    have hm'' (x : X) : (univ.filter (fun z => f (m z) = x)).card = 1 := by
      rw [card_filter]; simp [hm]
    obtain ⟨j, hjf, hjg⟩ := ih (fun e : ↥(univ.image m)ᶜ => f e) (fun e => g e)
      (residual_count f m hi d 1 hf hm'') (residual_count g m hi d 1 hg hm')
    exact ⟨extend_color m j, extend_factor f m d hf hm'' j hjf, extend_factor g m d hg hm' j hjg⟩

end BAM

namespace BAM
open Finset

namespace Far
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]

lemma dummy_count (n : V → ℕ) (v : V) :
    (univ.filter (fun e : Σ z, Fin (n z) => e.1 = v)).card = n v := by
  rw [card_filter, Fintype.sum_sigma]
  trans ∑ z : V, if z = v then n v else 0
  · refine sum_congr rfl fun z _ => ?_
    by_cases h : z = v <;> simp [h]
  · simp

lemma sum_fiber {B : Type} [Fintype B] (f : A → V) (g : B → V) (v : V) :
    (univ.filter (fun e => Sum.elim f g e = v)).card =
      (univ.filter (fun i => f i = v)).card + (univ.filter (fun i => g i = v)).card := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]
  rfl

end Far

open Far

theorem bip_factors {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : A → X) (g : A → Y) (d : ℕ)
    (hf : ∀ x, (univ.filter (fun e => f e = x)).card ≤ d)
    (hg : ∀ y, (univ.filter (fun e => g e = y)).card ≤ d) :
    ∃ j : A → Fin d, Function.Injective (fun e => (f e, j e)) ∧
      Function.Injective (fun e => (g e, j e)) := by
  let deg : X ⊕ Y → ℕ := Sum.elim
    (fun x => (univ.filter (fun e => f e = x)).card)
    (fun y => (univ.filter (fun e => g e = y)).card)
  let p : A ⊕ A → X ⊕ Y := Sum.elim (fun e => .inl (f e)) (fun e => .inr (g e))
  let q : A ⊕ A → X ⊕ Y := Sum.elim (fun e => .inr (g e)) (fun e => .inl (f e))
  have hp (v) : (univ.filter (fun e => p e = v)).card = deg v := by
    unfold p
    rw [sum_fiber]
    cases v <;> simp [deg]
  have hq (v) : (univ.filter (fun e => q e = v)).card = deg v := by
    unfold q
    rw [sum_fiber]
    cases v <;> simp [deg]
  let n := fun v => d - deg v
  let r : (Σ v, Fin (n v)) → X ⊕ Y := Sigma.fst
  have hu (l : A ⊕ A → X ⊕ Y) (hl : ∀ v, (univ.filter (fun e => l e = v)).card = deg v)
      (v) : (univ.filter (fun e => Sum.elim l r e = v)).card = d := by
    have hdeg : deg v ≤ d := by cases v with
      | inl x => exact hf x
      | inr y => exact hg y
    rw [sum_fiber, hl, show (univ.filter (fun e => r e = v)).card = n v from dummy_count n v]
    unfold n; omega
  obtain ⟨j, hj, hk⟩ := regular_factors (Sum.elim p r) (Sum.elim q r) d (hu p hp) (hu q hq)
  let t : A → Fin d := fun e => j (.inl (.inl e))
  refine ⟨t, ?_, ?_⟩
  · intro e e' he
    have hf' : f e = f e' := congrArg Prod.fst he
    have ht : j (.inl (.inl e)) = j (.inl (.inl e')) := congrArg Prod.snd he
    exact Sum.inl.inj (Sum.inl.inj (hj.1 (a₁ := .inl (.inl e)) (a₂ := .inl (.inl e'))
      (Prod.ext (congrArg Sum.inl hf') ht)))
  · intro e e' he
    have hg' : g e = g e' := congrArg Prod.fst he
    have ht : j (.inl (.inl e)) = j (.inl (.inl e')) := congrArg Prod.snd he
    exact Sum.inl.inj (Sum.inl.inj (hk.1 (a₁ := .inl (.inl e)) (a₂ := .inl (.inl e'))
      (Prod.ext (congrArg Sum.inr hg') ht)))

end BAM

namespace BAM
open Finset Far

/-- Orient an even regular multigraph and decompose it into directed two-factors.
Here H indexes half-edges, A edges, and V vertices. The flag distinguishes heads
from tails, and the factor index is constant along each edge. -/
theorem even_factors {H A V : Type} [Fintype H] [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]
    (a : H → A) (u : H → V) (d : ℕ)
    (ha : ∀ x, (univ.filter (fun e => a e = x)).card = 2)
    (hu : ∀ v, (univ.filter (fun e => u e = v)).card = 2*d) :
    ∃ j : H → Fin d, ∃ b : H → Bool,
      Function.Bijective (fun e => (a e, b e)) ∧
      Function.Bijective (fun e => (u e, j e, b e)) ∧
      ∀ e e', a e = a e' → j e = j e' := by
  classical
  obtain ⟨m, hm, hm'⟩ := balanced_section a u 2 d (by decide) ha hu
  have hi : Function.Injective m := Function.LeftInverse.injective hm
  let U := (univ.image m)ᶜ
  let g := fun e : U => a e
  have h1 : ∀ x, (univ.filter (fun e : U => g e = x)).card = 1 :=
    residual_count a m hi 1 1 ha (by intro x; rw [card_filter]; simp [hm])
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro x
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (univ.filter (fun e => g e = x)).card by
        rw [h1]; decide)
      exact ⟨e, (mem_filter.mp he).2⟩
    · rw [fiber_total g 1 h1, Nat.mul_one]
  let n : A ≃ U := (Equiv.ofBijective g hg).symm
  have hn (x : A) : a (n x) = x := (Equiv.ofBijective g hg).apply_symm_apply _
  have hn' (v : V) : (univ.filter (fun x => u (n x) = v)).card = d := by
    have hr := residual_count u m hi d d (fun v => by rw [hu, two_mul]) hm' v
    rw [← hr]
    exact card_bijective n n.bijective (by intro x; simp only [mem_filter, mem_univ])
  obtain ⟨c, hf, hc⟩ := regular_factors (fun x => u (m x)) (fun x => u (n x)) d hm' hn'
  let b := fun e => decide (e ∈ U)
  have hb (x) : b (m x) = false := by
    have h : m x ∉ U := fun h => (mem_compl.mp h) (mem_image_of_mem m (mem_univ _))
    simp only [b, decide_eq_false h]
  have hb' (x) : b (n x) = true := decide_eq_true (n x).property
  refine ⟨fun e => c (a e), b, ?_, ?_, fun _ _ h => congrArg c h⟩
  · apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by rw [fiber_total a _ ha, Fintype.card_prod, Fintype.card_bool]⟩
    rintro ⟨x, k⟩
    cases k with
    | false => exact ⟨m x, Prod.ext (hm _) (hb _)⟩
    | true => exact ⟨n x, Prod.ext (hn _) (hb' _)⟩
  · apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨v,j,k⟩
      cases k with
      | false =>
        obtain ⟨x, hx⟩ := hf.2 (v,j)
        have h1' : u (m x) = v := congrArg Prod.fst hx
        have h2' : c x = j := congrArg Prod.snd hx
        exact ⟨m x, by simp only [h1', hm, h2', hb]⟩
      | true =>
        obtain ⟨x, hx⟩ := hc.2 (v,j)
        have h1' : u (n x) = v := congrArg Prod.fst hx
        have h2' : c x = j := congrArg Prod.snd hx
        exact ⟨n x, by simp only [h1', hn, h2', hb']⟩
    · rw [fiber_total u _ hu, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, Nat.mul_comm 2 d]

end BAM

namespace BAM
open Finset

theorem bij_labels {E : Type} [Fintype E] {f : E → ℕ} (h : Function.Injective f)
    (hr : ∀ e, 1 ≤ f e ∧ f e ≤ Fintype.card E) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card E)) := by
  have he : univ.image f = Icc 1 (Fintype.card E) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨y, _, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr (hr y)
    · simp [card_image_of_injective _ h,Nat.card_Icc]
  refine ⟨fun y _ => hr y, Set.injOn_univ.mpr h, ?_⟩
  intro n hn
  obtain ⟨y, _, rfl⟩ := mem_image.mp (he.symm ▸ mem_Icc.mpr hn : n ∈ univ.image f)
  exact ⟨y, Set.mem_univ _, rfl⟩

namespace Board

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

theorem two_row {a b : E} (hne : a ≠ b) {x : X} (ha : B.L a = x) (hb : B.L b = x) :
    univ.filter (fun e => B.L e = x) = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro e h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [ha,hb]
  · rw [B.left_deg,card_pair hne]

theorem exists_two (x : X) : ∃ a b, a ≠ b ∧ B.L a = x ∧ B.L b = x := by
  obtain ⟨a,b,ne,he⟩ := card_eq_two.mp (B.left_deg x)
  have h (i : E) (hi : i ∈ ({a,b} : Finset E)) : B.L i = x :=
    (mem_filter.mp (show i ∈ univ.filter (fun e => B.L e = x) by rw [he]; exact hi)).2
  exact ⟨a,b,ne,h a (by simp),h b (by simp)⟩

end Board
end BAM

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

theorem other_end (e : E) : ∃ i, B.L i = B.L e ∧ i ≠ e := by
  obtain ⟨a,b,ne,ha,hb⟩ := B.exists_two (B.L e)
  by_cases h : a = e
  · exact ⟨b,hb,h ▸ ne.symm⟩
  · exact ⟨a,ha,h⟩

noncomputable def mate (e : E) := Classical.choose (B.other_end e)

theorem mateL (e : E) : B.L (B.mate e) = B.L e := (Classical.choose_spec (B.other_end e)).1

theorem mate_ne (e : E) : B.mate e ≠ e := (Classical.choose_spec (B.other_end e)).2

theorem mateR (e : E) : B.R (B.mate e) ≠ B.R e :=
  fun h => B.mate_ne e (B.inj (B.mateL e) h)

theorem pair_mate (e : E) : univ.filter (fun i => B.L i = B.L e) = {e,B.mate e} :=
  B.two_row (B.mate_ne e).symm rfl (B.mateL e)

theorem eq_or_mate {a b : E} (h : B.L a = B.L b) : a = b ∨ a = B.mate b := by
  have hm : a ∈ univ.filter (fun i => B.L i = B.L b) := mem_filter.mpr ⟨mem_univ _,h⟩
  simpa [B.pair_mate b] using hm

theorem mate_inv : Function.Involutive B.mate := by
  intro e
  exact (B.eq_or_mate ((B.mateL _).trans (B.mateL e))).resolve_right (B.mate_ne _)

theorem mate_bij : Function.Bijective B.mate := B.mate_inv.bijective

def Matching (M : Finset X) : Prop :=
  ∀ ⦃a b : E⦄, B.L a ∈ M → B.L b ∈ M → B.R a = B.R b → a = b

def MaxMatch (M : Finset X) : Prop :=
  B.Matching M ∧ ∀ N, B.Matching N → N.card ≤ M.card

theorem choose_match : ∃ M, B.MaxMatch M := by
  classical
  obtain ⟨M,h,hmax⟩ := exists_max_image (univ.filter B.Matching) Finset.card
    ⟨∅,by simp [Matching]⟩
  exact ⟨M,(mem_filter.mp h).2,fun N hn => hmax N (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩

def Free (M : Finset X) (y : Y) := ∀ e, B.R e = y → B.L e ∉ M

variable {B} {M : Finset X}

theorem Free.mono {y : Y} {N : Finset X} (h : B.Free M y) (hN : N ⊆ M) : B.Free N y :=
  fun a ha hmem => h a ha (hN hmem)

theorem Matching.grow (h : B.Matching M) {e : E} (ha : B.Free M (B.R e))
    (hb : B.Free M (B.R (B.mate e))) : B.Matching (insert (B.L e) M) := by
  have aux {a b : E} (he : B.L a = B.L e) (hmem : B.L b ∈ M)
      (hr : B.R a = B.R b) : False := by
    rcases B.eq_or_mate he with rfl|h
    · exact ha b hr.symm hmem
    · exact hb b (hr.symm.trans (congrArg B.R h)) hmem
  intro a b aM bM he
  rcases mem_insert.mp aM with aM|aM <;> rcases mem_insert.mp bM with bM|bM
  · exact B.inj (aM.trans bM.symm) he
  · exact (aux aM bM he).elim
  · exact (aux bM aM he.symm).elim
  · exact h aM bM he

theorem MaxMatch.block (hm : B.MaxMatch M) (e : E) (h : B.Free M (B.R e)) :
    ¬ B.Free M (B.R (B.mate e)) := by
  intro h'
  have hc := hm.2 _ (hm.1.grow h h')
  rw [card_insert_of_notMem (h e rfl)] at hc
  omega

theorem MaxMatch.augment (hm : B.MaxMatch M) {a b e f : E} (hx : B.L a ∈ M)
    (hab : B.L a = B.L b) (hne : B.R a ≠ B.R b)
    (he : B.R e = B.R a) (hf : B.R f = B.R b)
    (u : B.Free M (B.R (B.mate e))) (v : B.Free M (B.R (B.mate f))) :
    B.R (B.mate e) = B.R (B.mate f) := by
  by_contra hn
  let N := M.erase (B.L a)
  have hN : N ⊆ M := erase_subset _ _
  have ea : B.Free N (B.R e) := by
    intro i hi hn
    exact (mem_erase.mp hn).1 (congrArg B.L (hm.1 (hN hn) hx (hi.trans he)))
  have fb : B.Free N (B.R f) := by
    intro i hi hn
    have hbx : B.L b ∈ M := hab ▸ hx
    exact (mem_erase.mp hn).1 ((congrArg B.L (hm.1 (hN hn) hbx (hi.trans hf))).trans hab.symm)
  have mn : B.Matching N := fun _ _ hi hj => hm.1 (hN hi) (hN hj)
  have g := mn.grow ea (u.mono hN)
  have fg : B.Free (insert (B.L e) N) (B.R f) := by
    intro i hi hm
    rcases mem_insert.mp hm with h|h
    · rcases B.eq_or_mate h with h|h
      · exact hne (he.symm.trans (((congrArg B.R h).symm.trans hi).trans hf))
      · exact u b (hf.symm.trans (hi.symm.trans (congrArg B.R h))) (hab ▸ hx)
    · exact fb i hi h
  have vg : B.Free (insert (B.L e) N) (B.R (B.mate f)) := by
    intro i hi hm
    rcases mem_insert.mp hm with h|h
    · rcases B.eq_or_mate h with h|h
      · exact v a (he.symm.trans ((congrArg B.R h).symm.trans hi)) hx
      · exact hn ((congrArg B.R h).symm.trans hi)
    · exact v i hi (hN h)
  have hc := hm.2 _ (g.grow fg vg)
  have hpos : 0 < M.card := card_pos.mpr ⟨_,hx⟩
  rw [card_insert_of_notMem (fg f rfl),card_insert_of_notMem (ea e rfl)] at hc
  unfold N at hc
  rw [card_erase_of_mem hx] at hc
  omega

end BAM.Board
