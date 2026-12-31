import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace GK07

open Finset

def base (m i : ℕ) := 2^i * (20*m)
def near (m b x : ℕ) : Prop := b ≤ x ∧ x < b + m
def band (m b x : ℕ) : Prop := b + m ≤ x ∧ x < b + 6*m
def lo (m i : ℕ) := m + i
def hi (m i : ℕ) := 5*m - i
def shift (P : Finset ℕ) (j : ℕ) := P.image (fun x => x + j)
def W (P : Finset ℕ) (m i : ℕ) := shift P (lo m i) ∪ shift P (hi m i)
def Q (P : Finset ℕ) (m : ℕ) := shift P (6*m)
def E (P : Finset ℕ) (m : ℕ) := (range m).biUnion (W P m)

noncomputable def M (P : Finset ℕ) (m d x : ℕ) : ℝ :=
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   (((Q P m).filter fun q => Nat.dist q x = d).card:ℝ)
def valid (P : Finset ℕ) (m n : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ E P m, 0 ≤ w x ∧ w x ≤ 1) ∧
  (∀ d ∈ Icc 1 n, ∑ x ∈ E P m, M P m d x * w x = 0)
def ok (m k : ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ i ∈ range m, 0 ≤ t i) ∧
  (∀ S ⊆ range m, S.card = k → ∑ i ∈ S, t i ≤ 1)
def reprW (P : Finset ℕ) (m : ℕ) (w t : ℕ → ℝ) : Prop :=
  ∀ x ∈ E P m, w x = ∑ i ∈ range m, if x ∈ W P m i then t i else 0

end GK07

namespace GK07
open Finset

def slab (P : Finset ℕ) (m j : ℕ) :=
  P.filter (fun p => base m j ≤ p ∧ p < base m j + m)

structure Design (P : Finset ℕ) (m k r : ℕ) : Prop where
  hm : 0 < m
  hk : k < m
  place : ∀ p ∈ P, ∃ j ≤ r+2, near m (base m j) p
  anchor : ∀ j, r ≤ j → j ≤ r+2 → base m j ∈ P
  sole : ∀ j, r ≤ j → j ≤ r+2 → ∀ p ∈ P, near m (base m j) p → p = base m j
  cap : ∀ j, (slab P m j).card ≤ k
  full : ∀ S ⊆ range m, S.card = k → ∃ x ∈ E P m, ∀ i ∈ S, x ∈ W P m i

lemma base_order {m i j : ℕ} (h : i < j) : base m i + 20*m ≤ base m j := by
  have h₂ : 2^i + 1 ≤ (2:ℕ)^j := by
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at h₁
    have : 0 < (2:ℕ)^i := by positivity
    omega
  simpa only [base, Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right (20*m) h₂

lemma bases_unique {m i j x : ℕ} (hi : base m i ≤ x) (hi' : x < base m i + 10*m)
    (hj : base m j ≤ x) (hj' : x < base m j + 10*m) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := base_order (m := m) h
    omega
  · exact h
  · have := base_order (m := m) h
    omega

variable {P : Finset ℕ} {m k r : ℕ}

lemma flattenW {i x : ℕ} : x ∈ W P m i ↔
    ∃ p ∈ P, (x = p + lo m i ∨ x = p + hi m i) := by
  simp only [W, shift, mem_union, mem_image]
  constructor
  · rintro (⟨p,hp,h⟩|⟨p,hp,h⟩)
    · exact ⟨p,hp,Or.inl h.symm⟩
    · exact ⟨p,hp,Or.inr h.symm⟩
  · rintro ⟨p,hp,h|h⟩
    · exact Or.inl ⟨p,hp,h.symm⟩
    · exact Or.inr ⟨p,hp,h.symm⟩

end GK07

namespace GK07
open Finset

theorem build (m k : ℕ) (hk : 2 ≤ k) (hl : k < m) :
    ∃ P : Finset ℕ, ∃ r : ℕ, Design P m k r := by
  let R := powersetCard k (range m)
  let r := R.card
  let e : R ≃ Fin r := R.equivFin
  let block := fun j : ℕ =>
    if h : j < r then
      (e.symm ⟨j,h⟩).val.image (fun i => base m j + (m-1-i))
    else {base m j}
  let P := (range (r+3)).biUnion block
  have loc (j p : ℕ) (hp : p ∈ block j) : near m (base m j) p := by
    unfold block at hp
    split at hp
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      unfold near
      omega
    · obtain rfl := mem_singleton.mp hp
      unfold near
      omega
  have identify (j p : ℕ) (hp : p ∈ P) (hn : near m (base m j) p) :
      p ∈ block j := by
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
    obtain ⟨ha₁, ha₂⟩ := loc a p ha
    obtain ⟨hj₁, hj₂⟩ := hn
    have eq : a = j := bases_unique ha₁ (by omega) hj₁ (by omega)
    exact eq ▸ ha
  refine ⟨P, r, by omega, hl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hp
    exact ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), loc j p h⟩
  · intro j hr hj
    refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩
    simp [block, not_lt.mpr hr]
  · intro j hr _ p hp hn
    have hb := identify j p hp hn
    simpa [block, not_lt.mpr hr] using hb
  · intro j
    have sub : slab P m j ⊆ block j := by
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      exact identify j p h₁ h₂
    refine (card_le_card sub).trans ?_
    unfold block
    split
    · next hj =>
        have he : (e.symm ⟨j,hj⟩).val ∈ powersetCard k (range m) :=
          (e.symm ⟨j,hj⟩).property
        exact card_image_le.trans (mem_powersetCard.mp he).2.le
    · rw [card_singleton]
      omega
  · intro S hS hcard
    let v : R := ⟨S, mem_powersetCard.mpr ⟨hS,hcard⟩⟩
    let j := (e v).val
    have hj : j < r := (e v).isLt
    have hblock : block j = S.image (fun i => base m j + (m-1-i)) := by
      rw [show block j = (e.symm (e v)).val.image (fun i => base m j + (m-1-i)) from
        dite_eq_left hj, e.symm_apply_apply]
    let x := base m j + (2*m-1)
    have covered (i : ℕ) (hi : i ∈ S) : x ∈ W P m i := by
      have him := mem_range.mp (hS hi)
      refine flattenW.mpr ⟨base m j + (m-1-i), ?_, Or.inl ?_⟩
      · refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩
        rw [hblock]
        exact mem_image_of_mem _ hi
      · unfold x lo
        omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨x, mem_biUnion.mpr ⟨i,hS hi,covered i hi⟩, covered⟩

end GK07

namespace GK07

open Finset

variable {P : Finset ℕ} {m k r : ℕ}

private lemma within_band (D : Design P m k r) {p q u v : ℕ}
    (hp : p ∈ P) (hq : q ∈ P) (hu : u ≤ 6*m) (hv : v ≤ 6*m)
    (he : p+u = q+v) : p < q+m ∧ q < p+m := by
  obtain ⟨i, _, hi⟩ := D.place p hp
  obtain ⟨j, _, hj⟩ := D.place q hq
  unfold near at hi hj
  have heq : i = j :=
    bases_unique (x := p+u) (m := m) (by omega) (by omega) (by omega) (by omega)
  subst j
  omega

theorem Design.bounds {P : Finset ℕ} {m k r : ℕ} (D : Design P m k r) :
    ∃ n : ℕ, base m (r+2) ≤ n ∧ P ∪ Q P m ∪ E P m ⊆ Icc 0 n ∧
      Disjoint P (Q P m) ∧ Disjoint (P ∪ Q P m) (E P m) ∧
      (∀ i ∈ range m, Disjoint (shift P (lo m i)) (shift P (hi m i))) ∧
      (∀ i ∈ range m, ∃ x ∈ W P m i, ∀ j ∈ range m, x ∈ W P m j → i = j) := by
  let X := insert (base m (r+2)) (P ∪ Q P m ∪ E P m)
  have hx : base m (r+2) ∈ X := mem_insert_self _ _
  have hne : X.Nonempty := ⟨_, hx⟩
  refine ⟨X.max' hne, X.le_max' _ hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    exact mem_Icc.mpr ⟨Nat.zero_le x, X.le_max' _ (mem_insert_of_mem h)⟩
  · apply disjoint_left.mpr
    intro x hP hQ
    obtain ⟨p, h, he⟩ := mem_image.mp hQ
    change p + 6*m = x at he
    have := within_band D (u := 6*m) (v := 0) h hP le_rfl (Nat.zero_le _) (by omega)
    omega
  · apply disjoint_left.mpr
    intro x hPQ hE
    obtain ⟨i, hi, hw⟩ := mem_biUnion.mp hE
    have hi' := mem_range.mp hi
    obtain ⟨p, hp, he⟩ := flattenW.mp hw
    unfold lo GK07.hi at he
    have hs : ∃ u : ℕ, m ≤ u ∧ u ≤ 5*m ∧ x = p+u := by
      rcases he with h | h
      · exact ⟨m+i, by omega⟩
      · exact ⟨5*m-i, by omega⟩
    obtain ⟨u, hu, hu', he'⟩ := hs
    rcases mem_union.mp hPQ with hP | hQ
    · have := within_band D (u := u) (v := 0) hp hP (by omega) (Nat.zero_le _) (by omega)
      omega
    · obtain ⟨q, hq, eq⟩ := mem_image.mp hQ
      change q+6*m=x at eq
      have := within_band D (u := u) (v := 6*m) hp hq (by omega) le_rfl (by omega)
      omega
  · intro i hi
    have hi' := mem_range.mp hi
    apply disjoint_left.mpr
    intro x hl hh
    obtain ⟨p, hp, ep⟩ := mem_image.mp hl
    obtain ⟨q, hq, eq⟩ := mem_image.mp hh
    change p + (m+i) = x at ep
    change q + (5*m-i) = x at eq
    have := within_band D (u := m+i) (v := 5*m-i) hp hq (by omega) (by omega) (by omega)
    omega
  · intro i hi
    have hi' := mem_range.mp hi
    have ha := D.anchor r le_rfl (by omega)
    refine ⟨base m r + lo m i, flattenW.mpr ⟨_, ha, Or.inl rfl⟩, ?_⟩
    intro j hj hw
    have hj' := mem_range.mp hj
    obtain ⟨p, hp, he⟩ := flattenW.mp hw
    obtain ⟨t, _, ht⟩ := D.place p hp
    unfold lo GK07.hi at he
    unfold near at ht
    have heq : t = r := bases_unique (x := base m r + (m+i)) (m := m)
      (by omega) (by omega) (by omega) (by omega)
    subst t
    have := D.sole r le_rfl (by omega) p hp ht
    omega

end GK07

namespace GK07
open Finset

private theorem shift_inj (P : Finset ℕ) (c : ℕ) :
    Set.InjOn (fun x => x + c) (P : Set ℕ) := by
  intro x _ y _ h
  exact Nat.add_right_cancel h

theorem card_W (P : Finset ℕ) (m i : ℕ)
    (hd : Disjoint (shift P (lo m i)) (shift P (hi m i))) :
    (W P m i).card = 2 * P.card := by
  rw [W, card_union_of_disjoint hd, shift, shift, card_image_of_injOn (shift_inj P _),
    card_image_of_injOn (shift_inj P _), two_mul]

private theorem distance_transfer (P : Finset ℕ) (a b s d : ℕ) (hs : a + b = s) :
    (∑ x ∈ shift P a, ((P.filter fun p => Nat.dist p x = d).card : ℝ)) =
    ∑ x ∈ shift P b, (((shift P s).filter fun p => Nat.dist p x = d).card : ℝ) := by
  simp only [shift, natCast_card_filter, sum_image (shift_inj P a),
    sum_image (shift_inj P b), sum_image (shift_inj P s)]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [show Nat.dist q (p+a) = Nat.dist (p+s) (q+b) by unfold Nat.dist; omega]

private theorem M_on_W (P : Finset ℕ) (m i d : ℕ) (hi' : i ∈ range m)
    (hd : Disjoint (shift P (lo m i)) (shift P (hi m i))) :
    ∑ x ∈ W P m i, M P m d x = 0 := by
  have hlt := mem_range.mp hi'
  have hs : lo m i + hi m i = 6*m := by unfold lo hi; omega
  simp only [W, sum_union hd, M, Q, sum_sub_distrib]
  rw [distance_transfer P (lo m i) (hi m i) (6*m) d hs,
    distance_transfer P (hi m i) (lo m i) (6*m) d ((add_comm _ _).trans hs)]
  exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

theorem valid_of_repr (P : Finset ℕ) (m k n : ℕ) (w t : ℕ → ℝ)
    (hd : ∀ i ∈ range m, Disjoint (shift P (lo m i)) (shift P (hi m i)))
    (hc : ∀ x ∈ E P m, ∃ S ⊆ range m, S.card = k ∧ ∀ i ∈ range m, x ∈ W P m i → i ∈ S)
    (hok : ok m k t) (hr : reprW P m w t) : valid P m n w := by
  constructor
  · intro x hx
    obtain ⟨S, hS, hcard, hcover⟩ := hc x hx
    rw [hr x hx, ← sum_filter]
    constructor
    · exact sum_nonneg fun i hi => hok.1 i (mem_filter.mp hi).1
    · refine le_trans ?_ (hok.2 S hS hcard)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hok.1 i (hS hi))
      intro i hi
      exact hcover i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  intro d _
  calc
    _ = ∑ x ∈ E P m, ∑ i ∈ range m,
        if x ∈ W P m i then M P m d x * t i else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [hr x hx, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro i hi
      have he : (E P m).filter (fun x => x ∈ W P m i) = W P m i := by
        ext x
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
      rw [← sum_filter, he, ← sum_mul, M_on_W P m i d hi (hd i hi), zero_mul]

end GK07

namespace GK07

open Finset

private theorem iso_band (P : Finset ℕ) (m y : ℕ)
    (hp : ∀ p ∈ P, ∃ j, near m (base m j) p) (hy : y ∈ E P m) :
    ∃ j, band m (base m j) y := by
  obtain ⟨i, ihMem, hw⟩ := mem_biUnion.mp hy
  have hi' := mem_range.mp ihMem
  rcases mem_union.mp hw with hl | hr
  · obtain ⟨p, h, e⟩ := mem_image.mp hl
    obtain ⟨j, hj⟩ := hp p h
    refine ⟨j, ?_⟩
    change p + lo m i = y at e
    unfold lo at e
    unfold near at hj
    unfold band
    omega
  · obtain ⟨p, h, e⟩ := mem_image.mp hr
    obtain ⟨j, hj⟩ := hp p h
    refine ⟨j, ?_⟩
    change p + hi m i = y at e
    unfold hi at e
    unfold near at hj
    unfold band
    omega

private theorem iso_base_min (m i : ℕ) : 20*m ≤ base m i := by
  have h : 1 ≤ 2^i := Nat.pow_pos (by decide)
  simpa only [Nat.one_mul, base] using Nat.mul_le_mul_right (20*m) h

private theorem iso_jump (m i j : ℕ) (h : i < j) :
    base m i + base m i ≤ base m j := by
  unfold base
  rw [← Nat.add_mul, ← Nat.mul_two, ← Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

private theorem iso_round (m i j a b : ℕ)
    (h₁ : base m i + base m a < base m b + base m j + 20*m)
    (h₂ : base m b + base m j < base m i + base m a + 20*m) :
    base m i + base m a = base m b + base m j := by
  unfold base at *
  rw [← Nat.add_mul, ← Nat.add_mul] at *
  rcases lt_trichotomy (2^i + 2^a) (2^b + 2^j) with h | h | h
  · have H := Nat.mul_le_mul_right (20*m) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at H
    exact (not_lt_of_ge H h₂).elim
  · rw [h]
  · have H := Nat.mul_le_mul_right (20*m) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at H
    exact (not_lt_of_ge H h₁).elim

private theorem iso_high (m i j a b : ℕ) (hm : 0 < m) (hab : a < b)
    (he : base m i + base m a = base m b + base m j) :
    i = b ∧ base m j = base m a := by
  have h₁ := iso_jump m a b hab
  have h₂ := iso_base_min m a
  have h₃ := iso_base_min m j
  rcases lt_trichotomy i b with h | h | h
  · have := iso_jump m i b h
    omega
  · subst i
    omega
  · have hib := iso_jump m b i h
    rcases lt_trichotomy j i with h' | h' | h'
    · have := iso_jump m j i h'
      omega
    · subst j
      omega
    · have := iso_jump m i j h'
      omega

private theorem iso_ordinary (P : Finset ℕ) (m a b x p y : ℕ)
    (hm : 0 < m) (hp : ∀ z ∈ P, ∃ j, near m (base m j) z)
    (hu : ∀ r ∈ P, near m (base m b) r → r = base m b)
    (hab : a < b) (hax : band m (base m a) x)
    (hP : p ∈ P) (hY : y ∈ E P m)
    (hd : Nat.dist p y = base m b - x) : p = base m b ∧ y = x := by
  obtain ⟨i, hi⟩ := hp p hP
  obtain ⟨j, hj⟩ := iso_band P m y hp hY
  have hd₁ := iso_base_min m a
  have hd₂ := iso_jump m a b hab
  unfold near at hi
  unfold band at hj hax
  unfold Nat.dist at hd
  by_cases h : p ≤ y
  · have := iso_round m j i a b (by omega) (by omega)
    omega
  · have he := iso_round m i j a b (by omega) (by omega)
    obtain ⟨h₁, _⟩ := iso_high m i j a b hm hab he
    subst i
    have := hu p hP hi
    omega

private theorem iso_shifted (P : Finset ℕ) (m a b x p y : ℕ)
    (hm : 0 < m) (hp : ∀ z ∈ P, ∃ j, near m (base m j) z)
    (hab : a < b) (hax : band m (base m a) x)
    (hP : p ∈ P) (hY : y ∈ E P m) :
    Nat.dist (p + 6*m) y = base m b - x ↔
      (base m a ≤ p ∧ p < base m a + m) ∧ y = base m b + 6*m + p - x := by
  obtain ⟨i, hi⟩ := hp p hP
  obtain ⟨j, hj⟩ := iso_band P m y hp hY
  have hd₁ := iso_base_min m a
  have hd₂ := iso_jump m a b hab
  unfold near at hi
  unfold band at hj hax
  unfold Nat.dist
  constructor
  · intro hd
    by_cases h : p + 6*m ≤ y
    · have he := iso_round m j i a b (by omega) (by omega)
      obtain ⟨_, h₁⟩ := iso_high m j i a b hm hab he
      omega
    · have := iso_round m i j a b (by omega) (by omega)
      omega
  · omega

private theorem iso_sum (P F : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) :
    (∑ y ∈ F, ((P.filter fun p => Nat.dist p y = d).card : ℝ) * w y) =
    ∑ p ∈ P, ∑ y ∈ F, if Nat.dist p y = d then w y else 0 := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem isolate (P : Finset ℕ) (m n a b x : ℕ) (w : ℕ → ℝ)
    (hm : 0 < m) (hp : ∀ y ∈ P, ∃ j, near m (base m j) y)
    (hb : base m b ∈ P) (hu : ∀ p ∈ P, near m (base m b) p → p = base m b)
    (hn : base m b ≤ n) (hab : a < b)
    (hx : x ∈ E P m) (hax : band m (base m a) x)
    (hv : valid P m n w) :
    w x = ∑ p ∈ P, if (base m a ≤ p ∧ p < base m a + m) ∧
         base m b + 6*m + p - x ∈ E P m
      then w (base m b + 6*m + p - x) else 0 := by
  let d := base m b - x
  have hlt : x < base m b := by
    have := iso_base_min m a
    have := iso_jump m a b hab
    unfold band at hax
    omega
  have hv' := hv.2 d (mem_Icc.mpr (by unfold d; omega))
  simp only [M, sub_mul, sum_sub_distrib] at hv'
  rw [iso_sum, iso_sum] at hv'
  have hpos : (∑ p ∈ P, ∑ y ∈ E P m, if Nat.dist p y = d then w y else 0) = w x := by
    rw [sum_eq_single_of_mem (base m b) hb]
    · rw [sum_eq_single_of_mem x hx]
      · rw [ite_eq_left (Nat.dist_eq_sub_of_le_right hlt.le)]
      · intro y hy hneq
        apply ite_eq_right
        intro h
        exact hneq (iso_ordinary P m a b x _ y hm hp hu hab hax hb hy h).2
    · intro p hP hneq
      apply sum_eq_zero
      intro y hy
      apply ite_eq_right
      intro h
      exact hneq (iso_ordinary P m a b x p y hm hp hu hab hax hP hy h).1
  rw [hpos] at hv'
  rw [sub_eq_zero.mp hv']
  unfold Q shift
  rw [sum_image (by
    intro p _ q _ h
    change p + 6*m = q + 6*m at h
    omega)]
  apply sum_congr rfl
  intro p hp'
  let z := base m b + 6*m + p - x
  have hh : (∑ y ∈ E P m, if Nat.dist (p+6*m) y = d then w y else 0) =
      ∑ y ∈ E P m, if (base m a ≤ p ∧ p < base m a + m) ∧ y = z then w y else 0 := by
    apply sum_congr rfl
    intro y hy
    exact if_congr (iso_shifted P m a b x p y hm hp hab hax hp' hy) rfl rfl
  rw [hh]
  by_cases h : base m a ≤ p ∧ p < base m a + m
  · simp only [h, true_and, sum_ite_eq', z]
  · simp only [h, false_and, ite_false, sum_const_zero]

end GK07

namespace GK07

open Finset

theorem Design.cover {P : Finset ℕ} {m k r : ℕ} (D : Design P m k r)
    (x : ℕ) (hx : x ∈ E P m) :
    ∃ S ⊆ range m, S.card = k ∧ ∀ i ∈ range m, x ∈ W P m i → i ∈ S := by
  obtain ⟨i₀, hi₀, hw₀⟩ := mem_biUnion.mp hx
  obtain ⟨p₀, hp₀, hp₀'⟩ := flattenW.mp hw₀
  obtain ⟨j, _, hj⟩ := D.place p₀ hp₀
  have hxj : base m j ≤ x ∧ x < base m j + 10*m := by
    unfold near at hj
    unfold lo hi at hp₀'
    have := mem_range.mp hi₀
    omega
  let T := (range m).filter fun i => x ∈ W P m i
  have ht : T.card ≤ (slab P m j).card := by
    apply card_le_card_of_surjOn (fun p => if x < p+3*m then x-p-m else p+5*m-x)
    intro i hiT
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hiT
    obtain ⟨p, hp, he⟩ := flattenW.mp hi₂
    obtain ⟨t, _, ht⟩ := D.place p hp
    have := mem_range.mp hi₁
    unfold near at ht
    unfold lo hi at he
    have h : j = t := bases_unique hxj.1 hxj.2 (by omega) (by omega)
    subst t
    refine ⟨p, mem_filter.mpr ⟨hp, ht⟩, ?_⟩
    change (if x < p+3*m then x-p-m else p+5*m-x) = i
    split <;> omega
  have hsub : T ⊆ range m := filter_subset _ _
  have hle : k ≤ (range m).card := by rw [card_range]; exact D.hk.le
  obtain ⟨S, hTS, hS, heq⟩ := exists_subsuperset_card_eq hsub (ht.trans (D.cap j)) hle
  exact ⟨S, hS, heq, fun i h₁ h₂ => hTS (mem_filter.mpr ⟨h₁, h₂⟩)⟩

end GK07

namespace GK07
open Finset

theorem Design.reflect {P : Finset ℕ} {m k r n : ℕ} (D : Design P m k r)
    (hn : base m (r+2) ≤ n) (w : ℕ → ℝ) (hv : valid P m n w)
    (i : ℕ) (hi' : i < m) :
    w (base m (r+2) + lo m i) = w (base m (r+2) + hi m i) := by
  have hp (y : ℕ) (hy : y ∈ P) : ∃ j, near m (base m j) y := by
    obtain ⟨j, _, hj⟩ := D.place y hy
    exact ⟨j,hj⟩
  have include_anchor (a u : ℕ) (ha : base m a ∈ P) (hu : u = lo m i ∨ u = hi m i) :
      base m a + u ∈ E P m := by
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi', flattenW.mpr ⟨_,ha,?_⟩⟩
    exact hu.imp (congrArg (base m a + ·)) (congrArg (base m a + ·))
  have link (a b u v : ℕ) (ha : r ≤ a) (hab : a < b) (hb : b ≤ r+2)
      (huv : (u = lo m i ∧ v = hi m i) ∨ (u = hi m i ∧ v = lo m i)) :
      w (base m a + u) = w (base m b + v) := by
    have hA := D.anchor a ha (by omega)
    have hB := D.anchor b (by omega) hb
    have hn' : base m b ≤ n := by
      rcases hb.eq_or_lt with h|h
      · exact h.symm ▸ hn
      · have := base_order (m := m) h
        omega
    have hx := include_anchor a u hA (huv.imp And.left And.left)
    have hy := include_anchor b v hB (huv.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    unfold lo hi at huv
    have hax : band m (base m a) (base m a + u) := by unfold band; omega
    rw [isolate P m n a b _ w D.hm hp hB (D.sole b (by omega) hb) hn' hab hx hax hv,
      sum_eq_single_of_mem (base m a) hA]
    · rw [show base m b + 6*m + base m a - (base m a + u) = base m b + v by omega]
      exact ite_eq_left ⟨⟨le_rfl, by omega⟩,hy⟩
    · intro p hP hne
      apply ite_eq_right
      exact fun h => hne (D.sole a ha (by omega) p hP h.1)
  calc
    _ = w (base m r + hi m i) :=
      (link r (r+2) _ _ le_rfl (by omega) le_rfl (Or.inr ⟨rfl,rfl⟩)).symm
    _ = w (base m (r+1) + lo m i) :=
      link r (r+1) _ _ le_rfl (by omega) (by omega) (Or.inr ⟨rfl,rfl⟩)
    _ = _ := link (r+1) (r+2) _ _ (by omega) (by omega) le_rfl (Or.inl ⟨rfl,rfl⟩)

end GK07

namespace GK07
open Finset
variable {P : Finset ℕ} {m k r : ℕ}

lemma ofslot {i x p j : ℕ} (hi : i < m) (hp : near m (base m j) p)
    (h : x = p + lo m i ∨ x = p + GK07.hi m i) :
    band m (base m j) x := by
  unfold near at hp
  unfold lo GK07.hi at h
  unfold band
  omega

lemma Design.placeE (D : Design P m k r) {x : ℕ} (hx : x ∈ E P m) :
    ∃ j ≤ r+2, band m (base m j) x := by
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨p,hp,he⟩ := flattenW.mp hxi
  obtain ⟨j,hj,hjp⟩ := D.place p hp
  exact ⟨j,hj,ofslot (mem_range.mp hi) hjp he⟩

lemma Design.localize (D : Design P m k r) {x p i j : ℕ} (hp : p ∈ P)
    (hi : i < m) (hx : base m j ≤ x ∧ x < base m j + 10*m)
    (he : x = p + lo m i ∨ x = p + GK07.hi m i) :
    near m (base m j) p := by
  obtain ⟨a,_,ha⟩ := D.place p hp
  have h := ofslot hi ha he
  unfold band at h
  have haj : a = j := bases_unique (m := m) (x := x) (by omega) (by omega) hx.1 hx.2
  exact haj ▸ ha

lemma Design.solo (D : Design P m k r) {x i : ℕ}
    (hx : base m (r+2) ≤ x ∧ x < base m (r+2) + 10*m) (hi : i < m) :
    x ∈ W P m i ↔ (x = base m (r+2) + lo m i ∨ x = base m (r+2) + GK07.hi m i) := by
  rw [flattenW]
  constructor
  · rintro ⟨p,hp,he⟩
    rwa [← D.sole (r+2) (by omega) le_rfl p hp (D.localize hp hi hx he)]
  · exact fun h => ⟨_,D.anchor (r+2) (by omega) le_rfl,h⟩

noncomputable def rowWt (m : ℕ) (t : ℕ → ℝ) (x p : ℕ) : ℝ :=
  ∑ i ∈ range m, if x = p + lo m i ∨ x = p + hi m i then t i else 0

lemma rowWt_eq {x p i : ℕ} (t : ℕ → ℝ) (hi : i < m)
    (e : x = p + lo m i ∨ x = p + GK07.hi m i) : rowWt m t x p = t i := by
  unfold rowWt
  rw [sum_eq_single_of_mem i (mem_range.mpr hi), ite_eq_left e]
  intro j hj hne
  have hj' := mem_range.mp hj
  apply ite_eq_right
  unfold lo GK07.hi at e ⊢
  omega

lemma Design.rowRewrite (D : Design P m k r) (x : ℕ) (t : ℕ → ℝ) :
    (∑ p ∈ P, rowWt m t x p) =
      ∑ i ∈ range m, if x ∈ W P m i then t i else 0 := by
  unfold rowWt
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  by_cases hx : x ∈ W P m i
  · rw [ite_eq_left hx]
    obtain ⟨p,hp,he⟩ := flattenW.mp hx
    rw [sum_eq_single_of_mem p hp, ite_eq_left he]
    intro q hq hne
    apply ite_eq_right
    intro hq'
    obtain ⟨j,_,hj⟩ := D.place p hp
    have h := ofslot hi' hj he
    unfold band at h
    have h' := D.localize (j := j) hq hi' (by omega) hq'
    unfold near at hj h'
    unfold lo GK07.hi at he hq'
    omega
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun p hp => ite_eq_right (fun h => hx (flattenW.mpr ⟨p,hp,h⟩))

end GK07

namespace GK07
open Finset
variable {P : Finset ℕ} {m k r n : ℕ}

lemma Design.readRow (D : Design P m k r) (a x : ℕ) (w t : ℕ → ℝ)
    (ht : ∀ i < m, ∀ y ∈ W P m i, base m (r+2) ≤ y → y < base m (r+2)+10*m → w y = t i)
    (hx : band m (base m a) x) (p : ℕ) (hp : p ∈ P) :
    (if (base m a ≤ p ∧ p < base m a + m) ∧ base m (r+2)+6*m+p-x ∈ E P m
      then w (base m (r+2)+6*m+p-x) else 0) = rowWt m t x p := by
  let y := base m (r+2)+6*m+p-x
  have bounds (h : base m a ≤ p ∧ p < base m a + m) :
      base m (r+2) ≤ y ∧ y < base m (r+2)+10*m := by
    unfold band at hx
    unfold y
    omega
  split
  · rename_i h
    obtain ⟨i,hi,hwi⟩ := mem_biUnion.mp h.2
    have hib := mem_range.mp hi
    have hy := bounds h.1
    have he := (D.solo hy hib).mp hwi
    have he' : x = p + lo m i ∨ x = p + GK07.hi m i := by
      unfold lo GK07.hi at he ⊢
      unfold y at he
      unfold band at hx
      have := h.1
      omega
    exact (ht i hib y hwi hy.1 hy.2).trans (rowWt_eq t hib he').symm
  · rename_i h
    symm
    unfold rowWt
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    intro he
    have hib := mem_range.mp hi
    have hpx := D.localize (j := a) hp hib (by unfold band at hx; omega) he
    refine h ⟨hpx,mem_biUnion.mpr ⟨i,hi,(D.solo (bounds hpx) hib).mpr ?_⟩⟩
    unfold lo GK07.hi at he ⊢
    unfold y
    omega


theorem Design.recover (D : Design P m k r) (hn : base m (r+2) ≤ n)
    (w : ℕ → ℝ) (hv : valid P m n w) : ∃ t, ok m k t ∧ reprW P m w t := by
  let t := fun i => w (base m (r+2) + lo m i)
  have hb := D.anchor (r+2) (by omega) le_rfl
  have ht (i : ℕ) (hi' : i < m) (y : ℕ) (hy : y ∈ W P m i)
      (h1 : base m (r+2) ≤ y) (h2 : y < base m (r+2)+10*m) : w y = t i := by
    rcases (D.solo ⟨h1,h2⟩ hi').mp hy with he|he
    · rw [he]
    · rw [he]; exact (D.reflect hn w hv i hi').symm
  have hplace (y : ℕ) (hy : y ∈ P) : ∃ j, near m (base m j) y := by
    obtain ⟨j,_,hj⟩ := D.place y hy
    exact ⟨j,hj⟩
  have hr : reprW P m w t := by
    intro x hx
    obtain ⟨a,ha,hax⟩ := D.placeE hx
    rcases ha.eq_or_lt with heq|hlt
    · subst a
      unfold band at hax
      obtain ⟨i,hi,hwi⟩ := mem_biUnion.mp hx
      have hib := mem_range.mp hi
      have h1 : base m (r+2) ≤ x := by omega
      have h2 : x < base m (r+2)+10*m := by omega
      rw [ht i hib x hwi h1 h2,sum_eq_single_of_mem i hi,ite_eq_left hwi]
      intro j hj hne
      apply ite_eq_right
      intro hwj
      have hjb := mem_range.mp hj
      have hei := (D.solo ⟨h1,h2⟩ hib).mp hwi
      have hej := (D.solo ⟨h1,h2⟩ hjb).mp hwj
      unfold lo GK07.hi at hei hej
      omega
    · rw [isolate P m n a (r+2) x w D.hm hplace hb (D.sole _ (by omega) le_rfl)
        hn hlt hx hax hv, ← D.rowRewrite]
      exact sum_congr rfl (D.readRow a x w t ht hax)
  have ht0 (i : ℕ) (hi : i ∈ range m) : 0 ≤ t i :=
    (hv.1 _ (mem_biUnion.mpr ⟨i,hi,flattenW.mpr ⟨_,hb,Or.inl rfl⟩⟩)).1
  refine ⟨t,⟨ht0,?_⟩,hr⟩
  intro S hS hk
  obtain ⟨x,hx,hw⟩ := D.full S hS hk
  have hsub : S ⊆ (range m).filter fun i => x ∈ W P m i :=
    fun i hi => mem_filter.mpr ⟨hS hi,hw i hi⟩
  have hle := (hv.1 x hx).2
  rw [hr x hx, ← sum_filter] at hle
  exact le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => ht0 i (mem_filter.mp hi).1)) hle

end GK07
open GK07

theorem Conjectures.TriangleLogSaving.Gk07 : (open scoped Classical in
∀ m k : ℕ, 2 ≤ k → k < m →
∃ n : ℕ, ∃ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n ∧
 Disjoint P Q ∧ Disjoint (P ∪ Q) E ∧ P.Nonempty ∧
 (∃ s : ℕ, 0 < s ∧ Q = P.image (fun x => x+s)) ∧
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let Jm := Finset.range m
let ok := fun t : ℕ → ℝ => (∀ i ∈ Jm, 0 ≤ t i) ∧
 (∀ S ⊆ Jm, S.card = k → ∑ i ∈ S, t i ≤ 1)
∃ W : ℕ → Finset ℕ, ∃ b : ℕ, 0 < b ∧
 (∀ i ∈ Jm, W i ⊆ E ∧ (W i).card = b ∧
   ∃ x ∈ W i, ∀ j ∈ Jm, x ∈ W j → i = j) ∧
 ∀ w : ℕ → ℝ, valid w ↔ ∃ t, ok t ∧
   ∀ x ∈ E, w x = ∑ i ∈ Jm, if x ∈ W i then t i else 0) := by
  intro m k hk hl
  obtain ⟨P,r,D⟩ := GK07.build m k hk hl
  obtain ⟨n,hn,hsub,hq,he,hd,hu⟩ := D.bounds
  have hp : P.Nonempty := ⟨base m r,D.anchor r le_rfl (by omega)⟩
  refine ⟨n,P,Q P m,E P m,hsub,hq,he,hp,⟨6*m,by omega,rfl⟩,W P m,2*P.card,?_,?_,?_⟩
  · exact Nat.mul_pos (by decide) (Finset.card_pos.mpr hp)
  · intro i hi
    exact ⟨fun x h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩,card_W P m i (hd i hi),hu i hi⟩
  · intro w
    constructor
    · exact D.recover hn w
    · rintro ⟨t,hok,hr⟩
      exact valid_of_repr P m k n w t hd D.cover hok hr
