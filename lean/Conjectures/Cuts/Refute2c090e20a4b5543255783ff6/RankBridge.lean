import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   The sign and determinant arguments adapt the community proof of OA03
   (WOa03, Oa03/Geometry.lean, Shape.lean and Algebra.lean). Here the
   parent condition gives a uniform bound, independently of the edits. -/
open Finset
namespace OA09Rank

def D := range 171
def I := range 179
def P := range 28
def K := Ico 28 179
noncomputable def lin (U : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

abbrev Rows := ℕ → Finset ℕ
def Edge (r : Rows) (i j : ℕ) : Prop :=
  ¬ Disjoint (r i) (r j) ∧ (r i ≠ r j → ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i)

def Independent (r : Rows) : Prop :=
  ∀ S : Finset ℕ, S ⊆ I → 2 ≤ S.card → S.card ≤ 3 →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Edge r i j) →
    ∀ d : ℕ → ℝ, (∀ i ∈ I, i ∉ S → lin (r i) d = 0) →
      (∀ i ∈ S, lin (r i) d ≠ 0) → False

lemma mass {u : Finset ℕ} (hu : u ⊆ D) (w : ℕ → ℝ) :
    lin u w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ u, w x := by
  have he : D.filter (fun x => x ∈ u) = u := by
    ext x
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
  conv_rhs => rhs; rhs; rw [← he, sum_filter]
  rw [mul_sum,← sum_sub_distrib]
  unfold lin
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma strict_mass {w : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) {u v : Finset ℕ}
    (hv : v ⊆ D) (hs : u ⊆ v) (hne : u ≠ v) :
    (∑ x ∈ u, w x) < ∑ x ∈ v, w x := by
  have he : ∃ x ∈ v, x ∉ u := by
    by_contra! h
    exact hne (Subset.antisymm hs h)
  obtain ⟨x,hx,hn⟩ := he
  rw [← sum_sdiff hs]
  have hp : 0 < ∑ x ∈ v \ u, w x := sum_pos (fun y hy => hw y (hv (mem_sdiff.mp hy).1))
    ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  exact lt_add_of_pos_left _ hp

set_option maxRecDepth 32768 in
lemma balanced_edge {r : Rows} {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    {i j : ℕ} (si : r i ⊆ D) (sj : r j ⊆ D)
    (ci : (r i).card ≤ 26) (cj : (r j).card ≤ 26)
    (zi : lin (r i) m = 0) (zj : lin (r j) m = 0) :
    Edge r i j := by
  rw [mass si] at zi
  rw [mass sj] at zj
  refine ⟨?_,fun hij => ⟨?_,?_⟩⟩
  · intro h
    have ne : r i ∪ r j ≠ D := by
      intro e
      have t := card_union_le (r i) (r j)
      rw [e] at t
      have n : D.card = 171 := card_range _
      omega
    have hh := strict_mass hm (Subset.refl D) (union_subset si sj) ne
    rw [sum_union h] at hh
    linarith only [zi,zj,hh]
  · intro h
    linarith only [zi,zj,strict_mass hm sj h hij]
  · intro h
    linarith only [zi,zj,strict_mass hm si h hij.symm]

lemma lin_sum (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (w+v) = lin U w + lin U v := by
  rw [lin,lin,lin,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply]
  split <;> ring

lemma lin_diff (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (w-v) = lin U w - lin U v := by
  rw [lin,lin,lin,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply]
  split <;> ring

def Bad (H : Finset (Finset ℕ)) : Prop :=
  (∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0) ∧
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧ (∃ x ∈ D, w x ≠ v x) ∧
    ∀ U ∈ H, (lin U w)^2 = (lin U v)^2

def decode (L : List ℕ) : Finset (Finset ℕ) :=
  L.toFinset.image (fun n => D.filter (fun x => n.testBit x))

theorem impossible {r : Rows}
    (subset : ∀ i ∈ I, r i ⊆ D)
    (small : ∀ i ∈ I, (r i).card ≤ 26)
    (cap : ∀ S ⊆ I, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Edge r i j) → S.card ≤ 3)
    (indep : Independent r) : ¬ Bad (I.image r) := by
  classical
  rintro ⟨erase,w,v,positive,distinct,h⟩
  have equal (i : ℕ) (hi : i ∈ I) := h _ (mem_image_of_mem r hi)
  let S := I.filter fun i => lin (r i) (w-v) ≠ 0
  have hs : S ⊆ I := filter_subset _ _
  have nz (i : ℕ) (hi : i ∈ S) : lin (r i) (w-v) ≠ 0 := (mem_filter.mp hi).2
  have zero (i : ℕ) (hi : i ∈ I) (h : i ∉ S) : lin (r i) (w-v) = 0 :=
    not_not.mp fun hu => h (mem_filter.mpr ⟨hi,hu⟩)
  have two : 2 ≤ S.card := by
    by_contra! small
    have one : ∃ e ∈ I, S ⊆ {e} := by
      rcases S.eq_empty_or_nonempty with he|⟨e,he⟩
      · exact ⟨0,mem_range.mpr (by decide),he ▸ empty_subset _⟩
      · exact ⟨e,hs he,fun x hx => mem_singleton.mpr (card_le_one.mp (by omega : S.card ≤ 1) x hx e he)⟩
    obtain ⟨e,he,he'⟩ := one
    obtain ⟨x,hx,hne⟩ := distinct
    apply sub_ne_zero.mpr hne
    apply erase _ (mem_image_of_mem r he) (w-v) _ x hx
    intro U hu
    obtain ⟨ne,hw⟩ := mem_erase.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact zero i hi (fun h => ne (congrArg r (mem_singleton.mp (he' h))))
  have balanced (i : ℕ) (hi : i ∈ S) : lin (r i) (w+v) = 0 := by
    have prod : lin (r i) (w-v) * lin (r i) (w+v) = 0 := by
      rw [lin_diff,lin_sum,mul_comm,← sq_sub_sq,equal _ (hs hi),sub_self]
    exact (mul_eq_zero.mp prod).resolve_left (nz i hi)
  have edges : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Edge r i j := by
    intro i hi j hj h
    exact balanced_edge (fun x hx => add_pos (positive x hx).1 (positive x hx).2)
      (subset _ (hs hi)) (subset _ (hs hj))
      (small _ (hs hi)) (small _ (hs hj)) (balanced i hi) (balanced j hj)
  exact indep S hs two (cap S hs edges) edges (w-v) zero nz



abbrev Col := ℤ × ℤ × ℤ

def minor (p q : Col) : ℤ := p.1 * q.2.1 - q.1 * p.2.1

def vol (p q s : Col) : ℤ :=
  minor p q * s.2.2 - minor p s * q.2.2 + minor q s * p.2.2

def Relation (r : Rows) (u : ℕ → ℤ) : Prop :=
  ∀ x ∈ D, (∑ i ∈ I, u i) = 2 * ∑ i ∈ I.filter (fun i => x ∈ r i), u i

lemma signal_zero {r : Rows} {u : ℕ → ℤ} (hu : Relation r u)
    (d : ℕ → ℝ) : ∑ i ∈ I, (u i : ℝ) * lin (r i) d = 0 := by
  simp_rw [lin,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have hz : (∑ i ∈ I, (u i : ℝ)) = 2 * ∑ i ∈ I.filter (fun i => x ∈ r i), (u i : ℝ) := by
    exact_mod_cast hu x hx
  rw [sum_filter] at hz
  have hz' := congrArg (fun z => z * d x) (sub_eq_zero.mpr hz)
  simp only [sub_mul,mul_assoc,sum_mul,zero_mul] at hz'
  rw [← hz',mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

lemma active_zero {r : Rows} {u : ℕ → ℤ} (hu : Relation r u)
    {S : Finset ℕ} (hs : S ⊆ I) {d : ℕ → ℝ}
    (hz : ∀ i ∈ I, i ∉ S → lin (r i) d = 0) :
    ∑ i ∈ S, (u i : ℝ) * lin (r i) d = 0 := by
  rw [sum_subset hs (fun i hi hn => by rw [hz i hi hn,mul_zero])]
  exact signal_zero hu d

lemma pair_eq (p q : Col) (u v : ℝ) (hu : u ≠ 0)
    (h₁ : (p.1 : ℝ)*u + q.1*v = 0) (h₂ : (p.2.1 : ℝ)*u + q.2.1*v = 0) :
    minor p q = 0 := by
  have h : (minor p q : ℝ)*u = 0 := by
    unfold minor
    push_cast
    linear_combination (q.2.1 : ℝ) * h₁ - (q.1 : ℝ) * h₂
  exact_mod_cast (mul_eq_zero.mp h).resolve_right hu

lemma triple_eq (p q s : Col) (u v w : ℝ) (hu : u ≠ 0)
    (h₁ : (p.1 : ℝ)*u + (q.1*v + s.1*w) = 0)
    (h₂ : (p.2.1 : ℝ)*u + (q.2.1*v + s.2.1*w) = 0)
    (h₃ : (p.2.2 : ℝ)*u + (q.2.2*v + s.2.2*w) = 0) :
    vol p q s = 0 := by
  have h : (vol p q s : ℝ)*u = 0 := by
    unfold vol minor
    push_cast
    linear_combination ((q.2.1 : ℝ)*s.2.2 - (q.2.2 : ℝ)*s.2.1)*h₁ +
      ((q.2.2 : ℝ)*s.1 - (q.1 : ℝ)*s.2.2)*h₂ +
      ((q.1 : ℝ)*s.2.1 - (q.2.1 : ℝ)*s.1)*h₃
  exact_mod_cast (mul_eq_zero.mp h).resolve_right hu

lemma ordered (S : Finset ℕ) (h₂ : 2 ≤ S.card) (h₃ : S.card ≤ 3) :
    (∃ i j, i < j ∧ S = {i,j}) ∨
    (∃ i j k, i < j ∧ j < k ∧ S = {i,j,k}) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  let i := S.min' hs
  have hi : i ∈ S := S.min'_mem hs
  let T := S.erase i
  have ht : T.card = S.card - 1 := card_erase_of_mem hi
  have less (j : ℕ) (hj : j ∈ T) : i < j :=
    lt_of_le_of_ne (min'_le S j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
  have eq : S = insert i T := (insert_erase hi).symm
  by_cases h : T.card = 1
  · obtain ⟨j,hj⟩ := card_eq_one.mp h
    exact .inl ⟨i,j,less j (hj ▸ mem_singleton_self j),by rw [eq,hj]⟩
  obtain ⟨j,k,hne,hjk⟩ := card_eq_two.mp (show T.card = 2 by omega)
  right
  rcases lt_or_gt_of_ne hne with a | a
  · exact ⟨i,j,k,less j (by rw [hjk];simp),a,by rw [eq,hjk]⟩
  · exact ⟨i,k,j,less k (by rw [hjk];simp),a,by rw [eq,hjk,pair_comm]⟩

theorem byMinors {r : Rows} (g : ℕ → Col)
    (rel₁ : Relation r (fun i => (g i).1))
    (rel₂ : Relation r (fun i => (g i).2.1))
    (rel₃ : Relation r (fun i => (g i).2.2))
    (pair : ∀ i ∈ I, ∀ j ∈ I, i < j → Edge r i j → minor (g i) (g j) ≠ 0)
    (triple : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i < j → j < k →
      Edge r i j → Edge r i k → Edge r j k → vol (g i) (g j) (g k) ≠ 0) :
    Independent r := by
  intro S hs h₂ h₃ adj d hz nz
  have a := active_zero rel₁ hs hz
  have b := active_zero rel₂ hs hz
  have c := active_zero rel₃ hs hz
  rcases ordered S h₂ h₃ with ⟨i,j,hij,rfl⟩ | ⟨i,j,k,hij,hjk,rfl⟩
  · have mi : i ∈ ({i,j} : Finset ℕ) := by simp
    have mj : j ∈ ({i,j} : Finset ℕ) := by simp
    simp only [sum_pair hij.ne] at a b
    exact pair i (hs mi) j (hs mj) hij (adj i mi j mj hij.ne)
      (pair_eq (g i) (g j) _ _ (nz i mi) a b)
  · have mi : i ∈ ({i,j,k} : Finset ℕ) := by simp
    have mj : j ∈ ({i,j,k} : Finset ℕ) := by simp
    have mk : k ∈ ({i,j,k} : Finset ℕ) := by simp
    have hi : i ∉ ({j,k} : Finset ℕ) := by simp [hij.ne,(hij.trans hjk).ne]
    simp only [sum_insert hi,sum_pair hjk.ne] at a b c
    exact triple i (hs mi) j (hs mj) k (hs mk) hij hjk
      (adj i mi j mj hij.ne) (adj i mi k mk (hij.trans hjk).ne) (adj j mj k mk hjk.ne)
      (triple_eq (g i) (g j) (g k) _ _ _ (nz i mi) a b c)

end OA09Rank
