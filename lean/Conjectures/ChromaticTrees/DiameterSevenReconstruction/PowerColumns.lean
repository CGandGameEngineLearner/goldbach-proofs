import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PrimitiveRow

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowProjection
/-!
# A shared maximal deleted-constant record suffices on one side

Project the label coordinates in the direction of two candidate rows.
Once the projected products share a root their missing constant is fixed.
A simple label makes the projected equality integral, so the support
of each discrepant pair contains a whole copy of one of the two rows.
-/
noncomputable section
open Polynomial
namespace D7.Lock
open RowRec

def project (c d : Row) (i j : ℕ) :=
  curve j - if j=i then form curve c - form curve d else 0

lemma projection (c d : Row) (i : ℕ) (a : Row) :
    form (project c d i) a =
      form curve a - C (a.count i:ℚ) * (form curve c - form curve d) := by
  induction a using Multiset.induction_on with
  | empty => simp [form]
  | cons j a ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.count_cons,project]
    simp only [form,Multiset.map_cons,Multiset.sum_cons]
    by_cases he : j=i
    · subst j
      simp
      ring
    simp [he,Ne.symm he]
    ring

lemma project_pair {c d : Row} {i : ℕ} (hc : c.count i=1) (hd : d.count i=0) :
    form (project c d i) c=form (project c d i) d := by
  rw [projection,projection,hc,hd]
  simp

lemma project_lower {a b c d : Row} {i : ℕ} (disj : ∀ j ∈ c, j ∉ d)
    (e : form (project c d i) a=form (project c d i) b) (lt : b.count i<a.count i) :
    c ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro j
  by_cases hj : j ∈ c
  · rw [projection,projection] at e
    have a₁ := congrArg (fun f : Poly => f.coeff j) e
    simp only [coeff_sub,coeff_C_mul,form_coeff,Multiset.count_eq_zero.mpr (disj j hj),
      Nat.cast_zero,sub_zero] at a₁
    have h : (b.count i:ℚ)+1 ≤ a.count i := by exact_mod_cast lt
    have b₀ : 0 ≤ (b.count j:ℚ) := by positivity
    have c₀ : 0 ≤ (c.count j:ℚ) := by positivity
    have g : (c.count j:ℚ) ≤ a.count j := by nlinarith
    exact_mod_cast g
  simp [Multiset.count_eq_zero.mpr hj]

lemma meet {A B : Side} {c d : Row} (hc : c ∈ A) (hd : d ∈ B) (x : ℕ → Poly)
    (he : form x c=form x d) (eq : G labels A=G labels B) :
    A.map (form x)=B.map (form x) := by
  have hg : G x A=G x B := by rw [←labels_G,←labels_G,eq]
  obtain ⟨w,hw⟩ := (G_iff x A B).mp hg
  have hv := congrArg (eval (-(form x c))) hw
  obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hd
  simp [full,product_cons,he] at hv
  have hz : w=0 := by simpa [eq_comm] using hv
  rw [hz,map_zero] at hw
  exact product_injective (sub_eq_zero.mp hw)

lemma sum_tag (s : Side) : (s.map (form curve)).sum=form curve s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [form]
  | cons c s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih]
    simp [form]

lemma sum_of_G {A B : Side} (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) : A.sum=B.sum := by
  have hg : G curve A=G curve B := by rw [←labels_G,←labels_G,eq]
  have h := (G_elementary curve hs).mp hg 1 ha
  simp only [Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map,Function.comp_def,
    Multiset.prod_singleton] at h
  apply curve_injective
  rw [←sum_tag,←sum_tag]
  exact h

lemma no_intersection {A B : Side} (ne : A≠B) (he : G labels A=G labels B)
    {c : Row} (hc : c ∈ A) : c ∉ B := by
  intro hd
  exact ne (Multiset.map_injective curve_injective (meet hc hd curve rfl he))

lemma mem_sum {i : ℕ} (B : Side) (h : i ∈ B.sum) : ∃ b ∈ B, i ∈ b := by
  induction B using Multiset.induction_on with
  | empty => simp at h
  | cons b B ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨b,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨c,hc,k⟩ := ih h
    exact ⟨c,Multiset.mem_cons_of_mem hc,k⟩

theorem force {A B : Side} {c d : Row} {i : ℕ} (hc : c ∈ A) (hd : d ∈ B)
    (maxA : ∀ a ∈ A, a.card ≤ c.card) (maxB : ∀ b ∈ B, b.card ≤ c.card)
    (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) (disj : ∀ j ∈ c, j ∉ d)
    (hi : c.count i=1) (hn : d.count i=0) : A=B := by
  by_contra ne
  have p := meet hc hd _ (project_pair hi hn) eq
  have hm : i ∈ B.sum := by
    rw [←sum_of_G hs ha eq]
    obtain ⟨x,hx⟩ := Multiset.exists_cons_of_mem hc
    rw [hx,Multiset.sum_cons]
    exact Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp (by omega)))
  obtain ⟨b,hb,hbi⟩ := mem_sum B hm
  have hk : form (project c d i) b ∈ A.map (form (project c d i)) := by
    rw [p]
    exact Multiset.mem_map.mpr ⟨b,hb,rfl⟩
  obtain ⟨a,h₁,h₂⟩ := Multiset.mem_map.mp hk
  rcases lt_trichotomy (a.count i) (b.count i) with l|l|l
  · have e := Multiset.eq_of_le_of_card_le (project_lower disj h₂.symm l) (maxB b hb)
    exact no_intersection ne eq hc (e.symm ▸ hb)
  · rw [projection,projection,l] at h₂
    have e := curve_injective (sub_left_inj.mp h₂)
    exact no_intersection ne eq h₁ (e.symm ▸ hb)
  · have e := Multiset.eq_of_le_of_card_le (project_lower disj h₂ l) (maxA a h₁)
    have hpos := Multiset.count_pos.mpr hbi
    rw [←e,hi] at l
    omega

/-- A single overlap of the deleted-constant records at the largest
size removes the constant ambiguity in the whole side. -/
theorem overlap {A B : Side} {c d : Row} (hc : c ∈ A) (hd : d ∈ B)
    (maxA : ∀ a ∈ A, a.card ≤ c.card) (maxB : ∀ b ∈ B, b.card ≤ d.card)
    (sz : c.card=d.card) (hp : 0<c.card)
    (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) (shared : N c=N d) : A=B := by
  by_cases e : c=d
  · subst d
    exact Multiset.map_injective curve_injective (meet hc hd curve rfl eq)
  have disj (i : ℕ) (hi : i ∈ c) (hj : i ∈ d) := e (shared_root shared hi hj)
  have pp := hp
  rw [sz] at pp
  rcases separated shared e (Multiset.card_pos.mp hp) (Multiset.card_pos.mp pp) with
    ⟨i,h,k⟩ | ⟨i,h,k⟩
  · exact force hc hd maxA (fun b hb => (maxB b hb).trans_eq sz.symm) hs ha eq disj h k
  exact (force hd hc maxB (fun a h => (maxA a h).trans_eq sz) hs.symm (ha.trans_eq hs)
    eq.symm (fun i hi hj => disj i hj hi) h k).symm

end D7.Lock
end

-- Original module D7.PowerColumns
/-!
# Recovering type-by-label incidence by descending degree

When the inner vertices have no original leaf neighbours, an ordinary
edge records the size p of a row and one of its labels, as an unordered
pair. The missing direction is supplied by the first p-1 reciprocal
power sums and the cardinality of the row.
-/

noncomputable section
open Polynomial
namespace D7.Inc
open RowRec

def node (i : ℕ) := -reciprocal i
def power (c : Row) (k : ℕ) := moment (c.map node) k

lemma monic_size (c : Row) : (N c).natDegree=c.card := by
  apply le_antisymm
  · exact (natDegree_sub_le _ _).trans (by simp [monicRow_degree])
  by_cases h : c.card=0
  · omega
  apply le_natDegree_of_ne_zero
  rw [N_top c (Nat.pos_of_ne_zero h) rfl]
  exact one_ne_zero

lemma reversed (c : Row) (k : ℕ) (h : k≤c.card) :
    (elementary (c.map node)).coeff k=(monicRow c).coeff (c.card-k) := by
  induction c using Multiset.induction_on generalizing k with
  | empty =>
    have : k=0 := by simpa using h
    subst k
    simp [monicRow,elementary]
  | cons i c ih =>
    rw [Multiset.card_cons] at h ⊢
    rw [Multiset.map_cons,elementary_cons,Lock.add_label]
    cases k with
    | zero =>
      have e := (monicRow_monic (i ::ₘ c)).coeff_natDegree
      rw [monicRow_degree,Multiset.card_cons,Lock.add_label] at e
      rw [Nat.sub_zero,e,←elementary_cons,elementary_zero]
    | succ k =>
      rw [Nat.add_sub_add_right,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,
        coeff_X_mul,sub_mul,coeff_sub,coeff_C_mul,ih k (by omega),node]
      by_cases t : k=c.card
      · subst k
        have q := coeff_eq_zero_of_natDegree_lt (p:=elementary (c.map node))
          (show (elementary (c.map node)).natDegree<c.card+1 from
            (elementary_bound _).trans_lt (by simp))
        rw [q,Nat.sub_self,coeff_X_mul_zero]
        ring
      rw [ih _ (by omega),show c.card-k=c.card-(k+1)+1 by omega,coeff_X_mul]
      ring

lemma low_power {c d : Row} (h : N c=N d) {k : ℕ} (hk : k<c.card) :
    power c k=power d k := by
  have hs : c.card=d.card := by rw [←monic_size,h,monic_size]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases e : k=0
    · subst k
      simp [power,moment,hs]
    have hz := newton_first (L:=c.map node) (M:=d.map node) (Nat.pos_of_ne_zero e)
      (fun j _ hj => ih j hj (hj.trans hk))
    have hh := congrArg (fun q : Poly => q.coeff (c.card-k)) h
    simp only [N,coeff_sub,coeff_C,ite_eq_right (by omega : c.card-k≠0),sub_zero] at hh
    rw [reversed _ _ hk.le,reversed _ _ (by omega),←hs,hh,sub_self,mul_zero] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by norm_num)))

lemma group_monic {A B : Side} (h : A.map N=B.map N) (p : ℕ) :
    (group A p).map N=(group B p).map N := by
  have e := congrArg (Multiset.filter fun f : Poly => p=f.natDegree) h
  simpa only [Multiset.filter_map,Function.comp_def,monic_size,group] using e

lemma group_card_eq {A B : Side} (h : A.map N=B.map N) (p : ℕ) :
    (group A p).card=(group B p).card := by
  simpa only [Multiset.card_map] using congrArg Multiset.card (group_monic h p)

lemma power_add (c d : Row) (k : ℕ) : power (c+d) k=power c k+power d k := by
  simp [power,moment]

lemma power_union {A B : Side} (h : A.map N=B.map N) (p k : ℕ) (hk : k<p) :
    power (group A p).sum k=power (group B p).sum k := by
  have e := group_monic h p
  have hp (a : Row) (ha : a ∈ group A p) := (Multiset.mem_filter.mp ha).2
  suffices ∀ U V : Side, U.map N=V.map N → (∀ a ∈ U, p=a.card) →
      power U.sum k=power V.sum k from this _ _ e hp
  intro U V he
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at he
  induction he with
  | zero => exact fun _ => rfl
  | @cons a b U V eq _ ih =>
    intro hc
    have h₀ := hc a (Multiset.mem_cons_self ..)
    rw [Multiset.sum_cons,Multiset.sum_cons,power_add,power_add,low_power eq
      (show k<a.card by omega),ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))]

end D7.Inc
end
